module

public import Paper.ExteriorMetric

@[expose] public section

open Set Matrix Module Filter Topology
noncomputable section
namespace Paper
namespace Bochner
open Compound
variable {I J : Type*} [LinearOrder I] [LinearOrder J] [Fintype I] [Fintype J]
    {p : ℕ} {i j k : I} {A B C R : Matrix I I ℝ}

open scoped MatrixOrder

/-! ## Differentiation of the metric on forms -/

variable {M : ℝ → Matrix I I ℝ} {a b : ℝ → Total I} {u v : Total I} {t : ℝ}

omit [LinearOrder I] in
theorem dot_derivative (ha : HasDerivAt a u t) (hb : HasDerivAt b v t) :
    HasDerivAt (fun s => a s ⬝ᵥ b s) (u ⬝ᵥ b t + a t ⬝ᵥ v) t := by
  simp only [dotProduct,← Finset.sum_add_distrib]
  apply HasDerivAt.fun_sum
  intro i _
  exact (hasDerivAt_pi.mp ha i).mul (hasDerivAt_pi.mp hb i)

theorem metric_deriv (A D : Matrix I I ℝ)
    (h : ∀ i j, HasDerivAt (fun x => M x i j) ((A * M t + M t * Dᵀ) i j) t)
    (ha : HasDerivAt a u t) (hb : HasDerivAt b v t) :
    HasDerivAt (fun x => metric (M x) (a x) (b x))
      (metric (M t) (u + slot D (a t)) (b t) +
        metric (M t) (a t) (v + slot A (b t))) t := by
  have hh := dot_derivative ha (velocity_deriv A Dᵀ h hb)
  simp only [velocity,dotProduct_add,← slot_dot] at hh
  simp only [map_add,LinearMap.add_apply,metric_eq]
  convert hh using 1
  abel

namespace Jet
variable (P : Jet I)

theorem dual_db (i : I) : P.db i = (-P.Γ i) * P.B + P.B * (-P.dual i)ᵀ := by
  rw [← P.db_symm,db,transpose_neg,transpose_add,transpose_mul,transpose_mul,P.symm,
    transpose_transpose,add_comm,transpose_neg,Matrix.mul_neg,Matrix.neg_mul,neg_add]

theorem metric_rate (i : I) (h₀ : M t = P.B)
    (h : ∀ j k, HasDerivAt (fun x => M x j k) (P.db i j k) t)
    (ha : HasDerivAt a u t) (hb : HasDerivAt b v t) :
    HasDerivAt (fun x => metric (M x) (a x) (b x))
      (metric P.B (u - slot (P.dual i) (a t)) (b t) +
        metric P.B (a t) (v - slot (P.Γ i) (b t))) t := by
  have hh := metric_deriv (-P.Γ i) (-P.dual i) (M:=M) (by rw [h₀,← P.dual_db]; exact h) ha hb
  rwa [h₀,map_neg,map_neg,_root_.neg_apply,_root_.neg_apply,← sub_eq_add_neg,← sub_eq_add_neg] at hh

theorem metric_density (i : I) {w : ℝ → ℝ} {r : ℝ} (hw : HasDerivAt w (w t*(P.density i+r)) t)
    (h₀ : M t = P.B) (h : ∀ j k, HasDerivAt (fun x => M x j k) (P.db i j k) t)
    (ha : HasDerivAt a u t) (hb : HasDerivAt b v t) :
    HasDerivAt (fun x => w x * metric (M x) (a x) (b x))
      (w t * (metric P.B (u - slot (P.Γ i) (a t) + P.action i (a t) + r • a t) (b t) +
        metric P.B (a t) (v - slot (P.Γ i) (b t)))) t := by
  have hh := hw.mul (P.metric_rate i h₀ h ha hb)
  rw [h₀] at hh
  convert hh using 1
  simp only [action,dual,map_add,map_sub,_root_.add_apply,_root_.sub_apply,
    _root_.smul_apply,map_smul,LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,
    smul_eq_mul,show (1:Op I) (a t) = a t from rfl]
  ring

end Jet

end Bochner
end Paper
end
