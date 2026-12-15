module

public import Paper.DerivativeOfPull
public import Paper.JetCartan

@[expose] public section

open Set Matrix Module Filter Topology
noncomputable section
namespace Paper
namespace Bochner
open Compound
variable {I J : Type*} [LinearOrder I] [LinearOrder J] [Fintype I] [Fintype J]
    {p : ℕ} {i j k : I} {A B C R : Matrix I I ℝ}

open DeRham
open scoped ContDiff
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

open scoped MatrixOrder

/-! ## The pointwise metric on the exterior algebra -/

def metric (B : Matrix I I ℝ) : Total I →ₗ[ℝ] Total I →ₗ[ℝ] ℝ where
  toFun a := {
    toFun b := a ⬝ᵥ rep B b
    map_add' := fun _ _ => by rw [map_add,dotProduct_add]
    map_smul' := fun _ _ => by rw [map_smul,dotProduct_smul,RingHom.id_apply] }
  map_add' := by intro a b; ext c; exact add_dotProduct _ _ _
  map_smul' := by intro t a; ext c; exact smul_dotProduct _ _ _

theorem metric_eq (B : Matrix I I ℝ) (a b : Total I) : metric B a b = a ⬝ᵥ rep B b := rfl

theorem metric_symm (h : Bᵀ = B) (a b : Total I) : metric B a b = metric B b a := by
  rw [metric_eq,metric_eq,dotProduct_comm,rep_dot,h]

theorem metric_nonneg (h : B.PosSemidef) (a : Total I) : 0 ≤ metric B a a := by
  obtain ⟨M,hM⟩ := gram h
  have he := rep_dot Mᵀ a (rep Mᵀ a)
  rw [transpose_transpose] at he
  rw [metric_eq,hM,rep_mul,ContinuousLinearMap.comp_apply,← he,dotProduct]
  exact Finset.sum_nonneg (fun i _ => mul_self_nonneg _)

theorem metric_pos (h : B.PosDef) {a : Total I} (ha : a ≠ 0) : 0 < metric B a a :=
  rep_pos h ha

theorem metric_components [FiniteDimensional ℝ X] (b : Basis I ℝ X) (h : Bᵀ = B)
    (a : Form X p) : metric B (components b p a) (components b p a) =
      eval (lift p B) (coefficients b p a) := by
  rw [metric_eq,← (comp_grade b a).recover,dot_embed,rep_project,project_embed,
    eq_components,← Compound.transpose,h]
  rfl

theorem metric_eps (h : Bᵀ = B) (i : I) (a b : Total I) :
    metric B (eps i a) b = metric B a (insertOp (B i) b) := by
  rw [metric_eq,metric_eq,eps_dot,rep_iot,h]

theorem metric_wedge (B : Matrix I I ℝ) (v : I → ℝ) (a b : Total I) :
    metric B (wedge v a) b = metric B a (insertOp (B *ᵥ v) b) := by
  rw [metric_eq,metric_eq,wedge_dot,rep_insert]

theorem insertion_bound (h : B.PosSemidef) (v : I → ℝ) (a : Total I) :
    metric B (insertOp (B *ᵥ v) a) (insertOp (B *ᵥ v) a) ≤ eval B v * metric B a a := by
  have hh := metric_nonneg h (wedge v a)
  rw [← metric_wedge,metric_symm h.isHermitian.isSymm.eq]
  have he := insert_wedge (B *ᵥ v) v
  rw [dotProduct_comm] at he
  rw [metric_wedge,← mul_apply_eq_comp (f:=insertOp _) (g:=wedge v),
    eq_sub_of_add_eq he] at hh
  rw [_root_.sub_apply,_root_.smul_apply,mul_apply_eq_comp,map_sub,map_smul,smul_eq_mul] at hh
  exact sub_nonneg.mp hh

end Bochner
end Paper
end
