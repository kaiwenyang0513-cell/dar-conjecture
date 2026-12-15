module

public import Paper.CurvatureTerm

@[expose] public section

open Set Matrix Module Filter Topology
noncomputable section
namespace Paper
namespace Bochner
open Compound
variable {I J : Type*} [LinearOrder I] [LinearOrder J] [Fintype I] [Fintype J]
    {p : ℕ} {i j k : I} {A B C R : Matrix I I ℝ}

/-! ## Symmetric connection coefficients -/

def TorsionFree (Γ : I → Matrix I I ℝ) := ∀ i j k, Γ i j k = Γ k j i

variable {Γ D : I → Matrix I I ℝ}

omit [LinearOrder I] [Fintype I] in
theorem TorsionFree.add (h : TorsionFree Γ) (h' : TorsionFree D) :
    TorsionFree (fun i => Γ i + D i) :=
  fun i j k => by dsimp only; rw [Matrix.add_apply,Matrix.add_apply,h i j k,h' i j k]

theorem TorsionFree.wedge_slot (h : TorsionFree Γ) :
    ∑ i, eps i * slot (Γ i) = 0 := by
  simp only [slot_by_row,Finset.mul_sum,← mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro j _
  let M := Matrix.of (fun i k => Γ i j k)
  have hm : Mᵀ = M := by
    ext i k
    exact h k j i
  rw [← Finset.sum_mul]
  exact (congrArg (· * iot j) (wedge_square hm)).trans (zero_mul _)

theorem TorsionFree.trace_sum (h : TorsionFree Γ) :
    ∑ i, wedge (Γ i i) = ∑ i, (Γ i).trace • eps i := by
  simp only [wedge_eq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_smul,Matrix.trace]
  congr 1
  exact Finset.sum_congr rfl fun j _ => h j j i

theorem TorsionFree.adjoint_slot (h : TorsionFree Γ) :
    ∑ i, ((Γ i).trace • eps i - slot (Γ i) * eps i) = 0 := by
  have he (i : I) : slot (Γ i) * eps i = wedge (Γ i i) + eps i * slot (Γ i) :=
    sub_eq_iff_eq_add.mp (comm_eps _ _)
  simp only [he,Finset.sum_sub_distrib,Finset.sum_add_distrib,h.wedge_slot,h.trace_sum,add_zero,sub_self]

/-- At a point, the difference of the two connections is Δ = B ∇R.
The last equality expresses symmetry in the metric. -/
structure Jet (I : Type*) [LinearOrder I] [Fintype I] where
  B : Matrix I I ℝ
  A : Matrix I I ℝ
  Γ : I → Matrix I I ℝ
  Δ : I → Matrix I I ℝ
  symm : Bᵀ = B
  speed : Aᵀ = A
  conn : TorsionFree Γ
  diff : TorsionFree Δ
  self : ∀ i, Δ i * B = B * (Δ i)ᵀ

namespace Jet
variable (P : Jet I)

def dual (i) := P.Γ i + P.Δ i
def density (i) := (P.dual i).trace
def db (i) := -(P.dual i * P.B + P.B * (P.Γ i)ᵀ)
def action (i : I) : Op I := P.density i • (1:Op I) - slot (P.Δ i)

theorem dual_free : TorsionFree P.dual := P.conn.add P.diff

theorem db_symm (i) : (P.db i)ᵀ = P.db i := by
  rw [db,transpose_neg,transpose_add,transpose_mul,transpose_mul,P.symm,transpose_transpose,
    dual,transpose_add,Matrix.mul_add,Matrix.add_mul,P.self]
  abel

theorem row_db (i j) :
    P.db i j + P.Γ i *ᵥ P.B j = -(P.B *ᵥ P.dual i j) := by
  ext k
  simp only [Pi.add_apply,Pi.neg_apply,db,Matrix.neg_apply,Matrix.add_apply,Matrix.mul_apply,
    Matrix.transpose_apply,mulVec,dotProduct]
  have hh : ∑ l, P.dual i j l * P.B l k = ∑ l, P.B k l * P.dual i j l :=
    Finset.sum_congr rfl fun l _ => by rw [show P.B l k = P.B k l from Matrix.ext_iff.mpr P.symm k l,mul_comm]
  rw [hh]
  simp_rw [mul_comm (P.B j _)]
  ring

theorem row_delta (i j) :
    P.B *ᵥ P.Δ i j = ∑ r, P.B j r • (P.Δ r)ᵀ i := by
  ext k
  change (P.B * (P.Δ i)ᵀ) k j = _
  rw [← P.self i,Matrix.mul_apply]
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Matrix.transpose_apply]
  exact Finset.sum_congr rfl fun l _ => by
    rw [P.diff i k l,show P.B l j = P.B j l from Matrix.ext_iff.mpr P.symm j l,mul_comm]

end Jet

end Bochner
end Paper
end
