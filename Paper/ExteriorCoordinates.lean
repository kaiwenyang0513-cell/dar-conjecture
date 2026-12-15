module

public import Paper.DomainDecrease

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
variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

open scoped Matrix.Norms.Operator MatrixOrder
variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {x v : X} {f g : X → Y} {u w : Y} {c : X → ℝ} {r : ℝ}

namespace Minimum
open MeasureTheory Quadratic Paper.Bochner.Field Paper.Barrier
variable {K U : Set X} {F : Field X I} {τ h d : X → ℝ} {ε : ℝ}
    {a b : X → Total I} {M : X → Op I} {S : Set (X → Total I)}

open Nerve
variable [FiniteDimensional ℝ X] {l : Basis I ℝ X} {α η : Smooth X p}

/-! ## Identifying the coordinate differential with the exterior derivative -/

def encode (l : Basis I ℝ X) (p : ℕ) : Smooth X p →ₗ[ℝ] (X → Total I) where
  toFun a x := components l p (a.val x)
  map_add' a b := funext fun x => map_add (components l p) (a.val x) (b.val x)
  map_smul' t a := funext fun x => map_smul (components l p) t (a.val x)

theorem encode_apply (l : Basis I ℝ X) (α : Smooth X p) (x : X) :
    encode l p α x = components l p (α.val x) := rfl

theorem encode_smooth (l : Basis I ℝ X) (α : Smooth X p) :
    ContDiff ℝ ∞ (encode l p α) := (components l p).contDiff.comp (DeRham.smooth α)

theorem encode_part (l : Basis I ℝ X) (α : Smooth X p) (v x : X) :
    part v (encode l p α) x = components l p (part v α.val x) :=
  ((Bochner.rate (DeRham.smooth α).contDiffAt v).linear (components l p)).eq

omit [FiniteDimensional ℝ X] in
theorem eps_at (i : I) (α : Total I) (s : Finset I) :
    eps i α s = if i ∈ s then sign i s * α (s.erase i) else 0 := rfl

theorem exterior_at (l : Basis I ℝ X) (α : Smooth X p) (x : X) (s : Idx I (p+1)) :
    (∑ i, eps i (part (l i) (encode l p α) x)) s.val =
      components l (p+1) ((exterior α).val x) s.val := by
  rw [comp_at,exterior_apply,extDeriv_apply (diff α x),Finset.sum_apply]
  rw [← Finset.sum_subset (Finset.subset_univ s.val) (fun i _ h => by rw [eps_at,ite_eq_right h]),
    sum_pick]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [eps_at,ite_eq_left (show pick s k ∈ s.val from pick_mem s k),sign_pick,encode_part,
    show s.val.erase (pick s k) = (remove s k).val from rfl,comp_at,drop_eval,
    fderiv_continuousAlternatingMap_apply_const_apply (diff α x)]
  simp only [zsmul_eq_mul,Int.cast_pow,Int.cast_neg,Int.cast_one]
  rfl

theorem exterior_encode (F : Field X I) (α : Smooth X p) (x : X) :
    F.ext (encode F.e p α) x = encode F.e (p+1) (exterior α) x := by
  ext s
  by_cases hs : s.card = p+1
  · exact exterior_at F.e α x ⟨s,hs⟩
  rw [encode_apply,comp_grade _ _ _ hs,Field.ext,Jet.alt,Finset.sum_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [eps_at,encode_part]
  split
  next hi =>
    have hh : (s.erase i).card ≠ p := by
      rw [Finset.card_erase_of_mem hi]
      have := Finset.card_pos.mpr ⟨i,hi⟩
      omega
    rw [comp_grade _ _ _ hh,mul_zero]
  rfl

theorem pull_encode (l : Basis I ℝ X) {f : X → X} (hf : ContDiff ℝ ∞ f) (α : Smooth X p) :
    Family.pullSlots l f (encode l p α) = encode l p (pull f hf α) := by
  funext x
  rw [Family.pullSlots,encode_apply,encode_apply,pull_apply,components_pull l l]

end Minimum

end Bochner
end Paper
end
