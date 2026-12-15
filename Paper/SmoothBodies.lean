module

public import Paper.TopTransfer

@[expose] public section

open MeasureTheory Set Filter Topology ConvexVol
open scoped Pointwise RealInnerProductSpace ENNReal symmDiff
noncomputable section
namespace Paper
open ConvexVol.Caps ConvexVol.Tilt ConvexVol.Sharp

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    {K L D : Set X} {μ : Measure X} [μ.IsAddHaarMeasure]

local notation "d" => Module.finrank ℝ X

namespace Sections
open ConvexVol.Radial Metric SupportSets CutFamily
variable {P Q R : Set X} {s γ ε η a b α β r : ℝ} {N : ℕ} [NeZero N] {U : Rotation X N}
    {u x y z : X}

open TopologicalSpace
omit [MeasurableSpace X] [BorelSpace X]

/-! ## Bodies with a smooth support function and a ball summand -/

open scoped ContDiff

structure SmoothBody (D : Set X) : Prop extends Rounded D where
  smooth : ∀ u : X, u ≠ 0 → ContDiffAt ℝ ∞ (ht D) u

namespace SmoothBody

section operations
omit [FiniteDimensional ℝ X]

theorem add (hk : SmoothBody K) (hl : SmoothBody L) : SmoothBody (K+L) := by
  refine ⟨hk.toRounded.add hl.toRounded,fun u hu => ?_⟩
  have he : ht (K+L) = ht K + ht L := funext (height_sum hk.toSolid hl.toSolid)
  rw [he]
  exact (hk.smooth u hu).add (hl.smooth u hu)

theorem smul (hd : SmoothBody D) (ha : 0 < a) : SmoothBody (a • D) := by
  refine ⟨hd.toRounded.smul ha,fun u hu => ?_⟩
  rw [show ht (a • D) = fun v => a * ht D v from funext (Face.height_scale hd.toSolid ha.le)]
  exact contDiffAt_const.mul (hd.smooth u hu)

theorem combination {n : ℕ} {Z : Fin n → Set X} (hz : ∀ i, SmoothBody (Z i))
    {c : Fin n → ℝ} (hc : c ∈ Upper.weights n) : SmoothBody (∑ i, c i • Z i) := by
  obtain ⟨hp,i,hi⟩ := hc
  suffices ∀ s : Finset (Fin n), SmoothBody ((∑ j ∈ s, c j • Z j) + c i • Z i) by
    simpa only [Finset.sum_erase_add _ _ (Finset.mem_univ i)] using this (Finset.univ.erase i)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty,zero_add]
    exact (hz i).smul hi
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj,add_assoc]
    rcases (show 0 ≤ c j from hp j).eq_or_lt with he|he
    · rw [← he,zero_smul_set (hz j).ne,zero_add]
      exact ih
    exact ((hz j).smul he).add ih

end operations

def contact (D : Set X) (u : X) :=
  (InnerProductSpace.toDual ℝ X).symm (fderiv ℝ (ht D) u)

theorem contact_eq (hd : SmoothBody D) (hu : u ≠ 0) (hx : x ∈ face D u) :
    contact D u = x := by
  rw [contact,Face.gradient hd.toSolid ((hd.smooth u hu).differentiableAt (by simp)) hx]
  exact (InnerProductSpace.toDual ℝ X).symm_apply_apply x

theorem contact_mem (hd : SmoothBody D) (hu : u ≠ 0) : contact D u ∈ face D u := by
  obtain ⟨x,hx,he⟩ := hd.toSolid.attains u
  have hf : x ∈ face D u := ⟨hx,he⟩
  rwa [hd.contact_eq hu hf]

theorem smooth_contact (hd : SmoothBody D) (hu : u ≠ 0) :
    ContDiffAt ℝ ∞ (contact D) u := by
  exact (InnerProductSpace.toDual ℝ X).symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp u
    ((hd.smooth u hu).fderiv_right (by simp))

end SmoothBody

end Sections
end Paper
end
