module

public import Paper.SectionMeasurable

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

namespace Coordinate
open WithLp Compound DirectionsLemma
variable {k m n : ℕ} {v : Fin k → X} {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [FiniteDimensional ℝ Y]

open Module
variable {G : Generators K L} {C : Split X k m}

namespace Band
variable (B : Band G)

/-! ## Joint measurability of the affine lift from its values on the fixed basis -/

theorem fixed_record (i : Fin (B.k+2)) :
    Measurable (fun u => B.record u (B.base.val i)) := by
  classical
  by_cases hn : B.M.Nonempty
  · obtain ⟨w,hw⟩ := hn
    let p := B.base.val i
    have hp : G.inside p.1 p.2.1 := (B.samples hw i).1
    apply measurable_of_isClosed
    intro T ht
    let W := {u | ‖u‖ = 1 ∧ ∃ x ∈ T, x ∈ face (G.body p.1 p.2.1) u ∧
      B.split.project x = p.2.2}
    have he : (fun u => B.record u (B.base.val i)) ⁻¹' T =
        (B.M ∩ W) ∪ (B.Mᶜ ∩ (fun _ : X => (0:X)) ⁻¹' T) := by
      ext u
      constructor
      · intro hu
        by_cases h : u ∈ B.M
        · exact Or.inl ⟨h,B.unit h,B.record u p,hu,B.record_face (B.basis_valid h i)⟩
        exact Or.inr ⟨h,by simpa [record,h] using hu⟩
      · rintro (⟨hu,_,x,hx,hf,hz⟩|⟨hu,hz⟩)
        · change B.record u _ ∈ T
          rwa [B.record_agrees (B.basis_valid hu i) hf hz]
        change B.record u _ ∈ T
        rw [record,dite_eq_right hu]
        exact hz
    rw [he]
    exact (B.measurable.inter (B.compact_test (p:=p) hp ht).measurableSet).union
      (B.measurable.compl.inter (measurable_const ht.measurableSet))
  have he := not_nonempty_iff_eq_empty.mp hn
  simp [record,he]

omit [BorelSpace X] in
theorem by_basis (u : X) (p : Param B.k) :
    B.record u p = ∑ i, B.coordinates p i • B.record u (B.base.val i) := by
  simpa only [map_sum,map_smul] using! (congrArg (B.record u) (B.base.val.sum_repr p)).symm

theorem measurable_lift {Y : Type*} [MeasurableSpace Y] {u : Y → X} {p : Y → Param B.k}
    (hu : Measurable u) (hp : Measurable p) : Measurable (fun y => B.record (u y) (p y)) := by
  have he : (fun y => B.record (u y) (p y)) = (fun y => ∑ i, B.coordinates (p y) i • B.record (u y) (B.base.val i)) := funext fun _ => B.by_basis _ _
  rw [he]
  apply Finset.measurable_fun_sum
  intro i _
  have hm : Continuous (fun x => B.coordinates x i) :=
    (continuous_apply i).comp B.base.val.equivFun.toContinuousLinearEquiv.continuous
  exact (hm.measurable.comp hp).smul ((B.fixed_record i).comp hu)

end Band

end Coordinate

end Sections
end Paper
end
