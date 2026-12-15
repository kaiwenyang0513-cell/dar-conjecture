module

public import Paper.ChartLaws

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

open DirectionsLemma
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {G : Generators K L} {π : X →L[ℝ] E} {F H : Set E}

omit [MeasurableSpace X] [BorelSpace X]

namespace Generators

namespace Axes
variable (C : Axes G u π)

/-! ## The geometric meaning of the moving open mark -/

omit [FiniteDimensional ℝ X]
include C

theorem projected_combo (ha : 0 < a) (hb : 0 ≤ b) :
    interior (G.closedFace u π a b) =
      a • interior (π '' face K u) + b • interior (π '' face L u) := by
  obtain ⟨hk,hl⟩ := C.originals
  have hs : G.closedFace u π a 0 = a • (π '' face K u) := by
    simpa only [mul_one,mul_zero,first_closed] using
      G.scale u π (G.positive zero_le_one le_rfl (by norm_num)) ha
  rcases hb.eq_or_lt with hz|hb
  · subst b
    rw [hs,interior_smul₀ ha.ne',zero_smul_set hl.full,add_zero]
  have ht : G.closedFace u π 0 b = b • (π '' face L u) := by
    simpa only [mul_one,mul_zero,second_closed] using
      G.scale u π (G.positive le_rfl zero_le_one (by norm_num)) hb
  have hx := G.sum u π (G.positive ha.le le_rfl (by simpa using ha))
    (G.positive le_rfl hb.le (by simpa using hb))
  rw [add_zero,zero_add,hs,ht] at hx
  have h₁ : (interior (a • (π '' face K u))).Nonempty := by
    rw [interior_smul₀ ha.ne']
    exact hk.full.smul_set
  have h₂ : (interior (b • (π '' face L u))).Nonempty := by
    rw [interior_smul₀ hb.ne']
    exact hl.full.smul_set
  rw [hx,interior_total (hk.convex.smul _) (hl.convex.smul _) h₁ h₂,
    interior_smul₀ ha.ne',interior_smul₀ hb.ne']

omit C in
def contact (G : Generators K L) (u : X) (π : X →L[ℝ] E) (a b : ℝ) :=
  interior (G.closedFace u π a b) ∩ π '' (face (G.body a b) u ∩ interior L)

open FaceGrowth
theorem mark (hγ : 0 < γ) {t : ℝ} (ht : t ∈ Ico (0:ℝ) 1) :
    moving C.lift L (interior (π '' face K u)) (interior (π '' face L u)) γ t =
      contact G u π (γ*(1-t)) t := by
  have ha := mul_pos hγ (sub_pos.mpr ht.2)
  have hi := G.positive ha.le ht.1 (add_pos_of_pos_of_nonneg ha ht.1)
  rw [moving,contact,← C.projected_combo ha ht.1]
  ext z
  constructor
  · rintro ⟨hz,hx⟩
    exact ⟨hz,_,⟨C.lift_face hi (interior_subset hz),hx⟩,C.projection _ _ _⟩
  · rintro ⟨hz,x,⟨hx,hm⟩,rfl⟩
    exact ⟨hz,show C.lift (γ*(1-t),t,π x) ∈ interior L by rwa [C.recover hi hx]⟩

end Axes

end Generators

end Sections
end Paper
end
