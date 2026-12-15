module

public import Paper.PullLimits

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

open WithLp Module
variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
    {b₀ c₀ z₀ : Y} {v : X} {t : ℝ}

namespace Upper
variable (H : Upper X Y)
omit [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]

open TopologicalSpace
variable {A : ℕ → NonemptyCompacts X} {U₀ : NonemptyCompacts X} {S T O : Set Y}

/-! ## Stability of the interior and exclusion of horizontal limiting normals -/

theorem base_eventually (ha : Tendsto A atTop (𝓝 U₀)) (hA : ∀ k, Solid (A k : Set X))
    (hs : IsCompact S) (hi : S ⊆ H.base U₀) :
    ∀ᶠ k in atTop, S ⊆ H.base (A k) := by
  have hm := H.F.proj.continuous_of_finiteDimensional
  have ho : IsOpenMap H.F.proj := H.F.proj.isOpenMap_of_finiteDimensional H.F.surjective
  have hp (k) : Solid (H.F.proj '' (A k : Set X)) := by
    obtain ⟨x,hx⟩ := (hA k).full
    exact ⟨(hA k).compact.image hm,(hA k).convex.linear_image H.F.proj,
      ⟨_,ho.image_interior_subset _ (mem_image_of_mem _ hx)⟩⟩
  exact Selection.inside_compact ((hm.nonemptyCompacts_map.tendsto _).comp ha) hp hs hi

theorem strictly_above (hd : Solid D) (hx : x ∈ face D u) (hu : ‖u‖ = 1)
    (hv : 0 ≤ ⟪u,H.e⟫) (hi : H.F.proj x ∈ H.base D) : 0 < ⟪u,H.e⟫ := by
  refine lt_of_le_of_ne hv fun he => ?_
  obtain ⟨y,hy,hp⟩ := lift_inside H.F hd hi
  have hl := Gauge.interior_lt hd hy (norm_ne_zero_iff.mp (hu.trans_ne one_ne_zero))
  have h (z : X) : ⟪u,z⟫ = ⟪H.F.proj u,H.F.proj z⟫ := by
    have hm := H.dot_join u (H.F.proj z) ⟪H.e,z⟫
    rwa [H.normal.decompose H.rank,← he,mul_zero,add_zero] at hm
  rw [← hx.2,h y,h x,hp] at hl
  exact (lt_irrefl _ hl)

omit [FiniteDimensional ℝ Y] in
theorem slope_continuous (hu : 0 < ⟪u,H.e⟫) : ContinuousAt H.slope u := by
  exact (continuousAt_id.inner continuousAt_const).inv₀ hu.ne' |>.smul
    H.F.proj.continuous_of_finiteDimensional.continuousAt

end Upper

end Sections
end Paper
end
