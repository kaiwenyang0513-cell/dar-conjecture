module

public import Paper.FaceMean

@[expose] public section

open MeasureTheory Set Filter Topology ConvexVol
open scoped Pointwise RealInnerProductSpace ENNReal symmDiff
noncomputable section
namespace Paper
open ConvexVol.Caps ConvexVol.Tilt ConvexVol.Sharp

namespace Cells
open Real Scalar
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} {L : ι → E →L[ℝ] ℝ} {a b : ι → ℝ} {i j : ι} {x y : E}
    {r s : ℝ} {S : Set E}

variable {f g : E → ℝ} {J F G : Set E} {η : ℝ} {m k : ℕ}

open Triangle Growth
variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {φ u v w : E → ℝ}
    {δ ε α β : ℝ} {n l p : ℕ} {D : E → E → ℝ}

/-! ## Exhausting the open marked set with convex inner copies -/

open AffineMap

omit [MeasurableSpace E] [BorelSpace E] in
theorem inner_copy (hs : Patch J u) (hx : x ∈ J) (hr : r ∈ Ioo (0:ℝ) 1) :
    closure (homothety x r '' J) ⊆ J := by
  refine (closure_minimal (image_mono (f:=homothety x r) subset_closure)
    (hs.bounded.isCompact_closure.image (homothety_continuous x r)).isClosed).trans ?_
  rintro _ ⟨y,hy,rfl⟩
  have hi : x ∈ interior J := by rwa [hs.open_set.interior_eq]
  apply interior_subset
  apply hs.convex.openSegment_interior_closure_subset_interior hi hy
  rw [openSegment_eq_image_lineMap]
  exact ⟨r,hr,rfl⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem eventually_inside (hj : IsOpen J) (hy : y ∈ J) (x : E) :
    ∀ᶠ r in 𝓝[<] (1:ℝ), y ∈ homothety x r '' J := by
  have hi : y ∈ interior J := by rwa [hj.interior_eq]
  have ht : Tendsto (fun r : ℝ => r⁻¹) (𝓝[<] 1) (𝓝 1) := by
    have hh : ContinuousAt (fun r : ℝ => r⁻¹) 1 := by fun_prop (disch := norm_num)
    simpa using hh.tendsto.mono_left (nhdsWithin_le_nhds (s:=Iio (1:ℝ)))
  filter_upwards [ht.eventually (eventually_homothety_mem_of_mem_interior ℝ x hi),
    Ioo_mem_nhdsLT (zero_lt_one : (0:ℝ)<1)] with r hr hr'
  exact ⟨_,hr,by simp [← AffineMap.comp_apply,← homothety_mul,hr'.1.ne']⟩

theorem exhaust (h : Patch J u) (hx : x ∈ J) (μ : Measure E) [μ.IsAddHaarMeasure] :
    Tendsto (fun r : ℝ => ∫ z in homothety x r '' J, u z ∂μ) (𝓝[<] 1)
      (𝓝 (∫ z in J, u z ∂μ)) := by
  let D := fun r : ℝ => homothety x r '' J
  have hm (r) (hr : r ∈ Ioo (0:ℝ) 1) : MeasurableSet (D r) :=
    (homothety_isOpenMap x r hr.1.ne' J h.open_set).measurableSet
  have hi := h.integrable μ
  have ht : Tendsto (fun r => ∫ z in J, (D r).indicator u z ∂μ) (𝓝[<] (1:ℝ))
      (𝓝 (∫ z in J, u z ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun z => ‖u z‖) ?_ ?_ hi.norm ?_
    · filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0:ℝ)<1)] with r hr
      exact hi.aestronglyMeasurable.indicator (hm _ hr)
    · exact Eventually.of_forall fun r => Eventually.of_forall fun z => norm_indicator_le_norm_self _ _
    · filter_upwards [ae_restrict_mem h.open_set.measurableSet] with z hz
      exact tendsto_const_nhds.congr' ((eventually_inside h.open_set hz x).mono
        fun r hr => (Set.indicator_of_mem (show z ∈ D r from hr) u).symm)
  apply ht.congr'
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0:ℝ)<1)] with r hr
  rw [setIntegral_indicator (hm _ hr),inter_eq_self_of_subset_right
    (show D r ⊆ J from subset_closure.trans (inner_copy h hx hr))]

end Cells
end Paper
end
