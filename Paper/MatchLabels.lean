module

public import Paper.InterceptMin
public import Paper.PeakLip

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

/-! ## Matching the prescribed positive fractions by varying intercepts -/

variable [Fintype ι] [Nonempty ι] {w : ι → ℝ}

theorem derivative_in_cell [DecidableEq ι] (hr : 0 < r) (hx : x ∈ cell L a j)
    (w : ι → ℝ) (i : ι) :
    HasDerivAt (fun t => peak r L (vary w a i t) x)
      (r*((cell L a i).indicator (peak r L a) x-w i*peak r L a x)) 0 := by
  have h₀ : vary w a i 0 = a := by ext; simp [vary]
  have ht : Continuous (vary w a i) := by unfold vary; fun_prop
  have hs : ∀ᶠ t in 𝓝 0, x ∈ cell L (vary w a i t) j :=
    (ht.tendsto' 0 a h₀).eventually (stable hx)
  have hd := (((((hasDerivAt_id' (0:ℝ)).mul_const ((if j=i then 1 else 0)-w i)).const_add
    (a j)).const_add (L j x)).const_mul r).exp
  have he : HasDerivAt (fun t => peak r L (vary w a i t) x)
      (exp (r*(L j x+a j)) * (r*((if j=i then 1 else 0)-w i))) 0 := by
    apply HasDerivAt.congr_of_eventuallyEq (by
      simpa only [vary,zero_mul,add_zero,one_mul] using hd :
      HasDerivAt (fun t => exp (r*(L j x+vary w a i t j))) _ _)
    exact hs.mono fun _ h => at_peak hr h
  convert he using 1
  by_cases h : j = i
  · subst i
    rw [Set.indicator_of_mem hx,at_peak hr hx,ite_eq_left rfl]
    ring
  · have hn : x ∉ cell L a i := fun hi => (hx _ (Ne.symm h)).not_ge (hi _ h).le
    rw [Set.indicator_of_notMem hn,at_peak hr hx,ite_eq_right h]
    ring

variable [MeasurableSpace E] [BorelSpace E] {ν : Measure E}

theorem mass_deriv [DecidableEq ι] (hr : 0 < r) (hi : Integrable (peak r L 0) ν)
    (hc : ∀ᵐ x ∂ν, ∃ j, x ∈ cell L a j) (w : ι → ℝ) (i : ι) :
    HasDerivAt (fun t => mass ν r L (vary w a i t))
      (r*((∫ x in cell L a i, peak r L a x ∂ν)-w i*mass ν r L a)) 0 := by
  let G := fun x => r*((cell L a i).indicator (peak r L a) x-w i*peak r L a x)
  let b := fun j => (if j=i then 1 else 0)-w i
  let F := fun t => peak r L (vary w a i t)
  have hA := peak_integrable hr hi a
  have hM := (isOpen_cell L a i).measurableSet
  have hG : Integrable G ν :=
    ((hA.indicator hM).sub (hA.const_mul (w i))).const_mul r
  have hp (t : ℝ) : Integrable (F t) ν := peak_integrable hr hi _
  have he : ∫ x, G x ∂ν =
      r*((∫ x in cell L a i, peak r L a x ∂ν)-w i*mass ν r L a) := by
    unfold G mass
    rw [integral_const_mul,integral_sub (hA.indicator hM) (hA.const_mul _),
      integral_indicator hM,integral_const_mul]
  rw [← he]
  refine (hasDerivAt_integral_of_dominated_loc_of_lip (F:=F) (F':=G)
    (Ioo_mem_nhds (show (-1:ℝ) < 0 by norm_num) zero_lt_one)
    (Eventually.of_forall fun t => (hp t).aestronglyMeasurable) (hp 0)
    hG.aestronglyMeasurable ?_ (hA.const_mul (r*‖b‖*exp (r*‖b‖))) ?_).2
  · exact Eventually.of_forall fun x => peak_line hr L a b x
  · filter_upwards [hc] with x hx
    obtain ⟨j,hj⟩ := hx
    exact derivative_in_cell hr hj w i

/-- The weights need not come from a density bounded away from zero. -/
theorem match_masses (hr : 0 < r) (hn : ν ≠ 0) (hi : Integrable (peak r L 0) ν)
    (hc : ∀ a, ∀ᵐ x ∂ν, ∃ i, x ∈ cell L a i)
    (hp : ∀ i, 0 < w i) (hw : ∑ i, w i = 1) :
    ∃ a, ∀ i, (∫ x in cell L a i, peak r L a x ∂ν) = w i*mass ν r L a := by
  classical
  obtain ⟨a,ha,h⟩ := minimum hr hn hi hp
  refine ⟨a,fun i => ?_⟩
  have he := (stationary hw ha h i).hasDerivAt_eq_zero (mass_deriv hr hi (hc a) w i)
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hr.ne')

end Cells
end Paper
end
