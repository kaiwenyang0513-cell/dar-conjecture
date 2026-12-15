module

public import Paper.Exterior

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

open ConvexVol.Radial Metric SupportSets CutFamily

namespace Exterior
variable {x y u v : X} {t T : ℝ}

variable [Nontrivial X] {a : X → ℝ} {f : X → X → ℝ}

omit [Nontrivial X] in
theorem measurable_layer (hd : Window D) (ht : 0 < t) : MeasurableSet (layer D t) :=
  (shape hd ht).compact.measurableSet.diff hd.compact.measurableSet

omit [MeasurableSpace X] [BorelSpace X] in
theorem point_neg (hd : Window D) (ht : 0 < t) (a : X → ℝ) (x : X) :
    ((outer X).cut hd).point a change t⁻¹ x = -((layer D t).indicator a x) := by
  have he := ((outer X).cut hd).perturb_eq (inv_pos.mpr ht)
  rw [inv_inv,outer_eq hd ht] at he
  rw [point_change ((outer X).base hd) a (inv_pos.mpr ht),← he,Test.body]
  by_cases hx : x ∈ D
  · have hn : x ∉ layer D t := fun h => h.2 hx
    rw [indicator_of_mem hx,indicator_of_mem (subset D t hx),indicator_of_notMem hn,sub_self,neg_zero]
  by_cases hy : x ∈ expand D t
  · rw [indicator_of_notMem hx,indicator_of_mem hy,indicator_of_mem (show x ∈ layer D t from
      ⟨hy,hx⟩),zero_sub]
  have hn : x ∉ layer D t := fun h => hy h.1
  rw [indicator_of_notMem hx,indicator_of_notMem hy,indicator_of_notMem hn,sub_self,neg_zero]

theorem mass_neg (hd : Window D) (f : X → X → ℝ) :
    let A := (outer X).cut hd
    let N := unitNormals volume ((outer X).base hd)
    boundary N (fun w x => f w x * id (A.speed x)) = -surface volume D f := by
  intro A N
  have hh : boundary N f = surface volume D f := by
    rw [← surface_eq N,Test.body]
  rw [← hh]
  have he : boundary N (fun w x => f w x * id (A.speed x)) =
      boundary N (fun w x => - f w x) := by
    apply boundary_congr
    filter_upwards [regular_ae N] with x hx
    have ht : A.speed (project A.body x) = -1 := (outer X).speed hd hx
    rw [id_eq,ht,mul_neg_one]
  rw [he]
  simp only [boundary,mul_neg,integral_neg]

theorem limit (hd : Window D) (hm : Measurable a) {C : ℝ} (hb : ∀ x, ‖a x‖ ≤ C)
    (h : Trace D a f) :
    Tendsto (fun t : ℝ => (∫ x in layer D t, a x)/t) (𝓝[>] 0) (𝓝 (surface volume D f)) := by
  let A := (outer X).cut hd
  let N := unitNormals volume ((outer X).base hd)
  have h₁ := (trace_limit N hm (fun y _ => hb y) (trace hd h) change_mode change_value).comp
    tendsto_inv_nhdsGT_zero
  rw [mass_neg hd f] at h₁
  replace h₁ := h₁.neg
  rw [neg_neg] at h₁
  obtain ⟨M,B,R,hA⟩ := envelope ((outer X).base hd)
  refine h₁.congr' ?_
  filter_upwards [self_mem_nhdsWithin,tendsto_inv_nhdsGT_zero.eventually
    (eventually_ge_atTop B)] with t ht hT
  have ht' : 0 < t := ht
  have he := A.perturb_eq (inv_pos.mpr ht')
  rw [inv_inv] at he
  have hsub : layer D t ⊆ (2:ℝ) • A.body := by
    apply Subset.trans (show layer D t ⊆ expand D t from sdiff_subset)
    rw [← outer_eq hd ht',he]
    exact hA.in_double hT
  simp only [Function.comp_apply,point_neg hd ht',integral_neg,mul_neg,neg_neg]
  rw [setIntegral_indicator (measurable_layer hd ht'),inter_eq_self_of_subset_right hsub,
    div_eq_inv_mul]

end Exterior

end Paper
end
