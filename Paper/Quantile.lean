module

public import Paper.CDFImage

@[expose] public section

open MeasureTheory Set Filter Topology ConvexVol
open scoped Pointwise RealInnerProductSpace ENNReal symmDiff
noncomputable section
namespace Paper
open ConvexVol.Caps ConvexVol.Tilt ConvexVol.Sharp

namespace Triangle
open Cells
open Real Scalar
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S F G : Set (E × ℝ)} {f g h : E × ℝ → ℝ} {x y : E} {u v t r a b c : ℝ} {k : ℕ}

/-! ## Conditional quantiles, jointly continuous on the open domain -/

open scoped Classical in
def quantile (S : Set (E × ℝ)) (f : E × ℝ → ℝ) (x : E) (r : ℝ) :=
  if h : ∃ u ∈ vertical S x, cdf S f x u = r then h.choose else 0

variable (hs : Patch S f)
include hs

theorem quantile_spec (hx : x ∈ base S) (hr : r ∈ Ioo (0:ℝ) 1) :
    quantile S f x r ∈ vertical S x ∧ cdf S f x (quantile S f x r) = r := by
  have h := quantile_exists hs hx hr
  rw [quantile,dite_eq_left h]
  exact h.choose_spec

theorem quantile_strict (hx : x ∈ base S) :
    StrictMonoOn (quantile S f x) (Ioo (0:ℝ) 1) := by
  intro a ha b hb hab
  obtain ⟨hu,he⟩ := quantile_spec hs hx ha
  obtain ⟨hv,he'⟩ := quantile_spec hs hx hb
  exact (cdf_strict hs x).lt_iff_lt hu hv |>.mp (by rwa [he,he'])

theorem fixed_threshold (ht : t ∈ vertical S x) (r : ℝ) :
    (∀ᶠ p : E × ℝ in 𝓝 (x,r), t ∈ vertical S p.1) ∧
      ContinuousAt (fun p : E × ℝ => cdf S f p.1 t) (x,r) := by
  have he : ContinuousAt (fun p : E × ℝ => (p.1,t)) (x,r) := by fun_prop
  exact ⟨he.eventually (hs.open_set.mem_nhds ht),
    (cdf_cont hs (in_base.mpr ⟨t,ht⟩) t).tendsto.comp he.tendsto⟩

theorem quantile_cont (hx : x ∈ base S) (hr : r ∈ Ioo (0:ℝ) 1) :
    ContinuousAt (fun p : E × ℝ => quantile S f p.1 p.2) (x,r) := by
  let q := quantile S f x r
  obtain ⟨hq,he⟩ := quantile_spec hs hx hr
  have hi : ∀ᶠ p : E × ℝ in 𝓝 (x,r), p.2 ∈ Ioo (0:ℝ) 1 :=
    continuous_snd.continuousAt.eventually (isOpen_Ioo.mem_nhds hr)
  have h₂ := continuous_snd.tendsto (x,r)
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨t,⟨ht,hat⟩,htq⟩ := (sides ((vertical_open hs x).inter isOpen_Ioi)
      (u:=q) ⟨hq,ha⟩).1
    have hl := cdf_strict hs x ht hq htq
    rw [he] at hl
    obtain ⟨h₀,h₁⟩ := fixed_threshold hs ht r
    filter_upwards [hi,h₀,h₁.tendsto.eventually_lt h₂ hl] with p hp h₃ h₄
    obtain ⟨hu,hu'⟩ := quantile_spec hs (in_base.mpr ⟨t,h₃⟩) hp
    exact lt_trans (show a < t from hat) (((cdf_strict hs p.1).lt_iff_lt h₃ hu).mp
      (by rw [hu']; exact h₄))
  · intro a ha
    obtain ⟨t,⟨ht,hat⟩,htq⟩ := (sides ((vertical_open hs x).inter isOpen_Iio)
      (u:=q) ⟨hq,ha⟩).2
    have hl := cdf_strict hs x hq ht htq
    rw [he] at hl
    obtain ⟨h₀,h₁⟩ := fixed_threshold hs ht r
    filter_upwards [hi,h₀,h₂.eventually_lt h₁.tendsto hl] with p hp h₃ h₄
    obtain ⟨hu,hu'⟩ := quantile_spec hs (in_base.mpr ⟨t,h₃⟩) hp
    exact lt_trans (((cdf_strict hs p.1).lt_iff_lt hu h₃).mp
      (by rw [hu']; exact h₄)) (show t < a from hat)

theorem quantile_deriv (hx : x ∈ base S) (hr : r ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (quantile S f x) (f (x,quantile S f x r) / marginal S f x)⁻¹ r := by
  have ht := quantile_spec hs hx hr
  have hc : ContinuousAt (quantile S f x) r :=
    (quantile_cont hs hx hr).tendsto.comp
      (show ContinuousAt (fun t => (x,t)) r by fun_prop).tendsto
  apply HasDerivAt.of_local_left_inverse hc (cdf_deriv hs ht.1)
    (div_pos (hs.pos _ ht.1) (marginal_pos hs hx)).ne'
  filter_upwards [isOpen_Ioo.mem_nhds hr] with t ht
  exact (quantile_spec hs hx ht).2

end Triangle
end Paper
end
