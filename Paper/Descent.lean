module

public import Paper.Penalty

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

open WithLp
variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
local notation "mY" => Module.finrank ℝ Y

/-! ## Passing the volume comparison back to the boundary -/

open Test
variable {p q l : ℝ} {j : ℕ} {O : Set X} {B : Set Y}

theorem pass_lower {A B C J : ℝ → ℝ} {a b c z : ℝ}
    (ha : Tendsto A (𝓝[>] 0) (𝓝 a)) (hb : Tendsto B (𝓝[>] 0) (𝓝 b))
    (hc : Tendsto C (𝓝[>] 0) (𝓝 c)) (hz : z ≤ liminf J (𝓝[>] 0))
    (hj : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 ≤ J t) (hl : 0 ≤ l)
    (h : ∀ᶠ t in 𝓝[>] (0:ℝ), C t + l*J t ≤ A t + B t) :
    c + l*z ≤ a + b := by
  rcases hl.eq_or_lt with he|he
  · rw [← he,zero_mul,add_zero]
    exact le_of_tendsto_of_tendsto hc (ha.add hb) (by simpa only [← he,zero_mul,add_zero] using! h)
  rw [← le_sub_iff_add_le',← le_div_iff₀' he]
  have ht := ((ha.add hb).sub hc).div_const l
  rw [← ht.liminf_eq]
  refine hz.trans (liminf_le_liminf ?_ (isBoundedUnder_of_eventually_ge hj)
    ht.isCoboundedUnder_ge)
  filter_upwards [h] with t ht
  exact (le_div_iff₀' he).mpr (le_sub_iff_add_le'.mpr ht)

variable [Nontrivial X]

theorem VolumeInequality.layers (h : VolumeInequality p q l j K L O)
    (hk : Window K) (hl : Window L) {f g h' : Test X} (hs : Compatible K L f g h')
    {t : ℝ} (ht : 0 < t) :
    h'.fullRate volume (hk.add hl) j t + l * f.partRate volume hk j O t ≤
    1/p * f.fullRate volume hk j t + 1/q * g.fullRate volume hl j t := by
  have h0 := h _ _ _ (hs.penalty hk hl ht)
  have hu := mul_le_mul_of_nonneg_left h0
    (show 0 ≤ ((j:ℝ)+1)/t^(j+1) by positivity)
  simp only [penalty_eq,mul_add] at hu
  rw [mul_left_comm _ l,mul_left_comm _ (1/p),mul_left_comm _ (1/q)] at hu
  exact hu

theorem VolumeInequality.surface (h : VolumeInequality p q l j K L O) (hk : Window K)
    (hl : Window L) (hl₀ : 0 ≤ l) (hj : 0 < j) (ho : IsOpen O) :
    ProjectionInequality p q l j K L O := by
  intro f g h' hf hg hh h₀
  refine pass_lower ((full_limit volume hf hk hj).const_mul (1/p))
    ((full_limit volume hg hl hj).const_mul (1/q))
    (full_limit volume hh (hk.add hl) hj) (part_lower volume hf hk hj ho) ?_ hl₀ ?_
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact part_nonneg volume f hk j O ht
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact h.layers hk hl h₀ ht

theorem Frame.Normal.descend [Nontrivial Y] {F : Frame X Y} {e : X}
    (he : F.Normal e) (hr : mY+1 = d) (hk : Window K) (hl : Window L)
    (hl₀ : 0 ≤ l) (ho : MeasurableSet O) (hb : IsOpen B)
    (hlift : ∀ x ∈ K, F.proj x ∈ B → x ∈ O)
    (h : ProjectionInequality p q l j K L O) :
    ProjectionInequality p q l (j+1) (F.proj '' K) (F.proj '' L) B :=
  (he.volume_step hr hk hl hl₀ ho hb hlift h).surface
    (F.window hk) (F.window hl) hl₀ (Nat.succ_pos _) hb

end Paper
end
