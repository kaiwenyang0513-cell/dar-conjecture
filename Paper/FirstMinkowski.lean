module

public import Paper.AreaVariation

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

open ConvexVol.Radial Metric SupportSets CutFamily Sections
namespace Area
variable [Nontrivial X] {u x y z : X} {t s a b c r : ℝ}

open Equality
variable {φ : X → ℝ} {σ τ : Measure X}

/-! ## First Minkowski inequality and the normalization of the area measure -/

def work (σ : Measure X) (K : Set X) : ℝ := ∫ u, ht K u ∂σ

theorem work_self (hd : Window D) :
    work (marginal D) D = (d:ℝ) * volume.real D := by
  rw [work,integral_normal hd hd.continuous,surface_eq (unitNormals volume hd),boundary]
  have hh (y : X) : (d:ℝ) / ht D ((unitNormals volume hd).dir y) *
      ht D ((unitNormals volume hd).dir y) = d :=
    div_mul_cancel₀ _ (ht_pos hd (norm_ne_zero_iff.mp
      ((dir_unit (unitNormals volume hd) y).trans_ne one_ne_zero))).ne'
  simp_rw [hh]
  rw [setIntegral_const,smul_eq_mul,mul_comm]

theorem work_pos (hd : Window D) : 0 < work (marginal D) D := by
  rw [work_self hd]
  exact mul_pos (Nat.cast_pos.mpr Module.finrank_pos) (hd.pos volume)

theorem slope_le {f g : ℝ → ℝ} (hf : HasDerivWithinAt f a (Ici 0) 0)
    (hg : HasDerivWithinAt g b (Ici 0) 0) (he : f 0 = g 0)
    (h : ∀ᶠ t in 𝓝[>] (0:ℝ), f t ≤ g t) : a ≤ b := by
  rw [hasDerivWithinAt_iff_tendsto_slope,Ici_sdiff_left] at hf hg
  apply le_of_tendsto_of_tendsto hf hg
  filter_upwards [h,self_mem_nhdsWithin] with t ht hp
  rw [slope_def_field,slope_def_field,he,sub_zero]
  exact div_le_div_of_nonneg_right (sub_le_sub ht le_rfl) (le_of_lt hp)

omit [MeasurableSpace X] [BorelSpace X] in
theorem sum_subset_raised (hd : Window D) (hk : Solid K) (hs : 0 ≤ s) :
    D + s • K ⊆ raised hd hk.continuous s := by
  rintro _ ⟨x,hx,_,⟨y,hy,rfl⟩,rfl⟩
  rw [raised,Test.cut_iff]
  intro u _
  change ⟪u,x+s • y⟫ + s * (-ht K u) ≤ ht D u
  rw [inner_add_right,real_inner_smul_right]
  linarith only [hd.le u hx,mul_le_mul_of_nonneg_left (hk.le u hy) hs]

theorem minkowski (hd : Window D) (hk : Solid K) :
    (d:ℝ) * root d (volume.real D) ^ (d-1) * root d (volume.real K) ≤ work (marginal D) K := by
  have hn := (Module.finrank_pos (R:=ℝ) (M:=X)).ne'
  let x := root d (volume.real D)
  let y := root d (volume.real K)
  have hx : 0 < x := root_pos _ (hd.pos volume)
  have hy : 0 < y := root_pos _ (hk.pos volume)
  have hf := ((((hasDerivAt_id' (0:ℝ)).mul_const y).const_add x).pow d).hasDerivWithinAt (s:=Ici 0)
  simp only [one_mul,zero_mul,add_zero] at hf
  apply slope_le hf (first hd hk.continuous)
  · simp only [Pi.pow_apply,zero_mul,add_zero,raised_zero]
    exact root_pow hn measureReal_nonneg
  filter_upwards [self_mem_nhdsWithin,(Test.direction (-(ht K)) hk.continuous.neg).eventual_window hd]
    with t ht hw
  have hp : 0 < t := ht
  have hh := Brunn.compact_bm (volume : Measure X) hn zero_lt_one hp
    hd.compact hk.compact hd.ne hk.ne
  rw [one_mul,image_mix,one_smul] at hh
  have he : x + t*y ≤ root d (volume.real (D+t • K)) := hh
  apply (pow_le_pow_left₀ (by positivity : 0 ≤ x + t*y) he d).trans
  rw [root_pow hn measureReal_nonneg]
  exact measureReal_mono (sum_subset_raised hd hk hp.le) hw.compact.measure_lt_top.ne

end Area

end Paper
end
