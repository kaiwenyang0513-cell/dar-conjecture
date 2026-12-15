module

public import Paper.DominatedPull

@[expose] public section

open MeasureTheory Set Filter Topology ConvexVol
open scoped Pointwise RealInnerProductSpace ENNReal symmDiff
noncomputable section
namespace Paper
open ConvexVol.Caps ConvexVol.Tilt ConvexVol.Sharp

open ConvexVol.Radial Metric SupportSets CutFamily
open scoped ContDiff
open Sections Sections.SmoothBody Matrix Module
open scoped Matrix.Norms.Operator MatrixOrder
namespace NormalChart
variable {X Y I : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [LinearOrder I] [Fintype I]
    [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] {K L D : Set Y} {i j : I} {x v : X}
    {s t r : ℝ} {z : ℝ × X} {u w : Y}
variable {N : NormalChart X Y I}

open WithLp
variable {R : NormalChart X Y I} {a b c : ℝ} {p : ℕ} {A U : Set X} {y : Y}

variable (R : NormalChart X Y I)

variable [Nontrivial Y]

open Compound RegularGauge
variable {B C η δ : ℝ} {n : ℕ}

open Equality Windows
variable {R} {P Z : ℕ → Set Y} {q : ℕ → X}

open DeRham Bochner.Minimum Quadratic
variable [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    {Q : Periods X p} {S W : Set X} {β : X → Idx I p → ℝ} {α : Smooth X p}

open Sections.Coordinate
variable {J : Type*} [LinearOrder J] [Fintype J] (d : OrthonormalBasis J ℝ Y)
    {T h₀ γ : ℝ} {j : ℕ} {α₀ : Y → Idx J p → ℝ}

open Sweep
variable {τ : ℕ → Smooth X p} {φ : ℕ → ℕ} {V : Set Y}

variable {g : X → Idx I p → ℝ} {ψ : ℝ → ℝ} {J₀ : Set ℝ}

open scoped NNReal
variable {F : ℕ → X → Y} {e : X → Y} {v : X → Idx J p → ℝ}
    {w : ℕ → X → Idx J p → ℝ} {l : ℝ≥0} {σ : Measure Y}

/-! ## Uniform control of the preimages of exceptional normals -/

theorem normal_dominated (R : NormalChart X Y I) [Nonempty I] (hd : Window D)
    (hp : Padded D a) (hw : MeasurableSet W) (hc : 0 < c)
    (ha : ∀ x ∈ W, c ≤ R.area D x) (hm : Area.marginal D ≤ σ) :
    DominatedMap (volume.restrict W) σ c⁻¹ (R.normal D) := by
  have hn := (R.normal_continuous hd hp).measurable
  refine ⟨hn,Measure.le_iff.mpr fun V hv => ?_⟩
  have he := (hv.preimage hn).inter hw
  rw [Measure.map_apply hn hv,Measure.restrict_apply (hv.preimage hn),Measure.smul_apply,
    smul_eq_mul,ENNReal.ofReal_inv_of_pos hc,← ENNReal.mul_le_iff_le_inv
      (ENNReal.ofReal_pos.mpr hc).ne' ENNReal.ofReal_ne_top]
  apply le_trans _ (hm V)
  have h₀ : MeasurableSet ((Prod.fst : Y × Y → Y) ⁻¹' V) := hv.preimage measurable_fst
  rw [Area.marginal,Measure.fst_apply hv,← lintegral_indicator_one h₀,
    R.law_chart hd hp (f:=(Prod.fst ⁻¹' V).indicator 1) (measurable_const.indicator h₀),← lintegral_indicator_one he,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro x
  dsimp only
  by_cases hx : x ∈ R.normal D ⁻¹' V ∩ W
  · rw [indicator_of_mem hx,indicator_of_mem (show (R.normal D x,R.ray D x) ∈
      Prod.fst ⁻¹' V from hx.1),Pi.one_apply,Pi.one_apply,mul_one,mul_one]
    exact ENNReal.ofReal_le_ofReal (ha _ hx.2)
  rw [indicator_of_notMem hx,mul_zero]
  exact bot_le

omit [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    [FiniteDimensional ℝ X] in
theorem area_limit (R : NormalChart X Y I) (hP : Limit P K) (hp : Padded K a)
    (hx : Tendsto q atTop (𝓝 x)) :
    Tendsto (fun i => R.area (P i) (q i)) atTop (𝓝 (R.area K x)) := by
  have hu := (R.smooth.continuous.tendsto x).comp hx
  have hn := hP.normal hp hu (fun _ => R.ne_zero _) (R.ne_zero x)
  have ht := hP.height (fun i => R.normal_unit (hP.each i) (q i)) hn
  have hr := (hP.gauge hu).inv₀ (rate_pos hP.target (R.ne_zero x)).ne'
  have hc := ((R.spherical_continuous.tendsto x).comp hx).mul (hr.pow (Fintype.card I+1))
  exact hc.div ht (ht_pos hP.target (Gauge.normal_ne hP.target (R.ne_zero x))).ne'

omit [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y] in
theorem area_floor (R : NormalChart X Y I) (hP : Limit P K) (hp : Padded K a)
    (hs : IsCompact S) :
    ∃ c : ℝ, 0 < c ∧ (∀ x ∈ S, c ≤ R.area K x) ∧
      ∀ᶠ i in atTop, ∀ x ∈ S, c ≤ R.area (P i) x := by
  obtain ⟨B,hB⟩ := hs.exists_bound_of_continuousOn
    ((R.area_continuous hP.target hp).continuousOn.inv₀ fun x _ => (R.area_pos hP.target x).ne')
  let c := (|B|+1)⁻¹
  have h₀ (x : X) (hx : x ∈ S) : c < R.area K x := by
    have hh := hB x hx
    rw [Pi.inv_apply,Real.norm_of_nonneg (inv_pos.mpr (R.area_pos hP.target x)).le] at hh
    have he := one_div_lt_one_div_of_lt (inv_pos.mpr (R.area_pos hP.target x))
      ((hh.trans (le_abs_self _)).trans_lt (lt_add_one _))
    simpa only [one_div,inv_inv] using he
  refine ⟨c,by unfold c;positivity,fun x hx => (h₀ x hx).le,?_⟩
  apply compact_test hs
  intro k hk q _ x hx ht
  exact ((R.area_limit (hP.subseq hk) hp ht).eventually (lt_mem_nhds (h₀ _ hx))).mono
    fun _ h => le_of_lt h

end NormalChart
end Paper
end
