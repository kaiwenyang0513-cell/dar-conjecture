module

public import Paper.FiberConstancy

@[expose] public section

open MeasureTheory Set Filter Topology ConvexVol
open scoped Pointwise RealInnerProductSpace ENNReal symmDiff
noncomputable section
namespace Paper
open ConvexVol.Caps ConvexVol.Tilt ConvexVol.Sharp

namespace Chords
open Metric
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {U : Set E} {x y z v : E} {f g : E → ℝ≥0∞} {s t δ : ℝ}

open Sweep Compound Matrix
variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    [Nontrivial Y] [MeasurableSpace Y] [BorelSpace Y] {K L : Set Y} {T : ℝ}
    {J : Type*} [LinearOrder J] [Fintype J] {e : OrthonormalBasis J ℝ Y} {p : ℕ}
    {β : Y → Idx J p → ℝ} {k : ℕ → ℕ} {W : Y → ℝ≥0∞} {F : E → Y}

/-! ## Conditional mean of the bounded transform of the least solution -/

def compress {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (b : V) :=
  (1+‖b‖)⁻¹ • b

def expand {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (b : V) :=
  (1-‖b‖)⁻¹ • b

theorem roundtrip {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (b : V) :
    expand (compress b) = b := by
  have hn : 0 < 1 + ‖b‖ := by positivity
  rw [expand,compress,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hn),
    show 1 - (1+‖b‖)⁻¹ * ‖b‖ = (1+‖b‖)⁻¹ by field_simp;ring,
    inv_smul_smul₀ (inv_ne_zero hn.ne')]

def mean (μ : Measure E) (U : Set E) (b : E → Idx J p → ℝ) :=
  expand ((μ.real U)⁻¹ • ∫ z in U, compress (b z) ∂μ)

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] [NormedAddCommGroup E] [NormedSpace ℝ E] [LinearOrder J] in
theorem mean_eq (hn : μ U ≠ 0) (hf : μ U ≠ ⊤)
    {b : E → Idx J p → ℝ} {v : Idx J p → ℝ} (he : ∀ᵐ z ∂μ.restrict U, b z = v) :
    mean μ U b = v := by
  have h : (∫ z in U, compress (b z) ∂μ) = ∫ _z in U, compress v ∂μ :=
    integral_congr_ae (he.mono fun z hz => congrArg compress hz)
  rw [mean,h,setIntegral_const,inv_smul_smul₀ (show μ.real U ≠ 0 from
    ENNReal.toReal_ne_zero.mpr ⟨hn,hf⟩),roundtrip]

variable {A : Type*} [MeasurableSpace A] {D : A → Set E}

omit [FiniteDimensional ℝ E] [BorelSpace E] [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem sections_meas [SFinite μ] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
    (hd : MeasurableSet {x : A × E | x.2 ∈ D x.1}) {g : A × E → V} (hg : Measurable g) :
    Measurable fun a => ∫ z in D a, g (a,z) ∂μ := by
  have h := ((hg.indicator hd).stronglyMeasurable.integral_prod_right' (ν:=μ)).measurable
  convert h using 1
  ext a
  symm
  change (∫ z, (D a).indicator (fun z => g (a,z)) z ∂μ) = _
  exact integral_indicator (hd.preimage ((measurable_const (a:=a)).prodMk measurable_id))

omit [FiniteDimensional ℝ E] [BorelSpace E] [NormedAddCommGroup E] [NormedSpace ℝ E] [LinearOrder J] in
theorem mean_meas [SFinite μ] {b : A × E → Idx J p → ℝ}
    (hd : MeasurableSet {x : A × E | x.2 ∈ D x.1}) (hb : Measurable b) :
    Measurable fun a => mean μ (D a) (fun z => b (a,z)) := by
  have hm : Measurable fun a => μ.real (D a) := by
    simpa using (sections_meas (μ:=μ) hd (g:=fun _ => (1:ℝ)) measurable_const)
  have hc : Measurable fun x => compress (b x) :=
    (measurable_const.add hb.norm).inv.smul hb
  have hv := hm.inv.smul (sections_meas (μ:=μ) hd hc)
  exact (measurable_const.sub hv.norm).inv.smul hv

end Chords
end Paper
end
