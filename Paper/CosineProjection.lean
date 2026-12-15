module

public import Paper.UpperCoordinates
public import Paper.UpperGraph
public import Paper.Area
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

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
variable [Nontrivial X]
open Area

/-! ## The cosine-weighted boundary law on the upper graph -/

def cos (u : X) := ENNReal.ofReal (Frame.cosine H.e u)
def weighted (D : Set X) := (Area.law D).withDensity (fun z => H.cos z.1)
def project (z : X × X) := H.F.proj z.2

omit [FiniteDimensional ℝ X] [Nontrivial X] [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y] in
theorem cos_meas : Measurable H.cos :=
  (continuous_const.max (continuous_id.inner continuous_const)).measurable.ennreal_ofReal

omit [FiniteDimensional ℝ Y] [Nontrivial X] in
theorem project_meas : Measurable H.project :=
  H.F.proj.continuous_of_finiteDimensional.measurable.comp measurable_snd

omit [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y] in
theorem weighted_finite (hd : Window D) : IsFiniteMeasure (H.weighted D) := by
  apply isFiniteMeasure_withDensity_ofReal
  exact (Area.continuous_integrable hd (continuous_const.max
    (continuous_fst.inner continuous_const))).hasFiniteIntegral

theorem projection (hd : Window D) :
    (H.weighted D).map H.project = volume.restrict (H.F.proj '' D) := by
  let : IsFiniteMeasure (H.weighted D) := H.weighted_finite hd
  let : IsFiniteMeasure (volume.restrict (H.F.proj '' D)) :=
    isFiniteMeasure_restrict.mpr (H.F.window hd).compact.measure_lt_top.ne
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro a
  have ha : Continuous (fun y => a y) := a.continuous
  have hc : Continuous (Function.uncurry (fun u x => a (H.F.proj x) * Frame.cosine H.e u)) :=
    (a.continuous.comp (H.F.proj.continuous_of_finiteDimensional.comp continuous_snd)).mul
      (continuous_const.max (continuous_fst.inner continuous_const))
  rw [integral_map H.project_meas.aemeasurable ha.aestronglyMeasurable,weighted,
    integral_withDensity_eq_integral_toReal_smul (show Measurable (fun z : X × X => H.cos z.1) from H.cos_meas.comp measurable_fst)
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    ← H.normal.upper H.rank hd ha,← Area.integral hd hc.measurable]
  apply integral_congr_ae
  filter_upwards with z
  change (ENNReal.ofReal (Frame.cosine H.e z.1)).toReal • a (H.F.proj z.2) =
    a (H.F.proj z.2) * Frame.cosine H.e z.1
  rw [Frame.cosine,ENNReal.toReal_ofReal (le_max_left _ _),smul_eq_mul,mul_comm]

omit [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y] in
theorem weighted_support (hd : Window D) :
    ∀ᵐ z ∂H.weighted D, ‖z.1‖ = 1 ∧ z.2 ∈ face D z.1 ∧ 0 < ⟪z.1,H.e⟫ := by
  rw [weighted,ae_withDensity_iff (show Measurable (fun z : X × X => H.cos z.1) from H.cos_meas.comp measurable_fst)]
  filter_upwards [Area.supported hd] with z hz
  intro he
  refine ⟨hz.1,hz.2,?_⟩
  by_contra! hn
  exact he (by simp [cos,Frame.cosine,hn])

end Upper

end Sections
end Paper
end
