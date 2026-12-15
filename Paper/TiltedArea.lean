module

public import Paper.Area
public import Paper.ConvexOrder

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

namespace Equality
open Scalar Real
variable {s r t : ℝ} {f g : X → ℝ} {P Q : Set X}

open Area
variable [Nontrivial X] {φ : X → ℝ} {A : Set X}

/-! ## Tilted surface measure and the height-weighted normal law -/

def density (D : Set X) (x : X) := weight (tilt volume D) x / psi volume D

def normalLaw (D : Set X) : Measure X :=
  ((law D).withDensity (fun z => ENNReal.ofReal (density D z.2))).fst

def coneLaw (D : Set X) : Measure X :=
  (normalLaw D).withDensity (fun u => ENNReal.ofReal (ht D u / (d:ℝ)))

omit [Nontrivial X] in
theorem density_cont (D : Set X) : Continuous (density D) :=
  (weight_cont _).div_const _

omit [Nontrivial X] in
theorem density_pos (hd : Window D) (x : X) : 0 < density D x :=
  div_pos (weight_pos _ _) (psi_pos volume hd)

theorem normal_finite (hd : Window D) : IsFiniteMeasure (normalLaw D) := by
  have h := Area.continuous_integrable hd ((density_cont D).comp continuous_snd)
  have : IsFiniteMeasure ((law D).withDensity (fun z => ENNReal.ofReal (density D z.2))) :=
    isFiniteMeasure_withDensity_ofReal h.hasFiniteIntegral
  unfold normalLaw
  infer_instance

theorem normal_support (hd : Window D) :
    ∀ᵐ u ∂normalLaw D, ‖u‖ = 1 := by
  rw [normalLaw,Measure.fst,ae_map_iff (p:=fun u : X => ‖u‖ = 1) measurable_fst.aemeasurable
    (isClosed_eq continuous_id.norm continuous_const).measurableSet]
  exact (withDensity_absolutelyContinuous _ _).ae_le ((supported hd).mono fun _ h => h.1)

theorem normal_int (hd : Window D) (hc : Continuous φ) : Integrable φ (normalLaw D) := by
  have := normal_finite hd
  obtain ⟨B,hB⟩ := (isCompact_sphere (0:X) 1).exists_bound_of_continuousOn hc.continuousOn
  exact Integrable.of_bound hc.aestronglyMeasurable B ((normal_support hd).mono
    fun u hu => hB _ (mem_sphere_zero_iff_norm.mpr hu))

theorem normal_integral (hd : Window D) (hm : Measurable φ) :
    (∫ u, φ u ∂normalLaw D) =
      surface volume D (fun u x => weight (tilt volume D) x * φ u) / psi volume D := by
  let F := fun (u x : X) => weight (tilt volume D) x * φ u
  have hf : Measurable (Function.uncurry F) :=
    ((weight_cont _).measurable.comp measurable_snd).mul (hm.comp measurable_fst)
  have he : Measurable (fun z : X × X => ENNReal.ofReal (density D z.2)) :=
    ((density_cont D).measurable.comp measurable_snd).ennreal_ofReal
  rw [normalLaw,Measure.fst,integral_map measurable_fst.aemeasurable hm.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul he (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)),
    ← Area.integral hd hf,← integral_div]
  simp only [ENNReal.toReal_ofReal (density_pos hd _).le,smul_eq_mul]
  simp only [density,div_mul_eq_mul_div,
    Function.uncurry,F]

theorem cone_finite (hd : Window D) : IsFiniteMeasure (coneLaw D) :=
  isFiniteMeasure_withDensity_ofReal (normal_int hd (hd.continuous.div_const _)).hasFiniteIntegral

theorem cone_integral (hd : Window D) (φ : X → ℝ) :
    (∫ u, φ u ∂coneLaw D) = (∫ u, ht D u * φ u ∂normalLaw D) / (d:ℝ) := by
  rw [coneLaw,integral_withDensity_eq_integral_toReal_smul
    (hd.continuous.measurable.div_const _).ennreal_ofReal
    (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)),← integral_div]
  simp only [ENNReal.toReal_ofReal (div_nonneg (ht_nonneg hd _) (Nat.cast_nonneg _)),
    smul_eq_mul,div_mul_eq_mul_div]

/-- A weighted boundary integral allows the test to depend on position. -/
def areaTest (D : Set X) (F : X → X → ℝ) :=
  surface volume D (fun u x => weight (tilt volume D) x * F u x) / psi volume D

theorem areaTest_deriv (hd : Window D) (F : Test X) :
    HasDerivWithinAt (fun t => log (psi volume ((F.cut hd).perturb t)))
      (-areaTest D F.val) (Ici 0) 0 := by
  let N := unitNormals volume (F.base hd)
  have h := log_deriv N
  rw [← surface_eq N] at h
  have he := F.speed_eq volume hd (fun _ x r => weight (tilt volume D) x * r)
  rw [show tilt volume (F.cut hd).body = tilt volume D by rw [F.body],he,F.body,neg_div] at h
  exact h

theorem normal_deriv (hd : Window D) (hc : Continuous φ) :
    HasDerivWithinAt (fun t => log (psi volume (((Test.direction φ hc).cut hd).perturb t)))
      (-(∫ u, φ u ∂normalLaw D)) (Ici 0) 0 := by
  rw [normal_integral hd hc.measurable]
  exact areaTest_deriv hd (Test.direction φ hc)

end Equality

end Paper
end
