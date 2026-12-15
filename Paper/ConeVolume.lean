module

public import Paper.RadialSubstitution
public import Paper.Area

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

variable [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]

variable [Nontrivial Y] (R : NormalChart X Y I)

/-! ## Integration along radial segments -/

def radialWeight (n : ℕ) (s : ℝ) := ENNReal.ofReal (((n:ℝ)+1) * s^n)

theorem weight_integral (n : ℕ) : (∫⁻ s in Ioc (0:ℝ) 1, radialWeight n s) = 1 := by
  have hi : IntegrableOn (fun s : ℝ => ((n:ℝ)+1) * s^n) (Ioc 0 1) volume :=
    ((continuous_const.mul (continuous_id'.pow n)).continuousOn.integrableOn_compact
      (show IsCompact (Icc (0:ℝ) 1) from isCompact_Icc)).mono_set Ioc_subset_Icc_self
  have hh : ∀ᵐ s ∂volume.restrict (Ioc (0:ℝ) 1), 0 ≤ ((n:ℝ)+1)*s^n :=
    (ae_restrict_mem measurableSet_Ioc).mono fun _ hs =>
      mul_nonneg (by positivity) (pow_nonneg hs.1.le _)
  unfold radialWeight
  rw [← ofReal_integral_eq_lintegral_ofReal hi hh,← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_const_mul,integral_pow,one_pow,zero_pow (by omega),sub_zero,
    mul_div_cancel₀ _ (by positivity),ENNReal.ofReal_one]

omit [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X] in
theorem law_gauge (hd : Window D) (hp : Padded D a) {f : Y × Y → ℝ≥0∞}
    (hf : Measurable f) :
    (∫⁻ z, f z ∂Area.law D) =
      ∫⁻ y in D, ENNReal.ofReal ((finrank ℝ Y : ℝ) / ht D (Gauge.normal D y)) *
        f (Gauge.normal D y,project D y) := by
  rw [Area.as_map hd,lintegral_map hf (Area.point_meas hd),
    lintegral_withDensity_eq_lintegral_mul _ (Area.weight_meas hd) (show Measurable
      (fun y => f (Area.point hd y)) from hf.comp (Area.point_meas hd))]
  let P := unitNormals volume hd
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_of_ae P.normal,
    ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp
      (measure_singleton (μ:=volume) (0:Y)))] with y hy hn
  change y ≠ 0 at hn
  have he := hp.unique hd.toSolid (dir_unit P y) (Gauge.unit hd hn)
    (show project D y ∈ face D (P.dir y) from
      ⟨project_mem hd _,(hy _ (P.unit y)).mpr rfl⟩) (Gauge.normal_spec hd hn).2
  change ENNReal.ofReal ((finrank ℝ Y : ℝ) / ht D (P.dir y)) * f (P.dir y,project D y) = _
  rw [he]

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y]
    [BorelSpace Y] in
theorem cone_normal (hd : Window D) (hp : Padded D a) (hz : 0 < z.1) :
    Gauge.normal D (R.cone D z) = R.normal D z.2 := by
  have hn : R.cone D z ≠ 0 := smul_ne_zero hz.ne' (R.ray_ne hd _)
  have he := (Gauge.normal_spec hd hn).2
  rw [(R.cone_inverse hd hz).2.2] at he
  exact hp.unique hd.toSolid (Gauge.unit hd hn) (R.normal_unit hd _) he (R.ray_face hd _)

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y]
    [BorelSpace Y] in
theorem weight_split (hd : Window D) (hp : Padded D a) (hz : 0 < z.1) :
    ENNReal.ofReal (z.1 ^ Fintype.card I * R.coneJac D z.2) *
      ENNReal.ofReal ((finrank ℝ Y : ℝ) / ht D (Gauge.normal D (R.cone D z))) =
      radialWeight (Fintype.card I) z.1 * ENNReal.ofReal (R.area D z.2) := by
  rw [R.cone_normal hd hp hz,finrank_eq_card_basis R.b.toBasis,Fintype.card_option,
    Nat.cast_add,Nat.cast_one,radialWeight,area,
    ← ENNReal.ofReal_mul (mul_nonneg (pow_nonneg hz.le _) (by
      exact mul_nonneg (abs_nonneg _) (pow_nonneg (R.radius_pos hd _).le _))),
    ← ENNReal.ofReal_mul (mul_nonneg (by positivity) (pow_nonneg hz.le _))]
  congr 1
  ring

end NormalChart
end Paper
end
