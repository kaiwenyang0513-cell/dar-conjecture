module

public import Paper.WeakFields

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

open Equality Sections.Windows
namespace Sweep
variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    {K L D : Set Y} {a b c d s t r T M : ℝ} {u v w x y z : Y}
    {P Z : ℕ → Set Y} {q : ℕ → Y} {τ : ℕ → ℝ}

/-! ## The comparison measure for the time marginal -/

variable {A : Set ℝ} {l : ℕ} {C : ℝ≥0∞}

def factor (l : ℕ) (T s : ℝ) := ((1-s)/(1-T))^l

def allowance (l : ℕ) (T r : ℝ) : Measure ℝ :=
  (volume.restrict (Ioo 0 T)).withDensity fun s =>
    ENNReal.ofReal (factor l T s) * ENNReal.ofReal r

theorem factor_cont (l : ℕ) (T : ℝ) : Continuous (factor l T) := by
  unfold factor
  fun_prop

theorem factor_nonneg (l : ℕ) (hT : T < 1) (hs : s ∈ Ioo (0:ℝ) T) :
    0 ≤ factor l T s :=
  pow_nonneg (div_nonneg (sub_nonneg.mpr (hs.2.trans hT).le) (sub_nonneg.mpr hT.le)) _

theorem on_set (l : ℕ) (T r : ℝ) (hA : MeasurableSet A) :
    allowance l T r A =
      (∫⁻ s in A, ENNReal.ofReal (factor l T s) ∂volume.restrict (Ioo 0 T)) *
        ENNReal.ofReal r := by
  rw [allowance,withDensity_apply _ hA,lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]

theorem factor_finite (l : ℕ) (ht' : T < 1) (A : Set ℝ) :
    (∫⁻ s in A, ENNReal.ofReal (factor l T s) ∂volume.restrict (Ioo 0 T)) ≠ ⊤ := by
  have hh : IntegrableOn (factor l T) (Ioo 0 T) volume :=
    ((factor_cont l T).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hp : 0 ≤ᵐ[volume.restrict (Ioo 0 T)] factor l T :=
    (ae_restrict_mem measurableSet_Ioo).mono fun _ hs => factor_nonneg l ht' hs
  exact ne_top_of_le_ne_top
    ((lintegral_ofReal_ne_top_iff_integrable hh.aestronglyMeasurable hp).mpr hh)
    (setLIntegral_le_lintegral _ _)

theorem allowance_finite (l : ℕ) (ht' : T < 1) (r : ℝ) :
    IsFiniteMeasure (allowance l T r) := by
  constructor
  rw [on_set _ _ _ MeasurableSet.univ]
  exact lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top (factor_finite l ht' _) ENNReal.ofReal_ne_top)

theorem allowance_limit (ht' : T < 1) (hA : MeasurableSet A)
    (hh : ∀ b : ℝ, r < b → C ≤ allowance l T b A) : C ≤ allowance l T r A := by
  have hu := ENNReal.Tendsto.const_mul
    (ENNReal.tendsto_ofReal (tendsto_id.mono_left
      (nhdsWithin_le_nhds (a:=r) (s:=Ioi r)))) (Or.inr (factor_finite l ht' A))
  rw [on_set _ _ _ hA]
  apply ge_of_tendsto hu
  filter_upwards [self_mem_nhdsWithin] with b hb
  rw [← on_set _ _ _ hA]
  exact hh b hb

end Sweep
end Paper
end
