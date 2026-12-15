module

public import Paper.MinkowskiSequences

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

variable [IsFiniteMeasure σ] [IsFiniteMeasure τ]

open TopologicalSpace
variable {A B : ℕ → NonemptyCompacts X} {P Q : NonemptyCompacts X}
    {νs τs : ℕ → Measure X} [∀ n, IsFiniteMeasure (νs n)]

/-! ## Homogeneity and exact rescaling of the prescribed areas -/

omit [MeasurableSpace X] [BorelSpace X] in
theorem raised_scale (hd : Window D) (hr : 0 < r) (hc : Continuous φ) (t : ℝ) :
    raised (hd.smul hr) (show Continuous (fun u => r*φ u) from continuous_const.mul hc) t =
      r • raised hd hc t := by
  simpa only [raised,Pi.neg_def,mul_neg] using cut_scale hd hr hc.neg t

theorem marginal_scale (hd : Window D) (hr : 0 < r) {m : ℕ} (he : m+1 = d) :
    marginal (r • D) = ENNReal.ofReal (r^m) • marginal D := by
  have : IsFiniteMeasure (ENNReal.ofReal (r^m) • marginal D) :=
    Measure.smul_finite _ ENNReal.ofReal_ne_top
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  have h₁ := first (hd.smul hr) (show Continuous (fun u => r*f u) from
    continuous_const.mul f.continuous)
  have h₂ := (first hd f.continuous).const_mul (r^d)
  have hvol (S : Set X) : volume.real (r • S) = r^d * volume.real S :=
    Brunn.rescale volume S hr.le
  simp_rw [raised_scale hd hr f.continuous,hvol,integral_const_mul] at h₁
  have hh := same_deriv h₁ h₂
  rw [integral_smul_measure,ENNReal.toReal_ofReal (pow_nonneg hr.le _),smul_eq_mul]
  rw [← he,pow_succ',mul_assoc] at hh
  exact mul_left_cancel₀ hr.ne' hh

def scaleBody (r : ℝ) (P : NonemptyCompacts X) :=
  NonemptyCompacts.map (fun p : ℝ × X => p.1 • p.2)
    (continuous_fst.smul continuous_snd) (({r} : NonemptyCompacts ℝ) ×ˢ P)

omit [Nontrivial X] [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X] in
theorem scale_coe (r : ℝ) (P : NonemptyCompacts X) :
    (scaleBody r P : Set X) = r • (P : Set X) := by
  rw [scaleBody,NonemptyCompacts.coe_map,NonemptyCompacts.coe_prod,
    NonemptyCompacts.coe_singleton,image_prod]
  ext x
  simp [mem_smul_set]

omit [Nontrivial X] [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X] in
theorem scale_limit (ha : Tendsto A atTop (𝓝 P)) {r : ℕ → ℝ}
    (hr : Tendsto r atTop (𝓝 1)) : Tendsto (fun n => scaleBody (r n) (A n)) atTop (𝓝 P) := by
  have hu := NonemptyCompacts.continuous_singleton.continuousAt.tendsto.comp hr
  have hp := NonemptyCompacts.continuous_prod.continuousAt.tendsto.comp (hu.prodMk_nhds ha)
  have h : Continuous (fun p : ℝ × X => p.1 • p.2) := continuous_fst.smul continuous_snd
  have hh : Tendsto (fun n => scaleBody (r n) (A n)) atTop (𝓝 (scaleBody 1 P)) :=
    h.nonemptyCompacts_map.continuousAt.tendsto.comp hp
  have he : scaleBody 1 P = P := NonemptyCompacts.ext (by rw [scale_coe,one_smul])
  rwa [he] at hh

end Area

end Paper
end
