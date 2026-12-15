module

public import Paper.DensityDirections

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

/-! ## Agreement of derivatives on a measurable coincidence set -/

omit [FiniteDimensional ℝ X] [μ.IsAddHaarMeasure] [BorelSpace X] in
theorem DenseAt.tangent (h : DenseAt μ D x) (v : X) : v ∈ tangentConeAt ℝ D x := by
  let ε (n : ℕ) := (1:ℝ)/(n+1)
  have hε : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose t ht ht' y hy hy' using fun n => h.approx v (show 0 < ε n by unfold ε; positivity)
  have hl := squeeze_zero (fun n => (ht n).le) (fun n => (ht' n).le) hε
  have hv : Tendsto (fun n => (t n)⁻¹ • (y n - x)) atTop (𝓝 v) :=
    tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) hy' hε)
  have hz : Tendsto (fun n => y n-x) atTop (𝓝 0) := by
    simpa only [smul_inv_smul₀ (ht _).ne',zero_smul] using hl.smul hv
  exact mem_tangentConeAt_of_seq atTop _ _ hz
    (Eventually.of_forall fun n => by simpa using hy n) hv

theorem unique_ae (μ : Measure X) [μ.IsAddHaarMeasure] (hD : MeasurableSet D) :
    ∀ᵐ x ∂μ.restrict D, UniqueDiffWithinAt ℝ D x := by
  filter_upwards [dense_ae μ D,ae_restrict_mem hD] with x hx h
  rw [uniqueDiffWithinAt_iff]
  exact ⟨fun v => subset_closure (Submodule.subset_span (hx.tangent v)),subset_closure h⟩

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem derivative_ae_eq (hD : MeasurableSet D) {f g : X → Y} (he : EqOn f g D)
    (hf : ∀ᵐ x ∂μ.restrict D, DifferentiableAt ℝ f x)
    (hg : ∀ᵐ x ∂μ.restrict D, DifferentiableAt ℝ g x) :
    fderiv ℝ f =ᵐ[μ.restrict D] fderiv ℝ g := by
  filter_upwards [unique_ae μ hD,ae_restrict_mem hD,hf,hg] with x hu hx h₁ h₂
  have hh := h₁.hasFDerivAt.hasFDerivWithinAt.congr he.symm (he hx).symm
  exact (hh.fderivWithin hu).symm.trans (h₂.hasFDerivAt.hasFDerivWithinAt.fderivWithin hu)

end Sections
end Paper
end
