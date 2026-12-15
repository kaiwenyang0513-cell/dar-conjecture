module

public import Paper.TransitionDensity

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

open Equality Compound DeRham

/-! ## Substitution in the unweighted energy -/

def field (α : Smooth X p) (x : X) := Bochner.coefficients R.e.toBasis p (α.val x)

def transport (N : NormalChart X Y I) (D : Set Y) (α : Smooth X p) :=
  pullField R.e.toBasis N.e.toBasis (R.transfer N D) (N.field α)

omit [FiniteDimensional ℝ Y] [Nontrivial Y] in
theorem field_continuous (α : Smooth X p) : Continuous (R.field α) :=
  (Bochner.coefficients R.e.toBasis p).continuous.comp (DeRham.smooth α).continuous

variable [MeasurableSpace X] [BorelSpace X] {R}
    {μ : Measure X} [μ.IsAddHaarMeasure]

theorem Pair.energy_integral (H : Pair K L) (ht : t ∈ Ico 0 1) (hn : gap K L N.pole ≤ 0)
    (α : Smooth X p) (μ : Measure X) [μ.IsAddHaarMeasure] :
    0 ≤ N.energy K L μ t α ∧
    ENNReal.ofReal (N.energy K L μ t α) =
      ∫⁻ z in N.domain K L t, ENNReal.ofReal (N.energyDensity K L t α z) ∂μ := by
  have hh : 0 ≤ᵐ[μ.restrict (N.domain K L t)] N.energyDensity K L t α :=
    (ae_restrict_mem (H.domain_open N t).measurableSet).mono fun x hx =>
      H.density_nonneg (Ico_subset_Icc_self ht) (H.gap_on ht.2 hx) α
  exact ⟨integral_nonneg_of_ae hh,ofReal_integral_eq_lintegral_ofReal
    (H.integrable ht hn μ α) hh⟩

theorem Cover.energy_eq (h : R.Cover N K L t) (he : R.e = N.e) (hb : R.b = N.b)
    (α : Smooth X p) :
    R.radialEnergy K L (blend K L t) (R.transport N (blend K L t) α) =
      ENNReal.ofReal (N.energy K L volume t α) := by
  let D := blend K L t
  let V := R.contactDomain D L
  have hd (x : X) (hx : x ∈ V) := ((h.forward hx).differentiableAt (by simp)
    ).hasFDerivAt.hasFDerivWithinAt (s:=V)
  have hu := (R.contact_open h.window L).measurableSet
  rw [radialEnergy,(h.pair.energy_integral h.time h.pole α volume).2,
    ← h.bijection.image_eq,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hu hd h.bijection.injOn]
  exact lintegral_congr_ae ((ae_restrict_mem hu).mono fun _ hx => h.pull_density hx he hb α)

theorem Cover.reverse_energy (h : R.Cover N K L t) (he : R.e = N.e) (hb : R.b = N.b)
    (α β : Smooth X p)
    (hi : EqOn (R.transport N (blend K L t) α) (R.field β) (R.contactDomain (blend K L t) L)) :
    ENNReal.ofReal (N.energy K L volume t α) =
      R.radialEnergy K L (blend K L t) (R.field β) := by
  rw [← h.energy_eq he hb,radialEnergy,radialEnergy]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (R.contact_open h.window L).measurableSet] with x hx
  rw [radialDensity,radialDensity,hi hx]

end NormalChart
end Paper
end
