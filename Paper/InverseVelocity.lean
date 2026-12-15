module

public import Paper.ClassClosure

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

open Equality Compound Sweep
variable {T M : ℝ}

/-! ## The differential of the radial chart, viewed as a function of ambient position -/

def inverseJet (K L : Set Y) (y : Y) := (fderiv ℝ (R.recordPos K L) y).inverse

namespace Track
variable {R} (h : R.Track K L T)
include h

theorem record_equiv (hy : y ∈ Sweep.region K L T) :
    ∃ e : Y ≃L[ℝ] ℝ × X, e.toContinuousLinearMap = fderiv ℝ (R.recordPos K L) y := by
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    R.toAmbient.symm.toLinearEquiv.finrank_eq
    (f:=(fderiv ℝ (R.recordPos K L) y).toLinearMap)).mp (h.rank hy)
  exact ⟨ContinuousLinearEquiv.ofBijective (fderiv ℝ (R.recordPos K L) y)
    (LinearMap.ker_eq_bot.mpr (h.rank hy)) (LinearMap.range_eq_top.mpr hs),rfl⟩

theorem inverse_cont (hy : y ∈ Sweep.region K L T) :
    ContinuousAt (ContinuousLinearMap.inverse (R:=ℝ) (M:=Y) (M₂:=ℝ × X))
      (fderiv ℝ (R.recordPos K L) y) := by
  obtain ⟨E,hE⟩ := h.record_equiv hy
  rw [← hE]
  exact (contDiffAt_map_inverse (n:=1) E).continuousAt

theorem jet_cont (hy : y ∈ Sweep.region K L T) :
    ContinuousAt (R.inverseJet K L) y :=
  (h.inverse_cont hy).comp ((h.smooth hy).continuousAt_fderiv one_ne_zero)

theorem jet_path (hz : z ∈ R.radialSlab K L T) :
    R.inverseJet K L (R.path K L z) = fderiv ℝ (R.path K L) z := by
  have he : R.recordPos K L ∘ R.path K L =ᶠ[𝓝 z] id :=
    eventually_of_mem (h.opened.mem_nhds hz) fun _ => h.inverse
  have ht := (((h.smooth (h.into hz)).differentiableAt one_ne_zero).hasFDerivAt.comp z
    (h.path_deriv hz)).unique ((hasFDerivAt_id _).congr_of_eventuallyEq he)
  obtain ⟨E,hE⟩ := h.record_equiv (h.into hz)
  rw [inverseJet,← hE,ContinuousLinearMap.inverse_equiv]
  refine ContinuousLinearMap.ext fun w => ?_
  apply E.injective
  change E (E.symm w) = _
  rw [E.apply_symm_apply]
  have hh := DFunLike.congr_fun ht w
  rw [← hE] at hh
  exact hh.symm

theorem jet_pos (hy : y ∈ Sweep.region K L T) : 0 < R.jac (R.inverseJet K L y) := by
  obtain ⟨E,hE⟩ := h.record_equiv hy
  rw [inverseJet,← hE,ContinuousLinearMap.inverse_equiv]
  exact R.jac_pos E.symm.injective

omit [FiniteDimensional ℝ X] in
theorem angle_cont (hy : y ∈ Sweep.region K L T) : ContinuousAt R.angle y :=
  (R.angle_smooth (h.toTube.nonzero hy) (h.avoids hy)).continuousAt

end Track

end NormalChart
end Paper
end
