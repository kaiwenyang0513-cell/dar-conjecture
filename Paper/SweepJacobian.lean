module

public import Paper.SweepDifferential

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

namespace Track
variable {R} (h : R.Track K L T)
include h

/-! ## The Jacobian of the radial sweep is normal speed times the area density -/

theorem path_deriv (hz : z ∈ R.radialSlab K L T) :
    HasFDerivAt (R.path K L) (fderiv ℝ (R.path K L) z) z :=
  ((h.path_C1 hz).differentiableAt one_ne_zero).hasFDerivAt

theorem fixed_deriv (hz : z ∈ R.radialSlab K L T) (v : X) :
    fderiv ℝ (R.path K L) z (0,v) = fderiv ℝ (R.ray (blend K L z.1)) z.2 v := by
  have hd := (h.path_deriv hz).comp z.2
    ((hasFDerivAt_const z.1 z.2 (𝕜:=ℝ)).prodMk (hasFDerivAt_id (𝕜:=ℝ) z.2))
  exact (DFunLike.congr_fun (show fderiv ℝ (R.ray (blend K L z.1)) z.2 = _
    from hd.fderiv) v).symm

theorem speed (hz : z ∈ R.radialSlab K L T) :
    ⟪R.normal (blend K L z.1) z.2,fderiv ℝ (R.path K L) z (1,0)⟫ =
      gap K L (R.normal (blend K L z.1) z.2) := by
  obtain ⟨a,c,M,hc⟩ := h.bounds
  have he : time K L ∘ R.path K L =ᶠ[𝓝 z] Prod.fst :=
    eventually_of_mem (h.opened.mem_nhds hz) (fun _ => h.time_path)
  have hd := (hc.derivative (h.into hz)).comp z (h.path_deriv hz)
  have hh := DFunLike.congr_fun (hd.unique ((hasFDerivAt_fst (𝕜:=ℝ)
    ).congr_of_eventuallyEq he)) (1,0)
  change ⟪Sweep.gradient K L (R.path K L z),fderiv ℝ (R.path K L) z (1,0)⟫ = 1 at hh
  rw [Sweep.gradient,real_inner_smul_left,inv_mul_eq_div,div_eq_iff
    (h.toTube.gap_pos (h.into hz)).ne',one_mul,h.normal_path hz] at hh
  exact hh

theorem flux (hz : z ∈ R.radialSlab K L T) :
    R.jac (fderiv ℝ (R.path K L) z) =
      gap K L (R.normal (blend K L z.1) z.2) * R.area (blend K L z.1) z.2 := by
  obtain ⟨a,ha⟩ := h.toTube.ball (h.in_interval hz)
  have hp := h.toTube.gap_pos (h.into hz)
  rw [h.normal_path hz,← h.speed hz] at hp
  rw [R.jac_columns,← h.speed hz]
  simp only [h.fixed_deriv hz]
  exact R.flux (h.toTube.window (h.in_interval hz)) ha _ _ hp

end Track

end NormalChart
end Paper
end
