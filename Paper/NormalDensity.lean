module

public import Paper.TerminalTrials
public import Paper.ScalarForms
public import Paper.DensityOrder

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

variable [Nontrivial Y] {A : Set ℝ} {U T : Set X}

open Bochner.Minimum DeRham Compound
variable {p : ℕ} {P : Periods X p} [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [μ.IsAddHaarMeasure]

variable {l : ℕ} {α β : Smooth X p}

/-! ## The density matrix in equation (upper) in arbitrary coordinates -/

def normalizer (N : NormalChart X Y I) (K L : Set Y) (x : X) :=
  |((N.chart K L).U (0,x)).det|

omit [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X] in
theorem Pair.volume_identity (H : Pair K L) (ht : t ∈ Icc 0 1)
    (hg : 0 < gap K L (N.u x)) :
    0 < N.normalizer K L x ∧
    N.normalizer K L x * N.mass K L (t,x) = ((N.chart K L).R (t,x)).det := by
  have h := (H.frames (N:=N) (z:=(t,x)) ht hg).here
  let G := (N.chart K L).frame
  have he : (G.U (t,x)).det * (G.D (t,x)).det = (G.metric (t,x)).det := by
    rw [← Matrix.det_transpose,← Matrix.det_mul,h.duality,Bochner.MovingFrame.det_diagonal]
  refine ⟨abs_pos.mpr ((Matrix.isUnit_iff_isUnit_det _).mp h.bases.1).ne_zero,?_⟩
  rw [← (N.chart K L).metric_eq]
  change |(G.U (t,x)).det| * |(G.D (t,x)).det| = _
  rw [← abs_mul,he,abs_of_pos h.positive.det_pos]

omit [MeasurableSpace X] [BorelSpace X] [Nontrivial Y] [FiniteDimensional ℝ X] in
theorem Pair.metric_interpolation (H : Pair K L) (hg : 0 < gap K L (N.u x)) (t : ℝ) :
    (N.chart K L).R (t,x) = Compound.interpolate
      ((gap K L (N.u x))⁻¹ • N.radii K x) ((gap K L (N.u x))⁻¹ • N.radii L x) t := by
  rw [H.metric hg,Compound.interpolate,interpolate,smul_add]
  exact congrArg₂ (· + ·) (smul_comm _ _ _) (smul_comm _ _ _)

omit [MeasurableSpace X] [BorelSpace X] in
theorem Pair.density_order (H : Pair K L) (hp : p+l = Fintype.card I)
    (hs : s ∈ Icc 0 t) (ht : t < 1) (hg : 0 < gap K L (N.u x)) (α : Smooth X p) :
    N.energyDensity K L s α x ≤ ((1-s)/(1-t))^l * N.energyDensity K L t α x := by
  have hm := inv_pos.mpr hg
  have hd := Compound.density_order hp ((N.radii_positive H.left x).smul hm)
    ((N.radii_positive H.right x).smul hm).posSemidef hs ht
  rw [← H.metric_interpolation hg s,← H.metric_interpolation hg t] at hd
  have h₁ := H.volume_identity ⟨hs.1,hs.2.trans ht.le⟩ hg
  have h₂ := H.volume_identity ⟨hs.1.trans hs.2,ht.le⟩ hg
  have hh := eval_mono hd (Bochner.coefficients N.e.toBasis p (α.val x))
  rw [← h₁.2,← h₂.2] at hh
  simp only [eval,Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul] at hh
  apply le_of_mul_le_mul_left _ h₁.1
  unfold energyDensity eval
  change N.normalizer K L x * (N.mass K L (s,x) * _) ≤
    N.normalizer K L x * (_ * (N.mass K L (t,x) * _))
  simpa only [mul_assoc,mul_left_comm,mul_comm] using hh

omit [MeasurableSpace X] [BorelSpace X] in
theorem Pair.density_nonneg (H : Pair K L) (ht : t ∈ Icc 0 1)
    (hg : 0 < gap K L (N.u x)) (α : Smooth X p) : 0 ≤ N.energyDensity K L t α x := by
  have h := (H.frames (N:=N) (z:=(t,x)) ht hg).here
  have hp := h.positive
  rw [(N.chart K L).metric_eq] at hp
  exact mul_nonneg h.pos.le (eval_nonneg (lift_psd p hp.inv.posSemidef) _)

end NormalChart
end Paper
end
