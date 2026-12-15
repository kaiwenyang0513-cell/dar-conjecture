module

public import Paper.FiberCompare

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

variable [Nontrivial Y] {δ ε : ℝ} {q₀ : ℝ → Y}

namespace Ruling
variable (h : Ruling K L T x v δ)
include h

/-! ## Uniform comparability of the Hessians on the interior segment -/

theorem ratio (hc : Control K L T a c M)
    (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1)
    (hs' : DifferentiableAt ℝ (gradient K L) (along x v s))
    (ht' : DifferentiableAt ℝ (gradient K L) (along x v t)) (w : Y) :
    ⟪fderiv ℝ (gradient K L) (along x v s) w,w⟫ ≤ (δ/(1+δ))⁻¹ *
      ⟪fderiv ℝ (gradient K L) (along x v t) w,w⟫ := by
  have hp := h.pos
  have hb : δ/(1+δ) + 1/(1+δ) = 1 := by field_simp; ring
  have he : along x v s = (δ/(1+δ)) • along x v t +
      (1/(1+δ)) • along x v (s+δ*(s-t)) := by
    rw [div_eq_inv_mul,one_div,mul_smul,← smul_add,
      eq_inv_smul_iff₀ (by positivity : 1+δ ≠ 0)]
    unfold along
    module
  apply hc.compare (h.here ht) (h.inside _ (h.past hs ht)) (h.here hs)
    (by positivity : 0 < δ/(1+δ)) (by positivity) hb he
    ((h.same _ (h.central ht)).trans (h.same _ (h.central hs)).symm) _ ht' hs' w
  rw [h.affine hc.toTube (h.central hs),h.affine hc.toTube (h.central ht),
    h.affine hc.toTube (h.past hs ht)]
  simp only [along,add_sub_cancel_left,real_inner_smul_right]
  field_simp
  ring

open Compound WithLp
variable {J : Type*} [LinearOrder J] [Fintype J] (e : OrthonormalBasis J ℝ Y)

theorem tensor_order (hc : Control K L T a c M) (p : ℕ)
    (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1)
    (hs' : DifferentiableAt ℝ (gradient K L) (along x v s))
    (ht' : DifferentiableAt ℝ (gradient K L) (along x v t)) :
    tensor e K L p (along x v s) ≤ ((δ/(1+δ))⁻¹)^p • tensor e K L p (along x v t) := by
  have h₁ := hc.positive e (h.here hs) hs'
  have h₂ := hc.positive e (h.here ht) ht'
  rw [tensor,tensor,← Compound.scale]
  apply lift_mono _ h₁
  apply le_of_eval h₁.isHermitian (h₂.isHermitian.smul (IsSelfAdjoint.all _))
  intro z
  obtain ⟨w,hw⟩ := e.repr.surjective (toLp 2 z)
  have he := h.ratio hc hs ht hs' ht' w
  rw [← Coef.quadratic e,← Coef.quadratic e,hw] at he
  simpa only [Compound.eval,Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul] using he

end Ruling

end Sweep
end Paper
end
