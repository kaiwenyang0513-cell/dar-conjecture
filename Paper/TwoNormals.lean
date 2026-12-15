module

public import Paper.Pencil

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

/-! ## Constructing the pencil from the support functions in Proposition 9.2 -/

variable [Nontrivial X]

theorem Pair.pencil (h : Pair s K L) (b : TheoremB) :
    ∃ A : Pencil X, A.ref = central s K L ∧ A.Good (s-1) ∧ A.Good (s-1)⁻¹ ∧
      K = A.body (s-1) ∧ L = (s-1) • A.body (s-1)⁻¹ := by
  let D := central s K L
  let r := s-1
  have hr : 0 < r := h.parameter.1
  have hc : 0 < 1-r := sub_pos.mpr h.parameter.2
  have hd : Window D := h.central_window
  let f := fun u => (ht D u - ht K u)/(1-r)
  let g := fun u => (ht K u-r*ht D u)/(1-r)
  have hf : ∀ u, 0 ≤ f u := fun u => div_nonneg
    (sub_nonneg.mpr (ht_mono h.left.toSolid hd.toSolid (h.left_subset b) u)) hc.le
  have hi (u : X) : ht (K ∩ L) u = r*ht D u := by
    rw [h.central_inter b,Face.height_scale hd.toSolid hr.le]
  have hg : ∀ u, 0 ≤ g u := by
    intro u
    exact div_nonneg (sub_nonneg.mpr ((hi u).symm.trans_le
      (ht_mono h.inter.toSolid h.left.toSolid inter_subset_left _))) hc.le
  have he (u : X) : ht D u = g u + f u := by
    unfold g f
    field_simp
    ring
  have hk (u : X) : ht K u = g u + r*f u := by
    unfold g f
    field_simp
    ring
  have hl (u : X) : ht L u = r*g u + f u := by
    have h₁ := height_sum h.left.toSolid h.right.toSolid u
    rw [h.central_sum,Face.height_scale hd.toSolid (zero_lt_one.trans h.exponent.1).le] at h₁
    have h₂ : s = 1+r := by unfold r;ring
    change s*ht D u = ht K u+ht L u at h₁
    rw [h₂,he,hk] at h₁
    linarith only [h₁]
  have hm : Hom f := by
    intro a ha w
    unfold f
    rw [hd.hom ha,h.left.hom ha]
    ring
  have hn : Hom g := by
    intro a ha w
    unfold g
    rw [hd.hom ha,h.left.hom ha]
    ring
  have hh (x : X) (hx : ∀ u, ‖u‖ = 1 → f u = 0 ∨ g u = 0 → ⟪u,x⟫ ≤ ht D u) :
      x ∈ D := by
    have hx' : r • x ∈ K ∩ L := by
      apply active_determines h.left h.right
      intro u hu ha
      rw [real_inner_smul_right,hi]
      apply mul_le_mul_of_nonneg_left (hx u hu _) hr.le
      rcases ha with ha | ha
      · right
        change ht (K ∩ L) u = ht K u at ha
        unfold g
        rw [← hi,ha,sub_self,zero_div]
      left
      change ht (L ∩ K) u = ht L u at ha
      rw [inter_comm,hi,he,hl] at ha
      exact (mul_eq_zero.mp (show (1-r)*f u = 0 by linarith only [ha])).resolve_left hc.ne'
    rw [h.central_inter b] at hx'
    have hh' := (mem_smul_set_iff_inv_smul_mem₀ hr.ne' D (r • x)).mp hx'
    rw [inv_smul_smul₀ hr.ne'] at hh'
    exact hh'
  let A : Pencil X := ⟨f,g,hf,hg,(hd.continuous.sub h.left.continuous).div_const _,
    (h.left.continuous.sub (continuous_const.mul hd.continuous)).div_const _,hm,hn,D,hd,he,hh⟩
  have h₁ := A.realizes hr h.left.toSolid (funext fun u => (hk u).symm)
  have h₂ := A.realizes (inv_pos.mpr hr) (h.right.smul (inv_pos.mpr hr)).toSolid (by
    ext u
    rw [Face.height_scale h.right.toSolid (inv_pos.mpr hr).le,hl]
    change g u + r⁻¹*f u = _
    rw [mul_add,inv_mul_cancel_left₀ hr.ne'])
  refine ⟨A,rfl,h₁.1,h₂.1,h₁.2.symm,?_⟩
  rw [h₂.2,smul_inv_smul₀ hr.ne']

end Equality

end Paper
end
