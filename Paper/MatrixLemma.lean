module

public import Paper.SectionData

@[expose] public section

open Set Matrix Module Filter Topology
noncomputable section
namespace Paper
namespace SectionData

open scoped MatrixOrder

open Real Scalar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {U V X : E} {f g : E → ℝ} {q r s a b : ℝ} {m p : ℕ}

open Compound
variable {I : Type*} [LinearOrder I] [Fintype I] {ρ : E → ℝ} {A : E → Matrix I I ℝ}

/-! ## The differential inequality of the matrix lemma -/

variable {ω : Idx I p → ℝ}

theorem Regular.simple_estimate (h : Regular S ρ A) (hx : X ∈ S) (hu : U ∈ S)
    (hv : V ∈ S) (hs : s ∈ Ioo (1:ℝ) 2) (hη : Simple ω) (hw : 0 < energy (A X) ω) :
    gap (Fintype.card I) s (logMass ρ) X U V ≤ (2-s) *
      (fderiv ℝ (logMass ρ) X V - Fintype.card I + fderiv ℝ (logWeight A ω) X (V-U)) :=
  log_estimate h.cone h.mass_degree (h.weight_degree hx hw) (h.weighted_log hx hw hη)
    (h.weight_pos hx hw).2 (h.dMass hx) (h.dWeight hx hw) hx hu hv
    (le_of_not_gt fun hl => hw.ne' (above_rank hl _ _)) hs

theorem Regular.estimate (h : Regular S ρ A) (hx : X ∈ S) (hu : U ∈ S)
    (hv : V ∈ S) (hs : s ∈ Ioo (1:ℝ) 2) (hw : 0 < energy (A X) ω) :
    gap (Fintype.card I) s (logMass ρ) X U V ≤ (2-s) *
      (fderiv ℝ (logMass (weighted ρ A ω)) X V - Fintype.card I -
        fderiv ℝ (logWeight A ω) X U) := by
  let R := fderiv ℝ (logMass ρ) X V - Fintype.card I
  let c := gap (Fintype.card I) s (logMass ρ) X U V / (2-s) - R
  have hc (η : Idx I p → ℝ) (hη : Simple η) (hp : 0 < energy (A X) η) :
      c ≤ fderiv ℝ (logWeight A η) X (V-U) := by
    rw [show c = _ from rfl,sub_le_iff_le_add',div_le_iff₀' (sub_pos.mpr hs.2)]
    exact h.simple_estimate hx hu hv hs hη hp
  have h₁ : c ≤ fderiv ℝ (logWeight A ω) X (V-U) :=
    simple_direction h.cone.isOpen hx h.mixing h.semidefinite (h.matrix_diff _ hx)
      (V-U) hc hw
  unfold c R at h₁
  rw [map_sub,sub_le_iff_le_add',div_le_iff₀' (sub_pos.mpr hs.2)] at h₁
  rw [(h.dWeighted hx hw).fderiv,_root_.add_apply]
  linarith only [h₁]

/-- Lemma 6.2, including the original logarithm of the ratio. -/
theorem lemma_6_2 (h : Regular S ρ A) (hx : X ∈ S) (hu : U ∈ S)
    (hv : V ∈ S) (hs : s ∈ Ioo (1:ℝ) 2) (hw : 0 < energy (A X) ω) :
    ConvexOn ℝ S (logWeight A ω) ∧
      log ((coeff s)^(Fintype.card I) * ρ U * ρ V / (ρ (U+V)^s * ρ X^(2-s))) ≤
        (2-s) * (fderiv ℝ (logMass (weighted ρ A ω)) X V - Fintype.card I -
          fderiv ℝ (logWeight A ω) X U) := by
  refine ⟨(h.weight_pos hx hw).2,?_⟩
  rw [gap_ratio hs.1 (h.positive U hu) (h.positive V hv) (h.positive X hx)
    (h.positive _ (h.cone.add hu hv))]
  exact h.estimate hx hu hv hs hw

/-- First term of the cancellation on a cell. -/
theorem cell_bound (h : Regular S ρ A) (hx : X ∈ S) (hu : U ∈ S)
    (hv : V ∈ S) (hs : s ∈ Ioo (1:ℝ) 2) (hw : 0 < energy (A X) ω) :
    gap (Fintype.card I) s (logMass ρ) X U V ≤ (2-s) *
      (fderiv ℝ (logMass (weighted ρ A ω)) X V - Fintype.card I + p -
        fderiv ℝ (logWeight A ω) X (U-X)) := by
  rw [map_sub,euler (h.weight_degree hx hw) (h.dWeight hx hw) hx]
  linarith only [h.estimate hx hu hv hs hw]

end SectionData
end Paper
end
