module

public import Paper.SmoothGauss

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

/-! ## Radial contact domains and the choice of a common pole -/

open Equality

omit [FiniteDimensional ℝ X]
theorem radial_section (hd : Window D) (hl : Window L) (x : X) :
    x ∈ R.contactDomain D L ↔ project L (R.u x) ∉ D := by
  rw [R.contact_iff hd hl,← rate_iff hd,project,
    rate_hom hd (inv_pos.mpr (rate_pos hl (R.ne_zero x))).le,not_le,
    lt_inv_mul_iff₀ (rate_pos hl (R.ne_zero x)),mul_one]

theorem radial_inclusion (hk : Window K) (hl : Window L) (ht : t ∈ Icc (0:ℝ) 1) :
    R.contactDomain (blend K L t) L ⊆ R.contactDomain K L := by
  intro x hx
  rw [R.radial_section (blend_window hk hl ht) hl] at hx
  rw [R.radial_section hk hl]
  intro hh
  apply hx
  refine ⟨_,smul_mem_smul_set hh,_,smul_mem_smul_set (project_mem hl (R.u x)),?_⟩
  simp only [← add_smul,sub_add_cancel,one_smul]

theorem radial_avoid (hk : Window K) (hl : Window L) (ht : t ∈ Icc (0:ℝ) 1)
    (he : rate K R.pole ≤ rate L R.pole) (hy : y ∈ frontier (blend K L t))
    (hi : y ∈ interior L) : ‖y‖⁻¹ • y ≠ R.pole := by
  have hd := blend_window hk hl ht
  have hn : y ≠ 0 := fun h => hy.2 (h.symm ▸ hd.zero)
  have hp := inv_pos.mpr (norm_pos_iff.mpr hn)
  intro h
  rw [← h,rate_hom hk hp.le,rate_hom hl hp.le] at he
  have hh := le_of_mul_le_mul_left he hp
  have h₁ : y ∈ interior K := (Gauge.inside hk).mpr (hh.trans_lt ((Gauge.inside hl).mp hi))
  have h₂ : interior K ∩ interior L ⊆ interior (blend K L t) := by
    rw [← interior_inter]
    apply interior_mono
    intro z hz
    refine ⟨_,smul_mem_smul_set hz.1,_,smul_mem_smul_set hz.2,?_⟩
    simp only [← add_smul,sub_add_cancel,one_smul]
  exact hy.2 (h₂ ⟨h₁,hi⟩)

theorem radial_compact (hk : Window K) (hl : Window L) (he : rate K R.pole < rate L R.pole) :
    IsCompact (closure (R.contactDomain K L)) := by
  let U := sphere (0:Y) 1 ∩ {y | rate L y ≤ rate K y}
  have hu : IsCompact U := (isCompact_sphere _ _).inter_right
    (isClosed_le (rate_continuous hl) (rate_continuous hk))
  have hc : ContinuousOn R.proj U := by
    intro u hu
    have hn : u ≠ R.pole := fun h => he.not_ge (h ▸ hu.2)
    exact (R.proj_smooth _ (mem_sphere_zero_iff_norm.mp hu.1) hn).continuousAt.continuousWithinAt
  have hh := hu.image_of_continuousOn hc
  apply hh.of_isClosed_subset isClosed_closure
  refine closure_minimal ?_ hh.isClosed
  exact fun x hx => ⟨R.u x,⟨mem_sphere_zero_iff_norm.mpr (R.unit x),
    ((R.contact_iff hk hl _).mp hx).le⟩,R.inverse x⟩

end NormalChart
end Paper
end
