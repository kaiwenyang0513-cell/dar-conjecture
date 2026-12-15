module

public import Paper.CriticalDirection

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

/-! ## Transversality throughout the interpolation -/

namespace Pair

omit [FiniteDimensional ℝ X]

theorem no_contact (H : Pair K L) (hu : ‖u‖ = 1) (ht : t < 1) :
    point K L t u ∉ face L u := by
  have hn := norm_ne_zero_iff.mp (hu.trans_ne one_ne_zero)
  intro hx
  have he := (H.right.contact_eq hn hx).symm
  have hv : (1-t) • (contact K u - contact L u) = 0 := by
    rw [smul_sub,sub_smul 1 t (contact L u),one_smul,sub_sub_eq_add_sub,← point,he,sub_self]
  have hh := sub_eq_zero.mp ((smul_eq_zero.mp hv).resolve_left (sub_pos.mpr ht).ne')
  have hz := H.left.contact_mem hn
  rw [hh] at hz
  exact disjoint_left.mp (H.separated _ hu) hz (H.right.contact_mem hn)

theorem inner_positive (H : Pair K L) (hu : u ≠ 0) (ht : t ∈ Ico 0 1) :
    0 < ⟪u,point K L t u⟫ := by
  rw [H.point_pairing hu]
  exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr ht.2) (ht_pos H.first hu))
    (mul_nonneg ht.1 (ht_pos H.second hu).le)

theorem speed_positive (H : Pair K L) (hu : ‖u‖ = 1) (ht : t < 1)
    (hx : point K L t u ∈ L) : 0 < gap K L u := by
  have hm := (H.second.toSolid.le u hx).lt_of_ne fun he => H.no_contact hu ht ⟨hx,he⟩
  rw [H.point_pairing (norm_ne_zero_iff.mp (hu.trans_ne one_ne_zero))] at hm
  apply pos_of_mul_pos_left _ (sub_pos.mpr ht).le
  unfold gap
  linarith

variable [Nontrivial Y]

theorem no_parallel (H : Pair K L) (hu : ‖u‖ = 1) (ht : t ∈ Ico 0 1)
    (he : rate L (point K L t u) = 1) (r : ℝ) :
    ¬∀ w, fderiv ℝ (rate L) (point K L t u) w = r * ⟪u,w⟫ := by
  let x := point K L t u
  have hn := norm_ne_zero_iff.mp (hu.trans_ne one_ne_zero)
  have hx : x ≠ 0 := H.point_nonzero hn ⟨ht.1,ht.2.le⟩
  obtain ⟨a,ha⟩ := H.right.padded
  intro hp
  have hh (w : Y) : ⟪Gauge.gradient L x,w⟫ = r * ⟪u,w⟫ := by
    rw [← hp]
    exact congrArg (fun p : Y →L[ℝ] ℝ => p w)
      (Gauge.derivative H.second ha hx).fderiv.symm
  have hl := hh x
  rw [Gauge.pairing H.second hx,show rate L x = 1 from he] at hl
  have hr : 0 < r := pos_of_mul_pos_left (zero_lt_one.trans_eq hl) (H.inner_positive hn ht).le
  have hb := Gauge.grad_upper H.second hx (contact L u)
  rw [hh,(H.right.contact_mem hn).2] at hb
  have hv := (rate_iff H.second).mpr (H.right.contact_mem hn).1
  have hmem := (rate_iff H.second).mp he.le
  exact H.no_contact hu ht.2 ⟨hmem,(H.second.toSolid.le u hmem).antisymm
    (le_of_mul_le_mul_left ((hb.trans hv).trans_eq hl) hr)⟩

theorem transverse (H : Pair K L) (N : NormalChart X Y I)
    (ht : z.1 ∈ Ico 0 1) (he : (N.chart K L).depth z = 0) :
    ∃ v : X, fderiv ℝ (N.chart K L).depth z (0,v) ≠ 0 := by
  have hh : rate L (point K L z.1 (N.u z.2)) = 1 := (sub_eq_zero.mp he).symm
  have hg := H.speed_positive (N.unit _) ht.2 ((rate_iff H.second).mp hh.le)
  by_contra! hv
  obtain ⟨r,hr⟩ := Bochner.Surface.critical
    ((H.near ⟨ht.1,ht.2.le⟩ hg).self_of_nhds) hv
  apply H.no_parallel (N.unit _) ht hh (r * (gap K L (N.u z.2))⁻¹)
  intro w
  refine (hr w).trans ?_
  change r * ⟪N.scaled K L z.2,w⟫ = _
  rw [scaled,real_inner_smul_left,mul_assoc]

end Pair

end NormalChart
end Paper
end
