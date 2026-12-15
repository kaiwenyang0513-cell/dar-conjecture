module

public import Paper.OpenGraph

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

namespace Plane

/-! ## Splitting the angular sine kernel into two projected arcs -/

structure Corner (u v e f : X) : Prop where
  left : ‖u‖ = 1
  right : ‖v‖ = 1
  perpLeft : ‖e‖ = 1
  perpRight : ‖f‖ = 1
  orthLeft : ⟪u,e⟫ = 0
  orthRight : ⟪v,f⟫ = 0
  sine : ⟪v,e⟫ = ⟪u,f⟫
  pos : 0 < ⟪v,e⟫

variable {u v e f x z w : X}

def kernel (e f w : X) := min (Frame.cosine e w) (Frame.cosine f w)

theorem split_rule {a b r s : ℝ} (h : a+b ≤ 0) (h' : 0 ≤ s*a+r*b)
    (hne : ¬(a=0 ∧ b=0)) :
    min (max 0 r) (max 0 s) =
      (if 0 < a then max 0 r else 0) + (if 0 < b then max 0 s else 0) := by
  by_cases ha : 0 < a
  · have hb : b ≤ 0 := by linarith
    rw [ite_eq_left ha,ite_eq_right (not_lt.mpr hb),add_zero]
    apply min_eq_left
    rcases le_total r 0 with hr|hr
    · rw [max_eq_left hr];exact le_max_left _ _
    have hs : r ≤ s := by
      apply le_of_mul_le_mul_right _ ha
      nlinarith [mul_nonpos_of_nonneg_of_nonpos hr h]
    exact max_le_max le_rfl hs
  by_cases hb : 0 < b
  · rw [ite_eq_right ha,ite_eq_left hb,zero_add]
    apply min_eq_right
    rcases le_total s 0 with hs|hs
    · rw [max_eq_left hs];exact le_max_left _ _
    have hr : s ≤ r := by
      apply le_of_mul_le_mul_right _ hb
      nlinarith [mul_nonpos_of_nonneg_of_nonpos hs h]
    exact max_le_max le_rfl hr
  rw [ite_eq_right ha,ite_eq_right hb,add_zero]
  apply le_antisymm _ (le_min (le_max_left _ _) (le_max_left _ _))
  by_contra! hh
  have hr : 0 < r := (lt_max_iff.mp (lt_min_iff.mp hh).1).resolve_left (lt_irrefl _)
  have hs : 0 < s := (lt_max_iff.mp (lt_min_iff.mp hh).2).resolve_left (lt_irrefl _)
  have h₁ := mul_nonpos_of_nonneg_of_nonpos hs.le (not_lt.mp ha)
  have h₂ := mul_nonpos_of_nonneg_of_nonpos hr.le (not_lt.mp hb)
  exact hne ⟨(mul_eq_zero.mp (h₁.antisymm (by linarith))).resolve_left hs.ne',
    (mul_eq_zero.mp (h₂.antisymm (by linarith))).resolve_left hr.ne'⟩

section geometric
omit [MeasurableSpace X] [BorelSpace X]

theorem unique_coords (hn : d = 2) (hu : ‖u‖ = 1) (he : ‖e‖ = 1) (ho : ⟪u,e⟫ = 0)
    (hv : 0 < ⟪v,e⟫) (ha : ⟪u,x⟫ = 0) (hb : ⟪v,x⟫ = 0) : x = 0 := by
  have h : (axis hu).Normal e := ⟨he,ho⟩
  have hc := h.decompose (by rw [Module.finrank_self,hn]) x
  change ⟪u,x⟫ • u + ⟪e,x⟫ • e = x at hc
  rw [ha,zero_smul,zero_add] at hc
  have h' := hb
  rw [← hc] at h'
  rw [real_inner_smul_right] at h'
  rw [(mul_eq_zero.mp h').resolve_right hv.ne',zero_smul] at hc
  exact hc.symm

theorem Corner.dual (h : Corner u v e f) (hn : d = 2) (w : X) :
    ⟪v,e⟫ • w = ⟪w,f⟫ • u + ⟪w,e⟫ • v := by
  apply sub_eq_zero.mp
  apply unique_coords (u:=e) (e:=u) (v:=f) hn h.perpLeft h.left
    ((real_inner_comm _ _).trans h.orthLeft)
    (h.pos.trans_eq (h.sine.trans (real_inner_comm _ _)))
  · rw [inner_sub_right,inner_add_right,real_inner_smul_right,real_inner_smul_right,
      real_inner_smul_right,real_inner_comm u e,h.orthLeft,real_inner_comm v e,real_inner_comm w e]
    ring
  rw [inner_sub_right,inner_add_right,real_inner_smul_right,real_inner_smul_right,
    real_inner_smul_right,real_inner_comm v f,h.orthRight,real_inner_comm u f,real_inner_comm w f,h.sine]
  ring

theorem Corner.split (h : Corner u v e f) (hn : d = 2)
    (hx : x ≠ z) (hz : ⟪u+v,x⟫ ≤ ⟪u+v,z⟫) (hw : ⟪w,z⟫ ≤ ⟪w,x⟫) :
    kernel e f w = arc u e z w x + arc v f z w x := by
  have ha : ⟪u,x-z⟫ + ⟪v,x-z⟫ ≤ 0 := by
    rw [← inner_add_left,inner_sub_right]
    exact sub_nonpos.mpr hz
  have hb : 0 ≤ ⟪w,f⟫*⟪u,x-z⟫ + ⟪w,e⟫*⟪v,x-z⟫ := by
    rw [← real_inner_smul_left,← real_inner_smul_left,← inner_add_left,← h.dual hn,
      real_inner_smul_left,inner_sub_right]
    exact mul_nonneg h.pos.le (sub_nonneg.mpr hw)
  have hc : ¬(⟪u,x-z⟫ = 0 ∧ ⟪v,x-z⟫ = 0) :=
    fun he => hx (sub_eq_zero.mp
      (unique_coords hn h.left h.perpLeft h.orthLeft h.pos he.1 he.2))
  have hr := split_rule ha hb hc
  simp only [inner_sub_right,sub_pos] at hr
  simp only [kernel,arc,Frame.cosine,indicator,after,mem_ofPred_eq]
  exact hr

end geometric

end Plane

end Paper
end
