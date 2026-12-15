module

public import Paper.LabelMass

@[expose] public section

open MeasureTheory Set Filter Topology ConvexVol
open scoped Pointwise RealInnerProductSpace ENNReal symmDiff
noncomputable section
namespace Paper
open ConvexVol.Caps ConvexVol.Tilt ConvexVol.Sharp

namespace Cells
open Real Scalar
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} {L : ι → E →L[ℝ] ℝ} {a b : ι → ℝ} {i j : ι} {x y : E}
    {r s : ℝ} {S : Set E}

/-! ## The constrained minimum used to prescribe cell masses -/

variable [Fintype ι] [Nonempty ι] {w : ι → ℝ}

def average (w a : ι → ℝ) := ∑ i, w i*a i

omit [Nonempty ι] in
theorem box_lower [DecidableEq ι] (hw : ∀ i, 0 < w i) (ha : average w a = 0)
    (hab : a ≤ b) (i : ι) :
    -(∑ j ∈ Finset.univ.erase i, w j * b j)/w i ≤ a i := by
  rw [div_le_iff₀' (hw i)]
  unfold average at ha
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at ha
  have h := Finset.sum_le_sum (s:=Finset.univ.erase i) fun j _ =>
    mul_le_mul_of_nonneg_left (hab j) (hw j).le
  linarith

variable [MeasurableSpace E] [BorelSpace E] {ν : Measure E}

/-- Minimize the positive integral, equivalently its logarithm divided by r.
The coordinate bounds make the relevant sublevel set compact. -/
theorem minimum (hr : 0 < r) (hν : ν ≠ 0) (h : Integrable (peak r L 0) ν)
    (hw : ∀ i, 0 < w i) :
    ∃ a, average w a = 0 ∧ ∀ b, average w b = 0 → mass ν r L a ≤ mass ν r L b := by
  classical
  let F := mass ν r L
  let D := {a | average w a = 0} ∩ {a | F a ≤ F 0}
  have h0 : (0 : ι → ℝ) ∈ D := ⟨by simp [average],show F 0 ≤ F 0 from le_rfl⟩
  have hc : Continuous F := mass_cont hr h
  have hd : IsClosed D :=
    (isClosed_eq (by unfold average; fun_prop) continuous_const).inter (isClosed_le hc continuous_const)
  choose u hu using coordinate_upper hr hν h
  let v := fun i => -(∑ j ∈ Finset.univ.erase i, w j * u j)/w i
  have hsub : D ⊆ Icc v u := by
    intro a ha
    have h' : a ≤ u := fun i => hu i a ha.2
    exact ⟨box_lower hw ha.1 h',h'⟩
  obtain ⟨a,ha,hmin⟩ := (isCompact_Icc.of_isClosed_subset hd hsub).exists_isMinOn
    ⟨0,h0⟩ hc.continuousOn
  refine ⟨a,ha.1,fun b hb => ?_⟩
  rcases le_total (F b) (F 0) with h'|h'
  · exact hmin (show b ∈ D from ⟨hb,h'⟩)
  · exact (hmin h0).trans h'

def vary [DecidableEq ι] (w a : ι → ℝ) (i : ι) (t : ℝ) :=
  fun j => a j + t*((if j=i then 1 else 0) - w i)

omit [Nonempty ι] in
theorem vary_mean [DecidableEq ι] (hw : ∑ i, w i = 1) (a : ι → ℝ) (i : ι) (t : ℝ) :
    average w (vary w a i t) = average w a := by
  unfold average vary
  simp_rw [mul_add,mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    mul_ite,mul_one,mul_zero]
  simp only [← Finset.sum_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true,hw]
  ring

omit [BorelSpace E] in
theorem stationary [DecidableEq ι] (hw : ∑ i, w i = 1) (ha : average w a = 0)
    (h : ∀ b, average w b = 0 → mass ν r L a ≤ mass ν r L b) (i : ι) :
    IsLocalMin (fun t => mass ν r L (vary w a i t)) 0 := by
  have h0 : vary w a i 0 = a := by ext; simp [vary]
  exact Eventually.of_forall fun t => by
    dsimp only
    rw [h0]
    exact h _ ((vary_mean hw _ _ _).trans ha)

end Cells
end Paper
end
