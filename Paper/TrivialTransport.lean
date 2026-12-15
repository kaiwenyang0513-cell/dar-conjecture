module

public import Paper.TransportData

@[expose] public section

open MeasureTheory Set Filter Topology ConvexVol
open scoped Pointwise RealInnerProductSpace ENNReal symmDiff
noncomputable section
namespace Paper
open ConvexVol.Caps ConvexVol.Tilt ConvexVol.Sharp

namespace Triangle
open Cells
open Real Scalar
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S F G : Set E} {f g h : E → ℝ} {x y : E} {u v t r a b c : ℝ} {k : ℕ}

/-! ## The zero-dimensional base of triangular transport -/

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    [Subsingleton E] {μ : Measure E} [μ.IsAddHaarMeasure]

theorem same_density (hs : Patch S f) (ht : Patch F g)
    (he : (∫ x in S, f x ∂μ) = ∫ y in F, g y ∂μ) (x : E) : f x = g x := by
  have hf : f = fun _ => f x := funext fun y => congrArg f (Subsingleton.elim y x)
  have hg : g = fun _ => g x := funext fun y => congrArg g (Subsingleton.elim y x)
  have hp := hs.total_pos μ
  rw [hs.nonempty.eq_univ,Measure.restrict_univ,hf,integral_const,smul_eq_mul] at hp
  rw [hs.nonempty.eq_univ,ht.nonempty.eq_univ,Measure.restrict_univ,hf,hg,integral_const,
    integral_const,smul_eq_mul,smul_eq_mul] at he
  exact mul_left_cancel₀ (left_ne_zero_of_mul hp.ne') he

def trivial_plan (hs : Patch S f) (ht : Patch F g)
    (he : (∫ x in S, f x ∂μ) = ∫ y in F, g y ∂μ) : Plan S F f g 0 where
  toFun := id
  diag := fun _ => 0
  into := by rw [ht.nonempty.eq_univ]; exact fun _ _ => mem_univ _
  cont := fun _ _ => continuousAt_id
  dcont := fun _ _ => continuousAt_const
  pos := fun _ _ i => Fin.elim0 i
  change := by
    intro x _
    simpa using (same_density hs ht he x).symm

theorem zero (μ : Measure E) [μ.IsAddHaarMeasure] : Couplings μ 0 := by
  intro S F G f g h hs hf hg he he'
  let Y := trivial_plan hs hf he
  let Z := trivial_plan hs hg he'
  refine ⟨Y,Z,fun a b c _ _ _ _ H _ => ?_⟩
  have hx (x : E) : mix Y Z a b c x = x := Subsingleton.elim _ _
  change (∫⁻ x in S, ENNReal.ofReal (jac Y Z a b c x) * H (mix Y Z a b c x) ∂μ) ≤ _
  simp only [hx,jac,Finset.univ_eq_empty,Finset.prod_empty,ENNReal.ofReal_one,one_mul]
  exact setLIntegral_le_lintegral _ _

end Triangle
end Paper
end
