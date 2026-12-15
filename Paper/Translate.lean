module

public import Paper.Relabel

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

namespace Label
open Real Scalar
variable {s : ℝ} {m j : ℕ}

/-! ## Restoring the three actual positions at a given normal -/

open Side
omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]

def translate (s : ℝ) (z : X) (F : Family X m) : Family X m :=
  transfer (ContinuousLinearMap.id ℝ X) (-((s-1) • z)) (-z) F

theorem value_translate (s : ℝ) (z : X) (F : Family X m) (o : Side) (x : X) :
    value s o (translate s z F) x = value s o F (x - scale s o • z) := by
  rw [translate,value_transfer,ContinuousLinearMap.id_apply,sub_eq_add_neg x]
  cases o with
  | left => rfl
  | right => rw [offset,scale,one_smul]
  | total =>
    rw [offset,scale,sub_smul,one_smul,neg_sub,sub_add_eq_add_sub,add_neg_cancel,zero_sub]

theorem translate_cont (s : ℝ) (z : X) (m : ℕ) :
    Continuous (translate (m:=m) s z) := by
  apply continuous_pi
  intro i
  have he : (fun F : Family X m => (translate s z F) i) =
      fun F => ((F i).1, (F i).2.1 + (F i).1 (-((s-1) • z)), (F i).2.2 + (F i).1 (-z)) := by
    funext F
    simp [translate,transfer]
  rw [he]
  fun_prop

theorem translate_param (s : ℝ) (F : Family X m) :
    Continuous (fun z => translate s z F) := by
  apply continuous_pi
  intro i
  simp only [translate,transfer]
  fun_prop

theorem translate_onto (s : ℝ) (z : X) (m : ℕ) :
    Function.Surjective (translate (m:=m) s z) := by
  intro F
  refine ⟨translate s (-z) F,?_⟩
  funext i
  simp [translate,transfer]

end Label

end Paper
end
