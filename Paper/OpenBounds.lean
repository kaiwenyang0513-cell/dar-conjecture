module

public import Paper.TimeAllowance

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

variable (N : NormalChart X Y I)

variable [Nontrivial Y]

open Equality Compound Sweep
variable {T M : ℝ}

/-! ## Testing the upper bound on open sets of times -/

open DeRham
variable {J : Type*} [LinearOrder J] [Fintype J] [MeasurableSpace Y] [BorelSpace Y]

def OnTimes (d : OrthonormalBasis J ℝ Y) (K L : Set Y) (T : ℝ) (l : ℕ)
    (r : ℝ) (β : Y → Idx J p → ℝ) :=
  ∀ A : Set ℝ, IsOpen A → ∀ S : Set Y, MeasurableSet S → S ⊆ Sweep.region K L T →
    MapsTo (time K L) S A → (∫⁻ y in S, expense d K L β y) ≤ allowance l T r A

namespace Front
variable {N} (h : N.Front K L T)
include h

variable (d : OrthonormalBasis J ℝ Y)

variable [MeasurableSpace X] [BorelSpace X]
    {f : ℝ → ℝ≥0∞}

theorem on_times (α : Smooth X p)
    (hu : ∀ s ∈ Icc (0:ℝ) T, ENNReal.ofReal (N.energy K L volume s α) ≤
      ENNReal.ofReal (((1-s)/(1-T))^(Fintype.card I-p)) * ENNReal.ofReal r) :
    OnTimes d K L T (Fintype.card I-p) r (N.trial d K L T α) := by
  intro A hA S hS hs hi
  let f : ℝ → ℝ≥0∞ := A.indicator (fun _ => 1)
  have hm : Measurable f := measurable_const.indicator hA.measurableSet
  apply le_trans (b:=accumulated d K L T (N.trial d K L T α) f)
  · refine le_trans ?_ (lintegral_mono_set hs (f:=Sweep.weighted d K L T (N.trial d K L T α) f))
    apply setLIntegral_mono' hS
    intro y hy
    rw [Sweep.weighted,clock_eq (hs hy),show f (time K L y) = 1 from indicator_of_mem (hi hy) _,
      one_mul]
  refine (h.accumulated_le d α hm hu).trans_eq ?_
  rw [allowance,withDensity_apply _ hA.measurableSet,← lintegral_indicator hA.measurableSet]
  apply lintegral_congr
  intro s
  by_cases hh : s ∈ A
  · rw [show f s = 1 from indicator_of_mem hh _,one_mul,indicator_of_mem hh]
    rfl
  rw [show f s = 0 from indicator_of_notMem hh _,zero_mul,indicator_of_notMem hh]

end Front

end NormalChart
end Paper
end
