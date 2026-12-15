module

public import Paper.JointTrial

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

namespace Front
variable {N} (h : N.Front K L T)
include h

variable {J : Type*} [LinearOrder J] [Fintype J] (d : OrthonormalBasis J ℝ Y)

open DeRham
variable [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    {f : ℝ → ℝ≥0∞}

/-! ## The time marginal of a smooth trial -/

theorem accumulated_eq (α : Smooth X p) (hf : Measurable f) :
    accumulated d K L T (N.trial d K L T α) f =
      ∫⁻ s in Ioo (0:ℝ) T, f s * ENNReal.ofReal (N.energy K L volume s α) := by
  have ht : ContinuousOn (time K L) (Sweep.region K L T) :=
    fun _ hy => (h.smooth hy).fst.continuousAt.continuousWithinAt
  have hm := weighted_meas d h.tube ht (h.trial_meas d α) hf
  rw [accumulated,← h.onto,N.slab_integral (T:=T) (D₀:=N.domain K L)
    h.opened.measurableSet (fun _ _ => Iff.rfl) h.injective
    (fun z _ => (h.pair.position_smooth N).differentiable (by simp) z) hm]
  refine setLIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
  have hs' := h.tube.in_bounds (Ioo_subset_Icc_self hs)
  have hi := h.pair.integrable (N:=N) hs' h.pole volume α
  rw [(h.pair.energy_integral (N:=N) hs' h.pole α volume).2,← lintegral_const_mul'' _
    hi.aestronglyMeasurable.aemeasurable.ennreal_ofReal]
  refine setLIntegral_congr_fun (h.pair.domain_open N s).measurableSet fun x hx => ?_
  have hz : (s,x) ∈ N.normalSlab K L T := ⟨hs,hx⟩
  rw [Sweep.weighted,clock_eq (h.into hz),h.tube.time_eq (h.hit hz),
    mul_left_comm,h.trial_density d hz]

theorem accumulated_le {r : ℝ} (α : Smooth X p) (hf : Measurable f)
    (hu : ∀ s ∈ Icc (0:ℝ) T, ENNReal.ofReal (N.energy K L volume s α) ≤
      ENNReal.ofReal (((1-s)/(1-T))^(Fintype.card I-p)) * ENNReal.ofReal r) :
    accumulated d K L T (N.trial d K L T α) f ≤
      ∫⁻ s in Ioo (0:ℝ) T, f s *
        (ENNReal.ofReal (((1-s)/(1-T))^(Fintype.card I-p)) * ENNReal.ofReal r) := by
  rw [h.accumulated_eq d α hf]
  exact lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioo).mono fun s hs =>
    mul_le_mul_right (hu s (Ioo_subset_Icc_self hs)) _)

end Front

end NormalChart
end Paper
end
