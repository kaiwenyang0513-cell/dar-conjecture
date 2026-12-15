module

public import Paper.BallPartition
public import Paper.ConvexFilling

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

namespace Nerve
variable {I E F G : Type*} [LinearOrder I] [Fintype I]
    [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    [AddCommGroup G] [Module ℝ G] {s t : Finset I} {i j : I} {p n : ℕ}

open Metric
variable [Nonempty I] {N : ℕ} [NeZero N] {U : Rotation X N} {x y : X} {r : ℝ}
omit [MeasurableSpace X] [BorelSpace X]

namespace Caps
variable (A : Caps X I)

open DeRham
open scoped ContDiff
variable {W : Set X} {a : Finset I → Smooth X k}
    {T : Finset I → Current X k}

/-! ## The dual boundary sums preserve the cycle condition -/

omit [FiniteDimensional ℝ X] [Nonempty I]

def pairing (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] (k : ℕ) :
    Smooth X k →ₗ[ℝ] Current X k →ₗ[ℝ] ℝ := LinearMap.applyₗ

theorem adjoint_forms (a : Finset I → Smooth X k) (T : Finset I → Current X k) :
    (∑ s, T s (up a s)) = ∑ s, lower T s (a s) :=
  adjoint (pairing X k) a T

theorem next_cycle {U : Finset I → Current X (k+1)}
    (h : ∀ s, ∀ a : Smooth X k, U s (exterior a) = lower T s a) (s : Finset I) :
    (lower U s).Cycle := by
  change ∀ a : Smooth X k, lower U s (exterior a) = 0
  intro a
  change pairing X _ (exterior a) (lower U s) = 0
  rw [map_lower]
  change lower (fun t => U t (exterior a)) s = 0
  simp_rw [h]
  change lower (fun t => pairing X k a (lower T t)) s = 0
  rw [← map_lower,lower_lower,map_zero]

theorem bound_lower {S : Set X}
    (h : ∀ i ∉ s, (T (insert i s)).BoundedOn S) : (lower T s).BoundedOn S := by
  apply Current.BoundedOn.sum
  intro i _
  by_cases hi : i ∈ s
  · rw [downAt,ite_eq_left hi]
    exact Current.zero _
  rw [downAt,ite_eq_right hi]
  exact (h i hi).smul _

end Caps

end Nerve

end Paper
end
