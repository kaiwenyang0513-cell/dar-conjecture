module

public import Paper.RadiiSum
public import Paper.SmoothJacobian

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

namespace Sections
open ConvexVol.Radial Metric SupportSets CutFamily
variable {P Q R : Set X} {s γ ε η a b α β r : ℝ} {N : ℕ} [NeZero N] {U : Rotation X N}
    {u x y z : X}

open WithLp Module
variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
    {b₀ c₀ z₀ : Y} {v : X} {t : ℝ}

open Matrix Compound
open scoped MatrixOrder
variable {I : Type*} [LinearOrder I] [Fintype I] {p m : ℕ}
    {O : Set Y}

/-! ## Positive polynomial matrix densities integrated with a fixed nonnegative test -/

open Homogeneous
namespace Forms
variable {J : Type*} [Fintype J] [DecidableEq J] {q : ℕ} {E : Type*} [Fintype E]
    {F : Y → (J → ℝ) → Matrix E E ℝ} {f : Y → ℝ}

omit [MeasurableSpace Y] [BorelSpace Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y] [Fintype E] in
theorem coefficient_continuous {C : Y → Exponent J q → Matrix E E ℝ}
    (he : ∀ y a, value (C y) a = F y a)
    (hc : ∀ a, Continuous fun y => F y a) (r : Exponent J q) :
    Continuous (fun y => C y r) := by
  obtain ⟨c,hc'⟩ := Homogeneous.interpolate (M:=Matrix E E ℝ) r
  have hh (y) : C y r = ∑ a ∈ c.support, c a • F y a.val := by
    rw [← hc' (C y)]
    simp_rw [he]
  simp_rw [hh]
  exact continuous_finsetSum _ fun a _ => (hc a.val).const_smul (c a)

theorem polynomial_integral (hd : ∀ y, HasPositive q univ (F y))
    (hc : ∀ a, Continuous fun y => F y a)
    (hf : Continuous f) (hs : HasCompactSupport f) (hp : ∀ y, 0 ≤ f y) :
    HasPositive q univ (fun a => Matrix.of fun i j => ∫ y, f y * F y a i j) := by
  choose C hC he using hd
  let T (r : Exponent J q) (y : Y) := f y • C y r
  have hh (y a) : value (C y) a = F y a := he y (mem_univ _)
  have hi (r) : SummableEntries (T r) volume := by
    intro i j
    have ha := coefficient_continuous hh hc r
    have hb : Continuous (fun y => C y r i j) :=
      (continuous_apply j).comp ((continuous_apply i).comp ha)
    exact (hf.mul hb).integrable_of_hasCompactSupport hs.mul_right
  let B (r) := Matrix.of fun i j => ∫ y, T r y i j
  refine ⟨B,fun r => positive (hi r) (Eventually.of_forall
    (fun y => (hC y r).smul (hp y))) (fun _ _ => rfl),?_⟩
  intro a _
  ext i j
  change value B a i j = ∫ y, f y * F y a i j
  rw [value_apply]
  simp only [B,Matrix.of_apply,value,smul_eq_mul,← integral_const_mul]
  rw [← integral_finsetSum _ (fun r _ => (hi r i j).const_mul (term r a))]
  apply integral_congr_ae
  filter_upwards with y
  rw [← hh,value_apply]
  simp only [T,value,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

end Forms

end Sections
end Paper
end
