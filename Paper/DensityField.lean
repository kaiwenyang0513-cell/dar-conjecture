module

public import Paper.IntegratedMatrix
public import Paper.MatrixValues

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

open Homogeneous
variable {J R S Z : Type*} [Fintype J] [DecidableEq J] [Fintype R]
    [MeasurableSpace Z] {ν : Measure Z} {V W : Set Z}
    {A B : Z → Matrix R R ℝ} {F G : Set Z → Matrix R R ℝ} {q : ℕ}

/-! ## Matrix Radon–Nikodym densities, including signed linear combinations

The representing field is globally integrable. Its integral identity
is imposed on every measurable subset of the specified label set. -/

structure Field (ν : Measure Z) (V : Set Z) (F : Set Z → Matrix R R ℝ)
    (A : Z → Matrix R R ℝ) : Prop where
  meas : ∀ i j, Measurable fun z => A z i j
  entries : Forms.SummableEntries A ν
  eq : ∀ T ⊆ V, MeasurableSet T → ∀ i j, F T i j = ∫ z in T, A z i j ∂ν

namespace Field

omit [Fintype R] in
theorem restrict (h : Field ν V F A) (hs : W ⊆ V) (he : ∀ T ⊆ W, MeasurableSet T → G T = F T) :
    Field ν W G A := by
  refine ⟨h.meas,h.entries,fun T ht hm i j => ?_⟩
  rw [he T ht hm,h.eq T (ht.trans hs) hm]

theorem test (h : Field ν V F A) (hw : W ⊆ V) (hm : MeasurableSet W) (v : R → ℝ) :
    Compound.eval (F W) v = ∫ z in W, Compound.eval (A z) v ∂ν :=
  Forms.quadratic (fun i j => (h.entries i j).integrableOn) (h.eq W hw hm) v

theorem unique (h : Field ν V F A) (k : Field ν V F B) (hv : MeasurableSet V) :
    A =ᵐ[ν.restrict V] B := by
  have hh (i j : R) : (fun z => A z i j) =ᵐ[ν.restrict V] fun z => B z i j := by
    apply Integrable.ae_eq_of_forall_setIntegral_eq _ _ (h.entries i j).integrableOn
      (k.entries i j).integrableOn
    intro T ht _
    rw [Measure.restrict_restrict ht,← h.eq _ inter_subset_right (ht.inter hv),
      ← k.eq _ inter_subset_right (ht.inter hv)]
  filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr (hh i)] with z hz
  exact Matrix.ext fun i j => hz i j

omit [Fintype R] in
theorem combine {C : S → Z → Matrix R R ℝ} {D : S → Set Z → Matrix R R ℝ}
    (c : S → ℝ) (s : Finset S) (h : ∀ i ∈ s, Field ν V (D i) (C i)) :
    Field ν V (fun T => ∑ i ∈ s, c i • D i T) (fun z => ∑ i ∈ s, c i • C i z) := by
  constructor
  · intro i j
    simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
    exact Finset.measurable_fun_sum _ fun l hl => measurable_const.mul ((h l hl).meas i j)
  · intro i j
    simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
    exact integrable_finsetSum _ fun l hl => ((h l hl).entries i j).const_mul _
  intro T ht hm i j
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  rw [integral_finsetSum _ fun l hl => ((h l hl).entries i j).integrableOn.const_mul (c l)]
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [integral_const_mul,(h l hl).eq T ht hm i j]

omit [Fintype R] in
theorem polynomial {C : Exponent J q → Z → Matrix R R ℝ}
    {D : Exponent J q → Set Z → Matrix R R ℝ} (h : ∀ r, Field ν V (D r) (C r))
    (a : J → ℝ) : Field ν V (fun T => value (fun r => D r T) a)
      (fun z => value (fun r => C r z) a) :=
  combine (fun r => term r a) Finset.univ fun r _ => h r

end Field

end Sections
end Paper
end
