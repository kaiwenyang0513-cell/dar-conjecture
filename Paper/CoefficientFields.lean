module

public import Paper.PositiveFields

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

/-! ## Extracting densities of the coefficients by finite positive interpolation -/

structure Coefficients (ν : Measure Z) (V : Set Z) (q : ℕ) (U : Set (J → ℝ))
    (F : (J → ℝ) → Set Z → Matrix R R ℝ) where
  C : Exponent J q → Set Z → Matrix R R ℝ
  A : Exponent J q → Z → Matrix R R ℝ
  positive : ∀ T ⊆ V, MeasurableSet T → ∀ r, (C r T).PosSemidef
  eq : ∀ T ⊆ V, MeasurableSet T → ∀ a ∈ U, value (fun r => C r T) a = F a T
  rep : ∀ r, Field ν V (C r) (A r)

variable {U : Set (J → ℝ)} {D : (J → ℝ) → Set Z → Matrix R R ℝ}

namespace Coefficients

omit [Fintype R] in
theorem extract (hu : ∀ a : Positive J, a.val ∈ U)
    (hp : ∀ T ⊆ V, MeasurableSet T → HasPositive q U (fun a => D a T))
    (hf : ∀ a : Positive J, ∃ A, Field ν V (D a.val) A) :
    Nonempty (Coefficients ν V q U D) := by
  classical
  choose! C hC he using hp
  choose E hE using hf
  have ha (r : Exponent J q) : ∃ A, Field ν V (fun T => C T r) A := by
    obtain ⟨c,hc⟩ := interpolate (M:=Matrix R R ℝ) r
    refine ⟨_,(Field.combine (D:=fun a : Positive J => D a.val) c c.support
      (fun a _ => hE a)).restrict (Subset.refl V) ?_⟩
    intro T ht hm
    refine (hc (C T)).symm.trans ?_
    exact Finset.sum_congr rfl fun a _ => congrArg (fun m => c a • m)
      (he T ht hm (hu a))
  choose A hA using ha
  exact ⟨⟨fun r T => C T r,A,hC,fun T ht hm _ hu => he T ht hm hu,hA⟩⟩

variable (P : Coefficients ν V q U D)

def atLabel (z : Z) (a : J → ℝ) := value (fun r => P.A r z) a

omit [Fintype R] in
theorem all (a : J → ℝ) : Field ν V (fun T => value (fun r => P.C r T) a)
    (fun z => P.atLabel z a) :=
  Field.polynomial P.rep a

theorem psd (hv : MeasurableSet V) : ∀ᵐ z ∂ν.restrict V, ∀ r, (P.A r z).PosSemidef :=
  ae_all_iff.mpr fun r => (P.rep r).positive hv fun T ht hm => P.positive T ht hm r

end Coefficients

end Sections
end Paper
end
