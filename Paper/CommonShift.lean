module

public import Paper.FiniteLabels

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

variable [Nontrivial Y] {A : Set ℝ} {U T : Set X}

open Equality
variable {a b c d q : ℝ} {F G : Y → ℝ} {y : Y}

variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [μ.IsAddHaarMeasure]
    {f : X → ℝ} {W : Set X}

variable {g : X → ℝ}

/-! ## The shift in a reduced degree-zero class -/

variable (N K L)

def integrate (μ : Measure X) (f : X → ℝ) (t : ℝ) :=
  N.moment K L μ univ f t

def shift (μ : Measure X) (f : X → ℝ) (t : ℝ) :=
  -(N.integrate K L μ f t / N.integrate K L μ (fun _ => 1) t)

def scalarEnergy (μ : Measure X) (f : X → ℝ) (t : ℝ) :=
  N.integrate K L μ (fun x => f x ^ 2) t

def reduced (μ : Measure X) (f : X → ℝ) (t : ℝ) :=
  N.scalarEnergy K L μ (fun x => f x + N.shift K L μ f t) t

variable {N K L}

omit [FiniteDimensional ℝ X] [Nontrivial Y] [BorelSpace X] [μ.IsAddHaarMeasure] in
theorem integrate_eq (N : NormalChart X Y I) (K L : Set Y) (f : X → ℝ) (t : ℝ)
    (μ : Measure X) :
    N.integrate K L μ f t = ∫ x in N.domain K L t, N.mass K L (t,x) * f x ∂μ := by
  rw [integrate,moment,Measure.restrict_univ]

omit [FiniteDimensional ℝ X] [Nontrivial Y] [BorelSpace X] [μ.IsAddHaarMeasure] in
theorem integrate_nonneg (N : NormalChart X Y I) (K L : Set Y) (t : ℝ)
    (hf : ∀ x, 0 ≤ f x) (μ : Measure X) : 0 ≤ N.integrate K L μ f t := by
  rw [integrate_eq]
  exact integral_nonneg fun x => mul_nonneg (abs_nonneg _) (hf x)

namespace Pair

theorem mass_zero (H : Pair K L) (ht : t ∈ Ico 0 1)
    (hn : gap K L N.pole ≤ 0) (hz : N.integrate K L μ (fun _ => 1) t = 0) (g : X → ℝ) :
    N.integrate K L μ g t = 0 := by
  rw [integrate_eq] at hz ⊢
  have h := (integral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall fun _ => mul_nonneg (abs_nonneg _) zero_le_one)
    (H.scalar_integrable ht hn (continuous_const (y:=(1:ℝ))) μ)).mp hz
  apply integral_eq_zero_of_ae
  filter_upwards [h] with x hx
  change N.mass K L (t,x) * 1 = 0 at hx
  rw [mul_one] at hx
  exact mul_eq_zero_of_left hx _

theorem add_constant (H : Pair K L) (ht : t ∈ Ico 0 1)
    (hn : gap K L N.pole ≤ 0) (hf : Continuous f) (c : ℝ)
    (μ : Measure X) [μ.IsAddHaarMeasure] :
    N.integrate K L μ (fun x => f x+c) t = N.integrate K L μ f t +
      N.integrate K L μ (fun _ => 1) t * c := by
  simp only [integrate_eq,mul_one,mul_add]
  have hi : IntegrableOn (fun x => N.mass K L (t,x)) (N.domain K L t) μ := by
    simpa only [mul_one] using H.scalar_integrable ht hn (continuous_const (y:=(1:ℝ))) μ
  rw [integral_add (H.scalar_integrable ht hn hf μ) (hi.mul_const c),integral_mul_const]

theorem centered (H : Pair K L) (ht : t ∈ Ico 0 1)
    (hn : gap K L N.pole ≤ 0) (hf : Continuous f)
    (μ : Measure X) [μ.IsAddHaarMeasure] :
    N.integrate K L μ (fun x => f x+N.shift K L μ f t) t = 0 := by
  rw [H.add_constant ht hn hf,shift]
  by_cases h : N.integrate K L μ (fun _ => 1) t = 0
  · rw [H.mass_zero ht hn h f,h,zero_mul,add_zero]
  rw [mul_neg,mul_div_cancel₀ _ h,add_neg_cancel]

theorem cost_shift (H : Pair K L) (ht : t ∈ Ico 0 1)
    (hn : gap K L N.pole ≤ 0) (hf : Continuous f) (c : ℝ)
    (μ : Measure X) [μ.IsAddHaarMeasure] :
    N.scalarEnergy K L μ (fun x => f x+c) t = N.scalarEnergy K L μ f t +
      N.integrate K L μ f t * (2*c) + N.integrate K L μ (fun _ => 1) t * c^2 := by
  simp only [scalarEnergy,integrate_eq,mul_one]
  have hi : IntegrableOn (fun x => N.mass K L (t,x)) (N.domain K L t) μ := by
    simpa only [mul_one] using H.scalar_integrable ht hn (continuous_const (y:=(1:ℝ))) μ
  have h₁ := H.scalar_integrable (f:=fun x => f x ^ 2) ht hn (hf.pow 2) μ
  have h₂ := (H.scalar_integrable ht hn hf μ).mul_const (2*c)
  rw [← integral_mul_const,← integral_mul_const,← integral_add h₁ h₂,
    ← integral_add (h₁.integrable.fun_add h₂) (hi.mul_const (c^2))]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  ring

end Pair

end NormalChart
end Paper
end
