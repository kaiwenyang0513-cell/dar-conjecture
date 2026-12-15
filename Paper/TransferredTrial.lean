module

public import Paper.SelectedTrial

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

variable (R : NormalChart X Y I)

variable [Nontrivial Y]

open Compound RegularGauge
variable {B C η δ : ℝ} {n : ℕ}

open Equality Windows
variable {R} {P Z : ℕ → Set Y} {q : ℕ → X} {H : ℝ≥0∞}

open DeRham Bochner.Minimum Quadratic
variable [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y] [Nonempty I]
    {Q : Periods X p} {S W : Set X} {β : X → Idx I p → ℝ} {α : Smooth X p}

/-! ## Restoring the scalar factors and obtaining the upper limit -/

theorem Selected.transfer (h : R.Selected K L Q n η α H) (hk : Window K)
    (hη : 0 < η) (ha : Padded (R.low K n η) a) (hc : 0 < c)
    (hb : ∀ x ∈ R.contactDomain K L, R.multiplier (R.low K n η) (R.high L n η) p x ≤
      (1+c)*R.multiplier K L p x) :
    R.radialEnergy (R.low K n η) (R.high L n η) (R.low K n η) (R.field α) ≤
      ENNReal.ofReal (1+c)*H := by
  have hp : Window (R.low K n η) := approx_window R.b hk hη n
  rw [R.radial_formula hp ha]
  apply le_trans _ (mul_le_mul_right h.upper.le (ENNReal.ofReal (1+c)))
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_mem (R.contact_open hp _).measurableSet] with x hx
  have hm := ENNReal.ofReal_le_ofReal (hb x (h.inside (subset_closure hx)))
  rw [ENNReal.ofReal_mul (by positivity)] at hm
  have he : R.block (rate (R.low K n η)) x = R.nearMetric K n η x :=
    R.block_approx hk hη _ _
  rw [weighted,weighted,he,← mul_assoc]
  exact mul_le_mul_left hm _

theorem Initial.transfer_limit (h : R.Initial N K L) {idx : ℕ → ℕ}
    {z : ℕ → Smooth X p} {d : ℝ}
    (h₁ : Limit (fun i => R.low K (idx i) (Blur.radius i)) K)
    (h₂ : Limit (fun i => R.high L (idx i) (Blur.radius i)) L)
    (ha : ∀ i, Padded (R.low K (idx i) (Blur.radius i)) a)
    (hz : ∀ i, R.Selected K L Q (idx i) (Blur.radius i) (z i) (ENNReal.ofReal (d+Blur.radius i)))
    (hH : ENNReal.ofReal d < H) :
    ∀ᶠ i in atTop, R.radialEnergy (R.low K (idx i) (Blur.radius i))
      (R.high L (idx i) (Blur.radius i)) (R.low K (idx i) (Blur.radius i)) (R.field (z i)) +
      ENNReal.ofReal (Blur.radius i) < H := by
  obtain ⟨c,hc,hc'⟩ := slack hH
  have ht := (ENNReal.Tendsto.const_mul (a:=ENNReal.ofReal (1+c))
    (ENNReal.tendsto_ofReal (Blur.shrink.const_add d))
    (Or.inr ENNReal.ofReal_ne_top)).add (ENNReal.tendsto_ofReal Blur.shrink)
  rw [add_zero,ENNReal.ofReal_zero,add_zero] at ht
  filter_upwards [h.multiplier_bound h₁ h₂ p hc,ht.eventually (gt_mem_nhds hc')] with i hi hu
  exact (add_le_add_left ((hz i).transfer h.first (Blur.positive i) (ha i) hc hi) _).trans_lt hu

end NormalChart
end Paper
end
