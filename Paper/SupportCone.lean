module

public import Paper.RadialClass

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

open DeRham Bochner.Minimum
variable {S : Set X} {W M : Set Y} {ξ : Smooth Y p}

/-! ## A segment over the closed contact domain avoids the origin -/

def over (W : Set Y) := {y | y ≠ (0:Y) ∧ unitize y ∈ W}

omit [FiniteDimensional ℝ Y] [Nontrivial Y] in
theorem open_over (ho : IsOpen W) : IsOpen (over W) := by
  apply isOpen_iff_mem_nhds.mpr
  intro y hy
  exact inter_mem (eventually_ne_nhds hy.1) ((unit_derivative hy.1).continuousAt
    (ho.mem_nhds hy.2))

theorem Seed.direction (h : R.Seed K L S W ξ) (hk : Window K) (hl : Window L)
    (hy : 0 < rate K y) (he : rate L y ≤ rate K y) : y ∈ over W := by
  have hn : y ≠ 0 := by rintro rfl; rw [rate_zero hk] at hy; exact lt_irrefl _ hy
  refine ⟨hn,h.domain ⟨mem_sphere_zero_iff_norm.mpr (unit_vec hn),?_⟩⟩
  change rate L (unitize y) ≤ rate K (unitize y)
  rw [unitize,rate_hom hl (by positivity),rate_hom hk (by positivity)]
  exact mul_le_mul_of_nonneg_left he (by positivity)

theorem Seed.segment (h : R.Seed K L S W ξ) (hk : Window K) (hl : Window L)
    (hx : x ∈ closure (R.contactDomain K L)) (hy : y ∈ face K (R.normal K x))
    (hi : y ∈ L) (ht' : t ∈ Icc (0:ℝ) 1) :
    (1-t) • R.u x + t • y ∈ over W := by
  have h₀ := sub_nonneg.mpr ht'.2
  have hn := R.ne_zero x
  have h₁ := (rate_iff hl).mpr (R.closure_ray hk hl hx)
  rw [ray,project,rate_hom hl (inv_pos.mpr (rate_pos hk hn)).le,
    inv_mul_le_iff₀ (rate_pos hk hn),mul_one] at h₁
  have hz : ⟪Gauge.gradient K (R.u x),y⟫ = 1 := by
    change ⟪(ht K (R.normal K x))⁻¹ • R.normal K x,y⟫ = 1
    rw [real_inner_smul_left,hy.2]
    exact inv_mul_cancel₀ (ht_pos hk (Gauge.normal_ne hk hn)).ne'
  have hu := Gauge.grad_upper hk hn ((1-t) • R.u x + t • y)
  rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,hz,
    Gauge.pairing hk hn,mul_one] at hu
  apply h.direction hk hl
  · apply lt_of_lt_of_le _ hu
    rcases ht'.1.eq_or_lt with he|he
    · simpa [← he] using rate_pos hk hn
    exact add_pos_of_nonneg_of_pos (mul_nonneg h₀ (rate_pos hk hn).le) he
  have hs := (polar_window hl).subadd ((1-t) • R.u x) (t • y)
  rw [height_polar hl,rate_hom hl h₀,rate_hom hl ht'.1] at hs
  exact hs.trans ((add_le_add (mul_le_mul_of_nonneg_left h₁ h₀)
    (mul_le_of_le_one_right ht'.1 ((rate_iff hl).mpr hi))).trans hu)

end NormalChart
end Paper
end
