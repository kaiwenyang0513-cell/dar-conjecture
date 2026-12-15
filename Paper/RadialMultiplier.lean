module

public import Paper.CostApproximation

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

/-! ## The scalar multiplier in the radial gauge formula -/

def multiplier (K L : Set Y) (p : ℕ) (x : X) :=
  ((R.factor K x)⁻¹)^p * ((gap K L (R.normal K x))^(p+1) * R.area K x)

omit [FiniteDimensional ℝ X] in
theorem multiplier_cont (hk : Window K) (hl : Window L) (hp : Padded K a) (p : ℕ) :
    Continuous (R.multiplier K L p) := by
  have hg : Continuous (fun x => gap K L (R.normal K x)) :=
    (hl.continuous.sub hk.continuous).comp (R.normal_continuous hk hp)
  exact (((R.factor_cont hk hp).inv₀ fun x => (R.factor_pos hk x).ne').pow _).mul
    ((hg.pow _).mul (R.area_continuous hk hp))

theorem multiplier_pos (hk : Window K) (hl : Window L) (ht : Transverse K L)
    (p : ℕ) (hx : R.ray K x ∈ L) : 0 < R.multiplier K L p x :=
  mul_pos (pow_pos (inv_pos.mpr (R.factor_pos hk x)) _)
    (mul_pos (pow_pos (ht.positive hl.toSolid (R.normal_unit hk _) (R.ray_face hk _) hx) _)
      (R.area_pos hk _))

variable [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y] [Nonempty I]

theorem radial_formula (hk : Window K) (hp : Padded K a) (L : Set Y) (β : X → Idx I p → ℝ) :
    R.radialEnergy K L K β =
      ∫⁻ x in R.contactDomain K L, weighted (R.multiplier K L p) (R.block (rate K)) β x := by
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae (R.block_regular hk hp)] with x hx
  have h := cost_power (p:=p) (inv_pos.mpr (R.factor_pos hk x)) (R.block (rate K) x) (β x)
  rw [inv_inv] at h
  rw [radialDensity,hx.2,h,weighted,multiplier,
    ENNReal.ofReal_mul (pow_nonneg (inv_pos.mpr (R.factor_pos hk x)).le _)]
  ac_rfl

omit [Nontrivial Y] [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y] [Nonempty I] in
theorem closure_ray (hk : Window K) (hl : Window L) (hx : x ∈ closure (R.contactDomain K L)) :
    R.ray K x ∈ L :=
  (closure_minimal (show R.contactDomain K L ⊆ R.ray K ⁻¹' L from fun y hy =>
      (show R.ray K y ∈ L from interior_subset hy))
    (hl.compact.isClosed.preimage (R.ray_continuous hk))) hx

end NormalChart
end Paper
end
