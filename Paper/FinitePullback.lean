module

public import Paper.CurvatureEnergy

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

open Compound Sections.Coordinate
variable {J : Type*} [LinearOrder J] [Fintype J] (d : OrthonormalBasis J ℝ Y)

variable [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    {α : Y → Idx J p → ℝ} {β : X → Idx I p → ℝ} {γ : ℝ}

/-! ## An upper bound for continuous representatives on the sphere -/

variable {R} [Nonempty I]

theorem Initial.finite_pull (h : R.Initial N K L) (ha : Continuous α) :
    R.radialEnergy K L K (R.radialPull d K α) ≠ ⊤ := by
  obtain ⟨a,hp⟩ := h.left
  obtain ⟨C,hC,hc⟩ := R.curvature_energy d h.first hp p
  let f (x : X) := (gap K L (R.normal K x))^(p+1) * R.area K x
  have hg : Continuous (fun x => gap K L (R.normal K x)) :=
    (h.second.continuous.sub h.first.continuous).comp (R.normal_continuous h.first hp)
  have hf : Continuous f := (hg.pow _).mul (R.area_continuous h.first hp)
  let b (x : X) := ENNReal.ofReal (f x) * ENNReal.ofReal (C * ‖α (R.normal K x)‖^2)
  have hb : (∫⁻ x in R.contactDomain K L, b x) < ⊤ := by
    have ht : Continuous (fun x : X => max (f x) 0 * (C * ‖α (R.normal K x)‖^2)) :=
      (hf.max continuous_const).mul (continuous_const.mul
        ((ha.comp (R.normal_continuous h.first hp)).norm.pow 2))
    have hi := (ht.continuousOn.integrableOn_compact h.compact (μ:=volume)).mono_set subset_closure
    apply lt_of_le_of_lt _ ((hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x =>
      mul_nonneg (le_max_right (f x) 0) (mul_nonneg hC.le (sq_nonneg _)))).mp hi.hasFiniteIntegral)
    refine lintegral_mono fun x => ?_
    change _ ≤ ENNReal.ofReal (max (f x) 0 * (C * ‖α (R.normal K x)‖^2))
    rw [ENNReal.ofReal_mul (le_max_right _ _)]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_left _ _)) _
  refine (lt_of_le_of_lt (lintegral_mono_ae ?_) hb).ne
  filter_upwards [ae_restrict_of_ae (R.regular_ae d h.first hp)] with x hx
  have he : cost (lift p (R.second K x)) (R.radialPull d K α x) =
      ENNReal.ofReal (Compound.energy (R.curvature d K x) (α (R.normal K x))) :=
    hx.cost h.first hp _
  rw [radialDensity,he]
  exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (hc _ _)) _

end NormalChart
end Paper
end
