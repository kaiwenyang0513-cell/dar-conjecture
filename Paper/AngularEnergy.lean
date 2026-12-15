module

public import Paper.AlmostCurvature
public import Paper.MetricChange
public import Paper.NormalEnergy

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

namespace Coordinate
open WithLp Compound DirectionsLemma
variable {k m n : ℕ} {v : Fin k → X} {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [FiniteDimensional ℝ Y]

open Module
variable {G : Generators K L} {C : Split X k m}

open Area FaceGrowth
variable [Nontrivial X] {p : ℕ} {t : ℝ}

open Matrix
open scoped MatrixOrder
variable {I : Type*} [LinearOrder I] [Fintype I] (c : OrthonormalBasis I ℝ X)

/-! ## Energy of a spherical form in fixed ambient coordinates

The shape operator is zero on the normal line. Its exterior power
therefore ignores the choice of ambient extension of the form. -/

def density (K L D : Set X) (γ : ℝ) (α : X → Idx I p → ℝ) (z : X × X) :=
  ENNReal.ofReal ((ht L z.1 - γ * ht K z.1)^(p+1)) *
    (interior L).indicator (fun x => ENNReal.ofReal (energy
      (Coef.mat c (shape D z.1 x)) (α z.1))) z.2

def spherical (K L D : Set X) (γ : ℝ) (α : X → Idx I p → ℝ) :=
  ∫⁻ z, density c K L D γ α z ∂law D

omit [Nontrivial X] in
theorem measurable_pull {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y] {J : Type*} [LinearOrder J] [Fintype J]
    (H : Upper X Y) (b : OrthonormalBasis J ℝ Y)
    {α : X → Idx I p → ℝ} (ha : Measurable α) :
    Measurable (fun u => H.pullForm b c u (α u)) := by
  have hm : Continuous (fun u => ⟪u,H.e⟫ • H.covectors b c u) := by
    have hh : Continuous (fun u => ⟪u,H.e⟫) := continuous_id.inner continuous_const
    exact hh.smul (H.covectors_cont b c)
  apply Measurable.of_eval
  intro i
  simp only [Upper.pullForm,Matrix.mulVec,dotProduct]
  apply Finset.measurable_fun_sum
  intro j _
  exact (hm.matrix_submatrix (pick i) (pick j)).matrix_det.measurable.mul
    ((measurable_pi_apply j).comp ha)

namespace Band

variable (B : Band G)

def input (α : X → Idx I p → ℝ) (u : X) :=
  B.full.pullForm B.horizontalBasis c u (α u)

theorem piece_energy (hd : Window D) (ha : Padded D a) (γ : ℝ) (α : X → Idx I p → ℝ) :
    (∫⁻ z in B.M ×ˢ univ, density c K L D γ α z ∂law D) =
    B.integral D (B.multiplier p γ) (B.input c α) := by
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (B.measurable.prod MeasurableSet.univ),
    ae_restrict_of_ae (B.full.almost_graph hd ha),ae_restrict_of_ae (Area.supported hd)]
    with z hm hg hz
  have he := B.direction hm.1
  by_cases hx : z.2 ∈ interior L
  · rw [density,integrand,indicator_of_mem hx,indicator_of_mem hx,multiplier,Upper.cos,
      Frame.cosine,max_eq_right he.le]
    exact (B.full.graph_element B.horizontalBasis c hd ha hz.1 hz.2 he (hg he)
      (ht L z.1 - γ * ht K z.1) (α z.1)).symm
  rw [density,integrand,indicator_of_notMem hx,indicator_of_notMem hx,mul_zero,mul_zero]

end Band

end Coordinate

end Sections
end Paper
end
