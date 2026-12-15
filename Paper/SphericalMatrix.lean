module

public import Paper.ChartColumns
public import Paper.GaussMap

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

namespace Upper
variable (H : Upper X Y) (b : OrthonormalBasis I ℝ Y)
omit [MeasurableSpace X] [BorelSpace X]
omit [MeasurableSpace Y] [BorelSpace Y]
variable {J : Type*} [LinearOrder J] [Fintype J] (c : OrthonormalBasis J ℝ X)

/-! ## The shape operator in ambient coordinates and the differential of a slope chart -/

def covectors (u : X) := Coef.columns b (fun j => H.F.proj (tangentProj u (c j)))

def pullForm (u : X) (α : Idx J p → ℝ) :=
  Compound.lift p (⟪u,H.e⟫ • H.covectors b c u) *ᵥ α

omit [FiniteDimensional ℝ Y] [LinearOrder I] [LinearOrder J] in
theorem covectors_cont : Continuous (H.covectors b c) := by
  apply Coef.continuous_columns
  intro j
  exact H.F.proj.continuous_of_finiteDimensional.comp
    (tangent_continuous.clm_apply continuous_const)

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] [LinearOrder I] [LinearOrder J] in
theorem pull_entry (u : X) (i : I) (j : J) :
    (⟪u,H.e⟫ • H.covectors b c u) i j = ⟪c j,H.slopeDiff u (b i)⟫ := by
  rw [H.slope_pair,real_inner_smul_left,Matrix.smul_apply,covectors,Coef.columns,Matrix.of_apply,
    b.repr_apply_apply,real_inner_comm (b i)]
  rfl

variable [Nontrivial X]

theorem shape_formula (hd : Window D) (ha : Padded D a) (hu : ‖u‖ = 1)
    (hx : x ∈ face D u) (ht : 0 < ⟪u,H.e⟫)
    (hg : DifferentiableAt ℝ (H.grad D) (H.F.proj x)) :
    Coef.mat c (shape D u x) = ⟪u,H.e⟫ • ((H.covectors b c u)ᵀ *
      Coef.mat b (H.hess D (H.F.proj x)) * H.covectors b c u) := by
  ext i j
  rw [Coef.entry,(H.gauss_derivative hd ha hu hx ht hg).2,H.slope_pair,real_inner_smul_left,
    Matrix.smul_apply,covectors,Coef.product_entry,real_inner_comm (H.hess _ _ _)]
  rfl

theorem positive_shape (β : OrthonormalBasis I ℝ Y) (hd : Window D) (ha : Padded D a) (hu : ‖u‖ = 1)
    (hx : x ∈ face D u) (ht : 0 < ⟪u,H.e⟫)
    (hg : DifferentiableAt ℝ (H.grad D) (H.F.proj x)) :
    (Coef.mat c (shape D u x)).PosSemidef := by
  have hr : Rounded D := ⟨hd.toSolid,_,ha⟩
  have hb := H.over_interior hr ht hx
  rw [H.shape_formula β c hd ha hu hx ht hg]
  exact (congr_psd (Coef.positive β (H.symmetry hr hb hg) (H.psd hr hb hg)) _).smul ht.le

end Upper

end Sections
end Paper
end
