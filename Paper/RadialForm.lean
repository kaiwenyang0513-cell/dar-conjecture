module

public import Paper.RadialTangent
public import Paper.AmbientForms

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

/-! ## The second fundamental form in a radial chart -/

def second (D : Set Y) (x : X) : Matrix I I ℝ :=
  Matrix.of fun i j => ⟪fderiv ℝ (R.ray D) x (R.e i), fderiv ℝ (R.normal D) x (R.e j)⟫

def curvature (D : Set Y) (x : X) :=
  Coef.mat d (shape D (R.normal D x) (R.ray D x))

def radialMatrix (D : Set Y) (x : X) :=
  coord R.e.toBasis d.toBasis (fderiv ℝ (R.ray D) x)

def angular (D : Set Y) (x : X) :=
  coord R.e.toBasis d.toBasis (fderiv ℝ (R.normal D) x)

structure RegularAt (D : Set Y) (x : X) : Prop where
  regular : DifferentiableAt ℝ (Gauge.normal D) (R.ray D x)
  positive : (R.curvature d D x).PosSemidef

omit [FiniteDimensional ℝ X]

omit [LinearOrder J] in
theorem second_entry (D : Set Y) (x : X) :
    R.second D x = (R.radialMatrix d D x)ᵀ * R.angular d D x := by
  ext i j
  rw [radialMatrix,angular,inner_matrix]
  rfl

variable {R d}

theorem RegularAt.angular_eq (h : R.RegularAt d D x) (hd : Window D) (hp : Padded D a) :
    R.angular d D x = R.curvature d D x * R.radialMatrix d D x := by
  rw [angular,R.normal_deriv hd hp h.regular,coord_comp _ d.toBasis]
  rfl

theorem RegularAt.second_eq (h : R.RegularAt d D x) (hd : Window D) (hp : Padded D a) :
    R.second D x = (R.radialMatrix d D x)ᵀ * R.curvature d D x * R.radialMatrix d D x := by
  rw [R.second_entry d,h.angular_eq hd hp,Matrix.mul_assoc]

theorem RegularAt.psd (h : R.RegularAt d D x) (hd : Window D) (hp : Padded D a) :
    (R.second D x).PosSemidef := by
  rw [h.second_eq hd hp]
  exact congr_psd h.positive _

theorem tangent_inverse (R : NormalChart X Y I) (d : OrthonormalBasis J ℝ Y)
    (hd : Window D) (hp : Padded D a) (x : X) :
    R.curvature d D x * R.radialMatrix d D x * coord d.toBasis R.e.toBasis (R.back D x) =
      R.curvature d D x := by
  rw [Matrix.mul_assoc,radialMatrix,← coord_comp,R.right_inverse hd hp]
  exact shape_tangent d D (R.normal_unit hd x) _

theorem RegularAt.cost (h : R.RegularAt d D x) (hd : Window D) (hp : Padded D a)
    (α : Idx J p → ℝ) :
    Compound.cost (lift p (R.second D x)) ((lift p (R.angular d D x))ᵀ *ᵥ α) =
      ENNReal.ofReal (Compound.energy (R.curvature d D x) α) := by
  rw [h.second_eq hd hp,h.angular_eq hd hp,← Compound.transpose]
  exact tangent_cost h.positive (R.tangent_inverse d hd hp x) α

end NormalChart
end Paper
end
