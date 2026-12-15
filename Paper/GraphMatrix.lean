module

public import Paper.JointArea
public import Paper.ChartColumns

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

namespace Band
variable (B : Band G)

open Homogeneous
open scoped MatrixOrder
variable {p q : Param B.k} {j : ℕ} {w : Rn B.m}

variable {V : Set X} {T : Set (Rn B.k)} {z : Rn B.k} {y : Rn B.m}

open Matrix
open scoped MatrixOrder

/-! ## Matrix form of the spatial Hessian identity in a fixed horizontal frame -/

abbrev Axis := Fin (finrank ℝ (Horizontal B.k B.m))

abbrev form (p : ℕ) := Idx B.Axis p → ℝ

abbrev horizontalBasis := stdOrthonormalBasis ℝ (Horizontal B.k B.m)

def H (u : X) : Matrix (Fin B.m) B.Axis ℝ :=
  Coef.columns B.frame (fun j => B.residual u (B.horizontalBasis j))

def spatialAt (D : Set X) (x : X) :=
  Coef.mat B.horizontalBasis (B.full.hess D (B.full.F.proj x))

def reduce (u : X) (α : B.form j) :=
  Compound.lift j (B.H u) *ᵥ α

omit [BorelSpace X]

theorem matrix_formula (hu : u ∈ B.active p) (hd : B.Twice u p) :
    B.spatialAt (G.body p.1 p.2.1) (B.record u p) =
      (B.H u)ᵀ * B.actual p (B.split.slope u) * B.H u := by
  ext i j
  rw [spatialAt,Coef.entry,real_inner_comm,actual,H,Coef.product_entry]
  exact B.factor hu hd _ _

theorem energy_formula (hu : u ∈ B.active p) (hd : B.Twice u p) (α : B.form j) :
    energy (B.spatialAt (G.body p.1 p.2.1) (B.record u p)) α =
      energy (B.actual p (B.split.slope u)) (B.reduce u α) := by
  rw [B.matrix_formula hu hd,energy_congruence]
  rfl

end Band

end Coordinate

end Sections
end Paper
end
