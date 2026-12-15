module

public import Paper.AxialCoordinates
public import Paper.Decomposable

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
omit [MeasurableSpace X] [BorelSpace X]

/-! ## Orthonormal coordinate projections -/

omit [FiniteDimensional ℝ X]

def select (v : Fin k → X) : X →ₗ[ℝ] Rn k where
  toFun x := toLp 2 fun i => ⟪v i,x⟫
  map_add' _ _ := PiLp.ext fun _ => inner_add_right _ _ _
  map_smul' _ _ := PiLp.ext fun _ => real_inner_smul_right _ _ _

def assemble (v : Fin k → X) : Rn k →ₗ[ℝ] X where
  toFun y := ∑ i, y i • v i
  map_add' x y := by simp only [PiLp.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' c y := by simp only [PiLp.smul_apply,smul_eq_mul,mul_smul,Finset.smul_sum,
    RingHom.id_apply]

theorem selected (v : Fin k → X) (x : X) (i : Fin k) :
    select v x i = ⟪v i,x⟫ := rfl

theorem assembled (v : Fin k → X) (y : Rn k) :
    assemble v y = ∑ i, y i • v i := rfl

theorem adj (v : Fin k → X) (y : Rn k) (x : X) :
    ⟪y,select v x⟫ = ⟪assemble v y,x⟫ := by
  simp only [PiLp.inner_apply,selected,Real.inner_apply,assembled,sum_inner,
    real_inner_smul_left,mul_comm]

theorem retract (h : Orthonormal ℝ v) (y : Rn k) :
    select v (assemble v y) = y := by
  ext i
  rw [selected,assembled,inner_sum]
  simp only [real_inner_smul_right,orthonormal_iff_ite.mp h]
  simp

def frame (h : Orthonormal ℝ v) : Frame X (Rn k) where
  emb := {
    toLinearMap := assemble v
    norm_map' := fun y => by
      rw [norm_eq_sqrt_real_inner,norm_eq_sqrt_real_inner y,← adj,retract h]
  }
  proj := select v
  adj := adj v

end Coordinate

end Sections
end Paper
end
