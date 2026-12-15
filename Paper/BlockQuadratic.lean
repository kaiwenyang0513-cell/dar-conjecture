module

public import Paper.TiltBasis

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

namespace Tilted
open Submodule
variable (b : OrthonormalBasis I ℝ Y) {ω : Idx I p → ℝ}
omit [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]

/-! ## The Jacobian evaluated on an arbitrary simple form -/

theorem adapt (hp : p ≤ Fintype.card I) (hω : Simple ω) :
    ∃ E : Submodule ℝ Y, finrank ℝ E = p ∧ ∃ c : ℝ, 0 ≤ c ∧
    ∀ R : Y →L[ℝ] Y, Compound.eval (Compound.lift p (Coef.mat b R)) ω =
      c * ((Planes.along E).block R).det := by
  obtain ⟨F,rfl⟩ := hω
  obtain ⟨E,hE,u,rfl⟩ := planes b hp F
  let a := (stdOrthonormalBasis ℝ E).reindex (Fin.castOrderIso hE).toEquiv
  let M := Coef.columns a u
  let C := Planes.along E
  refine ⟨E,hE,M.det ^ 2,sq_nonneg _,fun R => ?_⟩
  let P := Coef.columns b (fun i => (u i : Y))
  have he : Pᵀ * Coef.mat b R * P = Mᵀ * Coef.mat a (C.block R) * M := by
    ext i j
    rw [show P = Coef.columns b (fun i => (u i : Y)) from rfl,
      show M = Coef.columns a u from rfl,Coef.product_entry,Coef.product_entry,
      real_inner_comm (u i) (C.block R (u j))]
    change ⟪R (u j : Y),(u i : Y)⟫ = ⟪u i,C.A.proj (R (u j : Y))⟫
    rw [C.A.adj,real_inner_comm]
    rfl
  have hd : (Coef.mat a (C.block R)).det = (C.block R).det :=
    LinearMap.det_toMatrix a.toBasis _
  rw [determinant_energy]
  change (Pᵀ * Coef.mat b R * P).det = M.det ^ 2 * (C.block R).det
  rw [he,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,hd]
  ring

end Tilted

end Sections
end Paper
end
