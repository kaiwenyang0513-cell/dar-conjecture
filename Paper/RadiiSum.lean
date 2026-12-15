module

public import Paper.RadiiMatrix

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

/-! ## Additivity of the Hessian of the support function -/

omit [MeasurableSpace Y] [BorelSpace Y] [FiniteDimensional ℝ Y]
variable {n : ℕ} {Z : Fin n → Set X} {c : Fin n → ℝ}

omit [FiniteDimensional ℝ X] in
theorem height_combination (hz : ∀ i, Solid (Z i)) (hc : 0 ≤ c) :
    ht (∑ i, c i • Z i) = fun u => ∑ i, c i * ht (Z i) u := by
  suffices ∀ t : Finset (Fin n), Represents (∑ i ∈ t, c i • Z i)
      (fun u => ∑ i ∈ t, c i * ht (Z i) u) from (this _).height
  intro t
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    change Represents ({0}:Set X) (fun _ => 0)
    exact ⟨isCompact_singleton,convex_singleton _,fun x y hy => by simp [mem_singleton_iff.mp hy],
      fun x => ⟨0,rfl,inner_zero_right _⟩⟩
  | @insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    exact ((represents_solid (hz i)).scale (hc i)).sum ih

theorem inverse_combination (hz : ∀ i, SmoothBody (Z i)) (hc : c ∈ weights n) :
    H.inverseSlope (∑ i, c i • Z i) = fun w => ∑ i, c i • H.inverseSlope (Z i) w := by
  funext w
  have hh := H.support_deriv (SmoothBody.combination hz hc) w
  rw [height_combination (fun i => (hz i).toSolid) hc.1] at hh
  have he := HasFDerivAt.fun_sum (u:=Finset.univ)
    (fun i _ => (H.support_deriv (hz i) w).const_smul (c i))
  have hu := hh.unique he
  have hi : Function.Injective (dual Y) := fun _ _ he =>
    ext_inner_right ℝ (fun v => DFunLike.congr_fun he v)
  apply hi
  rw [hu,map_sum]
  exact Finset.sum_congr rfl fun i _ => (map_smul (dual Y) _ _).symm

theorem radii_combination (hz : ∀ i, SmoothBody (Z i)) (hc : c ∈ weights n) (w : Y) :
    H.radiusMatrix b (∑ i, c i • Z i) w = ∑ i, c i • H.radiusMatrix b (Z i) w := by
  have hh := H.radii_deriv (SmoothBody.combination hz hc) w
  rw [H.inverse_combination hz hc] at hh
  have he := HasFDerivAt.fun_sum (u:=Finset.univ)
    (fun i _ => (H.radii_deriv (hz i) w).const_smul (c i))
  ext i j
  rw [radiusMatrix,Coef.entry,hh.unique he,_root_.sum_apply,inner_sum,
    Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro l _
  rw [_root_.smul_apply,real_inner_smul_right,Matrix.smul_apply,smul_eq_mul,
    radiusMatrix,Coef.entry]

end Upper

end Sections
end Paper
end
