module

public import Paper.SimplexCorrection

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

open ConvexVol.Radial Metric SupportSets CutFamily Sections
namespace Area
variable [Nontrivial X] {u x y z : X} {t s a b c r : ℝ}

open Equality
variable {φ : X → ℝ} {σ τ : Measure X}

variable [IsFiniteMeasure σ] [IsFiniteMeasure τ]

namespace Correction
variable {I : Type*} [Fintype I] [Nonempty I] (b : OrthonormalBasis I ℝ X)
omit [Nontrivial X]

/-! ## Correcting the first moment coordinate by coordinate -/

def moment (σ : Measure X) (i : I) := ∫ u, ⟪u,b i⟫ ∂σ

def excess (σ : Measure X) (n : ℕ) := meshSize n + ∑ i, |moment b σ i|

def amount (σ : Measure X) (n : ℕ) (i : I) := excess b σ n - moment b σ i

def fix (σ : Measure X) (n : ℕ) := σ + simplex b (amount b σ n) (excess b σ n)

instance finite_fix (σ : Measure X) [IsFiniteMeasure σ] (n : ℕ) :
    IsFiniteMeasure (fix b σ n) := by unfold fix;infer_instance

omit [Nonempty I] [FiniteDimensional ℝ X] [BorelSpace X] [IsFiniteMeasure σ] in
theorem excess_pos (σ : Measure X) (n : ℕ) : 0 < excess b σ n :=
  add_pos_of_pos_of_nonneg (mesh_pos n) (Finset.sum_nonneg fun _ _ => abs_nonneg _)

omit [Nonempty I] [FiniteDimensional ℝ X] [BorelSpace X] [IsFiniteMeasure σ] in
theorem amount_pos (σ : Measure X) (n : ℕ) (i : I) : 0 < amount b σ n i := by
  have h : |moment b σ i| ≤ ∑ j, |moment b σ j| :=
    Finset.single_le_sum (f:=fun j => |moment b σ j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ _)
  exact sub_pos.mpr ((le_abs_self _).trans h |>.trans_lt (lt_add_of_pos_left _ (mesh_pos n)))

omit [Nonempty I] in
theorem expand (h : OnSphere σ) (x : X) :
    (∫ u, ⟪u,x⟫ ∂σ) = ∑ i, moment b σ i * ⟪b i,x⟫ := by
  have hi (i : I) : Integrable (fun u => ⟪u,b i⟫ * ⟪b i,x⟫) σ :=
    (h.int (continuous_id.inner continuous_const)).mul_const _
  simp_rw [moment,← integral_mul_const]
  rw [← integral_finsetSum _ (fun i _ => hi i)]
  simp_rw [b.sum_inner_mul_inner]

theorem fix_int (h : OnSphere σ) (n : ℕ) (hc : Continuous φ) :
    (∫ v, φ v ∂fix b σ n) = (∫ v, φ v ∂σ) +
      (∑ i, amount b σ n i * φ (b i)) + (excess b σ n*‖total b‖) * φ (last b) := by
  rw [fix,integral_add_measure (h.int hc) ((simplex_on b _ _).int hc),
    simplex_eval b (fun i => (amount_pos b σ n i).le) (excess_pos b σ n).le,add_assoc]

theorem balanced (h : OnSphere σ) (n : ℕ) : Balanced (fix b σ n) := by
  intro x
  rw [fix_int b h n (show Continuous (fun u => ⟪u,x⟫) from continuous_id.inner continuous_const),
    expand b h,← Finset.sum_add_distrib]
  simp only [amount,← add_mul,add_sub_cancel,← Finset.mul_sum,← sum_inner]
  change excess b σ n * ⟪total b,x⟫ + _ = 0
  rw [last,real_inner_smul_left,inner_neg_left,← mul_assoc,
    mul_assoc (excess b σ n) ‖total b‖,mul_inv_cancel₀ (norm_ne_zero_iff.mpr (nonzero b))]
  ring

omit [FiniteDimensional ℝ X] [IsFiniteMeasure σ] in
theorem on (h : OnSphere σ) (n : ℕ) : OnSphere (fix b σ n) :=
  ae_add_measure_iff.mpr ⟨h,simplex_on _ _ _⟩

omit [Nonempty I] [FiniteDimensional ℝ X] [BorelSpace X] [IsFiniteMeasure σ] in
theorem le_fix (σ : Measure X) (n : ℕ) : σ ≤ fix b σ n := Measure.le_add_right le_rfl

end Correction

end Area

end Paper
end
