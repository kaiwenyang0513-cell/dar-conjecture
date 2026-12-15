module

public import Paper.SphericalMatrix
public import Paper.EnergyDiff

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

/-! ## The area factor and the powers of the support gap (§6, graph formula) -/

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] in
theorem pull_energy (u : X) (A : Matrix I I ℝ) (α : Idx J p → ℝ) :
    energy A (H.pullForm b c u α) =
      (⟪u,H.e⟫ * ⟪u,H.e⟫)^p * energy ((H.covectors b c u)ᵀ * A * H.covectors b c u) α := by
  rw [pullForm,← energy_congruence,Matrix.transpose_smul,Matrix.smul_mul,
    Matrix.smul_mul,Matrix.mul_smul,smul_smul,energy_scale]

theorem cancel_factor (p : ℕ) (g e : ℝ) {t : ℝ} (ht : 0 < t) :
    (ENNReal.ofReal t * ENNReal.ofReal ((g/t)^(p+1))) * ENNReal.ofReal ((t*t)^p*e) =
      ENNReal.ofReal (g^(p+1)) * ENNReal.ofReal (t^p*e) := by
  have h : t*(t⁻¹)^(p+1)*(t*t)^p = t^p := by
    rw [pow_succ,inv_pow,mul_pow]
    field_simp
  rw [div_eq_inv_mul,mul_pow,ENNReal.ofReal_mul (by positivity : 0 ≤ (t⁻¹)^(p+1)),
    ENNReal.ofReal_mul (by positivity : 0 ≤ (t*t)^p),ENNReal.ofReal_mul (pow_nonneg ht.le p)]
  rw [← h,ENNReal.ofReal_mul (by positivity : 0 ≤ t*(t⁻¹)^(p+1)),
    ENNReal.ofReal_mul ht.le]
  simp only [mul_assoc,mul_comm,mul_left_comm]

variable [Nontrivial X]

theorem graph_element (hd : Window D) (ha : Padded D a) (hu : ‖u‖ = 1)
    (hx : x ∈ face D u) (ht : 0 < ⟪u,H.e⟫)
    (hg : DifferentiableAt ℝ (H.grad D) (H.F.proj x)) (g : ℝ) (α : Idx J p → ℝ) :
    (ENNReal.ofReal ⟪u,H.e⟫ * ENNReal.ofReal ((g/⟪u,H.e⟫)^(p+1))) *
      ENNReal.ofReal (energy (Coef.mat b (H.hess D (H.F.proj x))) (H.pullForm b c u α)) =
    ENNReal.ofReal (g^(p+1)) * ENNReal.ofReal (energy (Coef.mat c (shape D u x)) α) := by
  rw [H.pull_energy b c,H.shape_formula b c hd ha hu hx ht hg,energy_scale,cancel_factor p g _ ht]

end Upper

end Sections
end Paper
end
