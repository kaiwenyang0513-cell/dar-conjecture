module

public import Paper.IntegratedPolynomial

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

open TopologicalSpace
variable {A : ℕ → NonemptyCompacts X} {U₀ : NonemptyCompacts X} {S T : Set Y}
    {f : Y → ℝ}

open Homogeneous
variable {n : ℕ} [NeZero n] {V : Set X → Prop}

/-! ## Polynomiality of the smooth densities and reduction to smooth approximation -/

omit [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
  [FiniteDimensional ℝ Y] [NeZero n] in
theorem cofactor_continuous (he : p+m = Fintype.card I) (P : Fin n → Set X)
    (hp : ∀ i, SmoothBody (P i)) (c : Fin n → ℝ) :
    Continuous (fun w => cofactor he (∑ i, c i • H.radiusMatrix b (P i) w)) := by
  have h : Continuous (fun w => ∑ i, c i • H.radiusMatrix b (P i) w) :=
    continuous_finsetSum _ fun i _ => (H.radii_continuous b (hp i)).const_smul (c i)
  have hc : Continuous (fun w => lift m (∑ i, c i • H.radiusMatrix b (P i) w)) :=
    continuous_matrix fun i j => (h.matrix_submatrix (pick i) (pick j)).matrix_det
  exact (continuous_const.matrix_mul hc).matrix_mul continuous_const

theorem smooth_polynomial : H.TestPolynomial b SmoothBody := by
  intro n hn P hp f hf hs h₀ p hi
  let he := Nat.add_sub_of_le hi
  let F (w : Y) (c : Fin n → ℝ) := cofactor he (∑ i, c i • H.radiusMatrix b (P i) w)
  have hh (w) : HasPositive (Fintype.card I-p) univ (F w) :=
    smooth_density he (fun i => (H.radii_positive b (hp i) w).posSemidef)
  obtain ⟨C,hC,hc⟩ := Forms.polynomial_integral hh (H.cofactor_continuous b he P hp) hf hs h₀
  refine ⟨C,hC,?_⟩
  intro c hpos
  rw [hc (mem_univ c)]
  ext i j
  change (∫ w, f w * F w c i j) = H.tested b (∑ i, c i • P i) p f i j
  rw [H.smooth_tested b (SmoothBody.combination hp hpos) he]
  simp_rw [H.radii_combination b hp hpos]
  rfl

theorem polynomial_of_smooth (hv : DenseClass (SmoothBody (X:=X))) : H.Polynomial b :=
  H.polynomial_transfer b hv (H.smooth_polynomial b)

end Upper

end Sections
end Paper
end
