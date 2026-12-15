module

public import Paper.ChartJacobian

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

/-! ## Signed volume of a vector and a tangent frame -/

variable (R : NormalChart X Y I)

def signedVolume (y : Y) (v : I → Y) :=
  (R.columns (fun i => i.elim y v)).det

def shear (a : ℝ) (f : I → ℝ) (M : Matrix I I ℝ) : Matrix (Option I) (Option I) ℝ :=
  Matrix.of fun i j => i.elim (j.elim a f) fun k => j.elim 0 (M k)

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]

theorem shear_det (a : ℝ) (f : I → ℝ) (M : Matrix I I ℝ) :
    (shear a f M).det = M.det * a := by
  let e : I ⊕ Unit ≃ Option I := (Equiv.optionEquivSumPUnit I).symm
  have hh : (shear a f M).submatrix e e =
      Matrix.fromBlocks M 0 (Matrix.of fun (_ : Unit) i => f i) (a • (1 : Matrix Unit Unit ℝ)) := by
    ext i j
    cases i <;> cases j <;> simp [Matrix.submatrix_apply,e,shear]
  rw [← det_submatrix_equiv_self e (shear a f M),hh,det_fromBlocks_zero₁₂,det_smul,
    det_one,mul_one,Fintype.card_unit,pow_one]

theorem columns_shear (y : Y) (v : I → Y) (a : ℝ) (f : I → ℝ) (M : Matrix I I ℝ) :
    R.signedVolume (a • y) (fun j => f j • y + ∑ i, M i j • v i) =
    R.signedVolume y v * (M.det * a) := by
  unfold signedVolume
  rw [← shear_det a f,← Matrix.det_mul]
  congr 1
  ext i j
  cases j <;> simp [columns,shear,Matrix.mul_apply,Fintype.sum_option,
    inner_add_right,inner_sum,real_inner_smul_right,mul_comm]

theorem columns_backward (y : Y) (v : I → Y) (a : ℝ) (f : I → ℝ) :
    R.signedVolume (a • y + ∑ i, f i • v i) v = R.signedVolume y v * a := by
  have h : (shear a f 1).det = a := by rw [shear_det,det_one,one_mul]
  unfold signedVolume
  conv_rhs => rhs; rw [← h,← Matrix.det_transpose]
  rw [← Matrix.det_mul]
  congr 1
  ext i j
  cases j <;> simp [columns,shear,Matrix.mul_apply,Fintype.sum_option,Matrix.one_apply,
    inner_add_right,inner_sum,real_inner_smul_right,mul_comm]

theorem radial_scale (y : Y) (v : I → Y) (a c : ℝ) (f : I → ℝ) :
    R.signedVolume (a • y) (fun j => f j • y + c • v j) =
    R.signedVolume y v * (c ^ Fintype.card I * a) := by
  simpa [Matrix.smul_apply,Matrix.one_apply,det_smul,ite_smul] using
    R.columns_shear y v a f (c • 1)

theorem spatial_scale (y : Y) (v : I → Y) (c : ℝ) :
    R.signedVolume y (fun j => c • v j) = R.signedVolume y v * c ^ Fintype.card I := by
  simpa using R.radial_scale y v 1 c (fun _ => 0)

theorem spatial_chain (y : Y) (v : I → Y) (M : Matrix I I ℝ) :
    R.signedVolume y (fun j => ∑ i, M i j • v i) = R.signedVolume y v * M.det := by
  simpa using R.columns_shear y v 1 (fun _ => 0) M

theorem jac_columns (L : (ℝ × X) →L[ℝ] Y) :
    R.jac L = |R.signedVolume (L (1,0)) (fun i => L (0,R.e i))| := by
  suffices he : (fun i => L (R.axes i)) =
      (fun i : Option I => i.elim (L (1,0)) (fun i => L (0,R.e i))) by
    rw [jac,he,signedVolume]
  funext i
  rw [axes,Basis.reindex_apply,Basis.prod_apply]
  cases i with
  | none =>
    change L ((Basis.singleton Unit ℝ) (), (0:X)) = L ((1:ℝ),0)
    rw [Basis.singleton_apply]
  | some i => rfl

end NormalChart
end Paper
end
