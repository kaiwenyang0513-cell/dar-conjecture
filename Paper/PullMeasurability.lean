module

public import Paper.MatrixPullback

@[expose] public section

open Set Matrix Module Filter Topology
noncomputable section
namespace Paper
namespace Compound

variable {I J K : Type*} [LinearOrder I] [LinearOrder J] [LinearOrder K]
    [Fintype I] [Fintype J] [Fintype K] {p : ℕ}

open DeRham MeasureTheory
open scoped ENNReal MatrixOrder RealInnerProductSpace

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (b : Basis I ℝ X) (c : OrthonormalBasis J ℝ Y)

omit [LinearOrder J] in
theorem coord_inner (L : X →L[ℝ] Y) (j : J) (i : I) :
    coord b c.toBasis L j i = ⟪c j,L (b i)⟫ := by
  rw [coord_apply,c.coe_toBasis_repr_apply,c.repr_apply_apply]

omit [LinearOrder J] in
theorem inner_matrix (L M : X →L[ℝ] Y) (i j : I) :
    ((coord b c.toBasis L)ᵀ * coord b c.toBasis M) i j =
      ⟪L (b i),M (b j)⟫ := by
  rw [Matrix.mul_apply,← c.sum_inner_mul_inner (L (b i)) (M (b j))]
  apply Finset.sum_congr rfl
  intro k _
  rw [Matrix.transpose_apply,coord_inner,coord_inner,real_inner_comm (L (b i))]

variable [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X]
    [MeasurableSpace Y] [BorelSpace Y] [FiniteDimensional ℝ Y]

omit [FiniteDimensional ℝ X] [BorelSpace Y] in
theorem measurable_field (c : Basis J ℝ Y) {f : X → Y} {g : Y → Idx J p → ℝ}
    (hf : Measurable f) (hg : Measurable g) : Measurable (pullField b c f g) :=
  measurable_pullVector b c (measurable_fderiv ℝ f) (hg.comp hf)

omit [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] in
theorem continuous_pullVector (c : Basis J ℝ Y) :
    Continuous (fun z : (X →L[ℝ] Y) × (Idx J p → ℝ) => pullVector b c z.1 z.2) := by
  apply continuous_pi
  intro i
  simp only [pullVector,Matrix.mulVec,dotProduct,Matrix.transpose_apply]
  apply continuous_finsetSum
  intro j _
  have hh : Continuous (fun L : X →L[ℝ] Y => lift p (coord b c L) j i) :=
    ((continuous_matrix fun k l => coord_cont b c k l).matrix_submatrix
      (pick j) (pick i)).matrix_det
  exact (hh.comp continuous_fst).mul ((continuous_apply j).comp continuous_snd)

end Compound
end Paper
end
