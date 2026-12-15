module

public import Paper.Ellipsoid
public import Mathlib.Analysis.InnerProductSpace.Spectrum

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

open Metric
namespace John
omit [MeasurableSpace X] [BorelSpace X]

/-! ## Principal axes and stretching in one direction -/

open Finset
variable {ι : Type*} [Fintype ι]

section basis
omit [FiniteDimensional ℝ X]

def axes (b : OrthonormalBasis ι ℝ X) (a : ι → ℝ) : Endo X :=
  b.toBasis.constr ℝ (fun i => a i • b i)

theorem axes_apply (b : OrthonormalBasis ι ℝ X) (a : ι → ℝ) (i : ι) :
    axes b a (b i) = a i • b i :=
  b.toBasis.constr_basis ℝ (fun j => a j • b j) i

theorem det_diag (b : OrthonormalBasis ι ℝ X) (a : ι → ℝ) (T : Endo X)
    (h : ∀ i, T (b i) = a i • b i) :
    LinearMap.det T = ∏ i, a i := by
  classical
  have he : LinearMap.toMatrix b.toBasis b.toBasis T = Matrix.diagonal a := by
    ext i j
    rw [LinearMap.toMatrix_apply,Matrix.diagonal_apply]
    change b.toBasis.repr (T (b j)) i = _
    rw [h,map_smul,show b.toBasis.repr (b j) = Finsupp.single j 1 from b.toBasis.repr_self j,
      Finsupp.smul_apply,Finsupp.single_apply,smul_eq_mul]
    by_cases h : i = j
    · simp [h]
    simp [h,Ne.symm h]
  rw [← LinearMap.det_toMatrix b.toBasis,he,Matrix.det_diagonal]

theorem det_axes (b : OrthonormalBasis ι ℝ X) (a : ι → ℝ) :
    LinearMap.det (axes b a) = ∏ i, a i := det_diag b a _ (axes_apply b a)

theorem axes_symmetric (b : OrthonormalBasis ι ℝ X) (a : ι → ℝ) :
    (axes b a).IsSymmetric := by
  have h (i j : ι) : ⟪axes b a (b i),b j⟫ = ⟪b i,axes b a (b j)⟫ := by
    rw [axes_apply,axes_apply,real_inner_smul_left,real_inner_smul_right]
    by_cases he : i=j
    · rw [he]
    rw [b.orthonormal.inner_eq_zero he,mul_zero,mul_zero]
  intro x y
  rw [← b.sum_repr x,← b.sum_repr y]
  simp_rw [map_sum,map_smul,sum_inner,inner_sum,real_inner_smul_left,
    real_inner_smul_right,h]

def stretch (u : X) (p q : ℝ) : Endo X :=
  q • LinearMap.id + (p-q) • (innerSL ℝ u).toLinearMap.smulRight u

theorem stretch_apply (u : X) (p q : ℝ) (x : X) :
    stretch u p q x = q • x + ((p-q)*⟪u,x⟫) • u := by
  simp only [stretch,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.smulRight_apply,
    LinearMap.id_apply,ContinuousLinearMap.coe_coe,innerSL_apply_apply,smul_smul]

theorem det_stretch_aux (b : OrthonormalBasis ι ℝ X) (i : ι) (p q : ℝ) :
    LinearMap.det (stretch (b i) p q) = p*q^(d-1) := by
  classical
  let a := fun j : ι => if j=i then p else q
  have he (j : ι) : stretch (b i) p q (b j) = a j • b j := by
    rw [stretch_apply]
    by_cases hj : j=i
    · subst j
      rw [real_inner_self_eq_norm_sq,b.norm_eq_one,one_pow,mul_one,← add_smul,
        add_sub_cancel,show a i = p by simp [a]]
    rw [b.orthonormal.inner_eq_zero (Ne.symm hj),mul_zero,zero_smul,add_zero,
      show a j = q by simp [a,hj]]
  rw [det_diag _ _ _ he,← mul_prod_erase _ a (mem_univ i)]
  have he' : (∏ j ∈ univ.erase i, a j) = ∏ _j ∈ univ.erase i, q :=
    prod_congr rfl fun j hj => ite_eq_right (mem_erase.mp hj).1
  rw [he',prod_const,card_erase_of_mem (mem_univ i),card_univ,← Module.finrank_eq_card_basis b.toBasis,
    show a i = p by simp [a]]

end basis

theorem det_stretch {u : X} (hu : ‖u‖ = 1) (p q : ℝ) :
    LinearMap.det (stretch u p q) = p*q^(d-1) := by
  have ho : Orthonormal ℝ ((↑) : ({u} : Set X) → X) := by
    constructor
    · intro x
      rwa [show x.val = u from x.property]
    intro i j hij
    exact (hij (Subsingleton.elim _ _)).elim
  obtain ⟨w,b,hw,hb⟩ := ho.exists_orthonormalBasis_extension
  let i : w := ⟨u,hw (mem_singleton u)⟩
  have he : b i = u := by rw [hb]
  rw [← he]
  exact det_stretch_aux b i p q

theorem det_adjoint (A : Endo X) : LinearMap.det (LinearMap.adjoint A) = LinearMap.det A := by
  let b := stdOrthonormalBasis ℝ X
  rw [← LinearMap.det_toMatrix b.toBasis,LinearMap.toMatrix_adjoint,
    Matrix.det_conjTranspose,LinearMap.det_toMatrix,star_trivial]

end John

end Paper
end
