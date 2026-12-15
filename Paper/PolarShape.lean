module

public import Paper.Axes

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

/-! ## Replacing a nonsingular matrix by the positive square root of A A* -/

open LinearMap

variable {A B : Endo X}

theorem adjoint_ne_zero (ha : LinearMap.det A ≠ 0) : LinearMap.det (adjoint A) ≠ 0 := by
  rw [det_adjoint]; exact ha

theorem image_mono_of_square (ha : LinearMap.det A ≠ 0)
    (he : A.comp (adjoint A) = B.comp (adjoint B)) :
    A '' ballRef X ⊆ B '' ballRef X := by
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨u,hu⟩ := (invertible (adjoint_ne_zero ha)).surjective x
  rw [invertible_apply] at hu
  subst x
  have h := DFunLike.congr_fun he u
  simp only [comp_apply] at h
  have hn : ‖adjoint B u‖^2 = ‖adjoint A u‖^2 := by
    rw [← real_inner_self_eq_norm_sq,adjoint_inner_left,← h,← adjoint_inner_left,
      real_inner_self_eq_norm_sq]
  exact ⟨adjoint B u,mem_closedBall_zero_iff.mpr
    ((le_of_sq_le_sq hn.le (norm_nonneg _)).trans (mem_closedBall_zero_iff.mp hx)),h.symm⟩

theorem gram_symmetric (A : Endo X) : (A.comp (adjoint A)).IsSymmetric := by
  intro x y
  rw [comp_apply,comp_apply,← adjoint_inner_right,adjoint_inner_left]

theorem axes_adjoint {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ X)
    (a : ι → ℝ) : adjoint (axes b a) = axes b a := by
  ext x
  apply ext_inner_right ℝ
  intro y
  rw [adjoint_inner_left,axes_symmetric]

set_option maxHeartbeats 520000 in
theorem principal (ha : LinearMap.det A ≠ 0) :
    ∃ (b : OrthonormalBasis (Fin d) ℝ X) (a : Fin d → ℝ), (∀ i, 0 < a i) ∧
      (axes b a).comp (axes b a) = A.comp (adjoint A) := by
  let h := gram_symmetric A
  let b := h.eigenvectorBasis rfl
  let l := h.eigenvalues rfl
  have he (i : Fin d) : A (adjoint A (b i)) = l i • b i := h.apply_eigenvectorBasis rfl i
  have hp (i : Fin d) : 0 < l i := by
    have hn : adjoint A (b i) ≠ 0 := by
      intro hz
      have hi := (invertible (adjoint_ne_zero ha)).injective
        (show invertible (adjoint_ne_zero ha) (b i) = invertible (adjoint_ne_zero ha) 0 by
          rw [map_zero,invertible_apply,hz])
      simpa [hi] using b.norm_eq_one i
    have hq : ‖adjoint A (b i)‖^2 = l i := by
      rw [← real_inner_self_eq_norm_sq,adjoint_inner_left,he,real_inner_smul_right,
        real_inner_self_eq_norm_sq,b.norm_eq_one,one_pow,mul_one]
    exact hq ▸ pow_pos (norm_pos_iff.mpr hn) 2
  refine ⟨b,fun i => Real.sqrt (l i),fun i => Real.sqrt_pos_of_pos (hp i),?_⟩
  apply b.toBasis.ext
  intro i
  change axes b _ (axes b _ (b i)) = A (adjoint A (b i))
  rw [axes_apply,map_smul,axes_apply,smul_smul,Real.mul_self_sqrt (hp i).le,he]

theorem polar (ha : LinearMap.det A ≠ 0) :
    ∃ (b : OrthonormalBasis (Fin d) ℝ X) (a : Fin d → ℝ), (∀ i, 0 < a i) ∧
      LinearMap.det (axes b a) = |LinearMap.det A| ∧ axes b a '' ballRef X = A '' ballRef X := by
  obtain ⟨b,a,hp,he⟩ := principal ha
  have hn : 0 < LinearMap.det (axes b a) := by
    rw [det_axes]
    exact Finset.prod_pos fun i _ => hp i
  have hs := congrArg LinearMap.det he
  rw [det_comp,det_comp,det_adjoint,← sq,← sq,← sq_abs (LinearMap.det A)] at hs
  have h : (axes b a).comp (adjoint (axes b a)) = A.comp (adjoint A) := by
    rw [axes_adjoint,he]
  exact ⟨b,a,hp,(sq_eq_sq₀ hn.le (abs_nonneg _)).mp hs,
    Subset.antisymm (image_mono_of_square hn.ne' h) (image_mono_of_square ha h.symm)⟩

omit [FiniteDimensional ℝ X] in
theorem fits_of_image {c : X} (h : Fits D c A) (he : B '' ballRef X ⊆ A '' ballRef X) :
    Fits D c B := by
  intro x hx
  obtain ⟨u,hu,heq⟩ := he ⟨x,mem_closedBall_zero_iff.mpr hx,rfl⟩
  rw [← heq]
  exact h u (mem_closedBall_zero_iff.mp hu)

theorem positive_optimal (hd : Window D) :
    ∃ (c : X) (b : OrthonormalBasis (Fin d) ℝ X) (a : Fin d → ℝ),
      (∀ i, 0 < a i) ∧ Optimal D c (axes b a) := by
  obtain ⟨c,A,h⟩ := exists_optimal hd
  obtain ⟨b,a,hp,hdet,he⟩ := polar h.det
  refine ⟨c,b,a,hp,fits_of_image h.fits he.subset,?_,?_⟩
  · rw [hdet]
    exact (abs_pos.mpr h.det).ne'
  intro y T hy
  rw [hdet,abs_abs]
  exact h.maximal y T hy

end John

end Paper
end
