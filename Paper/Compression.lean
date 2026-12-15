module

public import Paper.HessianMix

@[expose] public section

open Set Matrix Module Filter Topology
noncomputable section
namespace Paper
namespace Compound

open scoped MatrixOrder

variable {I J : Type*} [Fintype I] [Fintype J] {A B : Matrix I I ℝ}

/-! ## Coordinates on the common image

The injection N need not be orthogonal. A fixed left inverse M gives
positive definite coordinates M A Mᵀ, with the congruence by Nᵀ
recovering the original semidefinite form. -/

theorem coordinates (A : Matrix I I ℝ) :
    ∃ (r : ℕ) (N : Matrix I (Fin r) ℝ) (M : Matrix (Fin r) I ℝ),
      M * N = 1 ∧ Set.range A.mulVec = Set.range N.mulVec := by
  classical
  let W := LinearMap.range A.mulVecLin
  let r := finrank ℝ W
  let e : (Fin r → ℝ) ≃ₗ[ℝ] W := (Module.finBasis ℝ W).equivFun.symm
  let f := W.subtype.comp e.toLinearMap
  have hf : Function.Injective f := W.subtype_injective.comp e.injective
  obtain ⟨g,hg⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  refine ⟨r,LinearMap.toMatrix' f,LinearMap.toMatrix' g,?_,?_⟩
  · rw [← LinearMap.toMatrix'_comp,hg,LinearMap.toMatrix'_id]
  · ext x
    constructor
    · intro hx
      refine ⟨e.symm ⟨x,hx⟩,?_⟩
      rw [LinearMap.toMatrix'_mulVec]
      change ↑(e (e.symm _)) = x
      rw [LinearEquiv.apply_symm_apply]
    · rintro ⟨y,rfl⟩
      rw [LinearMap.toMatrix'_mulVec]
      exact (e y).property

variable [DecidableEq J] {N : Matrix I J ℝ} {M : Matrix J I ℝ}

theorem recover (h : M*N = 1) (ha : A.IsHermitian)
    (hr : Set.range A.mulVec ⊆ Set.range N.mulVec) : N * (M*A*Mᵀ) * Nᵀ = A := by
  have he : N * M * A = A := by
    apply Matrix.mulVec_injective
    funext x
    obtain ⟨y,hy⟩ := hr (mem_range_self x)
    rw [← mulVec_mulVec,← hy,mulVec_mulVec,Matrix.mul_assoc,h,Matrix.mul_one]
  have ht := congrArg Matrix.transpose he
  rw [transpose_mul,transpose_mul,ha.isSymm.eq] at ht
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,he,Matrix.mul_assoc,ht]

theorem compressed_pd (h : M*N = 1) (ha : A.PosSemidef)
    (hr : Set.range N.mulVec ⊆ Set.range A.mulVec) : (M*A*Mᵀ).PosDef := by
  have hc := congr_psd ha Mᵀ
  rw [transpose_transpose] at hc
  apply PosDef.of_dotProduct_mulVec_pos hc.isHermitian
  intro y hy
  refine (hc.dotProduct_mulVec_nonneg y).lt_of_ne ?_
  intro he
  rw [star_trivial] at he
  have hh : eval (Mᵀᵀ*A*Mᵀ) y = 0 := by rw [transpose_transpose]; exact he.symm
  rw [eval_congr,eval] at hh
  have hk : A *ᵥ Mᵀ *ᵥ y = 0 := ha.dotProduct_mulVec_zero_iff.mp (by rwa [star_trivial])
  obtain ⟨x,hx⟩ := hr (mem_range_self y)
  apply hy
  apply dotProduct_self_eq_zero.mp
  calc
    y ⬝ᵥ y = y ⬝ᵥ M *ᵥ N *ᵥ y := by rw [mulVec_mulVec,h,one_mulVec]
    _ = (Mᵀ *ᵥ y) ⬝ᵥ A *ᵥ x := by rw [hx,dotProduct_mulVec,mulVec_transpose]
    _ = 0 := by rw [swap ha.isHermitian,hk,zero_dotProduct]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E}

theorem Mixing.compress (ho : IsOpen S) (hn : S.Nonempty) {D : E → Matrix I I ℝ}
    (hd : ∀ x ∈ S, (D x).PosSemidef) (h : Mixing S D) :
    ∃ (r : ℕ) (N : Matrix I (Fin r) ℝ) (M : Matrix (Fin r) I ℝ),
      M * N = 1 ∧ Mixing S (fun x => M * D x * Mᵀ) ∧
      ∀ x ∈ S, (M * D x * Mᵀ).PosDef ∧ N * (M * D x * Mᵀ) * Nᵀ = D x := by
  obtain ⟨z,hz⟩ := hn
  obtain ⟨r,N,M,hm,hr⟩ := coordinates (D z)
  refine ⟨r,N,M,hm,?_,?_⟩
  · intro x hx y hy a b ha hb hab
    simpa only [transpose_transpose] using (h hx hy ha hb hab).congr Mᵀ
  · intro x hx
    have he := (h.common ho hd hx hz).trans hr
    exact ⟨compressed_pd hm (hd x hx) he.symm.subset,
      recover hm (hd x hx).isHermitian he.subset⟩

end Compound
end Paper
end
