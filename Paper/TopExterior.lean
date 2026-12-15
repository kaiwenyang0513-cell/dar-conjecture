module

public import Paper.Hodge

@[expose] public section

open Set Matrix Module Filter Topology
noncomputable section
namespace Paper
namespace Compound

variable {I J K : Type*} [LinearOrder I] [LinearOrder J] [LinearOrder K]
    [Fintype I] [Fintype J] [Fintype K] {p : ℕ}

open scoped MatrixOrder

variable {q : ℕ} (h : p + q = Fintype.card I)

/-! ## Covariance of the complementary-degree pairing -/

theorem top_map (A : Matrix I I ℝ) (x : ⋀[ℝ]^(p+q) (I → ℝ)) :
    (standard I (p+q)).coord (topSlot h) (exteriorPower.map (p+q) A.toLin' x) =
      A.det * (standard I (p+q)).coord (topSlot h) x := by
  have he (i : Idx I (p+q)) : i = topSlot h :=
    Subtype.ext (Finset.eq_univ_of_card _ (by simp [h]))
  have hb : Function.Bijective (pick (topSlot h)) :=
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨(pick (topSlot h)).injective,by rw [Fintype.card_fin,h]⟩
  have hd : lift (p+q) A (topSlot h) (topSlot h) = A.det :=
    det_submatrix_equiv_self (Equiv.ofBijective _ hb) A
  rw [toMatrix,LinearMap.toMatrix_apply] at hd
  conv_lhs => rw [← (standard I (p+q)).sum_repr x]
  rw [map_sum,map_sum, Finset.sum_eq_single (topSlot h)]
  · rw [map_smul,map_smul,Basis.coord_apply,hd,Basis.coord_apply,smul_eq_mul,mul_comm]
  · exact fun i _ hi => (hi (he i)).elim
  · simp

theorem pairing_map (A : Matrix I I ℝ) (x : ⋀[ℝ]^p (I → ℝ)) (y : ⋀[ℝ]^q (I → ℝ)) :
    pairing h (exteriorPower.map p A.toLin' x) (exteriorPower.map q A.toLin' y) =
      A.det * pairing h x y := by
  have hw : exteriorPower.wedge ℝ (I → ℝ) p q (exteriorPower.map p A.toLin' x)
      (exteriorPower.map q A.toLin' y) =
        exteriorPower.map (p+q) A.toLin' (exteriorPower.wedge ℝ (I → ℝ) p q x y) := by
    apply Subtype.ext
    simp only [DirectSum.gMulLHom_apply_apply, SetLike.coe_gMul, exteriorPower.coe_map, map_mul]
  simp only [pairing, LinearMap.compr₂_apply, hw, top_map]

theorem hodge_mul (A : Matrix I I ℝ) :
    (lift q A)ᵀ * hodge h * lift p A = A.det • hodge h := by
  ext t s
  rw [Matrix.smul_apply, smul_eq_mul, hodge_entry, ← pairing_map]
  conv_rhs =>
    rw [← (standard I p).sum_repr (exteriorPower.map p A.toLin' (standard I p s)),
        ← (standard I q).sum_repr (exteriorPower.map q A.toLin' (standard I q t))]
  rw [Matrix.mul_apply, map_sum (pairing h), LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_apply,Finset.sum_mul,map_smul (pairing h),LinearMap.smul_apply,map_sum,
    smul_eq_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul,smul_eq_mul,Matrix.transpose_apply,hodge_entry,toMatrix,toMatrix,
    LinearMap.toMatrix_apply,LinearMap.toMatrix_apply]
  ring

end Compound
end Paper
end
