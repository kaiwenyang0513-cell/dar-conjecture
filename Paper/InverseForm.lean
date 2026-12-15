module

public import Paper.Forms

@[expose] public section

open Set Matrix Module Filter Topology
noncomputable section
namespace Paper
namespace Compound

open scoped MatrixOrder

variable {I J : Type*} [Fintype I] [Fintype J] {A B : Matrix I I ℝ}

/-! ## The extended inverse quadratic form (§§5, 6, 8)

We work with its epigraph. Thus an infinite value is represented by
the absence of any finite upper bound. No inverse is taken at a
singular matrix. -/

def Bound (A : Matrix I I ℝ) (z : I → ℝ) (c : ℝ) : Prop :=
  ∀ x : I → ℝ, 2 * (z ⬝ᵥ x) - eval A x ≤ c

theorem swap (ha : A.IsHermitian) (x y : I → ℝ) :
    x ⬝ᵥ A *ᵥ y = (A *ᵥ x) ⬝ᵥ y := by
  rw [dotProduct_mulVec,← mulVec_transpose,ha.isSymm.eq]

theorem bound_eval (ha : A.PosSemidef) (y : I → ℝ) : Bound A (A *ᵥ y) (eval A y) := by
  intro x
  have h := eval_nonneg ha (x-y)
  rw [eval,mulVec_sub,sub_dotProduct,dotProduct_sub,dotProduct_sub,
    dotProduct_comm x (A *ᵥ y),swap ha.isHermitian y x] at h
  unfold eval
  linarith

theorem bound_iff (ha : A.PosSemidef) {y : I → ℝ} {c : ℝ} :
    Bound A (A *ᵥ y) c ↔ eval A y ≤ c := by
  constructor
  · intro h
    have hn := h y
    rw [dotProduct_comm,← eval] at hn
    linarith
  · exact fun h x => (bound_eval ha y x).trans h

theorem Bound.kernel {z : I → ℝ} {c : ℝ} (h : Bound A z c) {x : I → ℝ}
    (hx : A *ᵥ x = 0) : z ⬝ᵥ x = 0 := by
  by_contra hn
  have he := h (((c+1)/(z ⬝ᵥ x)) • x)
  rw [eval,mulVec_smul,hx,smul_zero,dotProduct_zero,sub_zero,dotProduct_smul,
    smul_eq_mul,div_mul_cancel₀ _ hn] at he
  have hc := h 0
  simp only [dotProduct_zero,eval,mulVec_zero,mul_zero,sub_zero] at hc
  linarith

theorem Bound.range {z : I → ℝ} {c : ℝ} (h : Bound A z c) (ha : A.IsHermitian) :
    z ∈ Set.range A.mulVec := by
  classical
  have hk : dotProductEquiv ℝ I z ∈ (LinearMap.ker A.mulVecLin).dualAnnihilator :=
    (Submodule.mem_dualAnnihilator _).mpr (fun _ hx => h.kernel hx)
  rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker] at hk
  obtain ⟨f,hf⟩ := hk
  obtain ⟨y,rfl⟩ := (dotProductEquiv ℝ I).surjective f
  refine ⟨y,dotProduct_eq _ _ fun x => ?_⟩
  rw [← swap ha]
  exact DFunLike.congr_fun hf x

theorem finite_iff (ha : A.PosSemidef) (z : I → ℝ) :
    (∃ c, Bound A z c) ↔ z ∈ Set.range A.mulVec := by
  constructor
  · rintro ⟨c,hc⟩
    exact hc.range ha.isHermitian
  · rintro ⟨y,rfl⟩
    exact ⟨_,bound_eval ha y⟩

theorem le_of_eval (ha : A.IsHermitian) (hb : B.IsHermitian)
    (h : ∀ x, eval A x ≤ eval B x) : A ≤ B := by
  apply Matrix.le_iff.mpr
  apply PosSemidef.of_dotProduct_mulVec_nonneg (hb.sub ha)
  intro x
  rw [star_trivial,Matrix.sub_mulVec,dotProduct_sub]
  exact sub_nonneg.mpr (h x)

variable [DecidableEq I]

theorem cancel_inv_vec (ha : IsUnit A) (x : I → ℝ) : A *ᵥ A⁻¹ *ᵥ x = x := by
  rw [mulVec_mulVec,unit_right ha,one_mulVec]

theorem bound_pd_iff (ha : A.PosDef) {z : I → ℝ} {c : ℝ} :
    Bound A z c ↔ eval A⁻¹ z ≤ c := by
  have h := bound_iff ha.posSemidef (y := A⁻¹ *ᵥ z) (c := c)
  rw [eval,cancel_inv_vec ha.isUnit,dotProduct_comm] at h
  exact h

theorem inv_antitone (ha : A.PosDef) (hb : B.PosDef) (h : A ≤ B) : B⁻¹ ≤ A⁻¹ := by
  apply le_of_eval hb.isHermitian.inv ha.isHermitian.inv
  intro z
  apply (bound_pd_iff hb).mp
  have hx : Bound A z (eval A⁻¹ z) := (bound_pd_iff ha).mpr le_rfl
  exact fun x => (sub_le_sub_left (eval_mono h x) _).trans (hx x)

end Compound
end Paper
end
