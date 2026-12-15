module

public import Paper.InverseForm

@[expose] public section

open Set Matrix Module Filter Topology
noncomputable section
namespace Paper
namespace Compound

open scoped MatrixOrder

variable {I J : Type*} [Fintype I] [Fintype J] {A B : Matrix I I ℝ}

/-! ## Hessian mixing, common image and inverse concavity (§5) -/

variable {C : Matrix I I ℝ} {a b : ℝ}

def Mix (A B C : Matrix I I ℝ) (a b : ℝ) : Prop :=
  ∀ x y, eval C (a • x + b • y) ≤ a * eval A x + b * eval B y

theorem Mix.inverse (h : Mix A B C a b) {c : ℝ} {z : I → ℝ}
    (hz : Bound C z c) (x y : I → ℝ) :
    a * (2 * (z ⬝ᵥ x) - eval A x) + b * (2 * (z ⬝ᵥ y) - eval B y) ≤ c := by
  have hn := hz (a • x + b • y)
  rw [dotProduct_add,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul] at hn
  linarith only [h x y,hn]

theorem Mix.range_sub (h : Mix A B C a b) (ha : 0 < a)
    (hA : A.IsHermitian) (hC : C.PosSemidef) :
    Set.range C.mulVec ⊆ Set.range A.mulVec := by
  intro z hz
  obtain ⟨c,hc⟩ := (finite_iff hC z).mpr hz
  have h' : Bound A z (c/a) := by
    intro x
    apply (le_div_iff₀' ha).mpr
    simpa only [eval,mulVec_zero,dotProduct_zero,mul_zero,sub_zero,add_zero] using
      h.inverse hc x 0
  exact h'.range hA

theorem Mix.congr (h : Mix A B C a b) (M : Matrix I J ℝ) :
    Mix (Mᵀ*A*M) (Mᵀ*B*M) (Mᵀ*C*M) a b := by
  intro x y
  rw [eval_congr,eval_congr,eval_congr,mulVec_add,mulVec_smul,mulVec_smul]
  exact h _ _

theorem eval_sum (A B : Matrix I I ℝ) (a b : ℝ) (x : I → ℝ) :
    eval (a • A + b • B) x = a * eval A x + b * eval B x := by
  rw [eval,eval,eval,Matrix.add_mulVec,smul_mulVec,smul_mulVec,
    dotProduct_add,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul]

theorem Mix.inv_concave [DecidableEq I] (h : Mix A B C a b) (hA : A.PosDef)
    (hB : B.PosDef) (hC : C.PosDef) : a • A⁻¹ + b • B⁻¹ ≤ C⁻¹ := by
  apply le_of_eval ((hA.isHermitian.inv.smul (IsSelfAdjoint.all a)).add
    (hB.isHermitian.inv.smul (IsSelfAdjoint.all b))) hC.isHermitian.inv
  intro z
  have hb : Bound C z (eval C⁻¹ z) := (bound_pd_iff hC).mpr le_rfl
  have hi := h.inverse hb (A⁻¹ *ᵥ z) (B⁻¹ *ᵥ z)
  rw [eval,eval,cancel_inv_vec hA.isUnit,cancel_inv_vec hB.isUnit,
    dotProduct_comm (A⁻¹ *ᵥ z),dotProduct_comm (B⁻¹ *ᵥ z)] at hi
  rw [eval_sum,eval,eval]
  linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E}

/-- Extend the segment from any prescribed x beyond the interior point z. -/
theorem extend_inside (ho : IsOpen S) {z : E} (hz : z ∈ S) (x : E) :
    ∃ y ∈ S, ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ a+b=1 ∧ a • x + b • y = z := by
  let f (t : ℝ) := (1-t)⁻¹ • (z-t • x)
  have hf : ContinuousAt f 0 := by unfold f; fun_prop (disch := norm_num)
  have hm : ∀ᶠ t in 𝓝[>] (0:ℝ), f t ∈ S :=
    mem_nhdsWithin_of_mem_nhds (hf.preimage_mem_nhds (ho.mem_nhds (by simpa [f] using hz)))
  obtain ⟨t,ht,h₀,h₁⟩ := (hm.and (show ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioo 0 1 from
    Ioo_mem_nhdsGT zero_lt_one)).exists
  refine ⟨f t,ht,t,1-t,h₀,sub_pos.mpr h₁,by ring,?_⟩
  rw [show f t = _ from rfl,smul_inv_smul₀ (sub_pos.mpr h₁).ne',add_sub_cancel]

def Mixing (S : Set E) (A : E → Matrix I I ℝ) : Prop :=
  ∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, y ∈ S → ∀ ⦃a b : ℝ⦄, 0 < a → 0 < b → a+b=1 →
    Mix (A x) (A y) (A (a • x + b • y)) a b

theorem Mixing.common (ho : IsOpen S) {D : E → Matrix I I ℝ}
    (hd : ∀ x ∈ S, (D x).PosSemidef) (h : Mixing S D)
    {x z : E} (hx : x ∈ S) (hz : z ∈ S) :
    Set.range (D x).mulVec = Set.range (D z).mulVec := by
  suffices ∀ u ∈ S, ∀ v ∈ S, Set.range (D u).mulVec ⊆ Set.range (D v).mulVec from
    Subset.antisymm (this x hx z hz) (this z hz x hx)
  intro u hu v hv
  obtain ⟨y,hy,a,b,ha,hb,hab,he⟩ := extend_inside ho hu v
  have hm := h hv hy ha hb hab
  rw [he] at hm
  exact hm.range_sub ha (hd v hv).isHermitian (hd u hu)

end Compound
end Paper
end
