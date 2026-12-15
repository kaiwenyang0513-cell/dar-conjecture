module

public import Paper.NormalJet

@[expose] public section

open Set Matrix Module Filter Topology
noncomputable section
namespace Paper
namespace Bochner
open Compound
variable {I J : Type*} [LinearOrder I] [LinearOrder J] [Fintype I] [Fintype J]
    {p : ℕ} {i j k : I} {A B C R : Matrix I I ℝ}

open DeRham
open scoped ContDiff
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

open scoped Matrix.Norms.Operator MatrixOrder
variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {x v : X} {f g : X → Y} {u w : Y} {c : X → ℝ} {r : ℝ}

/-! ## The ambient Hessian of a convex defining function -/

theorem convex_second (hc : ConvexOn ℝ univ c) (h : ContDiffAt ℝ ∞ c x) (v : X) :
    0 ≤ fderiv ℝ (fderiv ℝ c) x v v := by
  let l := fun s : ℝ => x + s • v
  have he : l 0 = x := by simp [l]
  have hd (s) : HasDerivAt l v s := by
    simpa only [one_smul] using ((hasDerivAt_id' s).smul_const v).const_add x
  have hu : ConvexOn ℝ univ (c ∘ l) := by
    refine ⟨convex_univ,fun y _ z _ a b ha hb hab => ?_⟩
    have hl : l (a • y + b • z) = a • l y + b • l z := by
      simp only [l,smul_add,add_smul,smul_smul,smul_eq_mul]
      rw [add_add_add_comm,← add_smul a b x,hab,one_smul]
    rw [Function.comp_apply,hl]
    exact hc.2 (mem_univ _) (mem_univ _) ha hb hab
  have hm (s : ℝ) (hh : DifferentiableAt ℝ c (l s)) :
      HasDerivAt (c ∘ l) (fderiv ℝ c (l s) v) s :=
    hh.hasFDerivAt.comp_hasDerivAt s (hd s)
  have ht : ContDiffAt ℝ 1 c (l 0) := he.symm ▸ h.of_le (by simp)
  have hh := ((h.fderiv_right (m:=1) (by simp)).differentiableAt one_ne_zero).hasFDerivAt
  have hn : HasFDerivAt (fderiv ℝ c) (fderiv ℝ (fderiv ℝ c) x) (l 0) := by rwa [he]
  have hl := (hn.comp_hasDerivAt 0 (hd 0)).clm_apply (hasDerivAt_const (0:ℝ) v)
  rw [map_zero,add_zero] at hl
  apply ge_of_tendsto hl.tendsto_slope_zero_right
  filter_upwards [self_mem_nhdsWithin,
    (((hd 0).continuousAt.eventually (ht.eventually (by simp))).filter_mono nhdsWithin_le_nhds)]
      with s hs hs'
  have h₁ := hu.le_slope_of_hasDerivAt (mem_univ _) (mem_univ _) hs
    (hm _ (ht.differentiableAt one_ne_zero))
  have h₂ := hu.slope_le_of_hasDerivAt (mem_univ _) (mem_univ _) hs
    (hm _ (hs'.differentiableAt one_ne_zero))
  rw [zero_add,smul_eq_mul]
  exact mul_nonneg (inv_nonneg.mpr (le_of_lt hs)) (sub_nonneg.mpr (h₁.trans h₂))

def secondMatrix (c : X → ℝ) (x : X) (u : I → X) : Matrix I I ℝ :=
  Matrix.of fun i j => fderiv ℝ (fderiv ℝ c) x (u j) (u i)

omit [LinearOrder I] in
theorem second_eval (c : X → ℝ) (x : X) (u : I → X) (v : I → ℝ) :
    eval (secondMatrix c x u) v =
      fderiv ℝ (fderiv ℝ c) x (∑ i, v i • u i) (∑ i, v i • u i) := by
  simp only [eval,secondMatrix,Matrix.of_apply,mulVec,dotProduct,map_sum,map_smul,
    _root_.sum_apply,_root_.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

omit [LinearOrder I] in
theorem second_psd (hc : ConvexOn ℝ univ c) (h : ContDiffAt ℝ ∞ c x) (u : I → X) :
    (secondMatrix c x u).PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · rw [isHermitian_iff_isSymm]
    ext i j
    exact h.isSymmSndFDerivAt (by simp) _ _
  intro v
  rw [star_trivial]
  exact (convex_second hc h _).trans_eq (second_eval c x u v).symm

end Bochner
end Paper
end
