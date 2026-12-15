module

public import Paper.InverseForm
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp

@[expose] public section

open Set Matrix Module Filter Topology
noncomputable section
namespace Paper
namespace Compound

open scoped MatrixOrder

variable {I J : Type*} [Fintype I] [Fintype J] {A B : Matrix I I ℝ}

/-! ## The spatial and space-time block factorization on a fiber -/

variable {H : Matrix I J ℝ} {R : Matrix J I ℝ} {C : Matrix J J ℝ}

theorem fiber_factor [DecidableEq I] (hh : H*R = 1) (hc : C.IsHermitian)
    (hk : ∀ v, H *ᵥ v = 0 → C *ᵥ v = 0) : C = Hᵀ * (Rᵀ*C*R) * H := by
  have he : C*R*H = C := by
    apply Matrix.mulVec_injective
    funext v
    have hv := hk (R *ᵥ H *ᵥ v-v) (by
      rw [mulVec_sub,mulVec_mulVec,hh,one_mulVec,sub_self])
    rwa [mulVec_sub,sub_eq_zero,mulVec_mulVec,mulVec_mulVec] at hv
  have ht := congrArg Matrix.transpose he
  rw [transpose_mul,transpose_mul,hc.isSymm.eq] at ht
  rw [← Matrix.mul_assoc _ _ R,ht,he]

theorem flat_direction {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E → F} {D : E →L[ℝ] F}
    {x v : E} (hd : HasFDerivAt g D x) (he : ∀ᶠ t : ℝ in 𝓝 0, g (x+t • v) = g x) :
    D v = 0 := by
  have hl : HasDerivAt (fun t : ℝ => x+t • v) v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x
  have hh := hd.comp_hasDerivAt_of_eq 0 hl (by simp)
  exact hh.unique ((hasDerivAt_const _ (g x)).congr_of_eventuallyEq he)

theorem graph_factor [DecidableEq I] (hh : H*R = 1) (hc : C.IsHermitian)
    {g : (J → ℝ) → (J → ℝ)} {x : J → ℝ} {D : (J → ℝ) →L[ℝ] (J → ℝ)}
    (hd : HasFDerivAt g D x) (he : ∀ v, D v = C *ᵥ v)
    (hf : ∀ v, H *ᵥ v = 0 → ∀ᶠ t : ℝ in 𝓝 0, g (x+t • v) = g x) :
    C = Hᵀ * (Rᵀ*C*R) * H := by
  apply fiber_factor hh hc
  intro v hv
  exact (he v).symm.trans (flat_direction hd (hf v hv))

end Compound
end Paper
end
