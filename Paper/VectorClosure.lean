module

public import Paper.CommonForm

@[expose] public section

open MeasureTheory Set Filter Topology ConvexVol
open scoped Pointwise RealInnerProductSpace ENNReal symmDiff
noncomputable section
namespace Paper
open ConvexVol.Caps ConvexVol.Tilt ConvexVol.Sharp

namespace Quadratic

open WithLp
variable {X I : Type*} [MeasurableSpace X] {μ : Measure X} [Fintype I]
    {a b : ℕ → X → I → ℝ} {f g : X → I → ℝ} {C : ℝ} {φ : ℕ → ℕ}

/-! ## Hilbert space closure of a convex class of coefficient fields -/

theorem vector_affine (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (r s : ℝ)
    (h : MemLp (r • f + s • g) 2 μ) :
    vector (r • f + s • g) h = r • vector f hf + s • vector g hg := by
  unfold vector
  rw [← MemLp.toLp_const_smul,← MemLp.toLp_const_smul,← MemLp.toLp_add]
  apply Lp.ext
  refine (euclid_mem h).coeFn_toLp.trans (EventuallyEq.trans ?_
    (((euclid_mem hf).const_smul r).add ((euclid_mem hg).const_smul s)).coeFn_toLp.symm)
  filter_upwards with x
  simp only [Function.comp_apply,Pi.add_apply,Pi.smul_apply,map_add,map_smul]

theorem vector_close (hf : MemLp f 2 μ) (ha : ∀ n, MemLp (a n) 2 μ)
    (he : Tendsto (fun n => vector (a n) (ha n)) atTop (𝓝 (vector f hf))) :
    Small μ (fun n => f - a n) := by
  let C := ‖(euclid I).symm.toContinuousLinearMap‖
  have ht := (tendsto_iff_dist_tendsto_zero.mp he).pow 2
  rw [zero_pow two_ne_zero] at ht
  refine ⟨fun n => hf.sub (ha n),tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds (show Tendsto (fun n => C^2 *
      dist (vector (a n) (ha n)) (vector f hf)^2) atTop (𝓝 0) from
        by simpa using ht.const_mul (C^2)) (fun _ => pos _ _) ?_⟩
  intro n
  dsimp only
  rw [dist_comm,vector,vector,toLp_dist,Real.sq_sqrt (pos _ _)]
  apply size_mono ((euclid_mem hf).sub (euclid_mem (ha n)))
  filter_upwards with x
  have h := (euclid I).symm.toContinuousLinearMap.le_opNorm
    ((euclid I) (f x) - (euclid I) (a n x))
  rw [ContinuousLinearEquiv.coe_coe,map_sub,ContinuousLinearEquiv.symm_apply_apply,
    ContinuousLinearEquiv.symm_apply_apply] at h
  exact h

theorem test_closure {U : Set (X → I → ℝ)} (hc : Convex ℝ U)
    (hu : ∀ g ∈ U, MemLp g 2 μ) (hf : MemLp f 2 μ)
    (ht : ∀ g : X → I → ℝ, Measurable g → MemLp g 2 μ → ∀ r : ℝ,
      (∀ b ∈ U, (∫ x, b x ⬝ᵥ g x ∂μ) ≤ r) → (∫ x, f x ⬝ᵥ g x ∂μ) ≤ r) :
    ∃ a : ℕ → X → I → ℝ, (∀ n, a n ∈ U) ∧ Small μ (fun n => f - a n) := by
  let S := {v : Lp (EuclideanSpace ℝ I) 2 μ | ∃ b, ∃ hb : b ∈ U, vector b (hu b hb) = v}
  have hs : Convex ℝ S := by
    rintro _ ⟨b,hb,rfl⟩ _ ⟨c,hc',rfl⟩ r s hr hs he
    exact ⟨_,hc hb hc' hr hs he,vector_affine (hu b hb) (hu c hc') r s _⟩
  have hh : vector f hf ∈ closure S := by
    by_contra hn
    obtain ⟨L,r,hl,hr⟩ := geometric_hahn_banach_closed_point hs.closure isClosed_closure hn
    obtain ⟨g,hg,hg',he⟩ := represent ((InnerProductSpace.toDual ℝ _).symm L)
    have eq (b : X → I → ℝ) (hb : MemLp b 2 μ) :
        (∫ x, b x ⬝ᵥ g x ∂μ) = L (vector b hb) := by
      rw [← inner_vector hb hg',he,real_inner_comm,InnerProductSpace.toDual_symm_apply]
    apply hr.not_ge
    rw [← eq]
    apply ht g hg hg'
    intro b hb
    rw [eq b (hu b hb)]
    exact (hl _ (subset_closure (show vector b (hu b hb) ∈ S from ⟨b,hb,rfl⟩))).le
  obtain ⟨v,hv,ht'⟩ := mem_closure_iff_seq_limit.mp hh
  choose a ha he using hv
  refine ⟨a,ha,vector_close hf (fun i => hu _ (ha i)) ?_⟩
  exact ht'.congr (fun i => (he i).symm)

end Quadratic
end Paper
end
