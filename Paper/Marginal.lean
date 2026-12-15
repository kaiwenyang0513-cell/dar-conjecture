module

public import Paper.Density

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

open WithLp
namespace SectionSpace
variable {N : ℕ} [NeZero N]

/-! ## The normalized sum of N independent tilted points -/

theorem marginal (N : ℕ) [NeZero N] (hd : Window D) {f : X → ℝ} (hf : Continuous f) :
    Integrable (fun y => q N D y * f y) volume ∧
    (∫ x : Slots X N, joint D x * f (normalized X N x)) = ∫ y, q N D y * f y := by
  let F := fun x : Slots X N => joint D x * f (normalized X N x)
  have hi : Integrable F volume :=
    joint_int hd (hf.comp (normalized X N).continuous_of_finiteDimensional)
  have he (y : X) :
      (∫ z : E X N, F (z.val + lift N y)) = q N D y * f y := by
    simp only [F,normalized_add,integral_mul_const,density_formula N hd]
  have h := section_formula hi
  simp_rw [he] at h
  refine ⟨?_,h⟩
  let e := splitMeasurable X N
  have hp : MeasurePreserving e volume volume := product_preserving X N
  have hg : Integrable (F ∘ e) ((volume : Measure (E X N)).prod volume) :=
    (hp.integrable_comp_emb e.measurableEmbedding).mpr hi
  simp_rw [← he]
  exact hg.integral_prod_right

theorem probability (N : ℕ) [NeZero N] (hd : Window D) :
    Integrable (q N D) volume ∧ (∫ y, q N D y) = 1 := by
  have h := marginal N hd (continuous_const (y:=(1:ℝ)))
  simp only [mul_one,joint_mass N hd] at h
  exact ⟨h.1,h.2.symm⟩

theorem barycenter (N : ℕ) [NeZero N] (hd : Window D) (v : X) :
    Integrable (fun y => q N D y * ⟪v,y⟫) volume ∧ (∫ y, q N D y * ⟪v,y⟫) = 0 := by
  have h := marginal N hd (show Continuous (fun y => ⟪v,y⟫) from continuous_const.inner continuous_id)
  exact ⟨h.1,h.2.symm.trans (joint_mean N hd v)⟩

theorem centered (N : ℕ) [NeZero N] (hd : Window D) (v : X →L[ℝ] ℝ) :
    Integrable (fun y => q N D y * v y) volume ∧ (∫ y, q N D y * v y) = 0 := by
  have h := barycenter N hd ((InnerProductSpace.toDual ℝ X).symm v)
  simp_rw [InnerProductSpace.toDual_symm_apply] at h
  exact h

end SectionSpace

end Paper
end
