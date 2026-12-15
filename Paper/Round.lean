module

public import Paper.JohnInvariant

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

/-! ## A uniformly bounded representative for each candidate -/

open Metric John
variable {N : ℕ} [NeZero N] {U : Rotation X N}

theorem real_image (μ : Measure X) [μ.IsAddHaarMeasure] (e : X ≃L[ℝ] X) (D : Set X) :
    μ.real (e '' D) = |LinearMap.det (e : Endo X)| * μ.real D := by
  rw [measureReal_def,μ.addHaar_image_continuousLinearEquiv,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _),measureReal_def]

omit [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X] in
theorem Rotation.Invariant.image (h : U.Invariant D) (e : X ≃L[ℝ] X)
    (he : ∀ i x, e (U.move i x) = U.move i (e x)) : U.Invariant (e '' D) := by
  intro i
  rw [image_image]
  simp_rw [← he]
  rw [← image_image,h i]

theorem Candidate.image (h : Candidate U K L) (e : X ≃L[ℝ] X)
    (he : ∀ i x, e (U.move i x) = U.move i (e x)) :
    Candidate U (e '' K) (e '' L) :=
  ⟨(image_window e h.left.compact h.left.convex h.windows.1.zero).toSolid,
    (image_window e h.right.compact h.right.convex h.windows.2.zero).toSolid,
    h.invL.image e he,h.invR.image e he⟩

def radius (X : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] :=
  root (Module.finrank ℝ X) (volume.real (ballRef X))⁻¹ * (Module.finrank ℝ X : ℝ)

theorem round_map (hd : d ≠ 0) (h : Window D) (hu : U.Invariant D) (hv : volume.real D = 1) :
    ∃ f : X ≃L[ℝ] X, (∀ i x, f (U.move i x) = U.move i (f x)) ∧
      (∀ S : Set X, volume.real (f '' S) = volume.real S) ∧
      f '' D ⊆ closedBall (0:X) (radius X) := by
  obtain ⟨e,hp,_,_,he,hi,ho⟩ := John.equivariant h hu (Nat.pos_of_ne_zero hd)
  let t := LinearMap.det (e : Endo X)
  let r := root d t
  have hr : 0 < r := root_pos d hp
  let f := e.symm.trans (LinearEquiv.smulOfNeZero ℝ X r hr.ne').toContinuousLinearEquiv
  have hf (x : X) : f x = r • e.symm x := rfl
  refine ⟨f,?_,?_,?_⟩
  · intro i x
    rw [hf,hf,map_smul]
    congr 1
    apply e.injective
    rw [he,e.apply_symm_apply,e.apply_symm_apply]
  · intro S
    have him : f '' S = r • (e.symm '' S) := by
      rw [← image_smul,image_image]; rfl
    have hd' : LinearMap.det (e.symm : Endo X) = (LinearMap.det (e : Endo X))⁻¹ :=
      LinearEquiv.det_coe_symm e.toLinearEquiv
    rw [him,scaled_volume volume _ hr.le,real_image,hd',
      abs_inv,abs_of_pos hp,show r^d = LinearMap.det (e : Endo X) from root_pow hd hp.le,← mul_assoc,mul_inv_cancel₀ hp.ne',one_mul]
  have hb : 0 < volume.real (ballRef X) := ball_window.pos volume
  have ht : t ≤ (volume.real (ballRef X))⁻¹ := by
    have hle := (measureReal_mono hi h.compact.measure_lt_top.ne).trans_eq hv
    rw [real_image,abs_of_pos hp] at hle
    rwa [← one_div,le_div_iff₀ hb]
  rintro _ ⟨y,hy,rfl⟩
  obtain ⟨_,⟨x,hx,rfl⟩,rfl⟩ := ho hy
  rw [mem_closedBall_zero_iff,hf]
  change ‖r • e.symm ((d:ℝ) • e x)‖ ≤ _
  rw [map_smul,e.symm_apply_apply,norm_smul,Real.norm_of_nonneg hr.le,norm_smul,
    Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact mul_le_mul (root_mono _ hp.le ht)
    (mul_le_of_le_one_right (Nat.cast_nonneg _) (mem_closedBall_zero_iff.mp hx))
    (by positivity) (root_pos _ (inv_pos.mpr hb)).le

theorem Candidate.round (hd : d ≠ 0) (h : Candidate U K L) (s : ℝ) :
    ∃ P Q : Set X, Candidate U P Q ∧ volume.real (P+Q) = 1 ∧
      ratio volume s P Q = ratio volume s K L ∧
      P ⊆ closedBall (0:X) (radius X) ∧ Q ⊆ closedBall (0:X) (radius X) := by
  obtain ⟨P,Q,hc,hv,hr⟩ := h.normalize hd s
  obtain ⟨f,he,hm,hs⟩ := round_map hd (hc.windows.1.add hc.windows.2) (hc.invL.sum hc.invR) hv
  refine ⟨_,_,hc.image f he,?_,?_,(image_mono hc.subsets.1).trans hs,
    (image_mono hc.subsets.2).trans hs⟩
  · rwa [← image_add,hm]
  rw [← hr,ratio,ratio,← image_add,← image_inter f.injective,hm,hm,hm,hm]

end Paper
end
