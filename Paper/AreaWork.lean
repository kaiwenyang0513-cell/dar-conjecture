module

public import Paper.SphericalMeasures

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

open ConvexVol.Radial Metric SupportSets CutFamily Sections
namespace Area
variable [Nontrivial X] {u x y z : X} {t s a b c r : ℝ}

open Equality
variable {φ : X → ℝ} {σ τ : Measure X}

variable [IsFiniteMeasure σ] [IsFiniteMeasure τ]

/-! ## Translation invariance and coercivity of the integrated support -/

omit [Nontrivial X]

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
theorem translate_solid (hd : Solid D) (x : X) : Solid (x +ᵥ D) :=
  ⟨hd.compact.vadd _,hd.convex.vadd _,by rw [interior_vadd]; exact hd.full.vadd_set⟩

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
theorem translate_height (hd : Solid D) (x u : X) :
    ht (x +ᵥ D) u = ⟪u,x⟫ + ht D u := by
  obtain ⟨y,hy,he⟩ := hd.attains u
  obtain ⟨z,hz,hg⟩ := (translate_solid hd x).attains u
  obtain ⟨w,hw,rfl⟩ := mem_vadd_set.mp hz
  have hh := (translate_solid hd x).le u (vadd_mem_vadd_set hy)
  simp only [vadd_eq_add,inner_add_right,he] at hg hh
  exact (hg.symm.trans_le (add_le_add_right (hd.le u hw) _)).antisymm hh

theorem work_translate (hs : OnSphere σ) (hb : Balanced σ) (hd : Solid D) (x : X) :
    work σ (x +ᵥ D) = work σ D := by
  unfold work
  simp_rw [translate_height hd]
  rw [integral_add (hs.int (show Continuous fun u => ⟪u,x⟫ from continuous_id.inner continuous_const)) (hs.int hd.continuous),
    hb x,zero_add]

omit [FiniteDimensional ℝ X] [IsFiniteMeasure σ] [BorelSpace X] in
theorem work_scale (σ : Measure X) (hd : Solid D) (ha : 0 ≤ a) :
    work σ (a • D) = a * work σ D := by
  unfold work
  simp_rw [Face.height_scale hd ha,integral_const_mul]

theorem work_aligned (hs : OnSphere σ) (hb : Balanced σ) (hd : Solid D) :
    work σ (align volume D) = work σ D :=
  work_translate hs hb hd _

omit [FiniteDimensional ℝ X] [BorelSpace X] [IsFiniteMeasure σ] in
theorem width_lower (hw : Width σ c) (x : X) :
    c * ‖x‖ ≤ brightness σ x := by
  by_cases hx : x = 0
  · simp [hx,brightness,Frame.cosine]
  let e := ‖x‖⁻¹ • x
  have he : ‖e‖ = 1 := norm_smul_inv_norm (𝕜:=ℝ) hx
  have hh (u) : Frame.cosine x u = Frame.cosine e u * ‖x‖ := by
    conv_lhs => rw [← show ‖x‖ • e = x from smul_inv_smul₀ (norm_ne_zero_iff.mpr hx) x]
    rw [Frame.cosine,Frame.cosine,real_inner_smul_right,mul_comm _ ‖x‖,
      mul_max_of_nonneg _ _ (norm_nonneg _),mul_zero]
  apply (mul_le_mul_of_nonneg_right (hw _ he) (norm_nonneg x)).trans_eq
  simp only [brightness,hh,integral_mul_const]

theorem work_lower (hs : OnSphere σ) (hw : Width σ c) (hd : Window D) (hx : x ∈ D) :
    c * ‖x‖ ≤ work σ D := by
  refine (width_lower hw x).trans ?_
  exact integral_mono (hs.int (show Continuous (Frame.cosine x) from
    continuous_const.max (continuous_id.inner continuous_const))) (hs.int hd.continuous)
    (fun u => max_le (ht_nonneg hd _) (hd.le u hx))

theorem work_bound (hs : OnSphere σ) (hc : 0 < c) (hw : Width σ c)
    (hd : Window D) (hh : work σ D ≤ a) : D ⊆ closedBall (0:X) (a/c) := by
  intro x hx
  rw [mem_closedBall_zero_iff,le_div_iff₀ hc,mul_comm]
  exact (work_lower hs hw hd hx).trans hh

end Area

end Paper
end
