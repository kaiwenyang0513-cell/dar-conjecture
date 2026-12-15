module

public import Paper.CommonFaces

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

open ConvexVol.Radial Metric SupportSets CutFamily

namespace DirectionsLemma

/-! ## Directions of segments and the span of a face

The small-segment property on a face is written in terms of its
symmetric difference body. Small displacements exist in every vector
of the span, by convexity.
-/

def tangent (D : Set X) (u : X) := Submodule.span ℝ (face D u - face D u)

def Clear (D : Set X) (v : X) : Prop :=
  ∀ u : X, ‖u‖ = 1 → v ∉ tangent D u

section
omit [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X]

theorem segment_span (hd : Convex ℝ D) (hne : D.Nonempty) {v : X}
    (hv : v ∈ Submodule.span ℝ (D-D)) :
    ∀ᶠ t : ℝ in 𝓝 0, t • v ∈ D-D := by
  have hc := hd.sub hd
  obtain ⟨a,ha⟩ := hne
  have hz : (0:X) ∈ D-D := mem_sub.mpr ⟨a,ha,a,ha,sub_self a⟩
  induction hv using Submodule.span_induction with
  | mem x hx =>
    filter_upwards [Ioo_mem_nhds (by norm_num : (-1:ℝ) < 0) zero_lt_one] with t ht
    rcases le_total 0 t with h|h
    · exact hc.smul_mem_of_zero_mem hz hx ⟨h,ht.2.le⟩
    have hh : -x ∈ D-D := by
      obtain ⟨y,hy,z,hz',rfl⟩ := mem_sub.mp hx
      exact mem_sub.mpr ⟨z,hz',y,hy,(neg_sub _ _).symm⟩
    simpa using hc.smul_mem_of_zero_mem hz hh
      (show -t ∈ Icc (0:ℝ) 1 from ⟨neg_nonneg.mpr h,by linarith [ht.1]⟩)
  | zero => exact Eventually.of_forall fun t => by rw [smul_zero];exact hz
  | add x y _ _ ih jh =>
    have ht : Tendsto (fun t : ℝ => 2*t) (𝓝 0) (𝓝 0) := by
      simpa using (show Continuous (fun t : ℝ => 2*t) by fun_prop).tendsto 0
    filter_upwards [ht.eventually (ih.and jh)] with t h
    convert hc h.1 h.2 (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num) using 1
    module
  | smul r x _ ih =>
    have ht : Tendsto (fun t : ℝ => t*r) (𝓝 0) (𝓝 0) := by
      simpa using (show Continuous (fun t : ℝ => t*r) by fun_prop).tendsto 0
    simpa only [smul_smul] using ht.eventually ih

theorem small (hd : Solid D) (u : X) {v : X} (h : v ∈ tangent D u) :
    ∀ᶠ t : ℝ in 𝓝 0, t • v ∈ face D u - face D u := by
  obtain ⟨x,hx,he⟩ := hd.attains u
  exact segment_span (Face.convex hd.convex u) ⟨x,hx,he⟩ h

theorem sub_mem {u x y : X} (hx : x ∈ face D u) (hy : y ∈ face D u) :
    x-y ∈ tangent D u := Submodule.subset_span (Set.sub_mem_sub hx hy)

theorem Clear.ne_zero [Nontrivial X] {v : X} (hv : Clear D v) : v ≠ 0 := by
  obtain ⟨w,hw⟩ := (show (sphere (0:X) 1).Nonempty from NormedSpace.sphere_nonempty.mpr zero_le_one)
  intro he
  exact hv w (mem_sphere_zero_iff_norm.mp hw) (he.symm ▸ (tangent D w).zero_mem)

theorem Clear.smul {v : X} (hv : Clear D v) {t : ℝ} (ht : t ≠ 0) : Clear D (t • v) := by
  intro u hu hm
  exact hv u hu (by simpa only [inv_smul_smul₀ ht] using (tangent D u).smul_mem t⁻¹ hm)

theorem small_segment (hd : Solid D) {v : X} (h : ¬Clear D v) :
    v ∈ ⋃ n : ℕ, ((n:ℝ)+1) • differences D D := by
  unfold Clear at h
  push Not at h
  obtain ⟨u,hu,hv⟩ := h
  have ht : Tendsto (fun n : ℕ => ((n:ℝ)+1)⁻¹) atTop (𝓝 0) := by
    simp_rw [← one_div]
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨n,hn⟩ := (ht.eventually (small hd u hv)).exists
  obtain ⟨x,hx,y,hy,he⟩ := mem_sub.mp hn
  exact mem_iUnion.mpr ⟨n,mem_smul_set.mpr ⟨_,⟨(x,y),⟨u,hu,hx,hy⟩,rfl⟩,by
    dsimp only;rw [he,smul_inv_smul₀ (by positivity)]⟩⟩

end

theorem almost_clear (μ : Measure X) [μ.IsAddHaarMeasure] (hd : Window D) :
    ∀ᵐ v ∂μ, Clear D v := by
  have h : μ (⋃ n : ℕ, ((n:ℝ)+1) • differences D D) = 0 := by
    apply measure_iUnion_null
    intro n
    rw [μ.addHaar_smul_of_nonneg (by positivity),null μ hd hd,mul_zero]
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp h] with v hv
  exact Classical.byContradiction (fun hh => hv (small_segment hd.toSolid hh))

end DirectionsLemma

end Paper
end
