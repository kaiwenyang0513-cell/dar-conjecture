module

public import Paper.TangentCenters
public import Paper.RoundedSections
public import Paper.SolidNormals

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

namespace Sections
open ConvexVol.Radial Metric SupportSets CutFamily
variable {P Q R : Set X} {s γ ε η a b α β r : ℝ} {N : ℕ} [NeZero N] {U : Rotation X N}
    {u x y z : X}

open WithLp Module
variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
    {b₀ c₀ z₀ : Y} {v : X} {t : ℝ}

namespace Tilted
open ContinuousLinearMap
variable {F : X →L[ℝ] Y} {G : Y →ₗᵢ[ℝ] X}
omit [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]

/-! ## A ball summand in the tilted projection

The right inverse is isometric. The estimate below gives the uniform
inscribed tangent balls of the projected ellipsoid directly. -/

omit [FiniteDimensional ℝ X] in
theorem image_solid (hd : Solid D) (h : Function.Surjective F) : Solid (F '' D) :=
  ⟨hd.compact.image F.continuous,hd.convex.linear_image F.toLinearMap,
    (hd.full.image F).mono ((F.toLinearMap.isOpenMap_of_finiteDimensional h).image_interior_subset D)⟩

theorem adjoint_ne (h : ∀ w, F (G w) = w) (hu : ‖b₀‖ = 1) :
    adjoint F b₀ ≠ 0 := by
  intro he
  have hx := F.adjoint_inner_left (G b₀) b₀
  simp [h,he,hu] at hx

theorem tangent_bound (h : ∀ w, F (G w) = w) (hu : ‖b₀‖ = 1)
    (ha : 0 < a) (hr : 0 < r) (hr' : r ≤ a / ‖adjoint F b₀‖) (hw : ‖c₀‖ ≤ r) :
    ‖a • (‖adjoint F b₀‖⁻¹ • adjoint F b₀) + G (c₀ - r • b₀)‖ ≤ a := by
  have hn : ‖‖adjoint F b₀‖⁻¹ • adjoint F b₀‖ = 1 := norm_smul_inv_norm (𝕜:=ℝ) (adjoint_ne h hu)
  have hp : ⟪b₀,c₀⟫ ≤ r := (real_inner_le_norm _ _).trans (by rwa [hu,one_mul])
  have ht := mul_le_mul_of_nonpos_right hr' (sub_nonpos.mpr hp)
  rw [div_eq_mul_inv] at ht
  apply (sq_le_sq₀ (norm_nonneg _) ha.le).mp
  rw [norm_add_sq_real,norm_smul,Real.norm_eq_abs,abs_of_pos ha,hn,mul_one,
    real_inner_smul_left,real_inner_smul_left,F.adjoint_inner_left,h,G.norm_map,norm_sub_sq_real,
    inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hu,norm_smul,
    Real.norm_eq_abs,abs_of_pos hr,hu,real_inner_smul_right,real_inner_comm b₀ c₀]
  nlinarith [(sq_le_sq₀ (norm_nonneg c₀) hr.le).mpr hw]

theorem supporting_lift (hd : Solid D) (hf : Solid (F '' D)) (hx : x ∈ D)
    (hw : F x ∈ face (F '' D) b₀) : x ∈ face D (adjoint F b₀) := by
  refine ⟨hx,(hd.le _ hx).antisymm ?_⟩
  obtain ⟨y,hy,he⟩ := hd.attains (adjoint F b₀)
  rw [← he,F.adjoint_inner_left,F.adjoint_inner_left,hw.2]
  exact hf.le _ (mem_image_of_mem _ hy)

variable [Nontrivial Y]

theorem round_image (hd : Rounded D) (h : ∀ w, F (G w) = w) : Rounded (F '' D) := by
  have hf := image_solid hd.toSolid (show Function.Surjective F from fun w => ⟨_,h w⟩)
  obtain ⟨a,ha,C,_,_,_,he⟩ := hd.padded
  let r := a / (‖adjoint F‖ + 1)
  have hr : 0 < r := by unfold r; positivity
  refine ⟨hf,r,padded_of_centers hf hr ?_⟩
  intro z hz
  obtain ⟨u,hu,hs⟩ := unit_support hf hz
  obtain ⟨x,hx,rfl⟩ := hs.1
  have hv := adjoint_ne h hu
  have ht := supporting_lift hd.toSolid hf hx hs
  let v := ‖adjoint F u‖⁻¹ • adjoint F u
  have hv' : ‖v‖ = 1 := norm_smul_inv_norm (𝕜:=ℝ) hv
  have hx' : x ∈ face D v := by
    rwa [show v = ‖adjoint F u‖⁻¹ • adjoint F u from rfl,
      Face.direction hd.toSolid (inv_pos.mpr (norm_pos_iff.mpr hv))]
  have hc := (Padded.center_support hd.toSolid ha he hv' hx').1
  have hu' : r ≤ a / ‖adjoint F u‖ := by
    apply div_le_div_of_nonneg_left ha.le (norm_pos_iff.mpr hv)
    exact ((adjoint F).le_opNorm u).trans (by rw [hu,mul_one]; linarith)
  refine ⟨F x - r • u,?_,?_⟩
  · intro w hw
    refine ⟨x + G (w - r • u),?_,by rw [map_add,h];abel⟩
    have hb : a • v + G (w - r • u) ∈ a • ballRef X :=
      (scaled_ball ha _).mpr (tangent_bound h hu ha hr hu' hw)
    rw [he]
    convert add_mem_add hb hc using 1
    abel
  rw [sub_sub_cancel,norm_smul,Real.norm_eq_abs,abs_of_pos hr,hu,mul_one]

end Tilted

end Sections
end Paper
end
