module

public import Paper.PolarShape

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

open Metric
namespace John
omit [MeasurableSpace X] [BorelSpace X]

/-! ## Equality in the determinant comparison and uniqueness of the center -/

open Finset
variable {c : X} {A : Endo X}

omit [FiniteDimensional ℝ X] in
theorem component_bounds {u x : X} (hu : ‖u‖ = 1) (hx : ‖x‖ ≤ 1) :
    -1 ≤ ⟪u,x⟫ ∧ ⟪u,x⟫ ≤ 1 :=
  abs_le.mp ((abs_real_inner_le_norm u x).trans (by rwa [hu,one_mul]))

theorem Position.center (h : Position D) (hc : Fits D c LinearMap.id) : c = 0 := by
  by_contra hn
  let u := ‖c‖⁻¹ • c
  have hu : ‖u‖ = 1 := norm_smul_inv_norm (𝕜:=ℝ) hn
  have hr := norm_pos_iff.mpr hn
  have he : ‖c‖ • u = c := smul_inv_smul₀ hr.ne' _
  have hf : Fits D ((1/2:ℝ) • c) (stretch u (1+‖c‖/2) 1) := by
    intro x hx
    let t := (1+⟪u,x⟫)/2
    obtain ⟨hl,hr'⟩ := component_bounds hu hx
    have ht : t ∈ Icc (0:ℝ) 1 := by unfold t;constructor <;> linarith
    have hv := h.convex (h.ball x hx) (hc x hx) (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _)
    rw [LinearMap.id_apply] at hv
    rw [stretch_apply,one_smul,show (1+‖c‖/2-1)*⟪u,x⟫ = (⟪u,x⟫/2) * ‖c‖ by ring,
      mul_smul,he]
    convert hv using 1
    unfold t
    module
  have hle := h.maximal _ _ hf
  rw [det_stretch hu,one_pow,mul_one,abs_of_pos (by positivity)] at hle
  linarith

omit [FiniteDimensional ℝ X] in
theorem Position.midpoint (h : Position D) (hf : Fits D c A) :
    Fits D ((1/2:ℝ) • c) ((1/2:ℝ) • (LinearMap.id + A)) := by
  intro x hx
  have hm := h.convex (h.ball x hx) (hf x hx)
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  rw [LinearMap.smul_apply,LinearMap.add_apply,LinearMap.id_apply]
  convert hm using 1
  module

omit [FiniteDimensional ℝ X] in
theorem Position.rigid {ι : Type*} [Fintype ι] (h : Position D)
    {b : OrthonormalBasis ι ℝ X} {a : ι → ℝ} (ha : ∀ i, 0 < a i)
    (hf : Fits D c (axes b a)) (hd : LinearMap.det (axes b a) = 1) :
    axes b a = LinearMap.id := by
  let g := fun i => (1+a i)/2
  have hm := h.maximal _ _ (h.midpoint hf)
  have he (i) : ((1/2:ℝ) • (LinearMap.id + axes b a) : Endo X) (b i) = g i • b i := by
    rw [LinearMap.smul_apply,LinearMap.add_apply,LinearMap.id_apply,axes_apply]
    unfold g
    module
  rw [det_diag b g _ he] at hm
  rw [det_axes] at hd
  have hle : (∏ i, g i)^2 ≤ 1 := by nlinarith [abs_nonneg (∏ i, g i),sq_abs (∏ i, g i)]
  apply b.toBasis.ext
  intro i
  change axes b a (b i) = b i
  suffices hi : a i = 1 by rw [axes_apply,hi,one_smul]
  by_contra hne
  have hlt : (∏ i, a i) < ∏ i, (g i)^2 := by
    refine prod_lt_prod₀ (fun j _ => ha j) ?_ ⟨i,mem_univ i,?_⟩
    · intro j _
      unfold g
      nlinarith [sq_nonneg (1-a j)]
    unfold g
    nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hne)]
  rw [hd,Finset.prod_pow] at hlt
  exact hlt.not_ge hle

theorem Position.unique (h : Position D) (hf : Fits D c A) (hd : |LinearMap.det A| = 1) :
    c = 0 ∧ A '' ballRef X = ballRef X := by
  obtain ⟨b,a,hp,he,hi⟩ := polar (A:=A) (abs_pos.mp (zero_lt_one.trans_eq hd.symm))
  have hfit := fits_of_image hf hi.subset
  have haxes := h.rigid hp hfit (he.trans hd)
  rw [haxes] at hfit hi
  exact ⟨h.center hfit,hi.symm.trans (Set.image_id _)⟩

theorem Optimal.unique (hd : Convex ℝ D) (h : Optimal D c A) {y : X} {T : Endo X}
    (hf : Fits D y T) (he : |LinearMap.det T| = |LinearMap.det A|) :
    y = c ∧ T '' ballRef X = A '' ballRef X := by
  let e := invertible h.det
  let z := e.symm (y-c)
  let F := e.symm.toLinearMap.comp T
  have h' : ∀ x, A (e.symm x) = x := by
    intro x
    exact (invertible_apply h.det (e.symm x)).symm.trans (e.apply_symm_apply x)
  have hz : Fits (pull D c A) z F := by
    intro x hx
    change c + A (e.symm (y-c) + e.symm (T x)) ∈ D
    rw [map_add,h',h',← add_assoc,add_sub_cancel]
    exact hf x hx
  have he' : |LinearMap.det F| = 1 := by
    unfold F
    rw [LinearMap.det_comp,abs_mul,LinearEquiv.det_coe_symm,abs_inv,he]
    have hh : e.toLinearMap = A := invertible_map h.det
    rw [hh,inv_mul_cancel₀ (abs_pos.mpr h.det).ne']
  obtain ⟨hz',he''⟩ := (h.position hd).unique hz he'
  constructor
  · apply sub_eq_zero.mp
    rw [← e.apply_symm_apply (y-c),show e.symm (y-c) = 0 from hz',map_zero]
  calc
    _ = A '' (F '' ballRef X) := by
      rw [image_image]
      exact congrArg (· '' ballRef X) (funext fun x => (h' (T x)).symm)
    _ = _ := by rw [he'']

end John

end Paper
end
