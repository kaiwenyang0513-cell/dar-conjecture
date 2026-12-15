module

public import Paper.LawBounds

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

namespace Equality
open Scalar Real
variable {s r t : ℝ} {f g : X → ℝ} {P Q : Set X}

open Area
variable [Nontrivial X] {φ : X → ℝ} {A : Set X}

/-! ## The derivative along a Minkowski segment -/

def zroot (D : Set X) := root d (psi volume D)
def blend (K L : Set X) (t : ℝ) := (1-t) • K + t • L

omit [Nontrivial X] in
theorem zroot_pos (hd : Window D) : 0 < zroot D := root_pos _ (psi_pos volume hd)

theorem zroot_scale (D : Set X) (hr : 0 < r) : zroot (r • D) = r*zroot D := by
  rw [zroot,zroot,Tilt.scale volume _ hr,root_mul d (by positivity) (Tilt.nonneg _ _),
    pow_root (Module.finrank_pos (R:=ℝ) (M:=X)).ne' hr.le]

theorem zroot_power (hd : Window D) : zroot D ^ d = psi volume D :=
  root_pow (Module.finrank_pos (R:=ℝ) (M:=X)).ne' (psi_pos volume hd).le

theorem superadd (b : TheoremB) (hk : Window K) (hl : Window L) :
    zroot K + zroot L ≤ zroot (K+L) :=
  weighted_bm volume hk hl (optimized b (Module.finrank_pos (R:=ℝ) (M:=X)).ne' hk hl)

section
omit [MeasurableSpace X] [BorelSpace X]

omit [Nontrivial X] [FiniteDimensional ℝ X] in
theorem blend_zero (K : Set X) (hl : L.Nonempty) : blend K L 0 = K := by
  rw [blend,sub_zero,one_smul,zero_smul_set hl,add_zero]

omit [Nontrivial X] [FiniteDimensional ℝ X] in
theorem blend_one (hk : K.Nonempty) (L : Set X) : blend K L 1 = L := by
  rw [blend,sub_self,one_smul,zero_smul_set hk,zero_add]

omit [Nontrivial X] [FiniteDimensional ℝ X] in
theorem blend_window (hk : Window K) (hl : Window L) (ht : t ∈ Icc (0:ℝ) 1) :
    Window (blend K L t) := by
  rcases ht.1.eq_or_lt with h|h
  · rwa [← h,blend_zero K hl.ne]
  rcases ht.2.eq_or_lt with h'|h'
  · rwa [h',blend_one hk.ne]
  exact (hk.smul (sub_pos.mpr h')).add (hl.smul h)

omit [Nontrivial X] [FiniteDimensional ℝ X] in
theorem blend_height (hk : Window K) (hl : Window L) (hv : t ∈ Icc (0:ℝ) 1) (u : X) :
    ht (blend K L t) u = (1-t)*ht K u + t*ht L u :=
  congrFun (((represents_solid hk.toSolid).scale (sub_nonneg.mpr hv.2)).sum
    ((represents_solid hl.toSolid).scale hv.1)).height u

theorem cut_blend (hk : Window K) (hl : Window L) (hv : t ∈ Icc (0:ℝ) 1) :
    ((Test.direction (ht K - ht L) (hk.continuous.sub hl.continuous)).cut hk).perturb t =
      blend K L t := by
  ext x
  rw [Test.cut_iff,← (Test.zeroTest X).body (blend_window hk hl hv)]
  constructor
  · intro h u
    change ⟪u.val,x⟫ ≤ ht (blend K L t) u.val
    rw [blend_height hk hl hv]
    have he : ⟪u.val,x⟫ + t*(ht K u.val - ht L u.val) ≤ ht K u.val :=
      h u.val (mem_sphere_zero_iff_norm.mp u.property)
    linarith
  intro h u hu
  have he : ⟪u,x⟫ ≤ ht (blend K L t) u := h ⟨u,mem_sphere_zero_iff_norm.mpr hu⟩
  rw [blend_height hk hl hv] at he
  change ⟪u,x⟫ + t*(ht K u - ht L u) ≤ ht K u
  linarith

end

theorem blend_log (hk : Window K) (hl : Window L) :
    HasDerivWithinAt (fun t => log (psi volume (blend K L t)))
      ((∫ u, ht L u ∂normalLaw K) - d) (Ici 0) 0 := by
  have h := normal_deriv hk (hk.continuous.sub hl.continuous)
  simp only [Pi.sub_apply,integral_sub (normal_int hk hk.continuous)
    (normal_int hk hl.continuous),normalization hk,neg_sub] at h
  apply h.congr_of_eventuallyEq_of_mem _ (show (0:ℝ) ∈ Ici 0 from le_rfl)
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (ge_mem_nhds (zero_lt_one : (0:ℝ)<1))] with t ht hb
  rw [cut_blend hk hl ⟨ht,hb⟩]

theorem blend_deriv (hk : Window K) (hl : Window L) :
    HasDerivWithinAt (fun t => zroot (blend K L t))
      (zroot K * (((∫ u, ht L u ∂normalLaw K) - d) * (d:ℝ)⁻¹)) (Ici 0) 0 := by
  have h := ((blend_log hk hl).mul_const (d:ℝ)⁻¹).exp
  rw [blend_zero K hl.ne,← rpow_def_of_pos (psi_pos volume hk)] at h
  apply h.congr_of_eventuallyEq_of_mem _ (show (0:ℝ) ∈ Ici 0 from le_rfl)
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (ge_mem_nhds (zero_lt_one : (0:ℝ)<1))] with t ht hb
  exact rpow_def_of_pos (psi_pos volume (blend_window hk hl ⟨ht,hb⟩)) _

end Equality

end Paper
end
