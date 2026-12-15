module

public import Paper.TiltedArea
public import Paper.Summand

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

/-! ## Inward cuts at equality, without averaging the directions -/

open Test
variable [Nontrivial X] {F G H : Test X}

theorem Pair.inward (e : Pair s K L) (b : TheoremB)
    (hf : F.Nonneg) (hg : G.Nonneg) (hc : Compatible K L F G H) :
    s * areaTest (K+L) H.val ≤ areaTest K F.val + areaTest L G.val := by
  let A := (F.cut e.left).perturb
  let B := (G.cut e.right).perturb
  let S := (H.cut e.sum).perturb
  let T : ℝ → Set X := fun _ => K ∩ L
  have he := e.variation b Module.finrank_pos.ne' (A:=A) (B:=B) (S:=S) (T:=T)
    ((F.cut e.left).perturb_zero.trans (F.body e.left))
    ((G.cut e.right).perturb_zero.trans (G.body e.right))
    ((H.cut e.sum).perturb_zero.trans (H.body e.sum)) rfl
    (areaTest_deriv e.left F) (areaTest_deriv e.right G) (areaTest_deriv e.sum H)
    ((hasDerivAt_const (0:ℝ) (log (psi volume (K ∩ L)))).hasDerivWithinAt)
  have h : ∀ᶠ t in 𝓝[>] (0:ℝ), Window (A t) ∧ Window (B t) ∧ Window (S t) ∧ Window (T t) ∧
      A t+B t ⊆ S t ∧ A t ∩ B t ⊆ T t := by
    filter_upwards [F.eventual_window e.left,G.eventual_window e.right,
      H.eventual_window e.sum,self_mem_nhdsWithin] with t ha hb hs ht
    have hp := (show 0 < t from ht).le
    exact ⟨ha,hb,hs,e.inter,hc.inclusion e.left e.right hf hg hp,
      inter_subset_inter (hf.subset e.left hp) (hg.subset e.right hp)⟩
  linarith only [he h]

theorem areaTest_density (hd : Window D) (F : Test X) :
    areaTest D F.val = surface volume D (fun u x => density D x * F u x) := by
  rw [areaTest,div_eq_inv_mul,← surface_const_mul volume hd]
  simp only [density,div_eq_inv_mul,mul_assoc]

theorem weight_integrable (hd : Window D) (F : Test X) {w : X → ℝ} (hw : Continuous w) :
    BoundaryInt (unitNormals volume hd) (fun u x => w x * F u x) := by
  let N := unitNormals volume hd
  let u : X → Directions X := fun x => ⟨N.dir x,mem_sphere_zero_iff_norm.mpr (dir_unit N x)⟩
  have hu : Measurable u := N.meas.subtype_mk
  have hm : Measurable (fun x => F (N.dir x) (project D x)) :=
    F.cont.measurable.comp (hu.prodMk (measurable_project hd))
  obtain ⟨C,hC⟩ := F.bound hd.compact
  obtain ⟨W,hW⟩ := hd.compact.exists_bound_of_continuousOn hw.continuousOn
  refine boundary_int_of_bound N ((hw.measurable.comp (measurable_project hd)).mul hm).aemeasurable
    (C:=W*C) (Eventually.of_forall (fun x => ?_))
  have hp := project_mem hd x
  rw [norm_mul]
  exact mul_le_mul (hW _ hp) (hC _ (dir_unit N x) _ hp) (norm_nonneg _)
    ((norm_nonneg _).trans (hW _ hp))

theorem density_bounds (hd : Window D) :
    ∃ l u : ℝ, 0 < l ∧ 0 < u ∧ ∀ F : Test X, F.Nonneg →
      l*surface volume D F.val ≤ areaTest D F.val ∧ areaTest D F.val ≤ u*surface volume D F.val := by
  obtain ⟨x,_,hx⟩ := hd.compact.exists_isMinOn hd.ne (density_cont D).continuousOn
  obtain ⟨y,_,hy⟩ := hd.compact.exists_isMaxOn hd.ne (density_cont D).continuousOn
  refine ⟨_,_,density_pos hd x,density_pos hd y,fun F hf => ?_⟩
  rw [areaTest_density hd,← surface_const_mul volume hd,← surface_const_mul volume hd]
  have hi := weight_integrable hd F (density_cont D)
  constructor
  · exact surface_mono hd (weight_integrable hd F continuous_const) hi
      (fun v hv z hz => mul_le_mul_of_nonneg_right (hx hz) (hf v hv z))
  exact surface_mono hd hi (weight_integrable hd F continuous_const)
    (fun v hv z hz => mul_le_mul_of_nonneg_right (hy hz) (hf v hv z))

end Equality

end Paper
end
