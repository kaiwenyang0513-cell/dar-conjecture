module

public import Paper.UniformTangent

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

namespace Collar
open Metric ConvexVol.Radial
open scoped ContDiff
variable {N : ℕ} [NeZero N] {U : Rotation X N} {x y c : X} {r a b ε : ℝ}
    {S : Set X} {f : X → ℝ}
omit [MeasurableSpace X] [BorelSpace X]

omit [FiniteDimensional ℝ X]

/-! ## Pushing the centres of an invariant cover inside -/

theorem unit (hx : x ≠ 0) : ‖‖x‖⁻¹ • x‖ = 1 := by
  rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_norm,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

theorem distance (hx : x ≠ 0) : dist x (‖x‖⁻¹ • x) = |‖x‖ - 1| := by
  have hh : x - ‖x‖⁻¹ • x = (‖x‖-1) • (‖x‖⁻¹ • x) := by
    rw [sub_smul,one_smul,smul_inv_smul₀ (norm_ne_zero_iff.mpr hx)]
  rw [dist_eq_norm,hh,norm_smul,Real.norm_eq_abs,unit hx,mul_one]

def Regular (f : X → ℝ) :=
  (∀ x : X, ‖x‖ = 1 → ContDiffAt ℝ 1 f x) ∧
  (∀ x : X, ‖x‖ = 1 → f x = 0 → ∃ v : X, 0 < fderiv ℝ f x v) ∧
  (∀ x : X, x ≠ 0 → f (‖x‖⁻¹ • x) = f x)

def patch (f : X → ℝ) := {x | ‖x‖ = 1 ∧ 0 ≤ f x}
def Deep (f : X → ℝ) (a r : ℝ) (x : X) :=
  ∃ c : X, ‖c‖ = 1 ∧ a*r ≤ f c ∧ dist x c < r/2

theorem deep_of_near (h : Regular f) (hx : ‖x‖ = 1) (hr : r < 1)
    (hy : dist x y < r/4) (hf : a*r ≤ f y) : Deep f a r x := by
  have hn : y ≠ 0 := by
    rintro rfl
    rw [dist_zero_right,hx] at hy
    linarith
  refine ⟨_,unit hn,(h.2.2 y hn).symm ▸ hf, (dist_triangle _ y _).trans_lt ?_⟩
  rw [distance hn,← hx]
  have ht := abs_norm_sub_norm_le y x
  rw [← dist_eq_norm,dist_comm] at ht
  linarith

theorem small_vector (h : Regular f) (hx : ‖x‖ = 1) (he : f x = 0) :
    ∃ v : X, ‖v‖ < 1/4 ∧ 0 < fderiv ℝ f x v := by
  obtain ⟨v,hv⟩ := h.2.1 x hx he
  have hp : 0 < ‖v‖ := norm_pos_iff.mpr fun ht => by simp [ht] at hv
  refine ⟨(8*‖v‖)⁻¹ • v,?_,?_⟩
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),inv_mul_eq_div,
      div_lt_iff₀ (by positivity)]
    linarith
  rw [map_smul,smul_eq_mul]
  positivity

theorem inside (h : Regular f) (hx : x ∈ patch f) :
    ∀ᶠ z : X × ℝ × ℝ in 𝓝 x ×ˢ (𝓝[>] 0 ×ˢ 𝓝[>] 0),
      z.1 ∈ patch f → Deep f z.2.1 z.2.2 z.1 := by
  let F := 𝓝 x ×ˢ (𝓝[>] (0:ℝ) ×ˢ 𝓝[>] (0:ℝ))
  have hx' : Tendsto (fun z : X × ℝ × ℝ => z.1) F (𝓝 x) := tendsto_fst
  have ha : Tendsto (fun z : X × ℝ × ℝ => z.2.1) F (𝓝 0) :=
    (tendsto_fst.comp tendsto_snd).mono_right nhdsWithin_le_nhds
  have hr : Tendsto (fun z : X × ℝ × ℝ => z.2.2) F (𝓝[>] 0) := tendsto_snd.comp tendsto_snd
  have hr' := hr.mono_right nhdsWithin_le_nhds
  have hr₀ : ∀ᶠ z in F, 0 < z.2.2 := hr.eventually self_mem_nhdsWithin
  have hf := h.1 x hx.1
  rcases hx.2.eq_or_lt with he|he
  · obtain ⟨v,hv,hp⟩ := small_vector h hx.1 he.symm
    let L := fderiv ℝ f x
    have ht : Tendsto (fun z : X × ℝ × ℝ => z.1 + z.2.2 • v) F (𝓝 x) := by
      simpa only [zero_smul,add_zero] using hx'.add (hr'.smul (tendsto_const_nhds (x:=v)))
    have hl := (hf.hasStrictFDerivAt one_ne_zero).isLittleO.def (show 0 < L v by exact hp)
    filter_upwards [hr₀,hr'.eventually (gt_mem_nhds zero_lt_one),
      ha.eventually (gt_mem_nhds (show 0 < L v/2 by exact half_pos hp)),
      (ht.prodMk_nhds hx').eventually hl] with z hz hz' hz'' hu hy
    have hh : dist z.1 (z.1 + z.2.2 • v) < z.2.2/4 := by
      rw [dist_comm,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hz]
      nlinarith
    refine deep_of_near h hy.1 hz' hh ?_
    change ‖f (z.1 + z.2.2 • v) - f z.1 - L (z.1 + z.2.2 • v - z.1)‖ ≤
      L v * ‖z.1 + z.2.2 • v - z.1‖ at hu
    rw [add_sub_cancel_left,map_smul,smul_eq_mul,Real.norm_eq_abs,norm_smul,Real.norm_eq_abs,
      abs_of_pos hz] at hu
    have hl' := mul_lt_mul_of_pos_left hv (mul_pos (show 0 < L v from hp) hz)
    nlinarith [(abs_le.mp hu).1,hy.2,mul_lt_mul_of_pos_right hz'' hz]
  have ht := (ha.mul hr').eventually_lt (hf.continuousAt.tendsto.comp hx') (by simpa using he)
  filter_upwards [ht,hr₀] with z hz hu hy
  exact ⟨_,hy.1,hz.le,by rw [dist_self]; positivity⟩

theorem centers (h : Regular f) (hs : IsCompact (patch f)) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ x ∈ patch f, Deep f a r x := by
  have hh := tube (l:=𝓝[>] (0:ℝ) ×ˢ 𝓝[>] (0:ℝ))
    (P:=fun x z => x ∈ patch f → Deep f z.1 z.2 x) hs (fun _ => inside h)
  obtain ⟨A,hA,B,hB,hi⟩ := Filter.mem_prod_iff.mp hh
  obtain ⟨a,ha,ha'⟩ := (eventually_mem_set.mpr hA |>.and
    (self_mem_nhdsWithin (s:=Ioi (0:ℝ)) (a:=0))).exists
  refine ⟨a,ha',?_⟩
  filter_upwards [hB] with r hr x hx
  exact hi (a:=(a,r)) ⟨ha,hr⟩ x hx hx

end Collar
end Paper
end
