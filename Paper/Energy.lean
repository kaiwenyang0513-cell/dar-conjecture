module

public import Paper.Correlation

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

namespace Energy

/-! ## Integrating the two squares in Proposition 2.1 -/

theorem inner_pair (hk : Solid K) (hl : Solid L) (x : X) :
    (∫ y in L, cross K L (x-y)) = ∫ u in K, cross L L (x-u) := by
  let := isFiniteMeasure_restrict.mpr (hk.compact.measure_lt_top (μ:=volume)).ne
  let := isFiniteMeasure_restrict.mpr (hl.compact.measure_lt_top (μ:=volume)).ne
  let F (y u : X) := mark L (u-(x-y))
  have hm : Measurable (Function.uncurry F) :=
    (measurable_const.indicator hl.compact.measurableSet).comp
      (measurable_snd.sub (measurable_const.sub measurable_fst))
  have hi : Integrable (Function.uncurry F) ((volume.restrict L).prod (volume.restrict K)) :=
    Integrable.of_bound hm.aestronglyMeasurable 1 (Eventually.of_forall fun p =>
      (norm_indicator_le_norm_self (s:=L) (fun _ => (1:ℝ)) (p.2-(x-p.1))).trans_eq norm_one)
  have h (y u : X) : u - (x-y) = y - (x-u) := by abel
  simp_rw [as_integral _ hl.compact]
  rw [integral_integral_swap (f:=F) hi]
  simp_rw [F,h]

theorem identity (hk : Solid K) (hl : Solid L) :
    (∫ z, cross K L z ^ 2) = ∫ z, cross K K z * cross L L z := by
  simp_rw [sq,difference_test hk hl (cross_cont hk hl),difference_test hk hk (cross_cont hl hl),
    inner_pair hk hl]

theorem squares (hk : Solid K) (hl : Solid L) :
    (∫ z, cross K (-L) z ^ 2) = ∫ z, cross K L z ^ 2 := by
  rw [identity hk (neg_solid hl),identity hk hl]
  simp_rw [cross_neg]

theorem bound (hk : Solid K) (hl : Solid L) :
    (∫ z, cross K L z ^ 2) ≤ overlap volume K L * (volume.real K * volume.real L) := by
  have hi : Integrable (cross K L) volume := by
    simpa only [mul_one] using cross_integrable hk hl (continuous_const (y:=(1:ℝ)))
  have hb := (aligned_max volume hk hl).2.2.2
  rw [← mass hk hl,← integral_const_mul]
  simp_rw [sq]
  refine integral_mono (cross_integrable hk hl (cross_cont hk hl)) (hi.const_mul _) (fun z => ?_)
  exact mul_le_mul_of_nonneg_right (hb ⟨z,rfl⟩) measureReal_nonneg

theorem cauchy {f : X → ℝ} (hf : Continuous f) (hd : Solid D)
    (hz : ∀ x ∉ D, f x = 0) :
    (∫ z, f z)^2 ≤ volume.real D * ∫ z, f z ^ 2 := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s:=D) (f:=fun x => f x ^ 2)
      (by intro x hx; rw [hz x hx]; norm_num)]
  let a := ∫ z in D, f z
  let v := volume.real D
  have hv : 0 < v := hd.pos volume
  have hi : IntegrableOn (fun x => f x ^ 2) D volume :=
    (hf.pow 2).continuousOn.integrableOn_compact hd.compact
  have ha : IntegrableOn (fun x => 2*(a/v)*f x) D volume :=
    (continuous_const.mul hf).continuousOn.integrableOn_compact hd.compact
  have hb : IntegrableOn (fun _ : X => (a/v)^2) D volume :=
    continuous_const.continuousOn.integrableOn_compact hd.compact
  have hn : 0 ≤ ∫ x in D, f x^2 - 2*(a/v)*f x + (a/v)^2 := by
    refine integral_nonneg fun x => ?_
    change 0 ≤ f x^2 - 2*(a/v)*f x + (a/v)^2
    nlinarith [sq_nonneg (f x - a/v)]
  have hsub : Integrable (fun x => f x^2 - 2*(a/v)*f x) (volume.restrict D) := hi.sub ha
  rw [integral_add hsub hb,integral_sub hi ha,integral_const_mul,setIntegral_const,smul_eq_mul]
    at hn
  change 0 ≤ (∫ x in D, f x^2) - 2*(a/v)*a + v*(a/v)^2 at hn
  have hh := mul_nonneg hv.le hn
  change a^2 ≤ v*(∫ z in D, f z^2)
  have he : v*((∫ x in D, f x^2) - 2*(a/v)*a + v*(a/v)^2) =
      v*(∫ x in D, f x^2) - a^2 := by field_simp; ring
  exact sub_nonneg.mp (he ▸ hh)

theorem product (hk : Window K) (hl : Window L) :
    volume.real K * volume.real L ≤ volume.real (K+L) * overlap volume K L := by
  have hn := neg_solid hl.toSolid
  have hs : K - (-L) = K+L := by simp [sub_eq_add_neg]
  have h := cauchy (cross_cont hk.toSolid hn) (hk.add hl).toSolid
    (fun _ hz => cross_vanish (K:=K) (L:=-L) (by rwa [hs]))
  rw [mass hk.toSolid hn,neg_volume,squares hk.toSolid hl.toSolid,sq] at h
  have ht := h.trans (mul_le_mul_of_nonneg_left (bound hk.toSolid hl.toSolid) measureReal_nonneg)
  rw [← mul_assoc (volume.real (K+L))] at ht
  exact le_of_mul_le_mul_right ht (mul_pos (hk.pos volume) (hl.pos volume))

theorem invariant {N : ℕ} [NeZero N] {U : Rotation X N} (hd : d ≠ 0)
    (h : Candidate U K L) :
    volume.real K * volume.real L ≤ volume.real (K+L) * volume.real (K ∩ L) := by
  rw [← h.invL.maximal h.invR hd h.left h.right]
  exact product h.windows.1 h.windows.2

end Energy

end Paper
end
