module

public import Paper.ActiveCover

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

/-! ## The layer limit with j = 1 and the two minimizing tilts -/

variable {ι : Type*} [TopologicalSpace ι] [CompactSpace ι] [Nonempty ι]

theorem weighted_layer (F : CutFamily X ι) (hd : Window F.body) (hm : Measurable φ)
    (he : ∀ x u, F.Regular x u → (max 0 (F.speed x))^2 = φ u) :
    Tendsto (fun t : ℝ => 2/t^2 * avg F.body (fun x => max 0 (F.residual t x)))
      (𝓝[>] 0) (𝓝 (∫ u, φ u ∂normalLaw F.body)) := by
  let N := unitNormals volume hd
  let a := weight (tilt volume F.body)
  have h := (layer N (weight_cont (tilt volume F.body)) (show 0 < (1:ℕ) by decide)).div_const
    (psi volume F.body)
  have hh : boundary N (fun _ x => a x * (max 0 (F.speed x))^2) =
      boundary N (fun u x => a x * φ u) := by
    apply boundary_congr
    filter_upwards [regular_ae N] with y hy
    rw [he _ _ hy]
  rw [normal_integral hd hm,surface_eq N,← hh]
  apply h.congr
  intro t
  simp only [avg,wtIntegral,Nat.cast_one,one_add_one_eq_two,pow_one,mul_div_assoc,mul_comm
    (max 0 (F.residual t _))]

theorem full_layer (hk : Window K) (hc : Continuous φ) (hn : ∀ u, 0 ≤ φ u) :
    Tendsto (fun t : ℝ => 2/t^2 * avg K
      (fun x => max 0 (((Test.direction φ hc).cut hk).residual t x)))
      (𝓝[>] 0) (𝓝 (∫ u, φ u ^ 2 ∂normalLaw K)) := by
  let F := Test.direction φ hc
  have h := weighted_layer (F.cut hk) (F.base hk)
    (show Measurable (fun u => φ u ^ 2) from (hc.pow 2).measurable)
    (fun x u hr => by rw [F.speed hk hr];exact congrArg (· ^ 2) (max_eq_right (hn u)))
  rw [F.body] at h
  exact h

theorem joint_layer (hk : Window K) (hl : Window L) (hc : Continuous φ) (hn : ∀ u, 0 ≤ φ u) :
    Tendsto (fun t : ℝ => 2/t^2 * avg (K ∩ L)
      (fun x => max 0 (((Test.direction φ hc).cut hk).residual t x)))
      (𝓝[>] 0) (𝓝 (∫ u in active K L, φ u ^ 2 ∂normalLaw (K ∩ L))) := by
  let g := fun u => φ u ^ 2
  have hm : Measurable ((active K L).indicator g) :=
    (hc.pow 2).measurable.indicator (active_closed hk hl).measurableSet
  have he (x u) (hr : (two hk hl hc).Regular x u) :
      (max 0 ((two hk hl hc).speed x)) ^ 2 = (active K L).indicator g u := by
    rw [active_speed hk hl hc hn hr]
    by_cases h : u ∈ active K L
    · rw [indicator_of_mem h,indicator_of_mem h,max_eq_right (hn u)]
    rw [indicator_of_notMem h,indicator_of_notMem h,max_self,zero_pow (by decide : 2 ≠ 0)]
  have h := weighted_layer _ (two_window hk hl hc) hm he
  rw [two_body,integral_indicator (active_closed hk hl).measurableSet] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  unfold avg wtIntegral
  congr 2
  apply setIntegral_congr_fun (hk.inter hl).compact.measurableSet
  intro x hx
  exact congrArg (weight (tilt volume (K ∩ L)) x * ·) (same_penalty hk hl hc ht hx)

theorem Pair.lower_test (h : Pair s K L) (b : TheoremB) (hc : Continuous φ) (hn : ∀ u, 0 ≤ φ u) :
    (∫ u in active K L, φ u ∂normalLaw (K ∩ L)) ≤ ∫ u, φ u ∂normalLaw K := by
  have hp : Continuous (fun u => √(φ u)) := hc.sqrt
  have hi := joint_layer h.left h.right hp (fun _ => sqrt_nonneg _)
  have hk := full_layer h.left hp (fun _ => sqrt_nonneg _)
  simp only [sq_sqrt (hn _)] at hi hk
  apply le_of_tendsto_of_tendsto hi hk
  filter_upwards [self_mem_nhdsWithin] with t ht
  let f := (Test.direction _ hp).penalty h.left ht
  exact mul_le_mul_of_nonneg_left (h.order_left b f.cont f.convex) (by positivity)

theorem Pair.lower (h : Pair s K L) (b : TheoremB) :
    (normalLaw (K ∩ L)).restrict (active K L) ≤ normalLaw K := by
  have := normal_finite h.inter
  have := normal_finite h.left
  exact order_of_tests fun _ hc hn => h.lower_test b hc hn

end Equality

end Paper
end
