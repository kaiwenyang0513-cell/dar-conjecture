module

public import Paper.WeightedLayer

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

/-! ## Raising one list of support heights -/

def raised (hd : Window D) (hc : Continuous φ) :=
  ((Test.direction (-φ) hc.neg).cut hd).perturb

omit [MeasurableSpace X] [BorelSpace X] in
theorem raised_zero (hd : Window D) (hc : Continuous φ) : raised hd hc 0 = D := by
  rw [raised,perturb_zero,Test.body]

theorem raised_deriv (hd : Window D) (hc : Continuous φ) :
    HasDerivWithinAt (fun t => log (psi volume (raised hd hc t)))
      (∫ u, φ u ∂normalLaw D) (Ici 0) 0 := by
  have h := normal_deriv hd hc.neg
  simp only [Pi.neg_apply,integral_neg,neg_neg] at h
  exact h

omit [MeasurableSpace X] [BorelSpace X] in
theorem raised_sum (hk : Window K) (hl : Window L) (hc : Continuous φ) (t : ℝ) :
    raised hk hc t + L ⊆ raised (hk.add hl) hc t := by
  rintro _ ⟨x,hx,y,hy,rfl⟩
  rw [raised,Test.cut_iff] at hx ⊢
  intro u hu
  rw [height_sum hk.toSolid hl.toSolid,inner_add_right]
  change ⟪u,x⟫ + ⟪u,y⟫ + t * (-φ u) ≤ _
  have hh : ⟪u,x⟫ + t * (-φ u) ≤ ht K u := hx _ hu
  linarith only [hh,hl.le u hy]

theorem raised_inter (hk : Window K) (hl : Window L) (hc : Continuous φ) (hn : ∀ u, 0 ≤ φ u) :
    HasDerivWithinAt (fun t => log (psi volume (raised hk hc t ∩ L)))
      (∫ u in active K L \ active L K, φ u ∂normalLaw (K ∩ L)) (Ici 0) 0 := by
  let A := two hk hl hc.neg
  let N := unitNormals volume (two_window hk hl hc.neg)
  let B := active K L \ active L K
  have hb : MeasurableSet B :=
    (active_closed hk hl).measurableSet.diff (active_closed hl hk).measurableSet
  let a := weight (tilt volume A.body)
  have he : boundary N (fun _ x => a x*A.speed x) =
      surface volume A.body (fun u x => a x*B.indicator (-φ) u) := by
    rw [surface_eq N]
    apply boundary_congr
    filter_upwards [regular_ae N] with y hy
    rw [outward_speed hk hl hc hn hy]
  have h := log_deriv N
  rw [he,neg_div,← normal_integral (two_window hk hl hc.neg) (hc.neg.measurable.indicator hb),
    integral_indicator hb] at h
  simp only [Pi.neg_apply,integral_neg,neg_neg,two_body,two_perturb] at h
  exact h

theorem Pair.upper_test (h : Pair s K L) (b : TheoremB) (hc : Continuous φ) (hn : ∀ u, 0 ≤ φ u) :
    (∫ u, φ u ∂normalLaw K) ≤ s*(∫ u, φ u ∂normalLaw (K+L)) +
      (2-s)*(∫ u in active K L, φ u ∂normalLaw (K ∩ L)) := by
  have hd := (Module.finrank_pos (R:=ℝ) (M:=X)).ne'
  have ht := h.variation b hd (A:=raised h.left hc) (B:=fun _ => L) (S:=raised h.sum hc)
    (T:=fun t => raised h.left hc t ∩ L) (raised_zero h.left hc) rfl
    (raised_zero h.sum hc) (by rw [raised_zero])
    (raised_deriv h.left hc) (hasDerivWithinAt_const _ _ _) (raised_deriv h.sum hc)
    (raised_inter h.left h.right hc hn)
  have ha : ∀ᶠ t in 𝓝[>] (0:ℝ), Window (raised h.left hc t) :=
    (Test.direction _ hc.neg).eventual_window h.left
  have hv : ∀ᶠ t in 𝓝[>] (0:ℝ), Window (raised h.sum hc t) :=
    (Test.direction _ hc.neg).eventual_window h.sum
  have hh := ht ((ha.and hv).mono (fun t hm =>
    ⟨hm.1,h.right,hm.2,hm.1.inter h.right,raised_sum h.left h.right hc t,Subset.rfl⟩))
  rw [add_zero] at hh
  refine hh.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (sub_pos.mpr h.exponent.2).le))
  exact integral_mono_measure (Measure.restrict_mono sdiff_subset le_rfl)
    (Eventually.of_forall hn) (normal_int h.inter hc).integrableOn

end Equality

end Paper
end
