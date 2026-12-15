module

public import Paper.IntervalTest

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

open WithLp

/-! ## First variation of the two interval integrals -/

/-- Integration against the normalized minimizing exponential, denoted π in §9. -/
def avg (D : Set X) (f : X → ℝ) := wtIntegral volume D (tilt volume D) f / psi volume D

theorem avg_one (hd : Window D) : avg D (fun _ => 1) = 1 := by
  unfold avg wtIntegral
  simp only [mul_one]
  exact (div_eq_one_iff_eq (psi_pos volume hd).ne').mpr (best_tilt volume hd).best

theorem avg_nonneg (hd : Window D) (hf : ∀ x ∈ D, 0 ≤ f x) : 0 ≤ avg D f :=
  div_nonneg (setIntegral_nonneg hd.compact.measurableSet
    (fun x hx => mul_nonneg (weight_pos _ _).le (hf x hx))) (Tilt.nonneg _ _)

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
theorem thin_small (hd : Window D) (hr : 0 < r)
    (hc : Continuous f) (hv : ConvexOn ℝ D f) (hf : ∀ x ∈ D, 0 ≤ f x) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ t in 𝓝[>] (0:ℝ), Window (thin D r f t) ∧
      Laplace.Shell (block D r) (thin D r f t) (M*t) ∧ M*t ≤ 1/2 ∧ ∀ x ∈ D, t*f x ≤ 1 := by
  obtain ⟨M,hM,hb,ht⟩ := small_width hd.compact hc
  refine ⟨M,hM,?_⟩
  filter_upwards [ht,self_mem_nhdsWithin] with t h h₀
  have ht₀ : 0 < t := h₀
  refine ⟨thin_window hd hr ht₀.le hc hv hf hM hb h,thin_shell hd hr ht₀.le hf hM hb h,h,?_⟩
  intro x hx
  rw [mul_comm t]
  exact (mul_le_mul_of_nonneg_right (hb x hx) ht₀.le).trans (h.trans (by norm_num))

theorem thin_log (hd : Window D) (hr : 0 < r) (hc : Continuous f)
    (hv : ConvexOn ℝ D f) (hf : ∀ x ∈ D, 0 ≤ f x) :
    HasDerivWithinAt (fun t => log (psi volume (thin D r f t))) (-avg D f) (Ici 0) 0 := by
  obtain ⟨M,hM,hm⟩ := thin_small hd hr hc hv hf
  have he := shell_error volume (block_window hd hr) (B:=thin D r f)
    hM (hm.mono fun _ h => ⟨h.1,h.2.1,h.2.2.1⟩)
  let A := 2*r*wtIntegral volume D (tilt volume D) f
  have ht : Tendsto (fun t => (psi volume (thin D r f 0) - psi volume (thin D r f t))/t)
      (𝓝[>] (0:ℝ)) (𝓝 A) := by
    rw [thin_zero]
    have h := he.const_add A
    rw [add_zero] at h
    apply h.congr'
    filter_upwards [hm,self_mem_nhdsWithin] with t hh ht
    have ht₀ : 0 < t := ht
    rw [thin_mass hd hr hc hh.2.2.2 hh.1.compact]
    unfold A
    field_simp
    ring
  have h₀ := psi_pos volume hd
  have h := (right_deriv (f:=fun t => psi volume (thin D r f t)) ht).log
    (by rw [thin_zero];exact (psi_pos _ (block_window hd hr)).ne')
  rw [thin_zero,block_psi hd hr] at h
  convert h using 1
  unfold avg A
  field_simp

theorem Pair.weak_order (h : Pair s K L) (b : TheoremB) (hc : Continuous f)
    (hv : ConvexOn ℝ K f) (hf : ∀ x ∈ K, 0 ≤ f x) :
    (2-s)*avg (K ∩ L) f ≤ avg K f := by
  let A := thin K (s-1) f
  let B := block L 1
  let S := block K (s-1) + B
  let T := thin (K ∩ L) (s-1) f
  have hr := h.parameter.1
  have hv' := hv.subset inter_subset_left h.inter.convex
  have hf' : ∀ x ∈ K ∩ L, 0 ≤ f x := fun x hx => hf x hx.1
  have hT : T 0 = block K (s-1) ∩ B := by unfold B;rw [block_inter K L h.parameter.2.le];exact thin_zero _ _ _
  have hd : Module.finrank ℝ (Tower X) ≠ 0 := by rw [tower_dim];omega
  have hu := h.blocks.variation b hd (A:=A) (B:=fun _ => B) (S:=fun _ => S) (T:=T)
    (thin_zero _ _ _) rfl rfl hT (thin_log h.left hr hc hv hf)
    (hasDerivWithinAt_const _ _ _) (hasDerivWithinAt_const _ _ _) (thin_log h.inter hr hc hv' hf')
  obtain ⟨_,_,h₁⟩ := thin_small h.left hr hc hv hf
  obtain ⟨_,_,h₂⟩ := thin_small h.inter hr hc hv' hf'
  have he : ∀ᶠ t in 𝓝[>] (0:ℝ), Window (A t) ∧ Window B ∧ Window S ∧ Window (T t) ∧
      A t+B ⊆ S ∧ A t ∩ B ⊆ T t := by
    filter_upwards [h₁,h₂,self_mem_nhdsWithin] with t hx hy ht
    have ht₀ : 0 < t := ht
    exact ⟨hx.1,h.blocks.right,h.blocks.sum,hy.1,add_subset_add (thin_subset hr ht₀.le hf) Subset.rfl,
      (thin_inter h.parameter ht₀.le hf L).subset⟩
  linarith only [hu he]

end Equality

end Paper
end
