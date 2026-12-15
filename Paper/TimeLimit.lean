module

public import Paper.TimeHessian

@[expose] public section

open MeasureTheory Set Filter Topology ConvexVol
open scoped Pointwise RealInnerProductSpace ENNReal symmDiff
noncomputable section
namespace Paper
open ConvexVol.Caps ConvexVol.Tilt ConvexVol.Sharp

open ConvexVol.Radial Metric SupportSets CutFamily
open scoped ContDiff
open Sections Sections.SmoothBody Matrix Module
open scoped Matrix.Norms.Operator MatrixOrder

open Equality Sections.Windows
namespace Sweep
variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    {K L D : Set Y} {a b c d s t r T M : ℝ} {u v w x y z : Y}
    {P Z : ℕ → Set Y} {q : ℕ → Y} {τ : ℕ → ℝ}

variable [Nontrivial Y] {S : Set Y} {k : ℕ → ℕ}

/-! ## Joint graph convergence on compact inner subsets -/

structure Converges (P Z : ℕ → Set Y) (K L : Set Y) (T : ℝ) : Prop where
  limit : Tube K L T
  each : ∀ i, Tube (P i) (Z i) T
  left : Limit P K
  right : Limit Z L

namespace Converges
variable (h : Converges P Z K L T)
include h

omit [Nontrivial Y] [FiniteDimensional ℝ Y] in
theorem subseq (hk : Tendsto k atTop atTop) : Converges (P ∘ k) (Z ∘ k) K L T :=
  ⟨h.limit,fun i => h.each (k i),h.left.subseq hk,h.right.subseq hk⟩

theorem stay (hy : y ∈ region K L T) (hq : Tendsto q atTop (𝓝 y)) :
    ∀ᶠ i in atTop, q i ∈ region (P i) (Z i) T := by
  have hh := h.left.mixture h.right (fun _ => Ioo_subset_Icc_self h.limit.duration)
    tendsto_const_nhds
  have hp : 1 < rate K y := lt_of_not_ge (fun hf => hy.2 ((rate_iff h.left.target).mp hf))
  filter_upwards [(h.right.gauge hq).eventually (gt_mem_nhds
    ((Gauge.inside h.right.target).mp hy.1.1)),(hh.gauge hq).eventually (gt_mem_nhds
    ((Gauge.inside hh.target).mp hy.1.2)),(h.left.gauge hq).eventually (lt_mem_nhds hp)]
    with i h₁ h₂ h₃
  exact ⟨⟨(Gauge.inside (h.right.each i)).mpr h₁,(Gauge.inside (hh.each i)).mpr h₂⟩,
    fun hf => (not_le.mpr h₃) ((rate_iff (h.left.each i)).mpr hf)⟩

theorem inner (hs : IsCompact S) (hi : S ⊆ region K L T) :
    ∀ᶠ i in atTop, S ⊆ region (P i) (Z i) T := by
  suffices ∀ᶠ i in atTop, ∀ y ∈ S, y ∈ region (P i) (Z i) T from
    this.mono fun _ hu _ => hu _
  exact compact_test hs fun _ hk _ _ _ hy hq => (h.subseq hk).stay (hi hy) hq

theorem time_limit (hy : y ∈ region K L T) (hq : Tendsto q atTop (𝓝 y))
    (hi : ∀ i, q i ∈ region (P i) (Z i) T) :
    Tendsto (fun i => time (P i) (Z i) (q i)) atTop (𝓝 (time K L y)) := by
  let f := fun i => time (P i) (Z i) (q i)
  have hf (i : ℕ) : f i ∈ Icc (0:ℝ) T :=
    Ioo_subset_Icc_self ((h.each i).occurs (hi i)).1
  by_contra hn
  obtain ⟨U,hU,hc⟩ := not_tendsto_iff_exists_frequently_notMem.mp hn
  obtain ⟨k,hk,he⟩ := exists_seq_forall_of_frequently hc
  obtain ⟨t,ht',φ,hφ,hτ⟩ := isCompact_Icc.tendsto_subseq
    (x:=f ∘ k) (fun i => hf _)
  have h₀ := hk.comp hφ.tendsto_atTop
  have hh := (h.left.subseq h₀).mixture (h.right.subseq h₀) (s₀:=f ∘ k ∘ φ)
    (fun _ => Ico_subset_Icc_self (h.limit.in_bounds (hf _))) hτ
  have hr : rate (blend K L t) y = 1 := by
    apply tendsto_nhds_unique (hh.gauge (hq.comp h₀))
    exact tendsto_const_nhds.congr fun i =>
      ((Gauge.edge (hh.each i)).mp ((h.each _).occurs (hi _)).2.2.1).symm
  have ht₀ := h.limit.time_eq ⟨h.limit.in_bounds ht',(Gauge.edge hh.target).mpr hr,hy.1.1⟩
  rw [ht₀] at hU
  obtain ⟨i,hf'⟩ := (hτ.eventually hU).exists
  exact he (φ i) hf'

end Converges
end Sweep
end Paper
end
