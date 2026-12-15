module

public import Paper.InitialGeometry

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
namespace NormalChart
variable {X Y I : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [LinearOrder I] [Fintype I]
    [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] {K L D : Set Y} {i j : I} {x v : X}
    {s t r : ℝ} {z : ℝ × X} {u w : Y}
variable {N : NormalChart X Y I}

open WithLp
variable {R : NormalChart X Y I} {a b c : ℝ} {p : ℕ} {A U : Set X} {y : Y}

variable (R : NormalChart X Y I)

variable [Nontrivial Y]

open Compound RegularGauge
variable {B C η δ : ℝ} {n : ℕ}

open Equality Windows
variable {R} {P Z : ℕ → Set Y} {q : ℕ → X} {H : ℝ≥0∞}

namespace Initial
variable {S : Set X} (h : R.Initial N K L)
include h

/-! ## Compact subsets remain inside, while the regularized initial domain shrinks -/

theorem multiplier_bound (hP : Limit P K) (hZ : Limit Z L) (p : ℕ) (hc : 0 < c) :
    ∀ᶠ i in atTop, ∀ x ∈ R.contactDomain K L,
      R.multiplier (P i) (Z i) p x ≤ (1+c)*R.multiplier K L p x := by
  suffices ∀ᶠ i in atTop, ∀ x ∈ closure (R.contactDomain K L),
      R.multiplier (P i) (Z i) p x ≤ (1+c)*R.multiplier K L p x from
    this.mono fun i hi x hx => hi _ (subset_closure hx)
  apply compact_test h.compact
  intro k hk q _ x hx ht
  obtain ⟨a,ha⟩ := h.left
  have hu := h.multiplier_limit (hP.subseq hk) (hZ.subseq hk) ht p
  have hv := ((R.multiplier_cont h.first h.second ha p).tendsto _).comp ht
  exact (hu.eventually_lt (hv.const_mul (1+c)) (by nlinarith [h.positive p hx])).mono
    fun _ hi => le_of_lt hi

omit [FiniteDimensional ℝ X]

theorem short (hs : IsCompact S) (hi : S ⊆ R.contactDomain K L) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ico 0 1 ∧ S ⊆ R.contactDomain (blend K L t) L := by
  by_contra hn
  obtain ⟨τ,ht,hh⟩ := exists_seq_forall_of_frequently (not_eventually.mp hn)
  have hu : ∀ᶠ i in atTop, τ i ∈ Ico 0 1 := ht.eventually
    ((show ∀ᶠ s : ℝ in 𝓝[>] 0, s ∈ Ioo 0 1 from Ioo_mem_nhdsGT zero_lt_one).mono fun _ h => ⟨h.1.le,h.2⟩)
  obtain ⟨k,hk,hc⟩ := exists_seq_forall_of_frequently hu.frequently
  have he := (constant h.first).mixture (constant h.second)
    (s₀:=τ ∘ k) (fun i => Ico_subset_Icc_self (hc i))
    ((ht.mono_right nhdsWithin_le_nhds).comp hk)
  rw [blend_zero K h.second.ne] at he
  have hf : ∀ᶠ i in atTop, ∀ x ∈ S, x ∈ R.contactDomain (blend K L (τ (k i))) L := by
    apply compact_test hs
    intro j hj q _ x hx hq
    have hv := (R.smooth.continuous.tendsto x).comp hq
    have hh' := (he.subseq hj).projected hv (R.ne_zero _)
    exact hh'.eventually (isOpen_interior.mem_nhds (show R.ray K x ∈ interior L from hi hx))
  obtain ⟨i,hi'⟩ := hf.exists
  exact hh (k i) ⟨hc i,fun _ hx => hi' _ hx⟩

theorem inside (hP : Limit P K) (hZ : Limit Z L)
    (hs : IsCompact S) (ht : t ∈ Icc (0:ℝ) 1)
    (hi : S ⊆ R.contactDomain (blend K L t) L) :
    ∀ᶠ i in atTop, S ⊆ R.contactDomain (blend (P i) (Z i) t) (Z i) := by
  have hm := hP.mixture hZ (s₀:=fun _ => t) (fun _ => ht) tendsto_const_nhds
  suffices ∀ᶠ i in atTop, ∀ x ∈ S, x ∈ R.contactDomain (blend (P i) (Z i) t) (Z i) from
    this.mono fun _ hi _ hx => hi _ hx
  apply compact_test hs
  intro k hk q _ x hx hq
  have hu := (R.smooth.continuous.tendsto x).comp hq
  have h₀ := (R.contact_iff hm.target h.second x).mp (hi hx)
  filter_upwards [((hZ.subseq hk).gauge hu).eventually_lt ((hm.subseq hk).gauge hu) h₀] with i hh
  exact (R.contact_iff (hm.each _) (hZ.each _) _).mpr hh

end Initial
end NormalChart
end Paper
end
