module

public import Paper.InitialRecovery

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

open DeRham Bochner.Minimum Quadratic
variable [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y] [Nonempty I]
    {Q : Periods X p} {S W : Set X} {β : X → Idx I p → ℝ} {α : Smooth X p}

/-! ## A single smooth form on each approximating normal domain -/

structure Recovery (R N : NormalChart X Y I) (K L : Set Y) (Q : Periods X p) (t d : ℝ)
    (P Z : ℕ → Set Y) (β : ℕ → Smooth X p) : Prop where
  first : Limit P K
  second : Limit Z L
  left : ∃ a, ∀ i, Padded (P i) a
  right : ∃ b, ∀ i, Padded (Z i) b
  journey : ∀ i, R.Journey N (P i) (Z i) t
  closed : ∀ i, ClosedOn (β i) (N.domain (P i) (Z i) t)
  periods : ∀ i, ∀ s : Icc 0 t, Q.represents (R.contactDomain (blend (P i) (Z i) s.val) (Z i))
      (pull ((journey i).maps s).out ((journey i).maps s).forward (β i))
  upper : ∀ r : ℝ, d < r → ∀ᶠ i in atTop, ∀ s ∈ Icc 0 t,
    ENNReal.ofReal (N.energy (P i) (Z i) volume s (β i)) ≤
      ENNReal.ofReal (((1-s)/(1-t))^(Fintype.card I-p)) * ENNReal.ofReal r

theorem Initial.common_recovery (h : R.Initial N K L) {d : ℝ} (hd : 0 ≤ d)
    (he : R.initialValue K L Q = ENNReal.ofReal d) (hp : p ≤ Fintype.card I)
    (hq : Q.supported S) (hs : IsCompact S) (ht : t ∈ Ico (0:ℝ) 1)
    (hi : S ⊆ R.contactDomain (blend K L t) L) :
    ∃ P Z β, R.Recovery N K L Q t d P Z β := by
  obtain ⟨P,Z,α,hA⟩ := h.recovery hd he
  have hh := h.inside hA.first hA.second hs (Ico_subset_Icc_self ht) hi
  obtain ⟨m,hm⟩ := eventually_atTop.mp (hA.journeys.and hh)
  let k (i : ℕ) := m+i
  have hk : Tendsto k atTop atTop := tendsto_atTop_mono
    (fun i => Nat.le_add_left i m) tendsto_id
  have hJ (i : ℕ) : R.Journey N (P (k i)) (Z (k i)) t :=
    (hm _ (Nat.le_add_right m i)).1 t ht
  choose β hc hβ hu using fun i => (hJ i).upper hp hq hs
    (hm _ (Nat.le_add_right m i)).2 (hA.periods _) (Blur.positive (k i))
  obtain ⟨a,ha⟩ := hA.left
  obtain ⟨b,hb⟩ := hA.right
  refine ⟨P ∘ k,Z ∘ k,β,hA.first.subseq hk,hA.second.subseq hk,
    ⟨a,fun i => ha (k i)⟩,⟨b,fun i => hb (k i)⟩,hJ,hc,hβ,fun r hr => ?_⟩
  filter_upwards [hk.eventually (hA.upper r hr)] with i hi
  exact fun s hs => (hu i s hs).trans (mul_le_mul_right (le_of_lt hi) _)

end NormalChart
end Paper
end
