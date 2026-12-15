module

public import Paper.NormalMember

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

/-! ## The initial infimum is finite and strictly positive -/

open scoped Bochner.MovingFrame
variable {V : Set Y} {ξ : Smooth Y p}

theorem Initial.value_finite (h : R.Initial N K L) (hs : R.Seed K L S V ξ) :
    R.initialValue K L (R.constraints S ξ) ≠ ⊤ := by
  obtain ⟨D,hd,hw,ht⟩ := h.support_choice hs
  obtain ⟨g,hg,he⟩ := support_map hd hw
  obtain ⟨a,ha⟩ := h.left
  obtain ⟨P,b,hP,hB,hb,hh⟩ := R.normal_approximation h.first ha
  have hr := h.moving_segments hP hd hs.opened ht
  have hc := h.normal_member hP hb hB hh (ξ:=pull g hg ξ) (Q:=R.constraints S ξ)
    (hr.mono fun i hi => hs.rep hd (hP.each i) (hB i) hg he hi)
  exact ne_top_of_le_ne_top (h.finite_pull R.b (ambient_cont R.b (pull g hg ξ)))
    (iInf_le_of_le _ (iInf_le _ hc))

structure Prepared (R N : NormalChart X Y I) (K L : Set Y) (Q : Periods X p)
    (S : Set X) (d : ℝ) : Prop where
  geometry : R.Initial N K L
  compact : IsCompact S
  inside : S ⊆ R.contactDomain K L
  supported : Q.supported S
  positive : 0 < d
  initial : R.initialValue K L Q = ENNReal.ofReal d

theorem Initial.prepare (h : R.Initial N K L) (hc : Collar.Cohomology K L p) :
    ∃ (Q : Periods X p) (S : Set X) (d : ℝ), R.Prepared N K L Q S d := by
  obtain ⟨S,V,ξ,hs⟩ := h.seed hc
  obtain ⟨T,r,ht,hr⟩ := hs.detected
  have hq := R.constraints_supported S ξ
  have hd := h.value_pos ht hr hq hs.compact hs.inside
  have hf := h.value_finite hs
  exact ⟨_,S,_,h,hs.compact,hs.inside,hq,ENNReal.toReal_pos hd.ne' hf,
    (ENNReal.ofReal_toReal hf).symm⟩

theorem Prepared.smooth_sequence {d : ℝ} (h : R.Prepared N K L Q S d)
    (hp : p ≤ Fintype.card I) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioo 0 1 ∧ ∃ P Z β, R.Recovery N K L Q t d P Z β := by
  filter_upwards [h.geometry.short h.compact h.inside,self_mem_nhdsWithin] with t ht ht'
  exact ⟨⟨ht',ht.1.2⟩,h.geometry.common_recovery h.positive.le h.initial hp h.supported
    h.compact ht.1 ht.2⟩

end NormalChart
end Paper
end
