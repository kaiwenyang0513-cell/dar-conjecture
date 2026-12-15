module

public import Paper.PairSections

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

namespace Sections
open ConvexVol.Radial Metric SupportSets CutFamily
variable {P Q R : Set X} {s γ ε η a b α β r : ℝ} {N : ℕ} [NeZero N] {U : Rotation X N}
    {u x y z : X}

namespace Coordinate
open WithLp Compound DirectionsLemma
variable {k m n : ℕ} {v : Fin k → X} {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [FiniteDimensional ℝ Y]

open Module
variable {G : Generators K L} {C : Split X k m}

namespace Band
variable (B : Band G)

open Homogeneous
open scoped MatrixOrder
variable {p q : Param B.k} {j : ℕ} {w : Rn B.m}

namespace Series
variable {B} (S : B.Series)
omit [BorelSpace X]

/-! ## Recovering the positive coefficients on a pair of interior rays -/

theorem paired_field (h : (B.overlap p q).Nonempty) (hj : j ≤ Fintype.card (Fin B.m))
    (c : Positive (Fin 2)) :
    Field B.ref (B.overlap p q)
      (B.chart.sectionMatrix B.frame (c.val 0 • B.sliceAt p+c.val 1 • B.sliceAt q) j)
      (fun w => (S.family w).mat j (Family.pair p q c.val)) := by
  have ht : B.overlap p q ⊆ B.closedLabels (Family.pair p q c.val) :=
    fun _ hw => B.inner_subset _ (B.paired hw c.val c.property).1
  have hn : (B.valid (Family.pair p q c.val)).Nonempty := by
    obtain ⟨_,hx,_⟩ := ht h.choose_spec
    exact ⟨_,hx⟩
  apply (S.signed hj hn).restrict ht
  intro T hs hm
  obtain ⟨hp,hq⟩ := B.valid_pair h
  apply B.chart.locality B.frame
    (((B.regular hp).smul (c.property 0)).add ((B.regular hq).smul (c.property 1)))
    (B.regular hn) hm
  intro w hw
  rw [(B.paired (hs hw) c.val c.property).2]

end Series
namespace Series
variable {B} (S : B.Series)

theorem rays (p q : Param B.k) (hj : j ≤ Fintype.card (Fin B.m)) :
    ∀ᵐ w ∂B.ref.restrict (B.overlap p q), (S.family w).Ray j p q := by
  rcases (B.overlap p q).eq_empty_or_nonempty with h|h
  · simp [h]
  obtain ⟨hp,hq⟩ := B.valid_pair h
  have hr (i : Fin 2) : Rounded (![B.sliceAt p,B.sliceAt q] i) := by
    fin_cases i
    · exact B.regular hp
    · exact B.regular hq
  let D := fun a : Fin 2 → ℝ => B.chart.sectionMatrix B.frame
    (a 0 • B.sliceAt p + a 1 • B.sliceAt q) j
  apply simultaneous (D:=D) (P:=fun w a => (S.family w).mat j (Family.pair p q a))
    (B.overlap_measurable p q) _ (S.paired_field h hj)
  · intro w
    apply ((S.family w).mat_continuous j).comp
    unfold Family.pair
    fun_prop
  intro T ht hm
  simpa only [D,Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one] using
    Upper.Polynomial.strict B.chart B.frame (B.chart.polynomial B.frame) _ hr T hm ((B.overlap_bounded p q).subset ht) j hj

end Series

end Band

end Coordinate

end Sections
end Paper
end
