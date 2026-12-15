module

public import Paper.StrictEntry
public import Paper.ScalarMidpoint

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

variable [Nontrivial Y] {A : Set ℝ} {U T : Set X}

open Equality
variable {a b c d q : ℝ} {F G : Y → ℝ} {y : Y}

variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [μ.IsAddHaarMeasure]
    {f : X → ℝ} {W : Set X}

/-! ## A finite family of labels suffices near any interior time -/

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] [Nontrivial Y] in
theorem scalarClass.finite (hf : N.scalarClass K L t f) (hu : IsCompact U)
    (hi : U ⊆ N.domain K L t) : ∃ S : Finset ℝ, ∀ x ∈ U, f x ∈ S := by
  let D (r : ℝ) := interior {x | f x = r}
  have h : U ⊆ ⋃ r, D r := fun x hx => mem_iUnion.mpr
    ⟨f x,mem_interior_iff_mem_nhds.mpr (hf.2 x (hi hx))⟩
  obtain ⟨S,hS⟩ := hu.elim_finite_subcover D (fun _ => isOpen_interior) h
  refine ⟨S,fun x hx => ?_⟩
  obtain ⟨r,hr,hx⟩ := mem_iUnion₂.mp (hS hx)
  have he : f x = r := (show x ∈ {y | f y = r} from interior_subset hx)
  exact he.symm ▸ hr

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
theorem scalarClass.localLabel (hf : N.scalarClass K L t f) (H : Pair K L)
    (hn : gap K L N.pole ≤ 0) (hst : s < t) (ht : t < 1) (φ : ℝ → ℝ) :
    LocalLabel K L s (fun u => φ (f (N.proj u))) := by
  intro u hu hy
  have hp := H.speed_positive hu (hst.trans ht) hy
  have he : u ≠ N.pole := fun h => hp.not_ge (h.symm ▸ hn)
  have hi : N.proj u ∈ N.domain K L t := by
    change 0 < 1 - rate L (point K L t (N.u (N.proj u)))
    rw [N.inverse_unit u hu he]
    exact sub_pos.mpr ((Gauge.inside H.second).mp (H.strict_entry hu hst ht hy))
  exact ((N.proj_smooth u hu he).continuousAt.eventually (hf.2 _ hi)).mono fun _ h =>
    congrArg φ h

omit [FiniteDimensional ℝ X] in
theorem scalarClass.labelled (hf : N.scalarClass K L t f) (H : Pair K L)
    (hn : gap K L N.pole ≤ 0) (hs : s ∈ Ioo 0 t) (ht : t < 1) :
    ∃ a b F, Layer K L F a b ∧ s ∈ Ioo a b ∧ (∃ C, ∀ u, |F u| ≤ C) ∧
      (∀ x ∈ N.domain K L b, F (N.u x) = f x) ∧
      ∃ S : Finset ℝ, Nonempty (Labels N K L F b S) := by
  classical
  obtain ⟨r,hr,hr'⟩ := exists_between hs.2
  obtain ⟨h₁,h₂⟩ := H.compact_inside hn (hs.1.trans hr).le hr' ht
  obtain ⟨S,hS⟩ := hf.finite h₁ h₂
  let φ (x : ℝ) := if x ∈ S then x else 0
  let F (u : Y) := φ (f (N.proj u))
  have hF := hf.localLabel H hn hs.2 ht φ
  obtain ⟨a,b,ha,hb,h₃,h₄⟩ := H.labels ⟨hs.1,hs.2.trans ht⟩ hF
  let c := min b r
  have hi : s ∈ Ioo a c := ⟨h₃.1,lt_min h₃.2 hr⟩
  have hc : Layer K L F a c := by
    refine ⟨ha,(min_le_left _ _).trans_lt hb,(hi.1.trans hi.2).le,?_⟩
    have he : Icc a c ⊆ Icc a b := Icc_subset_Icc_right (min_le_left b r)
    exact fun u hu v hv => h₄ u (he hu) v (he hv)
  have hm (x : X) (hx : x ∈ N.domain K L c) : f x ∈ S :=
    hS x (subset_closure (H.domain_nested N (min_le_right b r) (hr'.trans ht) hx))
  refine ⟨a,c,F,hc,hi,?_,?_,S,?_⟩
  · obtain ⟨C,hC⟩ := S.finite_toSet.isCompact.exists_bound_of_continuousOn continuousOn_id
    refine ⟨max C 0,fun u => ?_⟩
    unfold F φ
    split_ifs with h
    · exact (hC _ h).trans (le_max_left _ _)
    exact (abs_zero.trans_le (le_max_right _ _))
  · intro x hx
    simp only [F,φ,N.inverse,ite_eq_left (hm x hx)]
  let W (i : S) := {x | f x = i.val}
  refine ⟨Subtype.val,W,fun i => (isClosed_eq hf.1 continuous_const).measurableSet,?_,?_,?_⟩
  · exact fun _ _ h => disjoint_left.mpr fun _ hi hj => h (Subtype.ext
      ((show f _ = _ from hi).symm.trans hj))
  · exact fun x hx => ⟨⟨f x,hm x hx⟩,rfl⟩
  intro i x hx
  simp only [F,φ,N.inverse,show f x = i.val from hx,ite_eq_left i.property]

end NormalChart
end Paper
end
