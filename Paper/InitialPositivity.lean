module

public import Paper.PeriodEstimate
public import Paper.RadialCoercivity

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

/-! ## Strict positivity of the initial infimum from one nonzero reduced period -/

omit [Nontrivial Y] [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y] [Nonempty I] in
theorem period_floor (R : NormalChart X Y I) {T : Current X p}
    (ht : (T,r) ∈ Q.tests) (hr : 0 < r) (hq : Q.supported S)
    (hs : IsCompact S) (ho : IsOpen U) (hi : S ⊆ U) :
    ∃ c : ℝ, 0 < c ∧ ∀ β, R.Member Q U β → c ≤ size (volume.restrict U) β := by
  obtain ⟨δ,hδ,hv⟩ := hs.exists_cthickening_subset_open ho hi
  let W := thickening δ S
  have hw : IsOpen W := isOpen_thickening
  have hc : IsCompact (closure W) := hs.cthickening.of_isClosed_subset isClosed_closure
    (closure_thickening_subset_cthickening δ S)
  have hu : closure W ⊆ U := (closure_thickening_subset_cthickening δ S).trans hv
  have ht' (x : X) (hx : x ∈ S) (y : X) (hy : y ∈ closedBall (0:X) (δ/2)) : x+y ∈ W := by
    refine mem_thickening_iff.mpr ⟨x,hx,?_⟩
    rw [dist_eq_norm,add_sub_cancel_left]
    exact (mem_closedBall_zero_iff.mp hy).trans_lt (half_lt_self hδ)
  obtain ⟨C,hC,hm⟩ := R.mean_bound (Q.cycles _ ht) (hq _ ht) hs hw hc (half_pos hδ) ht'
  refine ⟨(r/C)^2/2,by positivity,fun β hβ => ?_⟩
  obtain ⟨α,hα,ha⟩ := hβ.localRep W hw hc hu
  let μ := volume.restrict W
  have hle : μ ≤ volume.restrict U := Measure.restrict_mono_set _ (subset_closure.trans hu)
  have hf : MemLp β 2 μ := hβ.finite.mono_measure hle
  have hh (i : ℕ) : (r/C)^2/2 ≤ size μ β + size μ (β - R.field (α i)) := by
    have h := hm (α i) (hα i).1
    have he : T (α i) = r := (hα i).2 _ ht
    change |T (α i)| ≤ _ at h
    rw [he,abs_of_pos hr] at h
    have hb := (div_le_iff₀' hC).mpr h
    have hl := (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mpr hb
    rw [Real.sq_sqrt (Quadratic.pos _ _)] at hl
    have hu' := size_sub hf (ha.1 i)
    rw [sub_sub_cancel] at hu'
    change (r / C)^2 ≤ size μ (R.field (α i)) at hl
    linarith
  have hlim := (tendsto_const_nhds (x:=size μ β)).add ha.2
  rw [add_zero] at hlim
  refine (ge_of_tendsto hlim (Eventually.of_forall hh)).trans ?_
  exact integral_mono_measure hle (Eventually.of_forall fun _ => sq_nonneg _)
    (Quadratic.integrable hβ.finite)

theorem Initial.value_pos (h : R.Initial N K L) {T : Current X p}
    (ht : (T,r) ∈ Q.tests) (hr : 0 < r) (hq : Q.supported S)
    (hs : IsCompact S) (hi : S ⊆ R.contactDomain K L) :
    0 < R.initialValue K L Q := by
  obtain ⟨c,hc,hC⟩ := R.period_floor ht hr hq hs (R.contact_open h.first L) hi
  obtain ⟨b,hb,hB⟩ := h.coercive p
  apply lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (mul_pos hb hc))
  refine le_iInf fun β => le_iInf fun hβ => ?_
  by_cases ht : R.radialEnergy K L K β = ⊤
  · rw [ht]; exact le_top
  exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hC _ hβ) hb.le)).trans
    (hB _ hβ.meas ht).2

end NormalChart
end Paper
end
