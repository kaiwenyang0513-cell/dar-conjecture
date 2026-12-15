module

public import Paper.ClosedSmoothing
public import Paper.SmoothExtension

@[expose] public section

open Set Matrix Module Filter Topology
noncomputable section
namespace Paper
namespace Bochner
open Compound
variable {I J : Type*} [LinearOrder I] [LinearOrder J] [Fintype I] [Fintype J]
    {p : ℕ} {i j k : I} {A B C R : Matrix I I ℝ}

open DeRham
open scoped ContDiff
variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

open scoped Matrix.Norms.Operator MatrixOrder
variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {x v : X} {f g : X → Y} {u w : Y} {c : X → ℝ} {r : ℝ}

namespace Field
open Jet
variable {F : Field X I} {a b : X → Total I} {α β : Total I}

open MeasureTheory
variable [Nonempty I] [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [μ.IsAddHaarMeasure] {S U : Set X} {d : X → ℝ}

open Quadratic Metric

/-! ## Approximating the weighted trace on compact subsets -/

omit [MeasurableSpace X] [BorelSpace X] in
theorem extend_coeff (hv : ∀ x ∈ U, F.Valid x) (hs : IsCompact S) (hu : IsOpen U) (hi : S ⊆ U) :
    ∃ (V : Set X) (M : I → X → Op I), IsOpen V ∧ S ⊆ V ∧ V ⊆ U ∧
      (∀ i, ContDiff ℝ ∞ (M i)) ∧ (∀ i, HasCompactSupport (M i)) ∧
      ∀ i, EqOn (M i) (F.coefficient i) V := by
  obtain ⟨K,hk,h₁,h₂⟩ := exists_compact_between hs hu hi
  obtain ⟨c,hc,he,hz,ht,_⟩ := DeRham.cutoff hk hu h₂
  let M := fun (i : I) y => c y • F.coefficient i y
  refine ⟨interior K,M,isOpen_interior,h₁,interior_subset.trans h₂,?_,?_,?_⟩
  · intro i
    refine contDiff_iff_contDiffAt.mpr fun x => ?_
    by_cases hx : x ∈ U
    · exact hc.contDiffAt.smul ((hv _ hx).coefficient_smooth i)
    apply (contDiffAt_const (c:=(0:Op I))).congr_of_eventuallyEq
    filter_upwards [hz _ hx] with y hy
    exact (congrArg (· • F.coefficient i y) hy).trans (zero_smul _ _)
  · exact fun i => ht.smul_right
  intro i x hx
  exact (congrArg (· • F.coefficient i x) (he x (interior_subset hx)).eq_of_nhds).trans
    (one_smul _ _)

omit [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X] [Nonempty I] in
theorem Valid.dual_pos (h : F.Valid x) {α : Total I} (ha : α ≠ 0) :
    0 < α ⬝ᵥ F.dual x α := by
  rw [dual_pair]
  exact mul_pos h.positive (metric_pos h.pos ha)

theorem CoClosed.approximate (h : F.CoClosed μ U a) (ha : MemLp a 2 μ)
    (hv : ∀ x ∈ U, F.Valid x) (hs : IsCompact S) (hu : IsOpen U) (hi : S ⊆ U) :
    Small (μ.restrict S) (fun n => F.trace (Blur.mix μ n a)) := by
  obtain ⟨V,M,hV,hS,hU,hm,hk,he⟩ := extend_coeff hv hs hu hi
  have hw : Blur.Weak μ F.e V (fun i x => M i x (a x)) :=
    Blur.Weak.restrict h hU fun i x hx => by rw [he i hx]
  have hp (i) : MemLp (fun x => M i x (a x)) 2 μ := apply_compact ha (hm i).continuous (hk i)
  have ht := Small.sum (fun i => Blur.friedrichs (hm i) (hk i) ha (F.e i))
  have hd : ContinuousOn F.dual S :=
    fun x hx => (hv x (hi hx)).dual_smooth.continuousAt.continuousWithinAt
  obtain ⟨C,hC⟩ := inverse_bound hs hd (fun x hx _ => (hv _ (hi hx)).dual_pos)
  have hm' (n : ℕ) := Blur.mix_smooth (ha.locallyIntegrable (by norm_num)) n
  refine (ht.restrict S).dominated (C:=C) (fun n => square_on_compact hs (fun x hx =>
    ((hv _ (hi hx)).trace_smooth (hm' n).contDiffAt).continuousAt.continuousWithinAt)) ?_
  filter_upwards [Blur.interior_margin hs hV hS] with n hn
  filter_upwards [ae_restrict_mem hs.measurableSet] with x hx
  suffices (∑ i, Blur.comm μ (M i) (F.e i) n a x) =
      F.dual x (F.trace (Blur.mix μ n a) x) by
    rw [this]
    exact hC _ hx _
  have hg (i) : (fun y => M i y (Blur.mix μ n a y)) =ᶠ[𝓝 x]
      fun y => F.coefficient i y (Blur.mix μ n a y) :=
    (hV.eventually_mem (hS hx)).mono fun y hy => by dsimp only; rw [he i hy]
  simp only [Blur.comm,Finset.sum_sub_distrib]
  rw [hw.mixed hp (hn x hx).self_of_nhds,sub_zero,← (hv _ (hi hx)).operator (hm' n).contDiffAt]
  exact Finset.sum_congr rfl fun i _ => by rw [part,(hg i).fderiv_eq];rfl

end Field

end Bochner
end Paper
end
