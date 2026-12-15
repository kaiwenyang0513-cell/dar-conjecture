module

public import Paper.AreaTranslations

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

open ConvexVol.Radial Metric SupportSets CutFamily Sections
namespace Area
variable [Nontrivial X] {u x y z : X} {t s a b c r : ℝ}

open Equality
variable {φ : X → ℝ} {σ τ : Measure X}

variable [IsFiniteMeasure σ] [IsFiniteMeasure τ]

open TopologicalSpace
variable {A B : ℕ → NonemptyCompacts X} {P Q : NonemptyCompacts X}
    {νs τs : ℕ → Measure X} [∀ n, IsFiniteMeasure (νs n)]

/-! ## Choosing volume maximizers for a convergent sequence of prescribed measures -/

def factor (D : Set X) (νs : ℕ → Measure X) (A : ℕ → NonemptyCompacts X) (n : ℕ) :=
  (d:ℝ)*volume.real (A n : Set X)/work (νs n) D

structure Realizes (D : Set X) (νs : ℕ → Measure X) (A : ℕ → NonemptyCompacts X) : Prop where
  body : Window D
  sphere : ∀ n, OnSphere (νs n)
  limit : Weak νs (marginal D)
  bodies : ∀ n, Window (A n : Set X)
  positive : ∀ n, 0 < work (νs n) D
  charges : ∀ n, work (νs n) (A n) ≤ work (νs n) D
  volumes : ∀ n, volume.real D ≤ volume.real (A n : Set X)
  measure : ∀ n, marginal (A n : Set X) = ENNReal.ofReal (factor D νs A n) • νs n

theorem realize (hd : Window D) (hs : ∀ n, OnSphere (νs n))
    (hb : ∀ n, Balanced (νs n)) (hc : 0 < c) (hw : ∀ n, Width (νs n) c)
    (ht : Weak νs (marginal D)) :
    ∃ (A : ℕ → NonemptyCompacts X) (S : Set X),
      Realizes D νs A ∧ IsCompact S ∧ ∀ n, (A n : Set X) ⊆ S := by
  choose B hB ha hv he using fun n => prescribed (hs n) (hb n) hc (hw n) hd
  let A (n : ℕ) : NonemptyCompacts X := ⟨⟨B n,(hB n).compact⟩,(hB n).ne⟩
  have hh : Tendsto (fun n => work (νs n) D) atTop (𝓝 (work (marginal D) D)) :=
    ht _ hd.continuous
  obtain ⟨M,hM⟩ := hh.bddAbove_range
  exact ⟨A,_,⟨hd,hs,ht,hB,fun n => positive_work (hs n) hc (hw n) hd,ha,hv,he⟩,isCompact_closedBall (0:X) (M/c),
    fun n => work_bound (hs n) hc (hw n) (hB n) ((ha n).trans (hM (mem_range_self n)))⟩

namespace Realizes
variable (h : Realizes D νs A)
include h

omit [∀ n, IsFiniteMeasure (νs n)] in
theorem subseq {k : ℕ → ℕ} (hk : Tendsto k atTop atTop) :
    Realizes D (νs ∘ k) (A ∘ k) :=
  ⟨h.body,fun n => h.sphere (k n),h.limit.subseq hk,fun n => h.bodies (k n),fun n => h.positive (k n),
    fun n => h.charges (k n),
    fun n => h.volumes (k n),fun n => h.measure (k n)⟩

theorem inverse (ha : Tendsto A atTop (𝓝 P)) :
    (∃ x : X, D = x +ᵥ (P : Set X)) ∧ Tendsto (factor D νs A) atTop (𝓝 1) := by
  have hw (n) := (h.bodies n).toSolid
  have hp := Selection.solid ha hw (h.body.pos volume) h.volumes
  have hv := Selection.volume_convex ha hw
  have ht : Tendsto (fun n => work (νs n) D) atTop (𝓝 (work (marginal D) D)) :=
    h.limit _ h.body.continuous
  have hl := work_limit ha hp hw h.sphere h.limit
  have he := le_of_tendsto_of_tendsto hl ht (Eventually.of_forall h.charges)
  obtain ⟨heq,hx⟩ := rigid h.body hp he (ge_of_tendsto' hv h.volumes)
  refine ⟨hx,?_⟩
  have hm := (hv.const_mul (d:ℝ)).div ht (work_pos h.body).ne'
  rw [heq,← work_self h.body,div_self (work_pos h.body).ne'] at hm
  exact hm

end Realizes

end Area

end Paper
end
