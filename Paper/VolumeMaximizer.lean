module

public import Paper.WeakSupport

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

/-! ## The variational construction for the discrete Minkowski theorem -/

structure Maximizer (σ : Measure X) (a : ℝ) (D : Set X) : Prop extends Window D where
  allowed : work σ D ≤ a
  largest : ∀ L, Window L → work σ L ≤ a → volume.real L ≤ volume.real D

omit [Nontrivial X] in
theorem maximize (hs : OnSphere σ) (hb : Balanced σ) (hc : 0 < c) (hw : Width σ c)
    (hk : Window K) : ∃ D, Maximizer σ (work σ K) D := by
  let M := work σ K
  let W : Set ℝ := {r | ∃ D, Window D ∧ work σ D ≤ M ∧ volume.real D = r}
  have hn : volume.real K ∈ W := ⟨K,hk,le_rfl,rfl⟩
  let B := closedBall (0:X) (M/c)
  have hB : IsCompact B := isCompact_closedBall _ _
  have hu : BddAbove W := by
    refine ⟨volume.real B,?_⟩
    rintro _ ⟨D,hd,ha,rfl⟩
    exact measureReal_mono (work_bound hs hc hw hd ha) hB.measure_lt_top.ne
  have hp : 0 < sSup W := (hk.pos volume).trans_le (le_csSup hu hn)
  obtain ⟨r,_,ht,hr⟩ := exists_seq_tendsto_sSup ⟨_,hn⟩ hu
  have hh (n : ℕ) : ∃ A : NonemptyCompacts X, Window (A : Set X) ∧ work σ A ≤ M ∧
      volume.real (A : Set X) = r n ∧ (A : Set X) ⊆ B := by
    obtain ⟨D,hd,ha,he⟩ := hr n
    exact ⟨⟨⟨D,hd.compact⟩,hd.ne⟩,hd,ha,he,work_bound hs hc hw hd ha⟩
  choose U hU hM hV hS using hh
  obtain ⟨P,_,k,hk',ha⟩ :=
    (NonemptyCompacts.isCompact_subsets_of_isCompact hB).tendsto_subseq (x:=U) hS
  have hl := Selection.volume_convex ha (fun n => (hU (k n)).toSolid)
  have he : volume.real (P : Set X) = sSup W :=
    tendsto_nhds_unique_of_eventuallyEq hl (ht.comp hk'.tendsto_atTop)
      (Eventually.of_forall (fun n => hV (k n)))
  have hd := solid_of_pos P.isCompact (Selection.convex ha (fun n => (hU (k n)).convex))
    (μ:=volume) (he.symm ▸ hp : 0 < volume.real (P : Set X))
  have hlim := work_limit (νs:=fun _ => σ) (σ:=σ) ha hd (fun n => (hU (k n)).toSolid)
    (fun _ => hs) (fun _ _ => tendsto_const_nhds)
  refine ⟨align volume P,(alignment volume hd).toWindow,?_,?_⟩
  · rw [work_aligned hs hb hd]
    exact le_of_tendsto' hlim (fun n => hM (k n))
  intro L hL hl'
  rw [aligned_volume,he]
  exact le_csSup hu ⟨L,hL,hl',rfl⟩

end Area

end Paper
end
