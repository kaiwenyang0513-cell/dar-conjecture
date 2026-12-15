module

public import Paper.CorrectedMeshes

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

namespace Mesh
variable (T : Mesh X)

/-! ## Polytopes for a common sequence of refined partitions -/

open TopologicalSpace

theorem Data.solutions {T : Mesh X} (G : Data T D) (hd : Window D) {k : ℕ → ℕ}
    (hk : Tendsto k atTop atTop) (hc : 0 < c) (hw : ∀ i, Width (G.measures (k i)) c) :
    ∃ (A : ℕ → NonemptyCompacts X) (S : Set X),
      Realizes D (G.measures ∘ k) A ∧ IsCompact S ∧ ∀ n, (A n : Set X) ⊆ S := by
  have : ∀ n, IsFiniteMeasure ((G.measures ∘ k) n) := fun n => G.finite _
  exact realize hd (fun n => G.on (k n)) (fun n => G.balanced (k n)) hc hw (G.limit.subseq hk)

theorem Data.poly {T : Mesh X} (G : Data T D) (hw : Window K)
    {k : ℕ} (he : marginal K = G.measures k) : Polytope K := by
  obtain ⟨S,hf,hs⟩ := G.discrete k
  exact polytope hw hf (he.symm ▸ hs)

theorem polytopes {m : ℕ} (hm : 0 < m) (hr : m+1 = d)
    (hk : Window K) (hl : Window L) :
    ∃ (k : ℕ → ℕ) (U V : ℕ → Set X), Tendsto k atTop atTop ∧
      (∀ i, Window (U i) ∧ Window (V i) ∧ Polytope (U i) ∧ Polytope (V i) ∧
        (marginal K).map (T.send (k i)) ≤ marginal (U i) ∧
        (marginal L).map (T.send (k i)) ≤ marginal (V i)) ∧
      Weak (fun i => marginal (U i + V i)) (marginal (K+L)) := by
  obtain ⟨G⟩ := T.corrected hk
  obtain ⟨H⟩ := T.corrected hl
  obtain ⟨c,hc,hC⟩ := G.width
  obtain ⟨b,hb,hB⟩ := H.width
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hC.and hB)
  let n (i : ℕ) := i + N
  have hn : Tendsto n atTop atTop := tendsto_add_atTop_nat N
  obtain ⟨A,S,hA,hs,ha⟩ := G.solutions hk hn hc fun i => (hN _ (Nat.le_add_left N i)).1
  obtain ⟨B,W,hB,hw,hb⟩ := H.solutions hl hn hb fun i => (hN _ (Nat.le_add_left N i)).2
  obtain ⟨P,Q,f,hf,hp,hq⟩ := Selection.blaschke (hs.union hw)
    (A:=A) (B:=B) (fun i => (ha i).trans subset_union_left)
    (fun i => (hb i).trans subset_union_right)
  have : ∀ j, IsFiniteMeasure (((G.measures ∘ n) ∘ f) j) := fun j => G.finite _
  have : ∀ j, IsFiniteMeasure (((H.measures ∘ n) ∘ f) j) := fun j => H.finite _
  obtain ⟨U,V,hu,hv,he,hd,ht⟩ := joint_inverse hm hr (hA.subseq hf.tendsto_atTop)
    (hB.subseq hf.tendsto_atTop) hp hq
  refine ⟨n ∘ f,U,V,hn.comp hf.tendsto_atTop,fun i => ?_,ht⟩
  exact ⟨hu i,hv i,G.poly (hu i) (he i),H.poly (hv i) (hd i),
    (G.larger _).trans_eq (he i).symm,(H.larger _).trans_eq (hd i).symm⟩

end Mesh

end Area

end Paper
end
