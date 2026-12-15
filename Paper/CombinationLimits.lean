module

public import Paper.RoundedCombinations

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

open TopologicalSpace
omit [MeasurableSpace X] [BorelSpace X]

/-! ## Hausdorff limits of finite Minkowski combinations -/

def Approaches (Z : ℕ → Set X) (D : Set X) : Prop :=
  ∃ (A : ℕ → NonemptyCompacts X) (P : NonemptyCompacts X),
    (∀ k, (A k : Set X) = Z k) ∧ (P : Set X) = D ∧ Tendsto A atTop (𝓝 P)

namespace Approaches

variable {Z W : ℕ → Set X}
omit [FiniteDimensional ℝ X]

omit [InnerProductSpace ℝ X] in
theorem add (h : Approaches Z K) (g : Approaches W L) :
    Approaches (fun k => Z k + W k) (K+L) := by
  obtain ⟨A,P,ha,hp,ht⟩ := h
  obtain ⟨B,Q,hb,hq,hs⟩ := g
  refine ⟨_,_,?_,?_,Selection.sum_limit ht hs⟩
  · intro k
    rw [Selection.sum_coe,ha,hb]
  · rw [Selection.sum_coe,hp,hq]

theorem scale (h : Approaches Z D) (t : ℝ) :
    Approaches (fun k => t • Z k) (t • D) := by
  obtain ⟨A,P,ha,hp,ht⟩ := h
  have hc : Continuous (fun x : X => t • x) := continuous_const.smul continuous_id
  refine ⟨_,_,?_,?_,(hc.nonemptyCompacts_map.tendsto _).comp ht⟩
  · intro k
    exact congrArg (fun D : Set X => t • D) (ha k)
  · rw [← hp]
    rfl

omit [InnerProductSpace ℝ X] in
theorem sum {ι : Type*} {A : ℕ → ι → Set X} {P : ι → Set X}
    (h : ∀ i, Approaches (fun k => A k i) (P i)) (s : Finset ι) :
    Approaches (fun k => ∑ i ∈ s, A k i) (∑ i ∈ s, P i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    let Q : NonemptyCompacts X := ⟨⟨{0},isCompact_singleton⟩,singleton_nonempty _⟩
    simp only [Finset.sum_empty]
    exact ⟨fun _ => Q,Q,fun _ => rfl,rfl,tendsto_const_nhds⟩
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

end Approaches

end Sections
end Paper
end
