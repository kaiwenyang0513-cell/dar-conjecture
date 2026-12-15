module

public import Paper.Body
public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.Analysis.Convex.KreinMilman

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

/-! ## Removing closure in the finite-dimensional extreme point argument -/

namespace Hull
omit [MeasurableSpace X] [BorelSpace X]

def weights (n : ℕ) := Icc (0:Fin n → ℝ) 1 ∩ {w | ∑ i, w i = 1}

theorem weights_compact (n : ℕ) : IsCompact (weights n) :=
  isCompact_Icc.inter_right (isClosed_eq (by fun_prop) continuous_const)

def combinations (K : Set X) (n : ℕ) : Set X :=
  (fun p : (Fin n → ℝ) × (Fin n → X) => ∑ i, p.1 i • p.2 i) ''
    (weights n ×ˢ {z | ∀ i, z i ∈ K})

omit [FiniteDimensional ℝ X] in
theorem combinations_compact (hk : IsCompact K) (n : ℕ) :
    IsCompact (combinations K n) := by
  unfold combinations
  apply IsCompact.image _ (by fun_prop)
  exact (weights_compact n).prod (isCompact_pi_infinite (fun _ => hk))

theorem bounded_size (K : Set X) :
    convexHull ℝ K = ⋃ n ∈ Iic (d+1), combinations K n := by
  apply Subset.antisymm
  · intro x hx
    obtain ⟨ι,hi,z,w,hz,hind,hw,hs,he⟩ := eq_pos_convex_span_of_mem_convexHull hx
    let e := (Fintype.equivFin ι).symm
    refine mem_iUnion₂.mpr ⟨Fintype.card ι,hind.card_le_finrank_succ.trans
      (Nat.add_le_add_right (Submodule.finrank_le _) 1),(w ∘ e,z ∘ e),⟨⟨⟨fun i => (hw _).le,?_⟩,?_⟩,?_⟩,?_⟩
    · intro i
      exact (Finset.single_le_sum (f:=w) (fun j _ => (hw j).le) (Finset.mem_univ (e i))).trans_eq hs
    · exact (e.sum_comp w).trans hs
    · exact fun i => hz (mem_range_self _)
    exact (e.sum_comp (fun i => w i • z i)).trans he
  intro x hx
  obtain ⟨n,_,⟨w,z⟩,⟨hw,hz⟩,rfl⟩ := mem_iUnion₂.mp hx
  exact (convex_convexHull ℝ K).sum_mem (fun i _ => hw.1.1 i) hw.2
    (fun i _ => subset_convexHull ℝ _ (hz i))

theorem compact (hk : IsCompact K) : IsCompact (convexHull ℝ K) := by
  rw [bounded_size]
  exact (finite_Iic (d+1)).isCompact_biUnion fun n _ => combinations_compact hk n

theorem from_extremes (hd : IsCompact D) (hc : Convex ℝ D) (hk : IsCompact K)
    (h₁ : K ⊆ D) (h₂ : D.extremePoints ℝ ⊆ K) : D = convexHull ℝ K := by
  refine Subset.antisymm ?_ (convexHull_min h₁ hc)
  conv_lhs => rw [← closure_convexHull_extremePoints hd hc]
  exact closure_minimal (convexHull_mono h₂) (compact hk).isClosed

end Hull

end Paper
end
