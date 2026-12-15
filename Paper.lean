module

public import Paper.BoundarySegments
public import Paper.MainTheorems
public import Paper.PrincipalCurvature

@[expose] public section

/-! # Dar's conjecture in all positive dimensions

The statement below uses only standard Mathlib notions.
The sharper centroid bound, weighted inequality, equality cases and
stability results are stated in `Paper.Statement`.
-/

open MeasureTheory Set
open scoped Pointwise

namespace Paper

/-- The maximal intersection is positive, is attained, and satisfies Dar's inequality. -/
theorem dar_conjecture (d : ℕ) (hd : 0 < d) (P Q : Set (EuclideanSpace ℝ (Fin d)))
    (hP : IsCompact P) (cP : Convex ℝ P) (iP : (interior P).Nonempty)
    (hQ : IsCompact Q) (cQ : Convex ℝ Q) (iQ : (interior Q).Nonempty) :
    let M := ⨆ z : EuclideanSpace ℝ (Fin d), volume.real (P ∩ (z +ᵥ Q))
    0 < M ∧
    IsGreatest (range fun z : EuclideanSpace ℝ (Fin d) => volume.real (P ∩ (z +ᵥ Q))) M ∧
    (volume.real (P + Q)) ^ (1 / (d : ℝ)) ≥
      M ^ (1 / (d : ℝ)) + (volume.real P * volume.real Q / M) ^ (1 / (d : ℝ)) := by
  obtain ⟨hp,hm,hmax,h₁,h₂,_⟩ := dar_A d hd P Q ⟨hP,cP,iP⟩ ⟨hQ,cQ,iQ⟩
  refine ⟨hp.trans_le hm,hmax,?_⟩
  simpa only [bestOverlap,rhs,root,one_div] using h₁.trans h₂

end Paper
