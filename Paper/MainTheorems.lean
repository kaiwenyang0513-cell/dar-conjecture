module

public import Paper.WeightedInequality
public import Paper.Classification

@[expose] public section

namespace Paper

/-! # Main results of the simplified manuscript

The weighted inequality `dar_B` is proved in `Paper.WeightedInequality`.
The even-dimensional witnesses `dar_even_sharp` are constructed in `Paper.Boxes`.
The five statements are defined independently in `Paper.Statement`.
-/

/-- The two comparisons in (1.1), with attainment of the maximum. -/
theorem dar_A : TheoremA := A_of_B dar_B

/-- Equality in (1.2) and the two ordinary-volume equality cases. -/
theorem dar_C : TheoremC := C_of_B dar_B

/-- Corollary 1.1, the inverse bound and the interpolation estimates. -/
theorem dar_stability : Stability := stability_of_B dar_B

end Paper
