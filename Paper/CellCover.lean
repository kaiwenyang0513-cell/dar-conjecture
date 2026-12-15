module

public import Paper.StrictCells
public import Paper.Hyperplane

@[expose] public section

open MeasureTheory Set Filter Topology ConvexVol
open scoped Pointwise RealInnerProductSpace ENNReal symmDiff
noncomputable section
namespace Paper
open ConvexVol.Caps ConvexVol.Tilt ConvexVol.Sharp

namespace Cells
open Real Scalar
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} {L : ι → E →L[ℝ] ℝ} {a b : ι → ℝ} {i j : ι} {x y : E}
    {r s : ℝ} {S : Set E}

/-! ## Almost-everywhere partition and stability of the winning index -/

variable [Fintype ι]

theorem stable (hx : x ∈ cell L a i) :
    ∀ᶠ b in 𝓝 a, x ∈ cell L b i := by
  change ∀ᶠ b in 𝓝 a, ∀ j, j ≠ i → L j x + b j < L i x + b i
  apply eventually_all.mpr
  intro j
  by_cases he : j = i
  · exact Eventually.of_forall fun _ hn => False.elim (hn he)
  · exact (isOpen_lt (f := fun b : ι → ℝ => L j x + b j)
      (g := fun b : ι → ℝ => L i x + b i) (by fun_prop) (by fun_prop)).eventually_mem (hx _ he)
        |>.mono fun _ h _ => h

theorem cover_point [Nonempty ι]
    (hne : ∀ i j, i ≠ j → L i x + a i ≠ L j x + a j) :
    ∃ i, x ∈ cell L a i := by
  obtain ⟨i,hi,he⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j => L j x + a j)
  refine ⟨i,fun j hj => lt_of_le_of_ne ?_ (hne j i hj)⟩
  rw [← he]
  exact Finset.le_sup' (fun k => L k x + a k) (Finset.mem_univ j)

omit [Fintype ι] in
theorem restrict_cell {κ : Type*} (e : κ ↪ ι) (j : κ) (h : x ∈ cell L a (e j)) :
    x ∈ cell (L ∘ e) (a ∘ e) j :=
  fun k hk => h (e k) (e.injective.ne hk)

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    (μ : Measure E) [μ.IsAddHaarMeasure]

omit [Fintype ι] in
theorem no_tie (hl : Function.Injective L) (a : ι → ℝ) (hne : i ≠ j) :
    ∀ᵐ x ∂μ, L i x + a i ≠ L j x + a j := by
  have h := Graphs.linear_level_null μ (L i - L j) (sub_ne_zero.mpr (hl.ne hne)) (a j-a i)
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp h] with x hx
  change ¬ (L i - L j) x = _ at hx
  rw [_root_.sub_apply] at hx
  intro he
  apply hx
  linarith

theorem cover [Nonempty ι] (hl : Function.Injective L) (a : ι → ℝ) :
    ∀ᵐ x ∂μ, ∃ i, x ∈ cell L a i := by
  suffices ∀ᵐ x ∂μ, ∀ i j, i ≠ j → L i x + a i ≠ L j x + a j from
    this.mono fun _ h => cover_point h
  exact ae_all_iff.mpr fun _ => ae_all_iff.mpr fun _ =>
    ae_all_iff.mpr fun hn => no_tie μ hl a hn

theorem cover_on [Nonempty ι] (hl : Function.Injective L) (a : ι → ℝ) (S : Set E) :
    ∀ᵐ x ∂μ.restrict S, ∃ i, x ∈ cell L a i :=
  ae_restrict_of_ae (cover μ hl a)

end Cells
end Paper
end
