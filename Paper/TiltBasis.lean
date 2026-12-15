module

public import Paper.PartialDerivative
public import Paper.ChartColumns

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

open WithLp Module
variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
    {b₀ c₀ z₀ : Y} {v : X} {t : ℝ}

open Matrix Compound
open scoped MatrixOrder
variable {I : Type*} [LinearOrder I] [Fintype I] {p m : ℕ}
    {O : Set Y}

namespace Tilted
open Submodule
variable (b : OrthonormalBasis I ℝ Y) {ω : Idx I p → ℝ}
omit [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]

/-! ## A p-plane containing the columns of a simple form, also in the degenerate case -/

theorem extend_plane (E : Submodule ℝ Y) (he : finrank ℝ E ≤ p) (hp : p ≤ finrank ℝ Y) :
    ∃ F : Submodule ℝ Y, E ≤ F ∧ finrank ℝ F = p := by
  induction p,he using Nat.le_induction with
  | base => exact ⟨E,le_rfl,rfl⟩
  | succ n _ ih =>
    obtain ⟨F,hf,he⟩ := ih (by omega)
    obtain ⟨v,hv⟩ := F.exists_of_finrank_lt (by omega)
    have hx : v ∉ F := by simpa using hv 1 one_ne_zero
    exact ⟨F ⊔ ℝ ∙ v,hf.trans le_sup_left,(finrank_sup_span_singleton hx).trans (by rw [he])⟩

omit [LinearOrder I] in
theorem planes (hp : p ≤ Fintype.card I) (F : Matrix I (Fin p) ℝ) :
    ∃ E : Submodule ℝ Y, finrank ℝ E = p ∧
      ∃ u : Fin p → E, F = Coef.columns b (fun i => (u i : Y)) := by
  let v := fun i => b.repr.symm (toLp 2 (F.col i))
  have hv : finrank ℝ (span ℝ (range v)) ≤ p :=
    (finrank_range_le_card (R:=ℝ) v).trans_eq (Fintype.card_fin p)
  obtain ⟨E,hE,he⟩ := extend_plane (span ℝ (range v)) hv
    (hp.trans_eq (finrank_eq_card_basis b.toBasis).symm)
  have hu (i) : v i ∈ E := hE (subset_span (mem_range_self i))
  refine ⟨E,he,fun i => ⟨v i,hu i⟩,?_⟩
  ext i j
  simp only [Coef.columns,of_apply,v,LinearIsometryEquiv.apply_symm_apply,ofLp_toLp,col_apply]

omit [FiniteDimensional ℝ Y] in
theorem determinant_energy (M : Matrix I I ℝ) (F : Matrix I (Fin p) ℝ) :
    Compound.eval (Compound.lift p M) ((Compound.lift p F).col (full p)) =
      (Fᵀ * M * F).det := by
  rw [← mulVec_single_one,← eval_congr,← Compound.transpose,← Compound.mul,← Compound.mul,
    Compound.eval,mulVec_single_one,single_dotProduct,one_mul,col_apply,Compound.entry,full_pick]
  rfl

end Tilted

end Sections
end Paper
end
