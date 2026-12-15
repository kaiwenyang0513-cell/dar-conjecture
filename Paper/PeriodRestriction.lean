module

public import Paper.CommonRecovery

@[expose] public section

open MeasureTheory Set Filter Topology ConvexVol
open scoped Pointwise RealInnerProductSpace ENNReal symmDiff
noncomputable section
namespace Paper
open ConvexVol.Caps ConvexVol.Tilt ConvexVol.Sharp

open ConvexVol.Radial Metric SupportSets CutFamily
open scoped ContDiff
open Sections Sections.SmoothBody Matrix Module
open scoped Matrix.Norms.Operator MatrixOrder
namespace NormalChart
variable {X Y I : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [LinearOrder I] [Fintype I]
    [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] {K L D : Set Y} {i j : I} {x v : X}
    {s t r : ℝ} {z : ℝ × X} {u w : Y}
variable {N : NormalChart X Y I}

open WithLp
variable {R : NormalChart X Y I} {a b c : ℝ} {p : ℕ} {A U : Set X} {y : Y}

variable (R : NormalChart X Y I)

open Compound DeRham Quadratic
variable {S W : Set X} {T : Current X p} {α β : Smooth X p} {M δ : ℝ}

/-! ## Restricting a cycle to a compact carrier -/

def restrictForm (S : Set X) (p : ℕ) : Smooth X p →ₗ[ℝ] C(S,Idx I p → ℝ) where
  toFun α := ⟨fun x => R.field α x.val,(R.field_continuous α).comp continuous_subtype_val⟩
  map_add' := by intro α β; ext x; rfl
  map_smul' := by intro a α; ext x; rfl

omit [FiniteDimensional ℝ Y] in
theorem restriction_bound [CompactSpace S] (hb : T.BoundedOn S) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ α : Smooth X p, |T α| ≤ M * ‖R.restrictForm S p α‖ := by
  obtain ⟨M,hM,h⟩ := hb
  let L := Bochner.reconstruct R.e.toBasis p
  refine ⟨M*‖L‖,mul_nonneg hM (norm_nonneg L),fun α => ?_⟩
  rw [mul_assoc]
  apply h α _ (by positivity)
  intro x hx
  calc
    ‖α.val x‖ = ‖L (R.field α x)‖ := by rw [field];unfold L;rw [Bochner.reconstruct_coefficients]
    _ ≤ ‖L‖ * ‖R.field α x‖ := L.le_opNorm _
    _ ≤ _ := mul_le_mul_of_nonneg_left ((R.restrictForm S p α).norm_coe_le_norm ⟨x,hx⟩)
      (norm_nonneg L)

def periodLevel (S : Set X) (T : Current X p) (r : ℝ) :=
  closure ((R.restrictForm S p) '' {α | T α = r})

omit [FiniteDimensional ℝ Y] in
theorem periodLevel_convex (S : Set X) (T : Current X p) (r : ℝ) : Convex ℝ (R.periodLevel S T r) := by
  apply Convex.closure
  apply Convex.linear_image
  intro α hα β hβ a b ha hb he
  change T α = r at hα
  change T β = r at hβ
  change T _ = r
  rw [map_add,map_smul,map_smul,hα,hβ,← add_smul,he,one_smul]

omit [FiniteDimensional ℝ Y] in
theorem periodLevel_lower [CompactSpace S] {F : C(S,Idx I p → ℝ)}
    (h : ∀ α : Smooth X p, |T α| ≤ M * ‖R.restrictForm S p α‖)
    (hf : F ∈ R.periodLevel S T r) : |r| ≤ M * ‖F‖ := by
  refine closure_minimal (t:={f : C(S,Idx I p → ℝ) | |r| ≤ M * ‖f‖}) ?_
    (isClosed_le continuous_const (continuous_const.mul continuous_norm)) hf
  rintro _ ⟨α,hα,rfl⟩
  change T α = r at hα
  exact hα ▸ h α

end NormalChart
end Paper
end
