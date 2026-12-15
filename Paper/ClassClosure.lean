module

public import Paper.VectorClosure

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

variable [Nontrivial Y]

open Compound RegularGauge
variable {B C η δ : ℝ} {n : ℕ}

open Equality Windows
variable {R} {P Z : ℕ → Set Y} {q : ℕ → X} {H : ℝ≥0∞}

open DeRham Bochner.Minimum Quadratic
variable [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    {Q : Periods X p} {S W : Set X} {β : X → Idx I p → ℝ} {α : Smooth X p}

variable {g : X → Idx I p → ℝ} {C₀ : ℝ}

/-! ## Testing the local period class by Hilbert space separation -/

def repFields (R : NormalChart X Y I) (Q : Periods X p) (W : Set X) :=
  R.field '' {α | Q.represents W α}

def ceiling (R : NormalChart X Y I) (Q : Periods X p) (W : Set X)
    (g : X → Idx I p → ℝ) (r : ℝ) :=
  ∀ α : Smooth X p, Q.represents W α → (∫ x in W, R.field α x ⬝ᵥ g x) ≤ r

omit [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
  [FiniteDimensional ℝ Y] [Nontrivial Y] in
theorem rep_convex (R : NormalChart X Y I) (Q : Periods X p) (W : Set X) :
    Convex ℝ (R.repFields Q W) := by
  rintro _ ⟨α,hα,rfl⟩ _ ⟨η,hη,rfl⟩ a b _ _ he
  refine ⟨a • α+b • η,?_,?_⟩
  · refine ⟨fun x hx => ?_,fun z hz => ?_⟩
    · change DeRham.atPoint x (exterior _) = _
      rw [map_add,map_smul,map_smul,map_add,map_smul,map_smul,
        DeRham.at_apply,DeRham.at_apply,hα.1 x hx,hη.1 x hx,smul_zero,smul_zero,zero_add]
    rw [map_add,map_smul,map_smul,hα.2 z hz,hη.2 z hz,← add_smul,he,one_smul]
  funext x
  change Bochner.coefficients R.e.toBasis p (a • α.val x + b • η.val x) = _
  rw [map_add,map_smul,map_smul]
  rfl

omit [MeasurableSpace Y] [BorelSpace Y] [Nontrivial Y] [FiniteDimensional ℝ Y] in
theorem field_mem (R : NormalChart X Y I) (hs : IsCompact (closure W)) (α : Smooth X p) :
    MemLp (R.field α) 2 (volume.restrict W) := by
  have hc := R.field_continuous α
  rw [memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable]
  exact ((hc.norm.pow 2).continuousOn.integrableOn_compact hs).mono_set subset_closure

omit [MeasurableSpace Y] [BorelSpace Y] [Nontrivial Y] [FiniteDimensional ℝ Y] in
theorem rep_of_bound (R : NormalChart X Y I) (hs : IsCompact (closure W))
    (hb : MemLp β 2 (volume.restrict W))
    (hh : ∀ g : X → Idx I p → ℝ, Measurable g → MemLp g 2 (volume.restrict W) →
      ∀ r, R.ceiling Q W g r → (∫ x in W, β x ⬝ᵥ g x) ≤ r) :
    ∃ α : ℕ → Smooth X p, (∀ n, Q.represents W (α n)) ∧
      Small (volume.restrict W) (fun n => β - R.field (α n)) := by
  have hu : ∀ b ∈ R.repFields Q W, MemLp b 2 (volume.restrict W) := by
    rintro b ⟨a,_,rfl⟩
    exact R.field_mem hs _
  obtain ⟨b,hb',he⟩ := test_closure (R.rep_convex Q W) hu hb
    (fun g hg hl r h => hh g hg hl r fun α ha => h _ ⟨α,ha,rfl⟩)
  choose α ha he' using hb'
  refine ⟨α,ha,?_⟩
  rwa [show (fun n => β - R.field (α n)) = (fun n => β - b n) from
    funext fun i => congrArg (β - ·) (he' i)]

end NormalChart
end Paper
end
