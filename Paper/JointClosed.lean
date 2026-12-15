module

public import Paper.TimeDomination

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

open Equality Sections.Windows
namespace Sweep
variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    {K L D : Set Y} {a b c d s t r T M : ℝ} {u v w x y z : Y}
    {P Z : ℕ → Set Y} {q : ℕ → Y} {τ : ℕ → ℝ}

open Compound
variable [Nontrivial Y] {J : Type*} [LinearOrder J] [Fintype J] (e : OrthonormalBasis J ℝ Y)
    {p : ℕ} {β : Y → Idx J p → ℝ}

variable [MeasurableSpace Y] [BorelSpace Y] {f : ℝ → ℝ≥0∞}

open Bochner Bochner.Field Bochner.Minimum DeRham Quadratic
variable {S U : Set Y} {φ : Y → ℝ} {w : Total J} {γ : ℕ → Y → Idx J p → ℝ}

/-! ## Distributional closedness in the joint coordinates -/

def flat : Bochner.Field Y J where
  e := e.toBasis
  jet _ := ⟨1,0,0,0,transpose_one,transpose_zero,fun _ _ _ => rfl,
    fun _ _ _ => rfl,fun _ => by simp⟩
  weight _ := 1
  drift _ := 0

def testField (p : ℕ) (φ : Y → ℝ) (w : Total J) (y : Y) :=
  Bochner.project p (probe e.toBasis iot φ w y)

def Closed (U : Set Y) (β : Y → Idx J p → ℝ) :=
  ∀ φ : Y → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
    ∀ w, (∫ y in tsupport φ, β y ⬝ᵥ testField e p φ w y) = 0

omit [MeasurableSpace Y] [BorelSpace Y] [Nontrivial Y] [FiniteDimensional ℝ Y] in
theorem test_cont (p : ℕ) (hφ : ContDiff ℝ ∞ φ) (w : Total J) :
    Continuous (testField e p φ w) :=
  (Bochner.project p).continuous.comp (probe_smooth _ _ hφ w).continuous

omit [Nontrivial Y] in
theorem test_mem (p : ℕ) (hφ : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) (w : Total J) :
    MemLp (testField e p φ w) 2 (volume.restrict (tsupport φ)) := by
  have hc := test_cont e p hφ w
  exact (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mpr
    ((hc.norm.pow 2).continuousOn.integrableOn_compact hk)

omit [Nontrivial Y] [MeasurableSpace Y] [BorelSpace Y] [FiniteDimensional ℝ Y] in
theorem test_eq (a : Idx J p → ℝ) (φ : Y → ℝ) (w : Total J) (y : Y) :
    probe (flat e).e iot φ w y ⬝ᵥ embed p a = a ⬝ᵥ testField e p φ w y := by
  rw [dotProduct_comm,dot_embed]
  rfl

omit [Nontrivial Y] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    [LinearOrder J] [BorelSpace Y] in
theorem embed_mem {μ : Measure Y} (h : MemLp β 2 μ) :
    MemLp (fun y => embed p (β y)) 2 μ :=
  h.of_le_mul ((embed p).continuous.comp_aestronglyMeasurable h.aestronglyMeasurable)
    (Eventually.of_forall fun _ => (embed (I:=J) p).le_opNorm (β _))

omit [Nontrivial Y] in
theorem closed_iff (h : ∀ K : Set Y, IsCompact K → K ⊆ U → MemLp β 2 (volume.restrict K)) :
    Closed e U β ↔ (flat e).Closed volume U (fun y => embed p (β y)) := by
  rw [Field.closed_iff (fun K hk hi => embed_mem (h K hk hi))]
  simp only [test_eq,Closed]

omit [Nontrivial Y] in
theorem smooth_closed {α : Smooth Y p} (ha : ClosedOn α U) :
    Closed e U (fun y => coefficients e.toBasis p (α.val y)) := by
  have hs : Continuous (fun y => coefficients e.toBasis p (α.val y)) := (coefficients e.toBasis p).continuous.comp (DeRham.smooth α).continuous
  rw [closed_iff e (fun _ hk _ =>
    (memLp_two_iff_integrable_sq_norm hs.aestronglyMeasurable).mpr
      ((hs.norm.pow 2).continuousOn.integrableOn_compact hk))]
  change (flat e).Closed volume U (encode (flat e).e p α)
  apply Field.smooth_closed _ (fun _ _ => (encode_smooth _ _).contDiffAt)
  intro y hy
  rw [exterior_encode,encode_apply,ha _ hy,map_zero]

end Sweep
end Paper
end
