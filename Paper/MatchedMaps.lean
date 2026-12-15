module

public import Paper.CellIntegrals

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

variable {f g : E → ℝ} {J F G : Set E} {η : ℝ} {m k : ℕ}

open Triangle
variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} {φ : E → ℝ}
    {u v w : E → ℝ} {δ ε α β A B C D H : ℝ} {n l : ℕ}

namespace Partition
variable (P : Partition μ J φ η m)

/-! ## The simultaneous transports for the two lists of labels -/

/-- The same source distribution goes to the two normalized targets.
The first family is tilted with exponent one and the second with s−1. -/
structure Matching (P : Partition μ J φ η m) (F G : Set E)
    (f g u : E → ℝ) (s : ℝ) where
  left : Fin (m+1) → ℝ
  right : Fin (m+1) → ℝ
  Y : ∀ i, Plan (P.part i) (F ∩ cell P.L left i)
    (normalized J μ u) (normalized F μ (tilted f 1 P.L left)) (Module.finrank ℝ E)
  Z : ∀ i, Plan (P.part i) (G ∩ cell P.L right i)
    (normalized J μ u) (normalized G μ (tilted g (s-1) P.L right)) (Module.finrank ℝ E)
  joint : ∀ i, Substitute (Y i) (Z i) μ

theorem matching [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] (hs : 1 < s)
    (hf : Patch F f) (hg : Patch G g) (hu : Patch J u) :
    Nonempty (Matching P F G f g u s) := by
  obtain ⟨a,ha⟩ := P.match_target hu hf zero_lt_one
  obtain ⟨b,hb⟩ := P.match_target hu hg (sub_pos.mpr hs)
  choose Y Z hj using fun i => knothe μ (P.source (hu.normalize μ) i)
    (ha i).1 (hb i).1 (ha i).2 (hb i).2
  exact ⟨a,b,Y,Z,hj⟩

namespace Matching

variable {P} (R : Matching P F G f g u s) (i : Fin (m+1))

def first := tilted f 1 P.L R.left
def second := tilted g (s-1) P.L R.right
def sumLabel (v : E → ℝ) := tilted v ((s-1)/s) P.L (R.left+R.right)

def sumPull (v : E → ℝ) (i : Fin (m+1)) (x : E) :=
  R.sumLabel v ((R.Y i).toFun x + (R.Z i).toFun x) *
    ∏ j, ((R.Y i).diag x j + (R.Z i).diag x j)

def targetPull (v : E → ℝ) (α β : ℝ) (i : Fin (m+1)) (x : E) :=
  v (α • x + β • (R.Z i).toFun x) * ∏ j, (α+β*(R.Z i).diag x j)

omit [BorelSpace E] in
theorem first_change (h : 0 < ∫ y in F, R.first y ∂μ) (hx : x ∈ P.part i) :
    R.first ((R.Y i).toFun x) * (∏ j, (R.Y i).diag x j) =
      (∫ y in F, R.first y ∂μ) * normalized J μ u x := by
  have he := (R.Y i).change x hx
  rw [← he]
  change _ = _ * (R.first _ / (∫ y in F, R.first y ∂μ) * _)
  rw [← mul_assoc,mul_div_cancel₀ _ h.ne']

omit [BorelSpace E] in
theorem second_change (h : 0 < ∫ z in G, R.second z ∂μ) (hx : x ∈ P.part i) :
    R.second ((R.Z i).toFun x) * (∏ j, (R.Z i).diag x j) =
      (∫ z in G, R.second z ∂μ) * normalized J μ u x := by
  have he := (R.Z i).change x hx
  rw [← he]
  change _ = _ * (R.second _ / (∫ y in G, R.second y ∂μ) * _)
  rw [← mul_assoc,mul_div_cancel₀ _ h.ne']

end Matching

end Partition

end Cells
end Paper
end
