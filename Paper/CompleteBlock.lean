module

public import Paper.SplitFrame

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

namespace Coordinate
open WithLp Compound DirectionsLemma
variable {k m n : ℕ} {v : Fin k → X} {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [FiniteDimensional ℝ Y]
omit [MeasurableSpace X] [BorelSpace X]

/-! ## Completing a chosen minor by its complementary coordinates -/

variable {F : Frame X Y} {e : X} (b : OrthonormalBasis (Fin n) ℝ Y)

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] in
theorem normal_block (he : F.Normal e) (s : Idx (Fin n) k) :
    (block b F s).Normal e := by
  refine ⟨he.unit,?_⟩
  ext i
  rw [block_apply,he.perp,map_zero]
  rfl

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] in
theorem perp_blocks (F : Frame X Y) {s : Idx (Fin n) k} {t : Idx (Fin n) m}
    (ht : ∀ i : Fin k, ∀ j : Fin m, pick s i ≠ pick t j) (y : Rn m) :
    (block b F s).proj ((block b F t).emb y) = 0 := by
  ext i
  rw [block_apply]
  change b.repr (F.proj (F.emb (assemble (b ∘ pick t) y))) (pick s i) = 0
  rw [F.retract,b.repr_apply_apply,assembled,inner_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [real_inner_smul_right,Function.comp_apply,orthonormal_iff_ite.mp b.orthonormal,
    ite_eq_right (ht i j),mul_zero]

theorem subset_card (s : Idx (Fin n) k) : k ≤ n := by
  simpa only [show s.val.card = k from s.property,Fintype.card_fin] using Finset.card_le_univ s.val

def complement (s : Idx (Fin n) k) : Idx (Fin n) (n-k) :=
  powersetCard.compl ((Nat.sub_add_cancel (subset_card s)).trans (Fintype.card_fin n).symm) s

def complete (he : F.Normal e) (hr : n+1=d) (s : Idx (Fin n) k) : Split X k (n-k) where
  A := block b F s
  B := block b F (complement s)
  e := e
  normalA := normal_block b he s
  normalB := normal_block b he _
  perp := perp_blocks b F fun i j h => by
    have hn : pick (complement s) j ∉ s :=
      powersetCard.mem_compl.mp (pick_mem (complement s) j)
    exact hn (h ▸ pick_mem s i)
  dim := by rw [Nat.add_sub_of_le (subset_card s),hr]

abbrev AnySplit (X : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X] :=
  Σ k m : ℕ, Split X k m

def pack (he : F.Normal e) (hr : n+1=d) (s : Idx (Fin n) k) : AnySplit X :=
  ⟨k,n-k,complete b he hr s⟩

end Coordinate

end Sections
end Paper
end
