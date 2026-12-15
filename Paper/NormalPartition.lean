module

public import Paper.ChartCells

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

open Module
variable {G : Generators K L} {C : Split X k m}

/-! ## Countable partition of the entire unit sphere -/

structure Band (G : Generators K L) where
  k : ℕ
  m : ℕ
  split : Split X k m
  base : Base k
  M : Set X
  measurable : MeasurableSet M
  sub : M ⊆ cell G split base

theorem partition [Nontrivial X] (G : Generators K L) :
    ∃ B : ℕ → Band G, (Pairwise fun i j => Disjoint (B i).M (B j).M) ∧
      ⋃ i, (B i).M = sphere (0:X) 1 := by
  classical
  obtain ⟨W,hW,hw⟩ := finite_charts (X:=X)
  let I := Σ D : W, Base D.val.1
  let : Countable W := hW.countable.to_subtype
  let c (i : I) := cell G i.1.val.2.2 i.2
  have ht : ∀ u : X, ‖u‖ = 1 → ∃ i : I, u ∈ c i := by
    intro u hu
    obtain ⟨D,hD,hd⟩ := hw u hu K L G
    obtain ⟨b,hb⟩ := choose_basis hu hd
    exact ⟨⟨⟨D,hD⟩,b⟩,hb⟩
  obtain ⟨u,hu⟩ := (NormedSpace.sphere_nonempty.mpr zero_le_one :
    (sphere (0:X) 1).Nonempty)
  obtain ⟨i,_⟩ := ht u (mem_sphere_zero_iff_norm.mp hu)
  let : Nonempty I := ⟨i⟩
  obtain ⟨f,hf⟩ := exists_surjective_nat I
  let A (n : ℕ) := c (f n)
  have hm (n : ℕ) : MeasurableSet (A n) := cell_measurable G _ _
  let B : ℕ → Band G := fun n => ⟨_,_,(f n).1.val.2.2,(f n).2,disjointed A n,
    MeasurableSet.disjointed hm n,disjointed_le A n⟩
  refine ⟨B,disjoint_disjointed A,?_⟩
  change (⋃ n, disjointed A n) = _
  rw [iUnion_disjointed]
  ext x
  constructor
  · intro hx
    obtain ⟨n,hn⟩ := mem_iUnion.mp hx
    exact mem_sphere_zero_iff_norm.mpr hn.1.1
  · intro hx
    obtain ⟨i,hi⟩ := ht _ (mem_sphere_zero_iff_norm.mp hx)
    obtain ⟨n,rfl⟩ := hf i
    exact mem_iUnion.mpr ⟨n,hi⟩

end Coordinate

end Sections
end Paper
end
