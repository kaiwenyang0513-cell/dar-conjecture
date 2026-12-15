module

public import Paper.AngularPartition
public import Paper.PrincipalEnergies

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

open Area FaceGrowth
variable [Nontrivial X] {p : ℕ} {t : ℝ}

open Matrix
open scoped MatrixOrder
variable {I : Type*} [LinearOrder I] [Fintype I] (c : OrthonormalBasis I ℝ X)

/-! ## Strict growth of the intrinsic normal integral -/

theorem normal_representation (G : Generators K L)
    {α : X → Idx I p → ℝ} (ha : Measurable α) (hγ : 0 < γ) :
    ∃ W : Pieces K L p, ∀ t ∈ Ico (0:ℝ) 1, normalSum W γ t = normalIntegral c K L γ t α := by
  obtain ⟨B,hB,hU⟩ := partition G
  obtain ⟨W,hW⟩ := normal_energy B (inputs_meas c ha) hγ
  exact ⟨W,fun t ht => (hW t ht).trans (conversion c hB hU α hγ ht).symm⟩

theorem spherical_growth (H : Extremal U s P Q) (h : Admissible U P Q R s γ ε)
    (hp : p < d-1) :
    let K := primeLeft P R s ε
    let L := secondBody Q R ε
    ∀ᶠ t in 𝓝[>] (0:ℝ), 1 < Growth.gain (d-1-p) (margin s P Q) γ t ∧
      ∀ α : X → Idx I p → ℝ, Measurable α →
        ENNReal.ofReal (Growth.gain (d-1-p) (margin s P Q) γ t) *
          normalIntegral c K L γ 0 α ≤ normalIntegral c K L γ t α := by
  intro K L
  obtain ⟨G⟩ := generators H h
  obtain ⟨B,hB,hU⟩ := partition G
  have hγ := zero_lt_one.trans h.dilation
  filter_upwards [proposition_6_1 H h hp B,Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ)<1)]
    with t ht hm
  refine ⟨ht.1,fun α ha => ?_⟩
  dsimp only [K,L]
  rw [conversion c hB hU α hγ ⟨le_rfl,zero_lt_one⟩,
    conversion c hB hU α hγ ⟨hm.1.le,hm.2⟩]
  exact ht.2 _ (inputs_meas c ha)

end Coordinate

end Sections
end Paper
end
