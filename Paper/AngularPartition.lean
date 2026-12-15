module

public import Paper.AngularEnergy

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

/-! ## Summing over a partition of the sphere -/

variable {B : ℕ → Band G}

def inputs (B : ℕ → Band G) (α : X → Idx I p → ℝ) : Input B p :=
  fun i => (B i).input c α

omit [Nontrivial X] in
theorem inputs_meas {α : X → Idx I p → ℝ} (ha : Measurable α) (i : ℕ) :
    Measurable (inputs c B α i) :=
  measurable_pull c (B i).full (B i).horizontalBasis ha

theorem partition_energy (hd : Window D) (ha : Padded D a)
    (hp : Pairwise fun i j => Disjoint (B i).M (B j).M)
    (hu : (⋃ i, (B i).M) = sphere (0:X) 1) (α : X → Idx I p → ℝ) (γ : ℝ) :
    spherical c K L D γ α =
      ∑' i, (B i).integral D ((B i).multiplier p γ) (inputs c B α i) := by
  let U := fun i => (B i).M ×ˢ (univ : Set X)
  have hm (i) : MeasurableSet (U i) := (B i).measurable.prod MeasurableSet.univ
  have hh : Pairwise (Function.onFun Disjoint U) := by
    intro i j h
    exact Set.disjoint_left.mpr fun _ hi hj => Set.disjoint_left.mp (hp h) hi.1 hj.1
  have hs : ∀ᵐ z ∂law D, z ∈ ⋃ i, U i := by
    filter_upwards [Area.supported hd] with z hz
    obtain ⟨i,hi⟩ := mem_iUnion.mp (show z.1 ∈ ⋃ i, (B i).M from
      hu.symm ▸ mem_sphere_zero_iff_norm.mpr hz.1)
    exact mem_iUnion.mpr ⟨i,hi,mem_univ _⟩
  rw [spherical,← Measure.restrict_eq_self_of_ae_mem hs,lintegral_iUnion hm hh]
  exact tsum_congr fun i => (B i).piece_energy c hd ha γ α

def interpolated (K L : Set X) (γ t : ℝ) := (γ*(1-t)) • K + t • L

def normalIntegral (K L : Set X) (γ t : ℝ) (α : X → Idx I p → ℝ) :=
  spherical c K L (interpolated K L γ t) γ α

theorem conversion (hp : Pairwise fun i j => Disjoint (B i).M (B j).M)
    (hu : (⋃ i, (B i).M) = sphere (0:X) 1) (α : X → Idx I p → ℝ)
    (hγ : 0 < γ) (ht : t ∈ Ico (0:ℝ) 1) :
    normalIntegral c K L γ t α = graphEnergy B (inputs c B α) γ t := by
  have hm := mul_pos hγ (sub_pos.mpr ht.2)
  have h := G.positive hm.le ht.1 (add_pos_of_pos_of_nonneg hm ht.1)
  obtain ⟨a,ha⟩ := G.padded h
  rw [normalIntegral,interpolated,← G.actual hm.le ht.1,graphEnergy]
  exact partition_energy c (G.window h) ha hp hu α γ

end Coordinate

end Sections
end Paper
end
