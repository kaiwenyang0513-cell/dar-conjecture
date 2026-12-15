module

public import Paper.DirectionalWeight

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

/-! ## Proposition 6.1 in horizontal graph coordinates -/

abbrev Input (B : ℕ → Band G) (p : ℕ) := ∀ i, X → (B i).form p

def graphEnergy (B : ℕ → Band G) (α : Input B p) (γ t : ℝ) :=
  ∑' i, (B i).integral (G.body (γ*(1-t)) t) ((B i).multiplier p γ) (α i)

theorem normal_energy (B : ℕ → Band G) {α : Input B p}
    (ha : ∀ i, Measurable (α i)) (hγ : 0 < γ) :
    ∃ W : Pieces K L p, ∀ t ∈ Ico (0:ℝ) 1, normalSum W γ t = graphEnergy B α γ t := by
  choose W hW using fun i => (B i).represent (ha i) γ
  exact ⟨W,fun t ht => tsum_congr fun i => hW i t hγ ht⟩

theorem proposition_6_1 (H : Extremal U s P Q) (h : Admissible U P Q R s γ ε)
    (hp : p < d-1)
    {G : Generators (primeLeft P R s ε) (secondBody Q R ε)} (B : ℕ → Band G) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), 1 < Growth.gain (d-1-p) (margin s P Q) γ t ∧
      ∀ α : Input B p, (∀ i, Measurable (α i)) →
        ENNReal.ofReal (Growth.gain (d-1-p) (margin s P Q) γ t) * graphEnergy B α γ 0 ≤
          graphEnergy B α γ t := by
  filter_upwards [strict_sum_growth H h hp,Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ)<1)]
    with t ht ht'
  refine ⟨ht.1,fun α ha => ?_⟩
  obtain ⟨W,hW⟩ := normal_energy B ha (zero_lt_one.trans h.dilation)
  rw [← hW 0 ⟨le_rfl,zero_lt_one⟩,← hW t ⟨ht'.1.le,ht'.2⟩]
  exact ht.2 W

end Coordinate

end Sections
end Paper
end
