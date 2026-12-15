module

public import Paper.GraphGrowth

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

/-! ## Normal and slope versions of the support-function gap -/

namespace Band
variable (B : Band G)

def gap (γ : ℝ) (u : X) := (ht L u - γ * ht K u) / ⟪u,B.split.e⟫

def multiplier (p : ℕ) (γ : ℝ) (u : X) :=
  B.full.cos u * ENNReal.ofReal ((B.gap γ u)^(p+1))

omit [Nontrivial X] in
theorem multiplier_meas (p : ℕ) (γ : ℝ) : Measurable (B.multiplier p γ) := by
  have hk : Window K := by rw [← G.first_body]; exact G.window (G.positive zero_le_one le_rfl (by norm_num))
  have hl : Window L := by rw [← G.second_body]; exact G.window (G.positive le_rfl zero_le_one (by norm_num))
  have hm : Measurable (B.gap γ) :=
    (hl.continuous.measurable.sub (measurable_const.mul hk.continuous.measurable)).div
      (continuous_id.inner continuous_const).measurable
  exact B.full.cos_meas.mul (hm.pow_const _).ennreal_ofReal

omit [Nontrivial X] [BorelSpace X] in
theorem multiplier_ne (p : ℕ) (γ : ℝ) (u : X) : B.multiplier p γ u ≠ ∞ :=
  ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top

omit [Nontrivial X] [BorelSpace X] in
theorem slope_gap (hγ : 0 < γ) (hu : u ∈ B.M) :
    B.gap γ u =
      ht L (B.full.direction (B.full.slope u)) - ht (γ • K) (B.full.direction (B.full.slope u)) := by
  have hk : Window K := by rw [← G.first_body]; exact G.window (G.positive zero_le_one le_rfl (by norm_num))
  have hl : Window L := by rw [← G.second_body]; exact G.window (G.positive le_rfl zero_le_one (by norm_num))
  have h := B.direction hu
  have he : B.full.direction (B.full.slope u) = ⟪u,B.split.e⟫⁻¹ • u := by
    have hh := B.full.direction_slope h
    exact hh
  rw [he,gap,hl.hom (inv_nonneg.mpr h.le),Face.height_scale hk.toSolid hγ.le,
    hk.hom (inv_nonneg.mpr h.le)]
  ring

theorem represent {α : X → B.form p} (ha : Measurable α) (γ : ℝ) :
    ∃ W : ∀ u : X, Option (SectionTest K L u p), ∀ t : ℝ, 0 < γ → t ∈ Ico (0:ℝ) 1 →
      (∫⁻ u, portion γ t (W u) ∂common K L (K+L)) =
        B.integral (G.body (γ*(1-t)) t) (B.multiplier p γ) α := by
  rcases B.M.eq_empty_or_nonempty with he|he
  · refine ⟨fun _ => none,fun t _ _ => ?_⟩
    simp [portion,integral,he]
  obtain ⟨S⟩ := B.series he
  obtain ⟨W,hW⟩ := S.represent (B.multiplier_meas p γ) (B.multiplier_ne p γ) ha
  exact ⟨W,hW γ⟩

end Band

end Coordinate

end Sections
end Paper
end
