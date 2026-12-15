module

public import Paper.Actives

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

open ConvexVol.Radial Metric SupportSets CutFamily

namespace Equality
open Scalar Real
variable {s r t : ℝ} {f g : X → ℝ} {P Q : Set X}

open Area
variable [Nontrivial X] {φ : X → ℝ} {A : Set X}

/-! ## Covering almost every normal of the intersection -/

theorem ray_support (hd : Window D) (hA : MeasurableSet A)
    (h : ∀ᵐ y, (unitNormals volume hd).dir y ∈ A) :
    ∀ᵐ u ∂normalLaw D, u ∈ A := by
  rw [normalLaw,Measure.fst,ae_map_iff (p:=fun u => u ∈ A) measurable_fst.aemeasurable hA]
  apply (withDensity_absolutelyContinuous _ _).ae_le
  change ∀ᵐ z ∂law D, z.1 ∈ A
  rw [Area.as_map hd,ae_map_iff (p:=fun p : X × X => p.1 ∈ A)
    (Area.point_meas hd).aemeasurable (measurable_fst hA)]
  apply (withDensity_absolutelyContinuous _ _).ae_le
  exact ae_restrict_of_ae h

theorem acts (hk : Window K) (hl : Window L) (N : Normals volume (K ∩ L) (ballRef X)) :
    ∀ᵐ y, N.dir y ∈ active K L ∪ active L K := by
  have hc := continuous_const (X:=X) (y:=(0:ℝ))
  have h : ∀ N : Normals volume (two hk hl hc).body (ballRef X),
      ∀ᵐ y, N.dir y ∈ active K L ∪ active L K := by
    intro n
    filter_upwards [regular_ae n] with y hy
    exact (two_cases hk hl hc hy).imp And.left And.left
  rw [two_body] at h
  exact h N

theorem active_cover (hk : Window K) (hl : Window L) :
    ∀ᵐ u ∂normalLaw (K ∩ L), u ∈ active K L ∪ active L K :=
  ray_support (hk.inter hl)
    ((active_closed hk hl).union (active_closed hl hk)).measurableSet (acts hk hl _)

omit [MeasurableSpace X] [BorelSpace X] in
theorem same_penalty (hk : Window K) (hl : Window L) (hc : Continuous φ)
    (ht : 0 < t) {x : X} (hx : x ∈ K ∩ L) :
    max 0 ((two hk hl hc).residual t x) =
    max 0 (((Test.direction φ hc).cut hk).residual t x) := by
  let B := (Test.direction φ hc).cut hk
  let A := two hk hl hc
  rw [Test.residual_value A ht,Test.residual_value B ht]
  apply le_antisymm
  · refine max_le (le_max_left _ _) ?_
    obtain ⟨i,hi⟩ := A.hit t⁻¹ x
    rw [hi]
    cases i with
    | inl u =>
      exact (mul_le_mul_of_nonneg_left (B.below t⁻¹ x u) ht.le).trans (le_max_right _ _)
    | inr u =>
      apply le_trans _ (le_max_left _ _)
      change t*(0-t⁻¹*(Caps.ht L u.val-⟪u.val,x⟫)) ≤ 0
      exact mul_nonpos_of_nonneg_of_nonpos ht.le (sub_nonpos.mpr
        (mul_nonneg (inv_pos.mpr ht).le (sub_nonneg.mpr (hl.le _ hx.2))))
  refine max_le (le_max_left _ _) ?_
  obtain ⟨u,hu⟩ := B.hit t⁻¹ x
  rw [hu]
  exact (mul_le_mul_of_nonneg_left (A.below t⁻¹ x (Sum.inl u)) ht.le).trans (le_max_right _ _)

end Equality

end Paper
end
