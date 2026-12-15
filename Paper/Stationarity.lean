module

public import Paper.TransportDifferential

@[expose] public section

open Set Matrix Module Filter Topology
noncomputable section
namespace Paper
namespace Bochner
open Compound
variable {I J : Type*} [LinearOrder I] [LinearOrder J] [Fintype I] [Fintype J]
    {p : ℕ} {i j k : I} {A B C R : Matrix I I ℝ}

open DeRham
open scoped ContDiff
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

open scoped Matrix.Norms.Operator MatrixOrder
variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {x v : X} {f g : X → Y} {u w : Y} {c : X → ℝ} {r : ℝ}

namespace Minimum
open MeasureTheory Quadratic Paper.Bochner.Field Paper.Barrier
variable {K U : Set X} {F : Field X I} {τ h d : X → ℝ} {ε : ℝ}
    {a b : X → Total I} {M : X → Op I} {S : Set (X → Total I)}
variable {V W : X → X} {σ δ : ℝ}
variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X} {D : Differential X I}

/-! ## Stationarity under smooth vector fields up to the boundary -/

namespace Differential

def InteriorVariation (D : Differential X I) (μ : Measure X) (U : Set X)
    (ε : ℝ) (h : X → ℝ) (M : X → Op I) (a : X → Total I) : Prop :=
  ∀ W : X → X, ContDiff ℝ ∞ W → tsupport W ⊆ U → 0 ≤ ∫ x in U, D.rate ε h M a 0 W x ∂μ

theorem Regular.integrable (G : D.Regular (closure U)) (H : Defining U h)
    (ha : MemLp a 2 (μ.restrict U)) (hm : IntegrableOn (moment ε h M a) U μ)
    (hv : ContDiff ℝ ∞ V) (σ : ℝ) :
    IntegrableOn (D.rate ε h M a σ V) U μ :=
  cost_integrable H (G.level_cont hv σ) (G.matrix_cont hv σ) ha hm

theorem extend_variation (G : D.Regular (closure U)) (H : Defining U h) (he : 0 < ε)
    (hM : Uniform (μ.restrict U) M) (ha : MemLp a 2 (μ.restrict U))
    (hm : IntegrableOn (moment ε h M a) U μ) (hi : D.InteriorVariation μ U ε h M a)
    (hv : ContDiff ℝ ∞ V) :
    0 ≤ ∫ x in U, D.rate ε h M a 0 V x ∂μ := by
  have hc (n : ℕ) : ContDiff ℝ ∞ (cut U h n • V) := (H.cutoff_smooth n).smul hv
  apply ge_of_tendsto (variation_limit H he hM (G.correction_cont H hv) hm
    (G.integrable H ha hm hv 0) (fun n => G.integrable H ha hm (hc n) 0) (D.cut_rate H hv))
  exact Eventually.of_forall fun n => hi _ (hc n)
    ((tsupport_smul_subset_left _ _).trans (H.sub n))

theorem stationarity (G : D.Regular (closure U)) (H : Defining U h) (he : 0 < ε)
    (hM : Uniform (μ.restrict U) M) (ha : MemLp a 2 (μ.restrict U))
    (hm : IntegrableOn (moment ε h M a) U μ) (hi : D.InteriorVariation μ U ε h M a)
    (hv : ContDiff ℝ ∞ V) :
    (∫ x in U, D.rate ε h M a 0 V x ∂μ) = 0 := by
  refine le_antisymm ?_ (extend_variation G H he hM ha hm hi hv)
  have hh := extend_variation G H he hM ha hm hi (V:=-V) hv.neg
  rw [D.neg a V,integral_neg',neg_nonneg] at hh
  exact hh

theorem time_variation (G : D.Regular (closure U)) (H : Defining U h) (he : 0 < ε)
    (hM : Uniform (μ.restrict U) M) (ha : MemLp a 2 (μ.restrict U))
    (hm : IntegrableOn (moment ε h M a) U μ) (hi : D.InteriorVariation μ U ε h M a)
    (hv : ContDiff ℝ ∞ V) (σ : ℝ) :
    (∫ x in U, D.rate ε h M a σ V x ∂μ) = ∫ x in U, D.rate ε h M a σ 0 x ∂μ := by
  rw [D.split a V σ,integral_add' (G.integrable H ha hm (V:=0) contDiff_const σ)
    (G.integrable H ha hm hv 0),stationarity G H he hM ha hm hi hv,add_zero]

end Differential

end Minimum

end Bochner
end Paper
end
