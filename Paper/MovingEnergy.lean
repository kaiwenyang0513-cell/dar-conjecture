module

public import Paper.ChartCoverage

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
variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

open scoped Matrix.Norms.Operator MatrixOrder
variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {x v : X} {f g : X → Y} {u w : Y} {c : X → ℝ} {r : ℝ}

namespace Minimum
open MeasureTheory Quadratic Paper.Bochner.Field Paper.Barrier
variable {K U : Set X} {F : Field X I} {τ h d : X → ℝ} {ε : ℝ}
    {a b : X → Total I} {M : X → Op I} {S : Set (X → Total I)}

variable {s t r σ : ℝ} {A : Set ℝ}

open Shift
namespace Family
variable {G : Family X I} {V : X → X} {E : X ≃ₜ X} {l : Basis I ℝ X}
    [FiniteDimensional ℝ X]
variable {δ : ℝ}

variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [μ.IsAddHaarMeasure]

/-! ## Forward and reverse variational comparisons by change of variables -/

def Slices (G : Family X I) (A : Set ℝ) (l : Basis I ℝ X) (ε : ℝ) (p : ℕ) :=
  ∀ r ∈ A, ∃ F, G.Slice ε p r F (G.differential l r)

theorem Corridor.compare (H : G.Corridor A t K) (ht : G.Stable A l t)
    (hg : G.Slices A l ε p) (he : 0 < ε) (hk : HasCompactSupport V)
    (hv : ContDiff ℝ ∞ V) (ho : G.PointsOut l t σ δ K V)
    (μ : Measure X) [μ.IsAddHaarMeasure] :
    ∀ᶠ s in 𝓝[>] (0:ℝ), t+σ*s ∈ A → t+δ*s ∈ A →
      ∀ b ∈ G.admissible ε (t+σ*s), G.minimum μ ε (t+δ*s) ≤
        value (μ.restrict (G.domain (t+σ*s))) (G.price l ε t σ δ V s) b := by
  filter_upwards [H.pull ht hk hv ho] with s hs hu hw
  obtain ⟨E,hE,hi,hh⟩ := hs hu hw
  obtain ⟨F,hF⟩ := hg _ hu
  obtain ⟨F',hF'⟩ := hg _ hw
  rintro _ ⟨a,ha,rfl⟩
  rw [← price_integral he hE hF.compatible.domain.opened hi μ l a]
  exact least_le hF'.compatible.patch.uniform (hF'.compatible.patch.trials hF'.closed)
    (mem_image_of_mem _ (hh a ha))

theorem Corridor.comparison (H : G.Corridor A t K) (ht : G.Stable A l t)
    (hg : G.Slices A l ε p) (he : 0 < ε) (hk : HasCompactSupport V)
    (hv : ContDiff ℝ ∞ V) (ho : G.PointsOut l t 0 δ K V)
    (hi : ∀ᶠ s in 𝓝[>] (0:ℝ), t+δ*s ∈ A) (μ : Measure X) [μ.IsAddHaarMeasure] :
    (G.differential l t).Comparison μ (G.domain t) (fun x => G.depth (t,x)) ε
      (fun x => G.matrix (t,x)) (G.admissible ε t) δ V
      (fun s => G.minimum μ ε (t+δ*s)) := by
  have h₁ := subset_closure.trans H.covers
  refine ⟨K,_,_,h₁,H.regular.fixed_motion hv ho,fun x hx =>
    level_derivative (H.regular.depth x (h₁ hx)) l δ V,fun x hx =>
    matrix_derivative (H.regular.metric x (h₁ hx)) l δ V,?_⟩
  have hz : G.levelPath t 0 = fun z => G.depth (t,z.2) := by ext z; simp [levelPath]
  filter_upwards [H.compare ht hg he hk hv ho μ,hi] with s hs hw
  have hh := hs (by simpa using H.time) hw
  simpa only [zero_mul,add_zero,price,hz,expenseOp] using hh

theorem Corridor.back (H : G.Corridor A t K) (ht : G.Stable A l t)
    (hg : G.Slices A l ε p) (he : 0 < ε) (σ : ℝ) (μ : Measure X) [μ.IsAddHaarMeasure] :
    G.Back μ A ε t σ := by
  obtain ⟨V,hv,hk,ho⟩ := H.regular.choose_field H.transverse l σ 0
  have hh : G.PointsOut l t σ 0 K V := fun x hx h => .inr (ho x hx h)
  refine ⟨K,_,_,H.regular.motion hv hh,?_,?_⟩
  · simpa only [metricPath,mul_zero,add_zero] using H.regular.positive
  filter_upwards [H.compare ht hg he hk hv hh μ,H.preimage hk hv σ] with s hs hu ha
  refine ⟨(hu ha).1,?_⟩
  simpa only [zero_mul,add_zero,price] using hs ha (by simpa using H.time)

end Family

end Minimum

end Bochner
end Paper
end
