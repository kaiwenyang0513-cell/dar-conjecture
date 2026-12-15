module

public import Paper.MovingEnergy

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

/-! ## Monotonicity for a regular family of domains in a chart -/

theorem Corridor.fixed (H : G.Corridor A t K) (ht : G.Stable A l t)
    (hg : G.Slices A l ε p) (he : 0 < ε) (hk : HasCompactSupport V)
    (hv : ContDiff ℝ ∞ V) (ho : G.PointsOut l t 0 0 K V)
    (μ : Measure X) [μ.IsAddHaarMeasure] :
    (G.differential l t).Fixed μ (G.domain t) (fun x => G.depth (t,x))
      ε (fun x => G.matrix (t,x)) (G.admissible ε t) V := by
  have hi : ∀ᶠ s in 𝓝[>] (0:ℝ), t+0*s ∈ A := Eventually.of_forall fun _ => by simpa using H.time
  simpa only [zero_mul,add_zero,minimum] using H.comparison ht hg he hk hv ho hi μ

theorem Corridor.forth (H : G.Corridor A t K) (ht : G.Stable A l t)
    (hg : G.Slices A l ε p) (he : 0 < ε) (hj : A.OrdConnected)
    (hr : r ∈ A) (htr : t < r) (μ : Measure X) [μ.IsAddHaarMeasure] :
    G.Forth μ ε t (G.differential l t) := by
  constructor
  · intro W hw h
    have hk : HasCompactSupport W :=
      H.regular.compact.of_isClosed_subset (isClosed_tsupport _) ((h.trans subset_closure).trans H.covers)
    exact H.fixed ht hg he hk hw (G.inside l h) μ
  · obtain ⟨W,hw,hk,ho⟩ := H.regular.choose_field H.transverse l 0 0
    have hh : G.PointsOut l t 0 0 K W := fun x hx h => .inr (ho x hx h)
    refine ⟨W,hw,fun x hx h => ?_,H.fixed ht hg he hk hw hh μ⟩
    have hz : (G.differential l t).level 0 0 x = 0 :=
      map_zero ((G.differential l t).depth x)
    exact (ho x (H.covers hx) h).trans_eq hz
  obtain ⟨V,hv,hk,ho⟩ := H.regular.choose_field H.transverse l 0 1
  have hh : G.PointsOut l t 0 1 K V := fun x hx h => .inr (ho x hx h)
  have hu : ∀ᶠ s in 𝓝[>] (0:ℝ), t+1*s ∈ A := by
    filter_upwards [self_mem_nhdsWithin,(time_near t 1).eventually
      (gt_mem_nhds htr)] with s hs hu
    exact hj.out H.time hr ⟨by rw [one_mul];exact le_add_of_nonneg_right (le_of_lt hs),le_of_lt hu⟩
  exact ⟨V,hv,by simpa only [one_mul] using H.comparison ht hg he hk hv hh hu μ⟩

variable [Nonempty I]

theorem domain_decrease (he : 0 < ε) (hp : 0 < p) (hj : A.OrdConnected)
    (hg : G.Slices A l ε p)
    (hc : ∀ t ∈ A, ∃ K, G.Corridor A t K)
    (ht : ∀ t ∈ A, G.Stable A l t) (μ : Measure X) [μ.IsAddHaarMeasure] :
    AntitoneOn (G.minimum μ ε) A := by
  apply weighted_decrease he hp hj
  · intro t h
    obtain ⟨K,hK⟩ := hc t h
    obtain ⟨F,hF⟩ := hg t h
    exact ⟨F,G.differential l t,hF,fun _ hr htr => hK.forth (ht _ h) hg he hj hr htr μ⟩
  intro t h σ _
  obtain ⟨K,hK⟩ := hc t h
  exact hK.back (ht _ h) hg he σ μ

end Family

end Minimum

end Bochner
end Paper
end
