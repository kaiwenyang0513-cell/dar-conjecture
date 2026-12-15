module

public import Paper.Stationarity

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
variable {g : ℝ → ℝ} {C : ℝ}

/-! ## Comparisons along motions of a domain and of its forms -/

namespace Differential

def Comparison (D : Differential X I) (μ : Measure X) (U : Set X) (h : X → ℝ)
    (ε : ℝ) (M : X → Op I) (S : Set (X → Total I)) (σ : ℝ) (V : X → X) (g : ℝ → ℝ) :=
  ∃ (K : Set X) (w : ℝ × X → ℝ) (Q : ℝ × X → Op I), U ⊆ K ∧
    Motion K (fun z => h z.2) w (fun z => M z.2) Q ∧
    (∀ x ∈ U, HasDerivAt (fun s => w (s,x)) (D.level σ V x) 0) ∧
    (∀ x ∈ U, HasDerivAt (fun s => Q (s,x)) (D.changeOp σ V x) 0) ∧
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ b ∈ S, g s ≤ value (μ.restrict U) (expenseOp ε h w Q s) b

abbrev Fixed (D : Differential X I) (μ : Measure X) (U : Set X) (h : X → ℝ)
    (ε : ℝ) (M : X → Op I) (S : Set (X → Total I)) (V : X → X) :=
  D.Comparison μ U h ε M S 0 V (fun _ => least (μ.restrict U) M S)

theorem Comparison.bound (hc : D.Comparison μ U h ε M S σ V g)
    (H : Defining U h) (he : 0 < ε) (hM : Uniform (μ.restrict U) M)
    (ha : Minimizes (μ.restrict U) M S a)
    (hl : ∀ᶠ s in 𝓝[>] (0:ℝ), C ≤ (g s - least (μ.restrict U) M S)/s) :
    IntegrableOn (D.rate ε h M a σ V) U μ ∧ C ≤ ∫ x in U, D.rate ε h M a σ V x ∂μ := by
  obtain ⟨K,w,Q,hi,hm,hw,hr,hb⟩ := hc
  exact upper_variation he hm H.opened hi H.pos hM ha hw hr hb hl

theorem fixed_bound (hc : D.Fixed μ U h ε M S V)
    (H : Defining U h) (he : 0 < ε) (hM : Uniform (μ.restrict U) M)
    (ha : Minimizes (μ.restrict U) M S a) :
    IntegrableOn (D.rate ε h M a 0 V) U μ ∧ 0 ≤ ∫ x in U, D.rate ε h M a 0 V x ∂μ :=
  hc.bound H he hM ha (Eventually.of_forall fun s => by simp)

theorem moment_of_outward (hc : D.Fixed μ U h ε M S V)
    (H : Defining U h) (he : 0 < ε) (hM : Uniform (μ.restrict U) M)
    (ha : Minimizes (μ.restrict U) M S a) (hr : D.Regular (closure U))
    (hm : ContinuousOn M (closure U)) (hv : ContDiff ℝ ∞ V)
    (hs : ∀ x ∈ closure U, h x = 0 → D.level 0 V x < 0) :
    IntegrableOn (moment ε h M a) U μ :=
  finite_moment H hm (hr.level_cont hv _) (fun x hx h => (hs x hx h).ne)
    (hr.matrix_cont hv _) ha.finite (fixed_bound hc H he hM ha).1

structure Deformations (D : Differential X I) (μ : Measure X) (U : Set X) (h : X → ℝ)
    (ε : ℝ) (M : X → Op I) (S : Set (X → Total I)) (g : ℝ → ℝ) : Prop where
  interior : ∀ W, ContDiff ℝ ∞ W → tsupport W ⊆ U → D.Fixed μ U h ε M S W
  outward : ∃ V, ContDiff ℝ ∞ V ∧ (∀ x ∈ closure U, h x = 0 → D.level 0 V x < 0) ∧
    D.Fixed μ U h ε M S V
  forward : ∃ V, ContDiff ℝ ∞ V ∧ D.Comparison μ U h ε M S 1 V g

theorem Deformations.first_variation (hc : D.Deformations μ U h ε M S g)
    (H : Defining U h) (he : 0 < ε) (hM : Uniform (μ.restrict U) M)
    (ha : Minimizes (μ.restrict U) M S a) (hr : D.Regular (closure U))
    (hm : ContinuousOn M (closure U))
    (hl : ∀ᶠ s in 𝓝[>] (0:ℝ), C ≤ (g s - least (μ.restrict U) M S)/s) :
    IntegrableOn (moment ε h M a) U μ ∧ IntegrableOn (D.rate ε h M a 1 0) U μ ∧
      C ≤ ∫ x in U, D.rate ε h M a 1 0 x ∂μ := by
  obtain ⟨W,hw,hs,ht⟩ := hc.outward
  have hf := moment_of_outward ht H he hM ha hr hm hw hs
  have hi : D.InteriorVariation μ U ε h M a := fun B hb hk =>
    (fixed_bound (hc.interior B hb hk) H he hM ha).2
  obtain ⟨V,hv,hv'⟩ := hc.forward
  refine ⟨hf,hr.integrable H ha.finite hf (V:=0) contDiff_const 1,?_⟩
  rw [← time_variation hr H he hM ha.finite hf hi hv 1]
  exact (hv'.bound H he hM ha hl).2

end Differential

end Minimum

end Bochner
end Paper
end
