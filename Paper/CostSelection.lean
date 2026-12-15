module

public import Paper.JointCompact

@[expose] public section

open MeasureTheory Set Filter Topology ConvexVol
open scoped Pointwise RealInnerProductSpace ENNReal symmDiff
noncomputable section
namespace Paper
open ConvexVol.Caps ConvexVol.Tilt ConvexVol.Sharp

namespace Quadratic

open WithLp
variable {X I : Type*} [MeasurableSpace X] {μ : Measure X} [Fintype I]
    {a b : ℕ → X → I → ℝ} {f g : X → I → ℝ} {C : ℝ} {φ : ℕ → ℕ}

open Compound Matrix TopologicalSpace
variable {M : X → Matrix I I ℝ} {B : ℕ → X → Matrix I I ℝ}

/-! ## Measurable choices among finitely many constant dual tests -/

def dualTest (M : X → Matrix I I ℝ) (f : X → I → ℝ) (n : ℕ) (x : X) : ℝ :=
  payoff (M x) (f x) (denseSeq (I → ℝ) n)

def partialMax (u : ℕ → X → ℝ) : ℕ → X → ℝ
  | 0 => fun _ => 0
  | n+1 => fun x => max (partialMax u n x) (u n x)

omit [MeasurableSpace X] in
theorem partial_mono (u : ℕ → X → ℝ) : Monotone (partialMax u) :=
  monotone_nat_of_le_succ fun _ _ => le_max_left _ _

omit [MeasurableSpace X] in
theorem partial_le (u : ℕ → X → ℝ) (x : X) :
    (⨆ n, ENNReal.ofReal (u n x)) ≤ ⨆ n, ENNReal.ofReal (partialMax u n x) := by
  refine iSup_le fun n => le_iSup_of_le (n+1) (ENNReal.ofReal_le_ofReal ?_)
  exact le_max_right _ _

theorem partial_choice [IsFiniteMeasure μ] (hm : ∀ i j, Measurable fun x => M x i j)
    (hf : Measurable f) (n : ℕ) :
    ∃ g : X → I → ℝ, Measurable g ∧ MemLp g 2 μ ∧
      ∀ x, partialMax (dualTest M f) n x = payoff (M x) (f x) (g x) := by
  classical
  induction n with
  | zero =>
    refine ⟨fun _ => 0,measurable_const,MemLp.zero,?_⟩
    simp [partialMax,payoff,Compound.eval]
  | succ n ih =>
    obtain ⟨g,hg,hg',he⟩ := ih
    let v := denseSeq (I → ℝ) n
    let S := {x | payoff (M x) (f x) v ≤ payoff (M x) (f x) (g x)}
    have hs : MeasurableSet S := measurableSet_le (measurable_payoff hm hf measurable_const)
      (measurable_payoff hm hf hg)
    refine ⟨S.piecewise g (fun _ => v),hg.piecewise hs measurable_const,
      MemLp.piecewise hs.nullMeasurableSet (hg'.restrict _) (memLp_const _),fun x => ?_⟩
    change max (partialMax (dualTest M f) n x) (payoff (M x) (f x) v) = _
    rw [he]
    by_cases hx : x ∈ S
    · simp only [piecewise_eq_of_mem _ _ _ hx,max_eq_left (show payoff (M x) (f x) v ≤ _ from hx)]
    simp only [piecewise_eq_of_notMem _ _ _ hx,max_eq_right (le_of_not_ge
      (show ¬payoff (M x) (f x) v ≤ payoff (M x) (f x) (g x) from hx))]

theorem integrated_cost [IsFiniteMeasure μ] {H : ℝ≥0∞}
    (hm : ∀ i j, Measurable fun x => M x i j) (hf : Measurable f)
    (h : ∀ g : X → I → ℝ, MemLp g 2 μ → Integrable (fun x => payoff (M x) (f x) (g x)) μ ∧
      ENNReal.ofReal (∫ x, payoff (M x) (f x) (g x) ∂μ) ≤ H) :
    (∫⁻ x, cost (M x) (f x) ∂μ) ≤ H := by
  let u := dualTest M f
  choose g hg h₂ he using partial_choice (μ:=μ) hm hf
  have ht (n : ℕ) : Measurable fun x => ENNReal.ofReal (partialMax u n x) := by
    simp only [u,he]
    exact (measurable_payoff hm hf (hg n)).ennreal_ofReal
  apply le_trans (b:=∫⁻ x, ⨆ n, ENNReal.ofReal (partialMax u n x) ∂μ)
  · exact lintegral_mono fun x => (cost_countable _ _).le.trans (partial_le u x)
  rw [lintegral_iSup ht (fun _ _ hij x => ENNReal.ofReal_le_ofReal (partial_mono u hij x))]
  apply iSup_le
  intro n
  have h₀ : 0 ≤ᵐ[μ] fun x => payoff (M x) (f x) (g n x) := by
    filter_upwards with x
    rw [← he n x]
    exact partial_mono _ (Nat.zero_le n) x
  simp only [u,he]
  rw [← ofReal_integral_eq_lintegral_ofReal (h _ (h₂ n)).1 h₀]
  exact (h _ (h₂ n)).2

end Quadratic
end Paper
end
