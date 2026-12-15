module

public import Paper.SquareCompletion
public import Paper.LocalPairing

@[expose] public section

open Set Matrix Module Filter Topology
noncomputable section
namespace Paper
namespace Bochner
open Compound
variable {I J : Type*} [LinearOrder I] [LinearOrder J] [Fintype I] [Fintype J]
    {p : ℕ} {i j k : I} {A B C R : Matrix I I ℝ}

namespace Minimum
open MeasureTheory Quadratic
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {M : X → Op I}
    {a b : X → Total I} {z : ℕ → X → Total I} {S : Set (X → Total I)}

/-! ## Minimizing in the mean square completion -/

def pair (μ : Measure X) (M : X → Op I) (a b : X → Total I) :=
  ∫ x, a x ⬝ᵥ M x (b x) ∂μ

def value (μ : Measure X) (M : X → Op I) (a : X → Total I) := pair μ M a a

structure Uniform (μ : Measure X) (M : X → Op I) : Prop where
  measurable : AEStronglyMeasurable M μ
  bound : ∃ C : ℝ, ∀ᵐ x ∂μ, ‖M x‖ ≤ C
  symmetric : ∀ᵐ x ∂μ, ∀ a b, a ⬝ᵥ M x b = b ⬝ᵥ M x a
  positive : ∃ c : ℝ, 0 < c ∧ ∀ᵐ x ∂μ, ∀ a, c*‖a‖^2 ≤ a ⬝ᵥ M x a

namespace Uniform

theorem apply (h : Uniform μ M) (ha : MemLp a 2 μ) : MemLp (fun x => M x (a x)) 2 μ :=
  multiply ha h.measurable h.bound.choose_spec

theorem integrable (h : Uniform μ M) (ha : MemLp a 2 μ) (hb : MemLp b 2 μ) :
    Integrable (fun x => a x ⬝ᵥ M x (b x)) μ := dot_integrable ha (h.apply hb)

theorem lower (h : Uniform μ M) :
    ∃ c : ℝ, 0 < c ∧ ∀ a, MemLp a 2 μ → c * size μ a ≤ value μ M a := by
  obtain ⟨c,hc,hm⟩ := h.positive
  refine ⟨c,hc,fun a ha => ?_⟩
  rw [size,← integral_const_mul]
  exact integral_mono_ae ((Quadratic.integrable ha).const_mul _) (h.integrable ha ha)
    (hm.mono fun _ ht => ht _)

theorem nonnegative (h : Uniform μ M) (ha : MemLp a 2 μ) : 0 ≤ value μ M a := by
  obtain ⟨c,hc,hl⟩ := h.lower
  exact (mul_nonneg hc.le (pos μ a)).trans (hl a ha)

theorem value_limit (h : Uniform μ M) (ha : MemLp a 2 μ)
    (hz : Small μ (fun n => a - z n)) :
    Tendsto (fun n => value μ M (z n)) atTop (𝓝 (value μ M a)) := by
  exact dot_limit (w:=fun n x => M x (z n x)) ha (h.apply ha) hz
    ((hz.multiply h.measurable h.bound.choose_spec).congr fun n =>
      Eventually.of_forall fun x => map_sub (M x) _ _)

theorem parallelogram (h : Uniform μ M) (ha : MemLp a 2 μ) (hb : MemLp b 2 μ) :
    value μ M (a-b) + 4 * value μ M ((1/2:ℝ) • (a+b)) =
      2 * value μ M a + 2 * value μ M b := by
  have hm := (ha.add hb).const_smul (1/2:ℝ)
  unfold value pair
  rw [← integral_const_mul,← integral_const_mul,← integral_const_mul,
    ← integral_add (h.integrable (ha.sub hb) (ha.sub hb)) ((h.integrable hm hm).const_mul _),
    ← integral_add ((h.integrable ha ha).const_mul _) ((h.integrable hb hb).const_mul _)]
  apply integral_congr_ae
  filter_upwards with x
  simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,map_smul,map_add,map_sub,smul_dotProduct,
    dotProduct_smul,add_dotProduct,dotProduct_add,sub_dotProduct,dotProduct_sub,smul_eq_mul]
  ring

theorem increment (h : Uniform μ M) (ha : MemLp a 2 μ) (hb : MemLp b 2 μ) (t : ℝ) :
    value μ M (a+t • b) = value μ M a + 2*t * pair μ M b a + t^2 * value μ M b := by
  have hi : Integrable (fun x => a x ⬝ᵥ M x (a x) + 2*t*(b x ⬝ᵥ M x (a x))) μ :=
    (h.integrable ha ha).add ((h.integrable hb ha).const_mul _)
  unfold value pair
  rw [← integral_const_mul,← integral_const_mul,
    ← integral_add (h.integrable ha ha) ((h.integrable hb ha).const_mul _),
    ← integral_add hi ((h.integrable hb hb).const_mul _)]
  refine integral_congr_ae (h.symmetric.mono fun x hx => ?_)
  simp only [Pi.add_apply,Pi.smul_apply,map_add,map_smul,add_dotProduct,dotProduct_add,
    dotProduct_smul,smul_dotProduct,smul_eq_mul,hx (b x) (a x)]
  ring

end Uniform

end Minimum

end Bochner
end Paper
end
