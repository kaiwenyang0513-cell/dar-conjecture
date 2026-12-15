module

public import Paper.SectionData
public import Paper.MixedDensity

@[expose] public section

open Set Matrix Module Filter Topology
noncomputable section
namespace Paper
namespace Sections

open Compound Homogeneous SectionData Real
open scoped MatrixOrder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E}
    {X Y Z : E} {I J : Type*} [LinearOrder I] [Fintype I]
    [Fintype J] [DecidableEq J] {p q : ℕ}

/-! ## From a superadditive root on the section cone to strict positivity -/

def StrongRoot (S : Set E) (q : ℕ) (f : E → ℝ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, (f x)^((q:ℝ)⁻¹)+(f y)^((q:ℝ)⁻¹) ≤ (f (x+y))^((q:ℝ)⁻¹)

theorem root_concave {f : E → ℝ} (hq : 0 < q) (hS : Cone S)
    (hf : ∀ x ∈ S, 0 ≤ f x) (hh : ∀ x ∈ S, ∀ a : ℝ, 0 < a → f (a • x) = a^q * f x)
    (hr : StrongRoot S q f) :
    ConcaveOn ℝ S (fun x => (f x)^((q:ℝ)⁻¹)) := by
  refine ⟨hS.convex,?_⟩
  intro x hx y hy a b ha hb hab
  rcases ha.eq_or_lt with h|ha
  · subst a; simp at hab; simp [hab]
  rcases hb.eq_or_lt with h|hb
  · subst b; simp at hab; simp [hab]
  have hq' : (q:ℝ) ≠ 0 := by positivity
  have he := hr _ (hS.scale hx ha) _ (hS.scale hy hb)
  rw [hh x hx _ ha,hh y hy _ hb,mul_rpow (pow_nonneg ha.le _) (hf _ hx),
    mul_rpow (pow_nonneg hb.le _) (hf _ hy),← rpow_natCast_mul ha.le,← rpow_natCast_mul hb.le,
    mul_inv_cancel₀ hq',rpow_one,rpow_one] at he
  exact he

theorem positive_mass {f : E → ℝ} (hS : Cone S)
    (hf : ∀ x ∈ S, 0 ≤ f x) (hr : ConcaveOn ℝ S (fun x => f x ^ ((q:ℝ)⁻¹)))
    (hq : 0 < q) (hx : X ∈ S) (h : 0 < f X) (hz : Z ∈ S) : 0 < f Z := by
  obtain ⟨y,hy,a,b,ha,hb,hab,he⟩ := extend_inside hS.isOpen hz X
  have hi := hr.2 hx hy ha.le hb.le hab
  rw [he,smul_eq_mul,smul_eq_mul] at hi
  have hp := (add_pos_of_pos_of_nonneg (mul_pos ha (rpow_pos_of_pos h _))
    (mul_nonneg hb.le (rpow_nonneg (hf _ hy) _))).trans_le hi
  apply (hf _ hz).lt_of_ne
  intro hn
  change 0 < (f Z)^((q:ℝ)⁻¹) at hp
  rw [← hn,zero_rpow (by positivity)] at hp
  exact lt_irrefl _ hp

end Sections
end Paper
end
