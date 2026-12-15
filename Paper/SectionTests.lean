module

public import Paper.DenseProducts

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

namespace Family
variable (P : Family E I J)

/-! ## The inequalities on the dense set of parameters -/

structure Tests (S U : Set E) : Prop where
  cone : Cone S
  samples : U ⊆ S
  dense : S ⊆ closure U
  unit : ∃ x ∈ S, P.mass x = 1
  rays : ∀ p, p ≤ Fintype.card I → ∀ x ∈ U, ∀ y ∈ U, P.Ray p x y
  products : ∀ p, p < Fintype.card I → ∃ T : Set (Matrix I (Fin p) ℝ), Dense T ∧
    ∀ F ∈ T, ∀ x ∈ U, ∀ y ∈ U, P.rootTest F x + P.rootTest F y ≤ P.rootTest F (x+y)

namespace Tests
variable {P} {U : Set E} (h : P.Tests S U)
include h

theorem ray (hp : p ≤ Fintype.card I) (hx : X ∈ S) (hy : Y ∈ S) : P.Ray p X Y :=
  Ray.extend (h.rays p hp) (h.dense hx) (h.dense hy)

theorem nonneg (hp : p ≤ Fintype.card I) (ω : Idx I p → ℝ) (hx : X ∈ S) :
    0 ≤ P.scalar ω X := eval_nonneg (h.ray hp hx hx).nonnegative ω

theorem root (hp : p < Fintype.card I) {ω : Idx I p → ℝ} (hw : Simple ω) :
    ConcaveOn ℝ S (fun x => (P.scalar ω x)^((Fintype.card I : ℝ)-p)⁻¹) := by
  obtain ⟨T,ht,hT⟩ := h.products p hp
  rw [← Nat.cast_sub hp.le]
  exact root_concave (Nat.sub_pos_of_lt hp) h.cone (fun _ hx => h.nonneg hp.le _ hx)
    (fun x _ a _ => P.scalar_scale _ x a) (extend_root ht h.dense hT hw)

theorem positive (hx : X ∈ S) : 0 < P.mass X := by
  obtain ⟨u,hu,he⟩ := h.unit
  rcases Nat.eq_zero_or_pos (Fintype.card I) with hn|hn
  · have h₁ := P.mass_scale X 0
    have h₂ := P.mass_scale u 0
    simp only [zero_smul,hn,pow_zero,one_mul,he] at h₁ h₂
    rw [← h₁,h₂]
    exact zero_lt_one
  have hc := h.root hn (single_simple (nilSlot I))
  simp only [Nat.cast_zero,sub_zero,← mass_scalar] at hc
  exact positive_mass h.cone (fun y hy => by
    rw [mass_scalar]
    exact h.nonneg hn.le _ hy) hc hn hu (by rw [he]; exact zero_lt_one) hx

theorem semidefinite (hx : X ∈ S) : (P.hessian X).PosSemidef := by
  by_cases hn : 1 ≤ Fintype.card I
  · exact ((h.ray hn hx hx).nonnegative.submatrix powersetCard.ofSingleton).smul
      (inv_nonneg.mpr (h.positive hx).le)
  have : IsEmpty I := Fintype.card_eq_zero_iff.mp (by omega)
  have hz : P.hessian X = 0 := by ext i; exact isEmptyElim i
  rw [hz]
  exact PosSemidef.zero

end Tests

end Family

end Sections
end Paper
end
