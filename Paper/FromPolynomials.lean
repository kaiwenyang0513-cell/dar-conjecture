module

public import Paper.SampleGraphs
public import Paper.ProjectedData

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
namespace Samples
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {T : (I → ℝ) →L[ℝ] V} {w : V →L[ℝ] ℝ}

/-! ## From polynomial densities and section graphs to the hypotheses of §6 -/

section
variable {U : Set E} {P : Family E I J} {f : E → V → ℝ}
    (h : P.Tests S U) (g : P.Samples U T w f)
include h g

theorem regular : Regular S P.mass P.hessian where
  cone := h.cone
  positive := fun _ hx => h.positive hx
  mass_scale := fun x _ a _ => P.mass_scale x a
  mass_diff := fun _ _ => (P.mass_smooth (n:=1)).differentiable one_ne_zero _
  semidefinite := fun _ hx => h.semidefinite hx
  inverse_scale := fun x _ a ha => P.hessian_scale x a ha
  matrix_diff := fun _ hx i j =>
    (P.hessian_smooth (n:=1) (h.positive hx) i j).differentiableAt one_ne_zero
  mixing := g.mixing h
  root := by
    intro j hj η he
    exact (h.root hj he).congr fun x hx => congrArg (fun a : ℝ => a ^ ((Fintype.card I:ℝ)-j)⁻¹)
      (g.scalar h η hx)
  top := by
    intro η x hx y hy
    rw [← g.scalar h η hx,← g.scalar h η hy,P.top η x y]

theorem positive (ω : Idx I p → ℝ) (hp : p ≤ Fintype.card I) (hx : X ∈ S) (hy : Y ∈ S) :
    PositiveRay (fun t => weighted P.mass P.hessian ω (X+t • Y)) := by
  obtain ⟨Q,hQ,hq⟩ := (h.ray hp hx hy).positive ω
  refine ⟨Q,hQ,fun t ht => ?_⟩
  have hz : X + t • Y ∈ S := by
    rcases ht.eq_or_lt with h₀|ht
    · subst t; simpa using hx
    exact h.cone.add hx (h.cone.scale hy ht)
  exact (g.scalar h ω hz).symm.trans (hq t ht)

end

theorem data {S U : Set (ℝ × ℝ × E)} {P : Family (ℝ × ℝ × E) I J}
    {f : (ℝ × ℝ × E) → V → ℝ} (h : P.Tests S U) (g : P.Samples U T w f) :
    FaceGrowth.Data S P.mass P.hessian where
  toRegular := g.regular h
  scalar := P.mass_smooth
  smooth := fun η _ => ⟨P.scalar η,P.scalar_smooth η,fun _ hx => g.scalar h η hx⟩
  ray := fun η hp _ hx _ hy => g.positive h η hp hx hy

end Samples

end Family

end Sections
end Paper
end
