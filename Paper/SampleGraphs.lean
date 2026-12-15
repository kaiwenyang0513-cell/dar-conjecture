module

public import Paper.DenseMix
public import Paper.GraphJets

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

/-! ## The data on a countable set of sections

The functions are the negative upper heights at displacements from the
lifted support point. The origin need not be translated vertically. -/

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {U : Set E}

structure Samples (U : Set E) (T : (I → ℝ) →L[ℝ] V) (w : V →L[ℝ] ℝ)
    (f : E → V → ℝ) : Prop where
  derivatives : ∀ x ∈ U, ∃ A : Matrix I I ℝ, Jet T w (f x) A ∧
    ∀ p, P.mat p x = P.mass x • lift p A
  comparison : ∃ D : Set ℝ, Ioo (0:ℝ) 1 ⊆ closure D ∧
    ∀ x ∈ U, ∀ y ∈ U, ∀ t ∈ D, let z := (1-t) • x+t • y
      z ∈ U ∧ f z 0 = (1-t)*f x 0 + t*f y 0 ∧
        ∀ e u : I → ℝ, ∀ᶠ r in 𝓝[>] (0:ℝ),
          f z (r • T ((1-t) • e + t • u)) ≤ (1-t)*f x (r • T e) + t*f y (r • T u)

namespace Samples
variable {P} {T : (I → ℝ) →L[ℝ] V} {w : V →L[ℝ] ℝ} {f : E → V → ℝ}
    (h : P.Tests S U) (g : P.Samples U T w f)
include h g

theorem identify (p : ℕ) (hx : X ∈ S) :
    P.mat p X = P.mass X • lift p (P.hessian X) := by
  apply h.identity _ hx
  intro x hu
  obtain ⟨A,_,ha⟩ := g.derivatives x hu
  exact ⟨A,ha 1,ha p⟩

theorem scalar (ω : Idx I p → ℝ) (hx : X ∈ S) :
    P.scalar ω X = weighted P.mass P.hessian ω X := by
  rw [Family.scalar,g.identify h p hx,Compound.eval,Matrix.smul_mulVec,dotProduct_smul]
  rfl

theorem jet (hx : X ∈ U) : Jet T w (f X) (P.hessian X) := by
  obtain ⟨A,hd,ha⟩ := g.derivatives X hx
  rw [P.recover (h.positive (h.samples hx)) (ha 1)]
  exact hd

theorem mixing : Mixing S P.hessian := by
  obtain ⟨D,hd,hD⟩ := g.comparison
  apply mixing_dense h.cone.convex (fun _ hx => P.continuous_hessian (h.positive hx)) h.dense hd
  intro x hx y hy t ht
  obtain ⟨hz,he,hq⟩ := hD _ hx _ hy _ ht
  exact (g.jet h hx).compare (g.jet h hy) (g.jet h hz) he hq

end Samples

end Family

end Sections
end Paper
end
