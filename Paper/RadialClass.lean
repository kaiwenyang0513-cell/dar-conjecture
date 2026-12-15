module

public import Paper.FinitePullback
public import Paper.ContactLemma

@[expose] public section

open MeasureTheory Set Filter Topology ConvexVol
open scoped Pointwise RealInnerProductSpace ENNReal symmDiff
noncomputable section
namespace Paper
open ConvexVol.Caps ConvexVol.Tilt ConvexVol.Sharp

open ConvexVol.Radial Metric SupportSets CutFamily
open scoped ContDiff
open Sections Sections.SmoothBody Matrix Module
open scoped Matrix.Norms.Operator MatrixOrder
namespace NormalChart
variable {X Y I : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [LinearOrder I] [Fintype I]
    [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] {K L D : Set Y} {i j : I} {x v : X}
    {s t r : ℝ} {z : ℝ × X} {u w : Y}
variable {N : NormalChart X Y I}

open WithLp
variable {R : NormalChart X Y I} {a b c : ℝ} {p : ℕ} {A U : Set X} {y : Y}

variable (R : NormalChart X Y I)

variable [Nontrivial Y]

open Compound RegularGauge
variable {B C η δ : ℝ} {n : ℕ}

open Equality Windows
variable {R} {P Z : ℕ → Set Y} {q : ℕ → X} {H : ℝ≥0∞}

/-! ## Transporting the nonzero period of Lemma 4.1 into the radial chart -/

open DeRham Bochner.Minimum
variable {S : Set X} {W M : Set Y} {ξ : Smooth Y p}

def constraints (R : NormalChart X Y I) (S : Set X) (ξ : Smooth Y p) : Periods X p where
  tests := {z | z.1.Cycle ∧ z.1.BoundedOn S ∧ z.2 = z.1 (pull R.u R.smooth ξ)}
  cycles := fun _ hz => hz.1

structure Seed (R : NormalChart X Y I) (K L : Set Y) (S : Set X)
    (W : Set Y) (ξ : Smooth Y p) : Prop where
  opened : IsOpen W
  domain : sphere 0 1 ∩ {y | rate L y ≤ rate K y} ⊆ W
  closed : ClosedOn ξ W
  compact : IsCompact S
  inside : S ⊆ R.contactDomain K L
  detected : ∃ T, ∃ r : ℝ, (T,r) ∈ (R.constraints S ξ).tests ∧ 0 < r

omit [Nontrivial Y] [FiniteDimensional ℝ Y] in
theorem constraints_supported (R : NormalChart X Y I) (S : Set X) (ξ : Smooth Y p) :
    (R.constraints S ξ).supported S := fun _ hz => hz.2.1

omit [Nontrivial Y] [FiniteDimensional ℝ X] in
theorem extend_angle (R : NormalChart X Y I) (hs : IsCompact M)
    (hn : ∀ y ∈ M, ‖y‖ = 1) (he : R.pole ∉ M) :
    ∃ g : Y → X, ContDiff ℝ ∞ g ∧ ∀ y ∈ M, R.u (g y) = y := by
  let A := {y : Y | y ≠ 0 ∧ unitize y ≠ R.pole}
  have ho : IsOpen A := by
    apply isOpen_iff_mem_nhds.mpr
    intro y hy
    exact inter_mem (eventually_ne_nhds hy.1)
      ((unit_derivative hy.1).continuousAt.eventually (eventually_ne_nhds hy.2))
  have hi : M ⊆ A := by
    intro y hy
    refine ⟨norm_ne_zero_iff.mp ((hn y hy).trans_ne one_ne_zero),?_⟩
    rw [unitize,hn _ hy,inv_one,one_smul]
    exact fun h => he (h ▸ hy)
  obtain ⟨g,hg,h⟩ := extension (f:=R.angle) hs ho hi (fun _ hy => R.angle_smooth hy.1 hy.2)
  refine ⟨g,hg,fun y hy => ?_⟩
  rw [(h _ hy).eq_of_nhds,angle,hn _ hy,inv_one,one_smul]
  exact R.inverse_unit _ (hn _ hy) (fun h => he (h ▸ hy))

theorem Initial.seed (h : R.Initial N K L) (hc : Collar.Cohomology K L p) :
    ∃ S W ξ, R.Seed K L S W (p:=p) ξ := by
  obtain ⟨W,M,ξ,T,hu,hp,_⟩ := hc
  have he : R.pole ∉ M := fun hx => (h.radial.not_gt (hp.inside hx).2)
  obtain ⟨g,hg,hh⟩ := R.extend_angle hp.compact (fun _ hy => (hp.inside hy).1) he
  let S := g '' M
  let A := Current.push g hg T
  have hS : S ⊆ R.contactDomain K L := by
    rintro _ ⟨y,hy,rfl⟩
    rw [R.contact_iff h.first h.second,hh _ hy]
    exact (hp.inside hy).2
  refine ⟨S,W,ξ,hp.near,hu,hp.closed,hp.compact.image hg.continuous,hS,A,_,
    ⟨hp.cycle.pushforward hg,hp.bounded.pushforward hp.compact hg,rfl⟩,?_⟩
  change 0 < T (pull g hg (pull R.u R.smooth ξ))
  rw [← DeRham.pull_comp hg R.smooth,hp.cycle.straight hp.bounded hp.closed _]
  · exact hp.nonzero
  intro x hx t ht
  rw [Function.comp_apply,hh _ hx,sub_self,smul_zero,add_zero]
  exact hu ⟨mem_sphere_zero_iff_norm.mpr (hp.inside hx).1,(hp.inside hx).2.le⟩

end NormalChart
end Paper
end
