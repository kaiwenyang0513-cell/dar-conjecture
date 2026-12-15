module

public import Paper.MetricTime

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

namespace Model
open MeasureTheory Minimum Jet
variable {t s ε : ℝ} {K U : Set X} {L : Set ℝ} {F : Field X I}

open Paper.Barrier
variable {G : Model X I} {z : ℝ × X}

variable [FiniteDimensional ℝ X] {P : Periods X p} {b₀ : ℝ}

/-! ## The hypotheses of the weighted variational argument in a normal chart -/

structure Regular (G : Model X I) (L : Set ℝ) (K : Set X) (b₀ : ℝ) : Prop where
  positive : 0 < b₀
  compact : IsCompact K
  valid : ∀ t ∈ L, ∀ x ∈ K, G.Valid (t,x)
  tight : ∃ T : Set X, IsCompact T ∧ T ⊆ interior K ∧
    ∀ t ∈ L, ∀ x, -b₀ ≤ G.h (t,x) → x ∈ T
  transverse : ∀ t ∈ L, ∀ x ∈ K, G.h (t,x) ∈ Icc (-b₀) 0 →
    ∃ v : X, fderiv ℝ G.h (t,x) (0,v) ≠ 0

omit [FiniteDimensional ℝ X] in
theorem Regular.band (H : G.Regular L K b₀) : G.family.Band L K b₀ := by
  refine ⟨H.positive,fun t ht => ⟨H.compact,?_,?_,?_⟩,H.tight,H.transverse⟩
  · exact fun x hx => (H.valid t ht x hx).depth
  · exact fun x hx => (H.valid t ht x hx).matrix
  exact fun x hx => (H.valid t ht x hx).positive

theorem Regular.fits (H : G.Regular L K b₀) (P : Periods X p) (hs : s ∈ Icc 0 b₀)
    (he : 0 < ε) : (G.family.expand G.e P s).Fits G.e L ε := by
  intro t ht
  let B := G.family.expand G.e P s
  let U := B.domain t
  have hc := H.band.expanded ht hs G.e P
  have hd := hc.defining
  have hv (x : X) (hx : x ∈ closure U) := H.valid t ht x (hc.covers hx)
  have h (x : X) (hx : x ∈ U) := hv x (subset_closure hx)
  have hu (x : X) (hx : x ∈ U) : 0 < G.h (t,x)+s := hx
  have hk : Patch (G.field t s ε) U (fun x => G.matrix (t,x))
      (Paper.Barrier.root ε ∘ fun x => G.h (t,x)+s) := by
    refine ⟨hd.opened,hd.compact,hc.metric,fun x hx => (hv x hx).positive,
      (Paper.Barrier.smooth ε).continuous.comp_continuousOn
        (fun x hx => (hd.regular x hx).continuousAt.continuousWithinAt),
      fun x hx => Paper.Barrier.positive he (hu x hx),
      fun x hx => (h x hx).field_valid he (hu x hx),?_⟩
    intro x _
    change (Paper.Barrier.density ε (G.h (t,x)+s) * G.mass (t,x)) • rep (G.co (t,x)) =
      Paper.Barrier.density ε (G.h (t,x)+s) • (G.mass (t,x) • rep (G.co (t,x)))
    rw [mul_smul]
  refine ⟨G.field t s ε,rfl,hd,hk,
    Family.regular G.e (fun x hx => (hv x hx).depth.add contDiffAt_const)
      (fun x hx => (hv x hx).matrix),
    fun x hx => smooth_space (hv x hx).inverse,?_,?_,?_⟩
  · intro x hx
    have hw : ContDiffAt ℝ ∞ (fun y => Paper.Barrier.slope ε (G.h (t,y)+s) * G.time (t,y)) x :=
      (contDiffAt_const.div (((smooth_space (h x hx).depth).add contDiffAt_const).pow 2)
        (sq_pos_of_pos (hu x hx)).ne').mul
        (smooth_space (part_smooth (h x hx).depth (1,0)))
    exact hw.congr_of_eventuallyEq ((hd.opened.eventually_mem hx).mono
      fun y hy => penalty_eq (h y hy) P s ε)
  · exact fun x hx => barrier (h x hx) he (hu x hx) (penalty_eq (h x hx) P s ε)
  exact fun x hx => change (h x hx) P s ε

variable [Nonempty I] [MeasurableSpace X] [BorelSpace X]

theorem decrease (H : G.Regular L K b₀) (hp : 0 < p) (hj : L.OrdConnected)
    (hw : ∀ t ∈ L, ∃ T, IsCompact T ∧ T ⊆ G.family.domain t ∧ P.supported T)
    (hne : ∀ t ∈ L, ∃ α, P.represents ((G.family.expand G.e P b₀).domain t) α)
    (μ : Measure X) [μ.IsAddHaarMeasure] : AntitoneOn (G.family.raw G.e P μ) L := by
  refine Family.regular_decrease H.band hp hj hw hne ?_ μ
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds H.positive)]
    with s hs ht
  exact H.fits P ⟨le_of_lt hs,le_of_lt ht⟩ (sq_pos_of_pos hs)

end Model

end Bochner
end Paper
end
