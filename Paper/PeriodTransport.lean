module

public import Paper.PeriodClass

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

/-! ## Transport of the periods along the deformation -/

variable {P : Periods X p} {T : Set X}

omit [FiniteDimensional ℝ X] in
theorem Corridor.margin (H : G.Corridor A t K) (ho : IsOpen (G.domain t))
    (hc : IsCompact T) (hi : T ⊆ G.domain t) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ s in 𝓝 t, ∀ x ∈ T, ∀ y, dist y x ≤ r → y ∈ G.domain s := by
  obtain ⟨r,hr,hb⟩ := hc.exists_cthickening_subset_open ho hi
  let L := {x | x ∈ K ∧ x ∈ Metric.cthickening r T}
  have hl : IsCompact L :=
    H.regular.compact.inter_right Metric.isClosed_cthickening
  have hh := tube (P:=fun v x => 0 < G.depth (v,x)) (a:=t) hl
    (fun x hx => (H.regular.depth x hx.1).continuousAt.eventually (lt_mem_nhds (hb hx.2)))
  refine ⟨r,hr,?_⟩
  filter_upwards [hh] with s hs x hx y hy
  have hu := Metric.mem_cthickening_of_dist_le _ x _ _ hx hy
  exact hs y ⟨H.covers (subset_closure (hb hu)),hu⟩

theorem Corridor.period_stable (H : G.Corridor A t K) (ho : IsOpen (G.domain t))
    (hf : ∀ s ∈ A, G.forms s = P.trials l (G.domain s))
    (hc : IsCompact T) (hi : T ⊆ G.domain t) (hb : P.supported T) : G.Stable A l t := by
  obtain ⟨r,hr,hm⟩ := H.margin ho hc hi
  refine ⟨r,hr,?_⟩
  filter_upwards [continuous_fst.continuousAt.eventually hm] with z hz ha ha' W hw hd hg
  rw [hf _ ha,hf _ ha']
  rintro _ ⟨α,hα,rfl⟩
  change P.represents _ α at hα
  refine ⟨DeRham.pull W hw α,⟨hα.1.pullback hw hg,?_⟩,(pull_encode l hw α).symm⟩
  intro q hq
  refine Eq.trans ((P.cycles q hq).straight (hb q hq) hα.1 hw ?_) (hα.2 q hq)
  intro x hx s hs
  apply hz x hx
  rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg hs.1,
    ← dist_eq_norm]
  exact (mul_le_of_le_one_left (dist_nonneg (x:=W x) (y:=x)) hs.2).trans (hd x)

variable [MeasurableSpace X] [BorelSpace X] [Nonempty I]

theorem period_decrease (he : 0 < ε) (hp : 0 < p) (hj : A.OrdConnected)
    (hc : ∀ t ∈ A, ∃ K, G.Corridor A t K)
    (hg : ∀ t ∈ A, ∃ F : Field X I, F.e = l ∧ Compatible F (G.domain t)
      (fun x => G.depth (t,x)) ε (fun x => G.matrix (t,x)) (G.differential l t))
    (hf : ∀ s ∈ A, G.forms s = P.trials l (G.domain s))
    (ht : ∀ t ∈ A, ∃ T, IsCompact T ∧ T ⊆ G.domain t ∧ P.supported T)
    (hne : ∀ t ∈ A, ∃ α, P.represents (G.domain t) α)
    (μ : Measure X) [μ.IsAddHaarMeasure] : AntitoneOn (G.minimum μ ε) A := by
  apply domain_decrease he hp hj (l:=l) _ hc _ μ
  · intro t h
    obtain ⟨F,hF,hg'⟩ := hg t h
    obtain ⟨α,hα⟩ := hne t h
    refine ⟨F,hg',?_⟩
    rw [hf _ h,← hF]
    exact Periods.trial_class hp hα F
  intro t h
  obtain ⟨K,hK⟩ := hc t h
  obtain ⟨F,_,hF⟩ := hg t h
  obtain ⟨T,hT,hi,hb⟩ := ht t h
  exact hK.period_stable hF.domain.opened hf hT hi hb

end Family

end Minimum

end Bochner
end Paper
end
