module

public import Paper.LevelFamily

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
variable {P : Periods X p} {b₀ : ℝ}
variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [μ.IsAddHaarMeasure]

/-! ## Finiteness and order for the two variational problems -/

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
theorem Corridor.defining (H : G.Corridor A t K) :
    Defining (G.domain t) (fun x => G.depth (t,x)) := by
  have hh (x : X) (hx : x ∈ closure (G.domain t)) :
      ContDiffAt ℝ ∞ (fun x => G.depth (t,x)) x :=
    (H.regular.depth _ (H.covers hx)).comp x (contDiffAt_const.prodMk contDiffAt_id)
  exact ⟨isOpen_iff_mem_nhds.mpr fun x hx =>
    (hh x (subset_closure hx)).continuousAt.eventually (lt_mem_nhds hx),
    H.regular.compact.of_isClosed_subset isClosed_closure H.covers,hh,fun _ hx => hx,fun _ _ h => h⟩

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
theorem Corridor.metric (H : G.Corridor A t K) :
    ContinuousOn (fun x => G.matrix (t,x)) (closure (G.domain t)) :=
  fun _ hx => ((H.regular.metric _ (H.covers hx)).continuousAt.comp
    (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt

omit [FiniteDimensional ℝ X] in
theorem Corridor.integrable (H : G.Corridor A t K) (ha : Continuous a)
    (μ : Measure X) [μ.IsAddHaarMeasure] :
    IntegrableOn (base (fun x => G.matrix (t,x)) a) (G.domain t) μ := by
  have hs := H.defining.compact
  exact compact_base H.defining.opened hs H.metric
    ((square_on_compact hs ha.continuousOn).mono_measure (Measure.restrict_mono subset_closure le_rfl))

omit [FiniteDimensional ℝ X] in
theorem Corridor.weighted_integrable (H : G.Corridor A t K) (ha : Continuous a)
    (ε : ℝ) (μ : Measure X) [μ.IsAddHaarMeasure] :
    IntegrableOn (G.weighted ε t a) (G.domain t) μ := by
  have hi := H.defining
  have hc : ContinuousOn (fun x => Paper.Barrier.density ε (G.depth (t,x))) (closure (G.domain t)) :=
    (density_smooth ε).continuous.comp_continuousOn
      (fun x hx => (hi.regular _ hx).continuousAt.continuousWithinAt)
  have he : G.weighted ε t a = fun x =>
      Paper.Barrier.density ε (G.depth (t,x)) * base (fun y => G.matrix (t,y)) a x :=
    funext fun x => G.weighted_eq ε t a x
  rw [he]
  exact compact_factor hi.opened hi.compact hc (H.integrable ha μ)

omit [FiniteDimensional ℝ X] [μ.IsAddHaarMeasure] in
theorem Corridor.nonnegative (H : G.Corridor A t K) (a : X → Total I) :
    0 ≤ᵐ[μ.restrict (G.domain t)] base (fun x => G.matrix (t,x)) a :=
  (ae_restrict_mem H.defining.opened.measurableSet).mono fun _ hx =>
    base_pos (M:=fun x => G.matrix (t,x)) (H.regular.positive _ (H.covers (subset_closure hx))) a

omit [FiniteDimensional ℝ X] [μ.IsAddHaarMeasure] in
theorem Corridor.least (H : G.Corridor A t K) (ha : a ∈ S) :
    Minimum.least (μ.restrict (G.domain t)) (fun x => G.matrix (t,x)) S ≤
      value (μ.restrict (G.domain t)) (fun x => G.matrix (t,x)) a := by
  refine csInf_le ⟨0,?_⟩ (mem_image_of_mem _ ha)
  rintro _ ⟨b,_,rfl⟩
  exact integral_nonneg_of_ae (H.nonnegative b)

omit [FiniteDimensional ℝ X] [μ.IsAddHaarMeasure] in
theorem Corridor.le_weighted (H : G.Corridor A t K) (ha : a ∈ G.forms t) :
    G.minimum μ ε t ≤ ∫ x in G.domain t, G.weighted ε t a x ∂μ :=
  H.least (S:=G.admissible ε t) (mem_image_of_mem _ ha)

end Family

end Minimum

end Bochner
end Paper
end
