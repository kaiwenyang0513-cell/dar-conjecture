module

public import Paper.SlabVolumes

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

variable [Nontrivial Y] {A : Set ℝ} {U T : Set X}

open Equality
variable {a b c d q : ℝ} {F G : Y → ℝ} {y : Y}

variable [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    {μ : Measure X} [μ.IsAddHaarMeasure] {ν : Measure Y} [ν.IsAddHaarMeasure]

namespace Labels
open ScalarFlux
variable {J : Type*} [Fintype J] (C : Labels N K L F b J)

/-! ## The volume function for the scalar class satisfies the second variation test -/

theorem midpoint_bound (H : Pair K L) (hn : gap K L N.pole ≤ 0) (h : Layer K L F a b)
    (ht : t ∈ Ioo a b) (hf : ∃ C, ∀ u, |F u| ≤ C)
    (μ : Measure X) [μ.IsAddHaarMeasure] :
    let w := (N.ambient μ).real (stage K L a)
    0 < perturb w a (C.masses μ h.ordered) C.value t 0 ∧
    Midpoint w a (C.masses μ h.ordered) C.value t := by
  have he := C.near_formula H hn h ht hf μ
  have ho := Offset.small hf ht
  have hg (p q : ℝ) (hg : Offset F (offset F p q) a b) (u : Y) (hu : ‖u‖ = 1) :
      offset F p q u ∈ Icc (0:ℝ) 1 :=
    ⟨h.lower.le.trans (hg.size u hu).1,(hg.size u hu).2.trans h.upper.le⟩
  have h₁ : Tendsto (fun z : ℝ × ℝ => (z.1,-z.2)) (𝓝 (t,0)) (𝓝 (t,0)) := by
    simpa using (continuous_fst.prodMk continuous_snd.neg).tendsto (t,(0:ℝ))
  have h₂ : Tendsto (fun z : ℝ × ℝ => (z.1,(0:ℝ))) (𝓝 (t,0)) (𝓝 (t,0)) :=
    (continuous_fst.prodMk continuous_const).tendsto _
  refine ⟨(H.cut_pos (hg _ _ ho.self_of_nhds) _).trans_eq he.self_of_nhds,?_⟩
  unfold Midpoint
  filter_upwards [he,ho,h₁.eventually he,h₁.eventually ho,h₂.eventually he]
    with z hp hp' hm hm' hz
  rw [← hp,← hm,← hz]
  exact H.midpoint _ F (hg _ _ hp') (hg _ _ hm')

omit [MeasurableSpace Y] [BorelSpace Y] in
theorem slices (H : Pair K L) (ht : t ∈ Ico 0 1) (htb : t ≤ b) (hb : b < 1)
    (hn : gap K L N.pole ≤ 0) {f : X → ℝ} (hf : Continuous f)
    (g : ℝ → ℝ) (he : ∀ x ∈ N.domain K L t, f x = g (F (N.u x)))
    (μ : Measure X) [μ.IsAddHaarMeasure] :
    N.moment K L μ univ f t = ∑ i, C.localMass μ i t * g (C.value i) := by
  let D (i : J) := N.domain K L t ∩ C.piece i
  have hm (i : J) : MeasurableSet (D i) := (H.domain_open N t).measurableSet.inter (C.measurable i)
  have hd : Pairwise (Function.onFun Disjoint D) := fun i j hij =>
    disjoint_left.mpr fun _ hx hy => disjoint_left.mp (C.disjoint hij) hx.2 hy.2
  have hu : N.domain K L t = ⋃ i, D i := by
    ext x
    exact ⟨fun hx => (C.covers x (H.domain_nested N htb hb hx)).elim
      fun i hi => mem_iUnion.mpr ⟨i,hx,hi⟩,fun h => (mem_iUnion.mp h).elim fun _ hi => hi.1⟩
  have hi (i : J) : IntegrableOn (fun x => N.mass K L (t,x)*f x) (D i) μ :=
    (H.scalar_integrable ht hn hf μ).mono_set inter_subset_left
  rw [moment,Measure.restrict_univ,hu,integral_iUnion_fintype hm hd hi]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [localMass,moment,Measure.restrict_restrict (H.domain_open N t).measurableSet,
    ← integral_mul_const]
  refine setIntegral_congr_fun (hm i) fun x hx => ?_
  rw [he _ hx.1,C.agrees _ _ hx.2,mul_one]

end Labels

end NormalChart
end Paper
end
