module

public import Paper.SlabSlices
public import Paper.ScalarBrunn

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

/-! ## Exact volume formula for independent offsets on the closed components -/

omit [FiniteDimensional ℝ X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    [Fintype J] in
theorem partition (H : Pair K L) (hb : b < 1)
    (hc : ∀ i, t+q*C.value i ≤ b) :
    N.swept K L a b (offset F t q) =
      ⋃ i, N.part K L (C.piece i) a (t+q*C.value i) := by
  ext z
  constructor
  · rintro ⟨⟨hs,hx⟩,he⟩
    obtain ⟨i,hi⟩ := C.covers z.2 (H.domain_nested N hs.2 hb hx)
    rw [offset,C.agrees i _ hi] at he
    exact mem_iUnion.mpr ⟨i,⟨⟨hs.1,he⟩,hx⟩,hi⟩
  intro hz
  obtain ⟨i,⟨⟨h₁,h₂⟩,hx⟩,hi⟩ := mem_iUnion.mp hz
  exact ⟨⟨⟨h₁,h₂.trans (hc i)⟩,hx⟩,by rw [offset,C.agrees i _ hi]; exact h₂⟩

omit [MeasurableSpace Y] [BorelSpace Y] [BorelSpace X] [FiniteDimensional ℝ X]
    [Nontrivial Y] [Fintype J] in
theorem integral_eq (h : a ≤ b) (hc : c ∈ Icc a b) (μ : Measure X) (i : J) :
    primitive (C.masses μ h i) a c = primitive (C.localMass μ i) a c := by
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hc.1]
  exact fun s hs => C.masses_eq h ⟨hs.1,hs.2.trans hc.2⟩ μ i

theorem formula (H : Pair K L) (hn : gap K L N.pole ≤ 0) (h : Layer K L F a b)
    (g : Offset F (offset F t q) a b) (hc : ∀ i, t+q*C.value i ∈ Icc a b)
    (μ : Measure X) [μ.IsAddHaarMeasure] :
    (N.ambient μ).real (cut K L (offset F t q)) =
      perturb ((N.ambient μ).real (stage K L a)) a (C.masses μ h.ordered) C.value t q := by
  let D (i : J) := N.part K L (C.piece i) a (t+q*C.value i)
  have he : N.swept K L a b (offset F t q) = ⋃ i, D i :=
    C.partition H h.upper (fun i => (hc i).2)
  have hm (i : J) : MeasurableSet (D i) := H.part_measurable N _ _ (C.measurable i)
  have hd : Pairwise (Function.onFun Disjoint D) := by
    intro i j hij
    exact disjoint_left.mpr fun z hi hj => disjoint_left.mp (C.disjoint hij)
      (show z.2 ∈ C.piece i from hi.2) (show z.2 ∈ C.piece j from hj.2)
  have hi (i : J) : IntegrableOn (N.mass K L) (D i) (volume.prod μ) :=
    (H.slab_integrable hn h.lower.le ((hc i).2.trans_lt h.upper) μ).mono_set inter_subset_left
  rw [H.volume_eq hn h g (he.symm ▸ MeasurableSet.iUnion hm),he,integral_iUnion_fintype hm hd hi]
  apply congrArg (_ + ·)
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [C.integral_eq h.ordered (hc i)]
  exact H.part_integral hn h.lower.le ((hc i).2.trans_lt h.upper) (hc i).1 (C.measurable i) μ

theorem near_formula (H : Pair K L) (hn : gap K L N.pole ≤ 0) (h : Layer K L F a b)
    (ht : t ∈ Ioo a b) (hf : ∃ C, ∀ u, |F u| ≤ C)
    (μ : Measure X) [μ.IsAddHaarMeasure] :
    ∀ᶠ z : ℝ × ℝ in 𝓝 (t,0), (N.ambient μ).real (cut K L (offset F z.1 z.2)) =
      perturb ((N.ambient μ).real (stage K L a)) a (C.masses μ h.ordered) C.value z.1 z.2 := by
  have hc : ∀ᶠ z : ℝ × ℝ in 𝓝 (t,0), ∀ i, z.1+z.2*C.value i ∈ Icc a b := by
    apply eventually_all.mpr
    intro i
    exact (continuous_fst.add (continuous_snd.mul continuous_const)).continuousAt.eventually
      (Icc_mem_nhds (by simpa using ht.1) (by simpa using ht.2))
  filter_upwards [hc,Offset.small hf ht] with z hz hg
  exact C.formula H hn h hg hz μ

end Labels

end NormalChart
end Paper
end
