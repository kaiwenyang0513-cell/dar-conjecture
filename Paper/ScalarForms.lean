module

public import Paper.ZeroDegree
public import Paper.LogEnergy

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

variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [μ.IsAddHaarMeasure]
    {f : X → ℝ} {W : Set X}

variable {g : X → ℝ}

/-! ## Degree zero in the same coordinates as positive-degree forms -/

open DeRham Compound

def readZero (α : Smooth X 0) (x : X) := α.val x 0

omit [MeasurableSpace X] [BorelSpace X] [Nontrivial Y] in
theorem scalar_local {α : Smooth X 0} (ho : IsOpen U) (ha : ClosedOn α U) :
    Continuous (readZero α) ∧ ∀ x ∈ U, ∀ᶠ y in 𝓝 x, readZero α y = readZero α x := by
  constructor
  · exact (ContinuousAlternatingMap.apply ℝ X ℝ (0 : Fin 0 → X)).continuous.comp
      (DeRham.smooth α).continuous
  intro x hx
  obtain ⟨δ,hδ,hd⟩ := Metric.isOpen_iff.mp ho x hx
  filter_upwards [Metric.ball_mem_nhds x hδ] with y hy
  have he : (contract x (exterior α)).val y = 0 :=
    transit_zero (line_smooth x) (a:=exterior α) fun s hs =>
      ha _ (hd ((convex_ball x δ).add_smul_sub_mem (mem_ball_self hδ) hy hs))
  rw [← poincare_zero] at he
  have hh : α.val y 0 - α.val x 0 * 1 = 0 :=
    congrArg (fun a : Form X 0 => a 0) he
  rw [mul_one] at hh
  exact sub_eq_zero.mp hh

omit [MeasurableSpace X] [BorelSpace X] [Nontrivial Y] in
theorem Pair.scalar_class (H : Pair K L) {α : Smooth X 0}
    (ha : ClosedOn α (N.domain K L t)) : N.scalarClass K L t (readZero α) :=
  scalar_local (H.domain_open N t) ha

omit [Nontrivial Y] [BorelSpace X] [μ.IsAddHaarMeasure] in
theorem energy_zero (N : NormalChart X Y I) (K L : Set Y) (μ : Measure X) (t : ℝ)
    (α : Smooth X 0) :
    N.energy K L μ t α = N.scalarEnergy K L μ (readZero α) t := by
  rw [energy,scalarEnergy,integrate_eq]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only [energyDensity]
  congr 1
  let k : Idx I 0 := ⟨∅,rfl⟩
  have hu (i : Idx I 0) : i = k := Subtype.ext (Finset.card_eq_zero.mp i.property)
  rw [← Compound.energy,energy_degree_zero,dotProduct,
    Finset.sum_eq_single_of_mem k (Finset.mem_univ _) (fun i _ h => absurd (hu i) h),
    Bochner.coefficients_apply,sq]
  rw [show N.e.toBasis ∘ pick k = (0 : Fin 0 → X) from funext fun i => i.elim0]
  rfl

omit [Nontrivial Y] [BorelSpace X] [μ.IsAddHaarMeasure] in
theorem shift_energy (N : NormalChart X Y I) (K L : Set Y) (μ : Measure X) (t : ℝ)
    (α : Smooth X 0) (c : ℝ) :
    N.energy K L μ t (α+c • DeRham.one X) =
    N.scalarEnergy K L μ (fun x => readZero α x+c) t := by
  rw [energy_zero]
  apply congrArg (fun f => N.scalarEnergy K L μ f t)
  funext x
  change α.val x 0 + c*1 = α.val x 0 + c
  rw [mul_one]

theorem Pair.zero_minimum (H : Pair K L) (ht : t ∈ Ico 0 1)
    (hn : gap K L N.pole ≤ 0) {α : Smooth X 0} (ha : ClosedOn α (N.domain K L t))
    (μ : Measure X) [μ.IsAddHaarMeasure] :
    AntitoneOn (fun s => sInf (range fun c : ℝ =>
      N.energy K L μ s (α + c • DeRham.one X))) (Icc 0 t) := by
  have hf := H.scalar_class ha
  have he (s : ℝ) (hs : s ∈ Icc 0 t) :=
    H.reduced_eq ⟨hs.1,hs.2.trans_lt ht.2⟩ hn hf.1 μ
  intro a ha' b hb hab
  have hh := H.zero_degree ht hn hf μ ha' hb hab
  rw [he a ha',he b hb] at hh
  simpa only [shift_energy] using hh

end NormalChart
end Paper
end
