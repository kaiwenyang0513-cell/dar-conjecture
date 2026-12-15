module

public import Paper.CompactNet

@[expose] public section

open MeasureTheory Set Filter Topology ConvexVol
open scoped Pointwise RealInnerProductSpace ENNReal symmDiff
noncomputable section
namespace Paper
open ConvexVol.Caps ConvexVol.Tilt ConvexVol.Sharp

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    {K L D : Set X} {μ : Measure X} [μ.IsAddHaarMeasure]

local notation "d" => Module.finrank ℝ X

namespace Sections
open ConvexVol.Radial Metric SupportSets CutFamily
variable {P Q R : Set X} {s γ ε η a b α β r : ℝ} {N : ℕ} [NeZero N] {U : Rotation X N}
    {u x y z : X}

open WithLp Module
variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
    {b₀ c₀ z₀ : Y} {v : X} {t : ℝ}

open Matrix Compound
open scoped MatrixOrder
variable {I : Type*} [LinearOrder I] [Fintype I] {p m : ℕ}
    {O : Set Y}

namespace Upper
variable (H : Upper X Y) (b : OrthonormalBasis I ℝ Y)
omit [MeasurableSpace X] [BorelSpace X]

open TopologicalSpace
variable {A : ℕ → NonemptyCompacts X} {U₀ : NonemptyCompacts X} {S T : Set Y}
    {f : Y → ℝ}

/-! ## Simultaneous approximation on bounded Borel sets -/

theorem inner_matrix (hd : Rounded D) (ho : MeasurableSet O) (hO : Bornology.IsBounded O)
    (p : ℕ) :
    Tendsto (fun C : Compacts O => H.sectionMatrix b D p (InnerLimit.part C))
      atTop (𝓝 (H.sectionMatrix b D p O)) := by
  have := H.finite hd.toSolid
  refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
  obtain ⟨f,_,hf,he⟩ := H.entry_density b hd ho hO i j
    (ν:=H.measure D) (fun _ _ _ h => h)
  rw [← he O Subset.rfl ho]
  apply (InnerLimit.integral ho (measure_ne_top (H.measure D) O) hf.integrableOn).congr
  exact fun C => he _ (InnerLimit.subset C) (InnerLimit.compact C).measurableSet

theorem inner_volume (ho : MeasurableSet O) (hO : Bornology.IsBounded O) :
    Tendsto (fun C : Compacts O => volume.real (InnerLimit.part C))
      atTop (𝓝 (volume.real O)) := by
  have hh : IntegrableOn (fun _ => (1:ℝ)) O volume :=
    (continuousOn_const.integrableOn_compact hO.isCompact_closure).mono_set subset_closure
  have hl := InnerLimit.integral ho hO.measure_lt_top.ne hh
  simpa only [setIntegral_const,smul_eq_mul,mul_one] using hl

end Upper

end Sections
end Paper
end
