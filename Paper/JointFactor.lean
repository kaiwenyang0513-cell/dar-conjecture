module

public import Paper.BandChoice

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

open Equality Compound Sweep
variable {T M : ℝ}

variable [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    {f : Y → ℝ≥0∞}

open Sections.Coordinate
variable [Nonempty I] {J : Type*} [LinearOrder J] [Fintype J] {d : OrthonormalBasis J ℝ Y}
    {γ : ℝ} {β α b₀ : Y → Idx J p → ℝ}

/-! ## The joint form is the pullback of one measurable form on normals -/

variable {R}

theorem Track.factor (h : R.Track (γ • K) L T) (G : Generators K L)
    (hγ : 0 < γ) (H : Solution d (γ • K) L T β) :
    ∃ α : Y → Idx J p → ℝ, Measurable α ∧
      ∀ᵐ y ∂volume.restrict (Sweep.region (γ • K) L T),
        pullField d.toBasis d.toBasis (Sweep.outward (γ • K) L) α y = β y := by
  obtain ⟨k,W,HE⟩ := H.estimates
  obtain ⟨B,hB,hU⟩ := Coordinate.partition G
  let f (i : ℕ) := (B i).M.indicator ((B i).normalChoice d γ T β)
  have hm (i : ℕ) : Measurable (f i) := ((B i).normalChoice_meas HE).indicator (B i).measurable
  refine ⟨fun u => ∑' i, f i u,Measurable.tsum hm,?_⟩
  obtain ⟨a,c,M,hc⟩ := H.controls
  filter_upwards [hc.regular,ae_all_iff.mpr (fun i => (B i).chosen h hγ HE),
    ae_restrict_mem h.toTube.opened.measurableSet] with y hd hy hz
  let u := Sweep.outward (γ • K) L y
  obtain ⟨i,hi⟩ := mem_iUnion.mp (show u ∈ ⋃ i, (B i).M from hU.symm ▸
    mem_sphere_zero_iff_norm.mpr (h.toTube.unit hz))
  have he : bearing (γ • K) L T y = u := indicator_of_mem hz _
  have hh := hy i (he.symm ▸ hi)
  rw [he] at hh
  have hs : (∑' j, f j u) = (B i).normalChoice d γ T β u := by
    rw [tsum_eq_single i (fun j hj => indicator_of_notMem
      (show u ∉ (B j).M from fun h' => Set.disjoint_left.mp (hB hj) h' hi) _)]
    exact indicator_of_mem hi _
  exact (congrArg (pullVector d.toBasis d.toBasis
    (fderiv ℝ (Sweep.outward (γ • K) L) y)) hs).trans (hh hd)

end NormalChart
end Paper
end
