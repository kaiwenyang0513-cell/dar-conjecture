module

public import Paper.RemoveTruncation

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
variable {R} {P Z : ℕ → Set Y} {q : ℕ → X}

open DeRham Bochner.Minimum Quadratic
variable [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    {Q : Periods X p} {S W : Set X} {β : X → Idx I p → ℝ} {α : Smooth X p}

open Sections.Coordinate
variable {J : Type*} [LinearOrder J] [Fintype J] (d : OrthonormalBasis J ℝ Y)
    {T h₀ γ : ℝ} {j : ℕ} {α₀ : Y → Idx J p → ℝ}

open Sweep
variable {τ : ℕ → Smooth X p} {φ : ℕ → ℕ} {V : Set Y}

variable {g : X → Idx I p → ℝ} {ψ : ℝ → ℝ} {J₀ : Set ℝ}

open scoped NNReal
variable {F : ℕ → X → Y} {e : X → Y} {v : X → Idx J p → ℝ}
    {w : ℕ → X → Idx J p → ℝ} {l : ℝ≥0} {σ : Measure Y}

/-! ## Testing derivative minors against fixed square integrable coefficients -/

def testValue (R : NormalChart X Y I) (W : Set X) (e : X → Y)
    (v : X → Idx J p → ℝ) (g : X → Idx I p → ℝ) :=
  ∫ x in W, pullVector R.e.toBasis d.toBasis (fderiv ℝ e x) (v x) ⬝ᵥ g x

omit [Nontrivial Y] [MeasurableSpace Y] [BorelSpace Y]

theorem testValue_eq (R : NormalChart X Y I) (hw : IsOpen W) (h : LipschitzOnWith l e (closure W))
    (hv : MemLp v 2 (volume.restrict W)) (hg : MemLp g 2 (volume.restrict W)) :
    R.testValue d W e v g =
    ∑ i, ∑ j, ∫ x in W, (v x j * g x i) * lift p (coord R.e.toBasis d.toBasis (fderiv ℝ e x)) j i := by
  let M := fun x => lift p (coord R.e.toBasis d.toBasis (fderiv ℝ e x))
  have hi (i : Idx I p) (j : Idx J p) : IntegrableOn (fun x => v x j * g x i * M x j i) W := by
    have hc : Continuous (fun L : X →L[ℝ] Y => lift p (coord R.e.toBasis d.toBasis L) j i) :=
      ((continuous_matrix fun r s => coord_cont R.e.toBasis d.toBasis r s).matrix_submatrix
        (pick j) (pick i)).matrix_det
    obtain ⟨B,hB⟩ := (isCompact_closedBall (0:X →L[ℝ] Y) (l:ℝ)).exists_bound_of_continuousOn
      hc.continuousOn
    refine ((component hv j).integrable_mul (component hg i)).mul_bdd
      (hc.measurable.comp (measurable_fderiv ℝ e)).aestronglyMeasurable (c:=B) ?_
    filter_upwards [ae_restrict_mem hw.measurableSet] with x hx
    exact hB _ (mem_closedBall_zero_iff.mpr (norm_fderiv_le_of_lipschitzOn ℝ
      (mem_of_superset (hw.mem_nhds hx) subset_closure) h))
  have he (x : X) : pullVector R.e.toBasis d.toBasis (fderiv ℝ e x) (v x) ⬝ᵥ g x =
      ∑ i, ∑ j, (v x j * g x i) * M x j i := by
    simp only [pullVector,dotProduct,mulVec,Finset.sum_mul,transpose_apply,M]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  simp only [testValue,he]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j]
  exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ fun j _ => hi i j

theorem fixed_pull_test (R : NormalChart X Y I) (hw : IsOpen W) (hs : IsCompact (closure W))
    (h : LipschitzOnWith l e (closure W)) (hF : ∀ᶠ n in atTop, LipschitzOnWith l (F n) (closure W))
    (ht : TendstoUniformlyOn F e atTop (closure W))
    (hv : MemLp v 2 (volume.restrict W)) (hg : MemLp g 2 (volume.restrict W)) :
    Tendsto (fun i => R.testValue d W (F i) v g) atTop (𝓝 (R.testValue d W e v g)) := by
  have hh := tendsto_finsetSum Finset.univ fun i _ => tendsto_finsetSum Finset.univ fun j _ =>
    weak_rect R.e.toBasis d j i hs (hw.subset_interior_iff.mpr subset_closure) hw.measurableSet
      hF h ht ((component hv j).integrable_mul (component hg i))
  rw [R.testValue_eq d hw h hv hg]
  exact hh.congr' (hF.mono fun i hi => (R.testValue_eq d hw hi hv hg).symm)

end NormalChart
end Paper
end
