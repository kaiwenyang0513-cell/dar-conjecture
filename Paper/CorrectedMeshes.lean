module

public import Paper.FiniteSupports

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

open ConvexVol.Radial Metric SupportSets CutFamily Sections
namespace Area
variable [Nontrivial X] {u x y z : X} {t s a b c r : ℝ}

open Equality
variable {φ : X → ℝ} {σ τ : Measure X}

variable [IsFiniteMeasure σ] [IsFiniteMeasure τ]

namespace Mesh
variable (T : Mesh X)

/-! ## Data for the discrete Minkowski problem on each mesh -/

structure Data (T : Mesh X) (D : Set X) where
  measures : ℕ → Measure X
  finite : ∀ i, IsFiniteMeasure (measures i)
  discrete : ∀ i, ∃ S : Set X, S.Finite ∧ ∀ᵐ u ∂measures i, u ∈ S
  on : ∀ i, OnSphere (measures i)
  balanced : ∀ i, Balanced (measures i)
  width : ∃ c > 0, ∀ᶠ i in atTop, Width (measures i) c
  larger : ∀ i, (marginal D).map (T.send i) ≤ measures i
  limit : Weak measures (marginal D)

theorem corrected (hd : Window D) : Nonempty (Data T D) := by
  let b := stdOrthonormalBasis ℝ X
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp Module.finrank_pos
  let P (i) := (marginal D).map (T.send i)
  have hp (i) : OnSphere (P i) := T.image_sphere _ _
  have ht : Weak P (marginal D) := T.move_weak (on_sphere hd)
  refine ⟨fun i => Correction.fix b (P i) i,fun _ => inferInstance,fun i => ?_,
    fun i => Correction.on b (hp i) i,fun i => Correction.balanced b (hp i) i,?_,
    fun i => Correction.le_fix b _ _,Correction.weak b hp ht (moment_zero hd)⟩
  · have hh : ∀ᵐ x ∂P i, x ∈ range (T.send i) := by
      unfold P
      rw [ae_map_iff (p:=fun x => x ∈ range (T.send i))
        (T.meas i).aemeasurable (T.finite i).measurableSet]
      exact Eventually.of_forall fun _ => mem_range_self _
    exact Correction.finite b (T.finite i) hh i
  · obtain ⟨c,hc,hw⟩ := Area.width hd
    refine ⟨_,half_pos hc,?_⟩
    filter_upwards [T.eventual_width (on_sphere hd) hc hw] with i hi
    exact Correction.width b (hp i) hi i

end Mesh

end Area

end Paper
end
