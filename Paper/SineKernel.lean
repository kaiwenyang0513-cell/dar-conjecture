module

public import Paper.Corner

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

open ConvexVol.Radial Metric SupportSets CutFamily

namespace Plane

/-! ## The planar identity S_D = h_D'' + h_D on sine tents

A tent between the endpoint normals u and v is the minimum of the
positive sines from the two ends. The integral of a tent is the
corresponding angular second difference of the support function.
-/

variable [Nontrivial X] {u v e f : X} {p : ℝ}

theorem Corner.identity (h : Corner u v e f) (hn : d = 2) (hd : Window D) :
    surface volume D (fun w _ => kernel e f w) = ht D u + ht D v - ht D (u+v) := by
  obtain ⟨z,hz,hz'⟩ := hd.attains (u+v)
  let N := unitNormals volume hd
  have ht : surface volume D (fun w _ => kernel e f w) =
      surface volume D (fun w x => arc u e z w x + arc v f z w x) := by
    rw [surface_eq N,surface_eq N]
    apply boundary_congr
    filter_upwards [N.normal,project_avoids volume hd hn.ge z] with y hy he
    exact h.split hn he ((hd.le _ (project_mem hd y)).trans_eq hz'.symm)
      ((hd.le _ hz).trans_eq ((hy _ (N.unit y)).mpr rfl).symm)
  rw [ht,surface_add hd (int_arc hd _ _ _) (int_arc hd _ _ _),
    arc_identity hd hn h.left h.perpLeft h.orthLeft hz,
    arc_identity hd hn h.right h.perpRight h.orthRight hz,← hz',inner_add_left]
  ring

omit [MeasurableSpace X] [BorelSpace X] [Nontrivial X] [FiniteDimensional ℝ X] in
theorem kernel_cont (e f : X) : Continuous (kernel e f) :=
  (continuous_const.max (continuous_id.inner continuous_const)).min
    (continuous_const.max (continuous_id.inner continuous_const))

omit [MeasurableSpace X] [BorelSpace X] [Nontrivial X] [FiniteDimensional ℝ X] in
theorem kernel_nn (e f w : X) : 0 ≤ kernel e f w :=
  le_min (le_max_left _ _) (le_max_left _ _)

def diff (K D : Set X) (p : ℝ) (w : X) := ht K w - p*ht D w

omit [MeasurableSpace X] [BorelSpace X] [Nontrivial X] [FiniteDimensional ℝ X] in
theorem diff_cont (hk : Solid K) (hd : Solid D) (p : ℝ) : Continuous (diff K D p) :=
  hk.continuous.sub (continuous_const.mul hd.continuous)

omit [MeasurableSpace X] [BorelSpace X] [Nontrivial X] [FiniteDimensional ℝ X] in
theorem diff_hom (hk : Solid K) (hd : Solid D) (p : ℝ) :
    Hom (diff K D p) := by
  intro a ha w
  rw [diff,diff,hk.hom ha,hd.hom ha]
  ring

theorem Corner.comparison (h : Corner u v e f) (hn : d = 2) (hk : Window K) (hd : Window D)
    (hcomp : Dominates K D p) :
    diff K D p (u+v) ≤ diff K D p u + diff K D p v := by
  have hm := hcomp _ (kernel_cont e f) (kernel_nn e f)
  rw [h.identity hn hk,h.identity hn hd] at hm
  unfold diff
  linarith

end Plane

end Paper
end
