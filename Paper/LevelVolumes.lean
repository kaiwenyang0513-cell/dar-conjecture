module

public import Paper.PrescribedMass
public import Paper.Hyperplane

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

namespace Cuts
variable {r₁ r₂ : ℝ}

/-! ## Volumes on the two sides of a moving hyperplane -/

def below (D : Set X) (u : X) (t : ℝ) := D ∩ {x | ⟪u,x⟫ ≤ t}

def ordinate (D : Set X) (u : X) (t : ℝ) := root d (volume.real (below D u t))

def size (D : Set X) := root d (volume.real D)

omit [Nontrivial X] [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X] in
theorem compact (hd : Solid D) (u : X) (t : ℝ) : IsCompact (below D u t) :=
  hd.compact.inter_right (isClosed_le (continuous_const.inner continuous_id) continuous_const)

omit [Nontrivial X] [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X] in
theorem lower (hd : Solid D) (hx : x ∈ D) (u : X) : -ht D (-u) ≤ ⟪u,x⟫ := by
  have h := hd.le (-u) hx
  rwa [inner_neg_left,neg_le] at h

omit [Nontrivial X] [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X] in
theorem full (hd : Solid D) (h : ht D u ≤ t) : below D u t = D :=
  inter_eq_left.mpr (fun _ hx => (hd.le _ hx).trans h)

omit [Nontrivial X] in
theorem complement (hd : Solid D) (hu : u ≠ 0) (t : ℝ) :
    volume.real (below D u t) + volume.real (below D (-u) (-t)) = volume.real D := by
  have he : below D u t ∪ below D (-u) (-t) = D := by
    ext x
    simp only [below,mem_union,mem_inter_iff,mem_ofPred_eq,inner_neg_left,neg_le_neg_iff,
      ← and_or_left,le_total,and_true]
  have hn : volume (below D u t ∩ below D (-u) (-t)) = 0 := by
    refine measure_mono_null ?_ (Graphs.hyperplane_null volume u hu t)
    intro x hx
    have hh : ⟪-u,x⟫ ≤ -t := hx.2.2
    rw [inner_neg_left,neg_le_neg_iff] at hh
    exact le_antisymm hx.1.2 hh
  rw [← measureReal_union_add_inter (compact hd _ _).measurableSet
    (compact hd _ _).measure_lt_top.ne (compact hd _ _).measure_lt_top.ne,he,measureReal_def
      (s:=below D u t ∩ _),hn,ENNReal.toReal_zero,add_zero]

omit [Nontrivial X] in
theorem continuous (hd : Solid D) (hu : u ≠ 0) : Continuous (ordinate D u) := by
  have hc : Continuous (fun t => volume.real (below D u t)) := by
    apply continuous_iff_seqContinuous.mpr
    intro A t ha
    apply Selection.volume_limit hd.compact (compact hd u t) (fun k => compact hd u (A k))
      (fun _ => inter_subset_left)
    have hn : ∀ᵐ x, ⟪u,x⟫ ≠ t := by
      simpa only [ae_iff,not_not,ofPred_mem_eq] using Graphs.hyperplane_null volume u hu t
    filter_upwards [hn] with x hx
    rcases hx.lt_or_gt with h|h
    · filter_upwards [ha.eventually (lt_mem_nhds h)] with k hk
      exact and_congr_right' (iff_of_true (le_of_lt hk) h.le)
    · filter_upwards [ha.eventually (gt_mem_nhds h)] with k hk
      exact and_congr_right' (iff_of_false (not_le.mpr hk) (not_le.mpr h))
  exact hc.rpow_const (fun _ => Or.inr (by positivity))

end Cuts

end Area

end Paper
end
