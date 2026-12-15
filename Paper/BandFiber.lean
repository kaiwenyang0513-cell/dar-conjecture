module

public import Paper.BandTimeline
public import Paper.WeightedFiber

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

open Equality Sections.Windows
open Coordinate Compound Sweep
namespace Sections.Coordinate.Band

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    [MeasurableSpace Y] [BorelSpace Y] {K L : Set Y} {G : Generators K L}
    (B : Band G) {u : Y} {γ T s t : ℝ} {z z' : ℝ × Rn B.k}

/-! ## The parametrized open face is a fiber of the joint gradient -/

omit [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y] in
theorem body_time (G : Generators K L) (hγ : 0 < γ) (hs : s ∈ Ico (0:ℝ) 1) :
    G.body (γ*(1-s)) s = blend (γ • K) L s := by
  rw [G.actual (mul_pos hγ (sub_pos.mpr hs.2)).le hs.1,blend,smul_smul,mul_comm γ]

omit [BorelSpace Y] in
theorem domain_finite (hl : IsCompact L) (γ T : ℝ) (u : Y) :
    volume (B.cellDomain γ T u) ≠ ⊤ := by
  apply ne_of_lt
  refine lt_of_le_of_lt (measure_mono ?_) ((isCompact_Icc (a:=0) (b:=T)).prod
    (hl.image B.split.project.continuous)).measure_lt_top
  intro z hz
  exact ⟨Ioo_subset_Icc_self hz.1,_,interior_subset hz.2.2,
    (B.record_face (B.active_valid _ hz.2.1)).2⟩

omit [BorelSpace Y] in
theorem location_affine (γ : ℝ) (u : Y) (z w : ℝ × Rn B.k) (s : ℝ) :
    B.location γ u (z+s • (w-z)) = along (B.location γ u z)
      (B.location γ u w-B.location γ u z) s := by
  have he : timeline γ (z+s • (w-z)) = timeline γ z + s • (timeline γ w - timeline γ z) := by
    refine Prod.ext ?_ (Prod.ext rfl rfl)
    change γ*(1-(z.1+s*(w.1-z.1))) = γ*(1-z.1)+s*(γ*(1-w.1)-γ*(1-z.1))
    ring
  rw [location,he,map_add,map_smul,map_sub]
  rfl

variable [Nontrivial Y] (h : Tube (γ • K) L T) (hγ : 0 < γ)
include h hγ

omit [BorelSpace Y] [Nontrivial Y] in
theorem location_face (hz : z ∈ B.cellDomain γ T u) :
    B.location γ u z ∈ face (blend (γ • K) L z.1) u := by
  rw [← body_time G hγ (h.in_bounds (Ioo_subset_Icc_self hz.1))]
  exact (B.record_face (B.active_valid _ hz.2.1)).1

omit [BorelSpace Y] [Nontrivial Y] in
theorem location_hit (hz : z ∈ B.cellDomain γ T u) :
    Hit (γ • K) L (B.location γ u z) z.1 := by
  have hi := h.in_bounds (Ioo_subset_Icc_self hz.1)
  exact ⟨hi,Gauge.boundary (h.window hi).toSolid (B.location_face h hγ hz)
    (norm_ne_zero_iff.mp ((B.unit hz.2.1.1).trans_ne one_ne_zero)),hz.2.2⟩

omit [BorelSpace Y] in
theorem location_normal (hz : z ∈ B.cellDomain γ T u) :
    Sweep.outward (γ • K) L (B.location γ u z) = u := by
  have he := B.location_hit h hγ hz
  obtain ⟨a,ha⟩ := h.ball he.1
  rw [Sweep.outward,h.time_eq he]
  exact normal_at (h.window he.1) ha (B.unit hz.2.1.1) (B.location_face h hγ hz)

omit [BorelSpace Y] in
theorem fiber (u : Y) :
    Chords.Fiber (γ • K) L T (B.cellDomain γ T u) (B.location γ u) := by
  refine ⟨B.domain_open _ _ _,B.domain_convex h.second.convex _ _ _,fun z hz =>
    h.region_of_hit (B.location_hit h hγ hz) hz.1,fun z _ w _ s _ =>
      B.location_affine _ _ _ _ _,fun z hz w hw => ?_⟩
  rw [gradient,gradient,B.location_normal h hγ hz,B.location_normal h hγ hw]

end Sections.Coordinate.Band
end Paper
end
