module

public import Paper.SlabJacobian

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

/-! ## The volume swept out by different time offsets -/

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace Y] [BorelSpace Y] in
theorem Pair.swept_image (H : Pair K L) (hn : gap K L N.pole ≤ 0)
    (h : Layer K L F a b) (g : Offset F G a b) :
    N.position K L '' N.swept K L a b G = (cut K L G \ stage K L a) ∩ interior L := by
  ext y
  constructor
  · rintro ⟨⟨s,x⟩,⟨⟨hs,hx⟩,he⟩,rfl⟩
    exact ⟨⟨(H.time_cut h g hs hx).mpr he,fun hy =>
      hs.1.not_ge (H.ordered_time (h.time hs) hx hy)⟩,H.at_inside hx⟩
  rintro ⟨⟨hy,h₀⟩,hi⟩
  have hu : cut K L G ⊆ stage K L b :=
    H.cut_mono (fun u hu => (g.size u hu).2) (fun _ _ => h.upper.le)
  obtain ⟨s,hs,x,hx,he⟩ := H.entry hn ⟨h.lower,h.ordered.trans_lt h.upper⟩ h.upper
    h.ordered (hu hy) h₀ hi
  exact ⟨(s,x),⟨⟨hs,hx⟩,(H.time_cut h g hs hx).mp (he.symm ▸ hy)⟩,he⟩

def ambient (N : NormalChart X Y I) (μ : Measure X) :=
  (volume.prod μ).map N.toAmbient

omit [Nontrivial Y] [FiniteDimensional ℝ Y] in
instance haar (N : NormalChart X Y I) (μ : Measure X) [μ.IsAddHaarMeasure] :
    (N.ambient μ).IsAddHaarMeasure := N.toAmbient.isAddHaarMeasure_map _

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] [Nontrivial Y] in
theorem Pair.layer_volume (H : Pair K L) (h : Layer K L F a b) (g : Offset F G a b)
    (ν : Measure Y) [ν.IsAddHaarMeasure] :
    ν.real ((cut K L G \ stage K L a) ∩ interior L) =
      ν.real (cut K L G) - ν.real (stage K L a) := by
  have hu : stage K L a ⊆ cut K L G :=
    H.cut_mono (fun u hu => (g.size u hu).1)
      (fun u hu => (g.size u hu).2.trans h.upper.le)
  have he : ((cut K L G \ stage K L a) ∩ interior L) =ᵐ[ν] (cut K L G \ stage K L a) := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp (H.second.convex.addHaar_frontier ν)]
      with y hy
    exact propext ⟨fun hx => hx.1,fun hx =>
      ⟨hx,by by_contra hh; exact hy ⟨subset_closure hx.1.1,hh⟩⟩⟩
  rw [measureReal_congr he,measureReal_sdiff hu (H.cut_compact _).measurableSet
    (H.cut_compact _).measure_lt_top.ne]

theorem Pair.volume_eq (H : Pair K L) (hn : gap K L N.pole ≤ 0)
    (h : Layer K L F a b) (g : Offset F G a b) (hm : MeasurableSet (N.swept K L a b G))
    (μ : Measure X) [μ.IsAddHaarMeasure] :
    (N.ambient μ).real (cut K L G) = (N.ambient μ).real (stage K L a) +
      ∫ z in N.swept K L a b G, N.mass K L z ∂(volume.prod μ) := by
  have hj := H.change N (volume.prod μ) hm
    ((H.injective h N).mono (show N.swept K L a b G ⊆ N.slab K L a b from fun _ hz => hz.1))
  have hc := H.layer_volume h g (N.ambient μ)
  have hm' : MeasurableSet ((cut K L G \ stage K L a) ∩ interior L) :=
    ((H.cut_compact G).measurableSet.diff (H.cut_compact (fun _ => a)).measurableSet
    ).inter isOpen_interior.measurableSet
  rw [H.swept_image hn h g] at hj
  have he : (N.ambient μ).real ((cut K L G \ stage K L a) ∩ interior L) = _ :=
    congrArg ENNReal.toReal (Measure.map_apply (μ:=volume.prod μ) N.toAmbient.continuous.measurable hm')
  have hk := he.trans hj
  rw [hc] at hk
  linarith only [hk]

end NormalChart
end Paper
end
