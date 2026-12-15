module

public import Paper.Generic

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

namespace Label
open Real Scalar
variable {s : ℝ} {m j : ℕ}

open WithLp
variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
local notation "mY" => Module.finrank ℝ Y

open Area Side
variable {E : Frame X Y} {Z O : Set X} {p q l : ℝ} {w : X → ℝ}

/-! ## The segment formula for the recorded boundary integrals -/

open Exterior

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [MeasurableSpace W] [BorelSpace W] {G : Frame Y W} {B : Set X} {e : Y} {b : ℝ} {g : X → ℝ}
local notation "mW" => Module.finrank ℝ W

def testAt (E : Frame X Y) (D Z : Set X) (w g : X → ℝ) (u y : Y) :=
  observe E D Z w g (u,y)

omit [FiniteDimensional ℝ Y] in
theorem test_regular (hd : IsCompact D) (hz : IsCompact Z)
    (hi : E.Identifies D Z) (hw : Continuous w) (hg : Continuous g) :
    Weight (E.observed D Z) (testAt E D Z w g) := by
  refine ⟨observe_meas hd hz hi hw hg.measurable,?_⟩
  have hr := hi.continuous hd hz
  exact (hw.comp (E.emb.continuous.comp continuous_fst)).continuousOn.mul
    ((hg.comp_continuousOn hr).comp continuous_snd.continuousOn (fun _ hx => hx.2))

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
theorem test_integral [Nontrivial Y] (hd : Window (E.observed D Z))
    (hm : Measurable (observe E D Z w g)) :
    reading E D Z w g = surface volume (E.observed D Z) (testAt E D Z w g) :=
  Area.integral hd (f:=testAt E D Z w g) hm

section
omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ Y]
    [MeasurableSpace Y] [BorelSpace Y]

theorem translated (hd : Window (E.observed D Z)) (hb : 0 < b)
    (he : E.proj '' B = strip e b) (hi : E.Identifies D (Z+B)) (w g : X → ℝ) :
    Carries (E.observed D Z) e b (testAt E D (Z+B) w g) (testAt E D Z w g) := by
  intro y hy u hu t ht hz
  simp only [testAt,observe,Frame.record_carry hd hb he hi hy ht hu hz]

omit [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W] in
theorem side_record (hd : Window (E.observed D Z)) (hb : 0 < b)
    (he : E.proj '' B = strip e b) (hi : E.Identifies D (Z+B)) (h : G.Normal e)
    (hp : Window (G.proj '' E.observed D Z)) (hj : (E.next G).Identifies D Z) (w g : X → ℝ) :
    Along G (E.observed D Z) e b (testAt E D (Z+B) w g) (testAt (E.next G) D Z w g) := by
  intro x hx u hu hf t ht
  have hs := Ioo_subset_Icc_self ht
  have hh := embedded_face h hp.toSolid (extrude_shape hd e hb).toSolid hx hf hs
  have hz := Frame.record_carry hd hb he hi hx hs ((G.emb.norm_map _).trans hu) hh
  have hu' := norm_ne_zero_iff.mp (hu.trans_ne one_ne_zero)
  have hxp := Gauge.boundary hp.toSolid hf hu'
  have hxe := Gauge.boundary hd.toSolid (G.lift_face hx hf)
    (norm_ne_zero_iff.mp (((G.emb.norm_map _).trans hu).trans_ne one_ne_zero))
  have ha : (E.next G).record D Z (G.proj x) = E.record D Z x := by
    refine hj.eq (by rw [E.next_observed];exact hp.compact) (by rwa [E.next_observed]) ?_
    obtain ⟨hv,z,hz',heq⟩ := Frame.record_spec hd.compact hxe
    exact ⟨hv,z,hz',congrArg G.proj heq⟩
  simp only [testAt,observe,hz,ha]
  rfl

end

theorem reading_step [Nontrivial Y] [Nontrivial W] (hd : Window (E.observed D Z))
    (hD : IsCompact D) (hz : IsCompact Z) (hB : IsCompact B)
    (hb : 0 < b) (he : E.proj '' B = strip e b) (hi : E.Identifies D Z)
    (hi' : E.Identifies D (Z+B)) (h : G.Normal e) (hr : mW+1 = mY)
    (hl : G.Lifts (E.observed D Z)) (hj : (E.next G).Identifies D Z)
    (hw : Continuous w) (hg : Continuous g) :
    reading E D (Z+B) w g = reading E D Z w g + 2*b*reading (E.next G) D Z w g := by
  have ha : E.observed D (Z+B) = extrude (E.observed D Z) e b := by
    rw [E.observed_add,he,extrude]
  have hf := test_regular hD (hz.add hB) hi' hw hg
  have hp := G.window hd
  rw [test_integral (by rw [ha];exact extrude_shape hd e hb) hf.meas,
    test_integral hd (observe_meas hD hz hi hw hg.measurable),
    test_integral (by rw [E.next_observed];exact hp) (observe_meas hD hz hj hw hg.measurable),
    ha,E.next_observed]
  rw [ha] at hf
  exact add_area h hr hd hb hf (translated hd hb he hi' w g)
    (side_record hd hb he hi' h hp hj w g) hl

theorem reading_endpoints [Nontrivial Y] [Subsingleton W] (hd : Window (E.observed D Z))
    (hD : IsCompact D) (hz : IsCompact Z) (hB : IsCompact B)
    (hb : 0 < b) (he : E.proj '' B = strip e b) (hi : E.Identifies D Z)
    (hi' : E.Identifies D (Z+B)) (h : G.Normal e) (hr : mW+1 = mY)
    (hw : Continuous w) (hg : Continuous g) :
    reading E D (Z+B) w g = reading E D Z w g := by
  have ha : E.observed D (Z+B) = extrude (E.observed D Z) e b := by
    rw [E.observed_add,he,extrude]
  have hf := test_regular hD (hz.add hB) hi' hw hg
  rw [test_integral (by rw [ha];exact extrude_shape hd e hb) hf.meas,
    test_integral hd (observe_meas hD hz hi hw hg.measurable),ha]
  rw [ha] at hf
  exact endpoints h hr hd hb hf (translated hd hb he hi' w g)

end Label

end Paper
end
