module

public import Paper.RodLift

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

open WithLp
variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
local notation "mY" => Module.finrank ℝ Y

namespace Frame
variable {F : Frame X Y} {e : X}

open DirectionsLemma Zonoid Exterior
variable {n : ℕ} {a : ℝ} {v : X}

variable {Z B : Set X} {y u : Y} {x : X} {b t : ℝ}

omit [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]

section
omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]

theorem presents_mem (h : F.presents D Z y x) : y ∈ F.observed D Z :=
  present_iff.mpr ⟨x,h⟩

theorem observed_add (F : Frame X Y) (D Z B : Set X) :
    F.observed D (Z+B) = F.observed D Z + F.proj '' B := by
  rw [observed,← add_assoc,image_add]
  rfl

theorem present_add (h : F.presents D Z y x) {w : Y} (hw : w ∈ F.proj '' B) :
    F.presents D (Z+B) (y+w) x := by
  obtain ⟨hx,z,hz,rfl⟩ := h
  obtain ⟨w,hw,rfl⟩ := hw
  exact ⟨hx,_,add_mem_add hz hw,by rw [← add_assoc,map_add]⟩

theorem present_strip (h : F.presents D (Z+B) y x) (he : F.proj '' B = strip u b) :
    ∃ p : Y, F.presents D Z p x ∧ ∃ t ∈ Icc (-b) b, p+t • u = y := by
  obtain ⟨hx,_,⟨z,hz,v,hv,rfl⟩,rfl⟩ := h
  have hm : F.proj v ∈ strip u b := he ▸ mem_image_of_mem F.proj hv
  obtain ⟨t,ht,hh⟩ := hm
  exact ⟨_,⟨hx,z,hz,rfl⟩,t,ht,by dsimp only at hh ⊢;rw [hh,← add_assoc,← map_add]⟩

theorem clear_unique {A : Set Y} (hu : Clear A u) {v : Y} (hv : ‖v‖ = 1) {x y : Y}
    (hx : x ∈ face A v) (hy : y ∈ face A v) {i j : ℝ} (he : x+i • u = y+j • u) : x = y := by
  have ht : x-y = (j-i) • u := by rw [sub_smul];rw [sub_eq_sub_iff_add_eq_add,add_comm (j • u)];exact he
  rcases eq_or_ne (j-i) 0 with h|h
  · rw [h,zero_smul] at ht
    exact sub_eq_zero.mp ht
  exact (hu.smul h v hv (ht ▸ DirectionsLemma.sub_mem hx hy)).elim

end

omit [FiniteDimensional ℝ X] in
theorem Identifies.extend [Nontrivial Y] (h : F.Identifies D Z) (hd : Window (F.observed D Z))
    (hb : 0 < b) (he : F.proj '' B = strip u b) (hc : Clear (F.observed D Z) u) :
    F.Identifies D (Z+B) := by
  intro z hz x y hx hy
  rw [observed_add,he] at hz
  obtain ⟨w,hw,hz'⟩ := Gauge.exposed (extrude_shape hd u hb) hz
  obtain ⟨p,hp,i,hi,hi'⟩ := present_strip hx he
  obtain ⟨q,hq,j,hj,hj'⟩ := present_strip hy he
  have ha := (extrude_shape hd u hb).toSolid
  have hx' := old_face hd.toSolid ha (presents_mem hp) hi (show p+i • u ∈ face _ w by rwa [hi'])
  have hy' := old_face hd.toSolid ha (presents_mem hq) hj (show q+j • u ∈ face _ w by rwa [hj'])
  have hh := clear_unique hc hw hx' hy' (hi'.trans hj'.symm)
  subst q
  exact h p (Gauge.boundary hd.toSolid hx' (norm_ne_zero_iff.mp (hw.trans_ne one_ne_zero)))
    x y hp hq

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] in
theorem record_carry (hd : Window (F.observed D Z)) (hb : 0 < b)
    (he : F.proj '' B = strip u b) (hi : F.Identifies D (Z+B))
    (hy : y ∈ F.observed D Z) (ht : t ∈ Icc (-b) b)
    {w : Y} (hw : ‖w‖ = 1) (hz : y+t • u ∈ face (extrude (F.observed D Z) u b) w) :
    F.record D (Z+B) (y+t • u) = F.record D Z y := by
  have ha := (extrude_shape hd u hb).toSolid
  have hn := norm_ne_zero_iff.mp (hw.trans_ne one_ne_zero)
  have hx := Gauge.boundary hd.toSolid (old_face hd.toSolid ha hy ht hz) hn
  have hh : F.observed D (Z+B) = extrude (F.observed D Z) u b := by rw [observed_add,he,extrude]
  exact hi.eq (by rw [hh];exact ha.compact) (by rw [hh];exact Gauge.boundary ha hz hn)
    (present_add (record_spec hd.compact hx) (by rw [he];exact strip_mem u ht))

end Frame

end Paper
end
