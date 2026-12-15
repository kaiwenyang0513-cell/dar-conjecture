module

public import Paper.LabelTests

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

/-! ## One linear inverse and three compatible changes of intercepts -/

open Side DirectionsLemma
omit [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]

def offset (a b : X) : Side → X
  | left => a
  | right => b
  | total => a + b

def transfer (I : Y →L[ℝ] X) (a b : X) (F : Family X m) : Family Y m :=
  fun i => ((F i).1.comp I, (F i).2.1 + (F i).1 a, (F i).2.2 + (F i).1 b)

section
omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]

theorem value_transfer (I : Y →L[ℝ] X) (a b : X) (F : Family X m) (o : Side) (x : Y) :
    value s o (transfer I a b F) x = value s o F (I x + offset a b o) := by
  unfold value
  congr 1
  funext i
  congr 1
  simp only [logValue,transfer,ContinuousLinearMap.comp_apply,map_add]
  cases o <;> simp only [offset,shift,map_add] <;> ring

theorem affine_on_face {E : Frame X Y} (I : Y →L[ℝ] X) {u : X} {x y : X}
    (h : ∀ v ∈ tangent D u, I (E.proj v) = v) (hx : x ∈ face D u) (hy : y ∈ face D u) :
    I (E.proj x) + (y - I (E.proj y)) = x := by
  have he := h _ (DirectionsLemma.sub_mem hx hy)
  rw [map_sub,map_sub] at he
  rw [add_sub_left_comm,he,add_sub_cancel]

theorem sum_offset (E : Frame X Y) (I : Y →L[ℝ] X) {x y z : X}
    {u : X} (hx : x ∈ face K u) (hy : y ∈ face L u) (hz : z ∈ face (K+L) u)
    (hk : Solid K) (hl : Solid L) (hi : ∀ v ∈ tangent (K+L) u, I (E.proj v) = v) :
    I (E.proj z) + (x-I (E.proj x) + (y-I (E.proj y))) = z := by
  have he := affine_on_face I hi hz (Face.add_mem hk hl hx hy)
  rw [map_add,map_add] at he
  rw [← add_sub_add_comm]
  exact he

end

omit [FiniteDimensional ℝ X] in
theorem lift_labels {E : Frame X Y} (h : E.Lifts (K+L)) (hk : Window K) (hl : Window L)
    (F : Family X m) {u : Y} (hu : ‖u‖ = 1) :
    ∃ G : Family Y m, (∀ x ∈ face K (E.emb u), value s left G (E.proj x) = value s left F x) ∧
      (∀ y ∈ face L (E.emb u), value s right G (E.proj y) = value s right F y) ∧
      (∀ z ∈ face (K+L) (E.emb u), value s total G (E.proj z) = value s total F z) := by
  obtain ⟨f,hf⟩ := h.inverse (hk.add hl).toSolid u hu
  let I := f.toContinuousLinearMap
  obtain ⟨x,hx,he⟩ := hk.attains (E.emb u)
  obtain ⟨y,hy,he'⟩ := hl.attains (E.emb u)
  have hp : x ∈ face K (E.emb u) := ⟨hx,he⟩
  have hq : y ∈ face L (E.emb u) := ⟨hy,he'⟩
  let a := x-I (E.proj x)
  let b := y-I (E.proj y)
  have hh (z) (hz : z ∈ face (K+L) (E.emb u)) : I (E.proj z) + (a+b) = z :=
    sum_offset E I hp hq hz hk.toSolid hl.toSolid hf
  refine ⟨transfer I a b F,?_,?_,?_⟩
  · intro v hv
    rw [value_transfer,offset]
    congr 1
    have h' := hh _ (Face.add_mem hk.toSolid hl.toSolid hv hq)
    rw [map_add,map_add,add_add_add_comm,show I (E.proj y)+b = y from add_sub_cancel _ _] at h'
    exact add_right_cancel h'
  · intro v hv
    rw [value_transfer,offset]
    congr 1
    have h' := hh _ (Face.add_mem hk.toSolid hl.toSolid hp hv)
    rw [map_add,map_add,add_add_add_comm,show I (E.proj x)+a = x from add_sub_cancel _ _] at h'
    exact add_left_cancel h'
  intro v hv
  rw [value_transfer,offset,hh v hv]

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] in
theorem lift_mark {E : Frame X Y} (h : E.Lifts K) (O : Set X)
    {u : Y} (hu : ‖u‖ = 1) {x : X} (hx : x ∈ face K (E.emb u)) :
    E.proj x ∈ E.good K O ↔ x ∈ O := by
  constructor
  · intro hm
    exact Classical.byContradiction (fun hh => hm ⟨x,⟨hx.1,hh⟩,rfl⟩)
  rintro ho ⟨y,⟨hy,hn⟩,he⟩
  have hm : E.proj y ∈ face (E.proj '' K) u := by
    rw [he,E.face_image]
    exact mem_image_of_mem _ hx
  exact hn ((h u hu (E.lift_face hy hm) hx he).symm ▸ ho)

end Label

end Paper
end
