module

public import Paper.TiltSupports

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

namespace Sections
open ConvexVol.Radial Metric SupportSets CutFamily
variable {P Q R : Set X} {s γ ε η a b α β r : ℝ} {N : ℕ} [NeZero N] {U : Rotation X N}
    {u x y z : X}

open WithLp Module
variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
    {b₀ c₀ z₀ : Y} {v : X} {t : ℝ}

namespace Tilted
variable {V Z : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    [FiniteDimensional ℝ Z] [MeasurableSpace Z] [BorelSpace Z]
    {q w : Z} {τ σ : V} {O : Set Y}

namespace Planes
variable (C : Planes Y V Z) (H : Upper X Y)
omit [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    [MeasurableSpace V] [BorelSpace V] [MeasurableSpace Z] [BorelSpace Z]

/-! ## The top of the projection and its lifted slopes -/

def top (D : Set X) (q : Z) (t : V) := -(down Z).neg (C.body H D t) q

omit [FiniteDimensional ℝ Y] [FiniteDimensional ℝ V] in
theorem below (hd : Rounded D) (hx : x ∈ D) (he : C.out H x = q) (t : V) :
    C.score H t x ≤ C.top H D q t := by
  subst q
  have hh := (down Z).upper (C.rounded H hd t).toSolid
    (mem_image_of_mem (C.proj H t) hx)
  have hp : ⟪(down Z).e,C.proj H t x⟫ = C.score H t x := by
    change ⟪(down Z).e,toLp 2 (C.out H x,C.score H t x)⟫ = _
    rw [← Upper.standard_join,(down Z).normal.last]
  exact hp.symm.le.trans hh

omit [FiniteDimensional ℝ V] in
theorem transfer (hd : Rounded D) (hv : σ ∈ C.domain H D q)
    (he : C.partialSlope H D q σ = τ) :
    H.grad D (C.join σ q) = C.join τ (C.remaining H D τ q) ∧
    C.score H τ (H.graph D (C.join σ q)) = C.top H D q τ := by
  let b := C.join σ q
  let x := H.graph D b
  let w := C.B.proj (H.grad D b)
  have hb : b ∈ H.base D := hv
  have hs : x ∈ face D (H.direction (C.join τ w)) := by
    have he' : C.join τ w = H.grad D b := by
      rw [← he];exact C.join_proj _
    rw [he']; exact H.tangent hd.toSolid hb
  have hp := (C.face_iff H hd τ w hs.1).mpr hs
  have hq : (down Z).F.proj (C.proj H τ x) = q := by
    change C.B.proj (H.F.proj (H.graph D (C.join σ q))) = _
    rw [H.first,C.snd]
  have hu : 0 < ⟪(down Z).direction w,(down Z).e⟫ := by
    rw [Upper.direction,real_inner_comm (down Z).e,(down Z).normal.last]
    exact zero_lt_one
  have hg := (down Z).graph_eq (C.rounded H hd τ).toSolid hu hp
  have ht := (down Z).grad_eq (C.rounded H hd τ) hu hp
  rw [hq,(down Z).slope_direction] at ht
  rw [hq] at hg
  constructor
  · rw [remaining,ht,← he];exact (C.join_proj _).symm
  · rw [top,← (down Z).last,hg]
    change C.score H τ x = ⟪(down Z).e,toLp 2 (C.out H x,C.score H τ x)⟫
    rw [← Upper.standard_join,(down Z).normal.last]

omit [FiniteDimensional ℝ V] in
theorem top_attained (hd : Rounded D) (hq : q ∈ C.room H D) (t : V) :
    ∃ x ∈ D, C.out H x = q ∧ C.score H t x = C.top H D q t := by
  obtain ⟨v,hv,he⟩ := C.onto H hd hq t
  refine ⟨_,(H.tangent hd.toSolid (b₀:=C.join v q) hv).1,?_,(C.transfer H hd hv he).2⟩
  change C.B.proj (H.F.proj (H.graph D (C.join v q))) = _
  rw [H.first,C.snd]

end Planes

end Tilted

end Sections
end Paper
end
