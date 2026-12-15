module

public import Paper.TiltProjection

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

/-! ## Supporting faces before and after tilting -/

omit [FiniteDimensional ℝ V] in
theorem dual (t : V) (w : Z) :
    ContinuousLinearMap.adjoint (C.proj H t) ((down Z).direction w) =
      H.direction (C.join t w) := by
  apply ext_inner_right ℝ
  intro x
  rw [ContinuousLinearMap.adjoint_inner_left]
  have hh := H.dot (H.F.proj x) (C.join t w) ⟪H.e,x⟫
  rw [H.normal.decompose H.rank,C.join_inner] at hh
  rw [hh]
  change ⟪(down Z).direction w,toLp 2 (C.B.proj (H.F.proj x),C.score H t x)⟫ = _
  rw [← Upper.standard_join,(down Z).dot,score]
  ring

omit [FiniteDimensional ℝ V] in
theorem face_iff (hd : Rounded D) (t : V) (w : Z) (hx : x ∈ D) :
    C.proj H t x ∈ face (C.body H D t) ((down Z).direction w) ↔
      x ∈ face D (H.direction (C.join t w)) := by
  have hf := (C.rounded H hd t).toSolid
  rw [← C.dual H]
  refine ⟨supporting_lift hd.toSolid hf hx,fun he => ?_⟩
  have hi := mem_image_of_mem (C.proj H t) hx
  refine ⟨hi,(hf.le _ hi).antisymm ?_⟩
  obtain ⟨_,⟨z,hz,rfl⟩,hh⟩ := hf.attains ((down Z).direction w)
  rw [← hh,← ContinuousLinearMap.adjoint_inner_left,← ContinuousLinearMap.adjoint_inner_left,he.2]
  exact hd.le _ hz

def domain (D : Set X) (q : Z) := {v : V | C.join v q ∈ H.base D}

def partialSlope (D : Set X) (q : Z) (v : V) :=
  C.A.proj (H.grad D (C.join v q))

def remaining (D : Set X) (t : V) (q : Z) :=
  (down Z).grad (C.body H D t) q

omit [FiniteDimensional ℝ V] in
theorem onto (hd : Rounded D) (hq : q ∈ C.room H D) (t : V) :
    ∃ v ∈ C.domain H D q, C.partialSlope H D q v = t := by
  have hq' : q ∈ (down Z).base (C.body H D t) := by rwa [C.base H]
  have hh := (down Z).tangent (C.rounded H hd t).toSolid hq'
  obtain ⟨x,hx,he⟩ := hh.1
  let w := C.remaining H D t q
  have hs : C.proj H t x ∈ face (C.body H D t) ((down Z).direction w) := he.symm ▸ hh
  have hf := (C.face_iff H hd t w hx).mp hs
  have hg : H.F.proj x ∈ {b ∈ H.base D | H.grad D b = C.join t w} := by
    rw [H.gradient_fiber hd]
    exact mem_image_of_mem _ hf
  have hw : C.B.proj (H.F.proj x) = q := by
    change (down Z).F.proj (C.proj H t x) = q
    rw [he,(down Z).first]
  have heq : C.join (C.A.proj (H.F.proj x)) q = H.F.proj x := by rw [← hw,C.join_proj]
  refine ⟨C.A.proj (H.F.proj x),show C.join _ _ ∈ H.base D by rw [heq];exact hg.1,?_⟩
  rw [partialSlope,heq,hg.2,C.fst]

end Planes

end Tilted

end Sections
end Paper
end
