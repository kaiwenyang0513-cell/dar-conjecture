module

public import Paper.TiltCoordinates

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

/-! ## The image of (v,q,z) under (q,z + ⟪τ,v⟫) -/

def out : X →ₗ[ℝ] Z := C.B.proj.comp H.F.proj

def across : Frame X Z where
  emb := H.F.emb.comp C.B.emb
  proj := C.out H
  adj w _ := (C.B.adj w _).trans (H.F.adj _ _)

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] [FiniteDimensional ℝ V]
    [FiniteDimensional ℝ Z] in
theorem out_normal : (C.across H).Normal H.e := by
  refine ⟨H.normal.unit,?_⟩
  change C.B.proj (H.F.proj H.e) = 0
  rw [H.normal.perp,map_zero]

def score (t : V) (x : X) := ⟪H.e,x⟫ + ⟪t,C.A.proj (H.F.proj x)⟫

def proj (t : V) : X →L[ℝ] Vertical Z :=
  LinearMap.toContinuousLinearMap {
  toFun x := toLp 2 (C.out H x,C.score H t x)
  map_add' x y := by
    simp only [score,map_add,inner_add_right]
    rw [add_add_add_comm]
    rfl
  map_smul' a x := by
    simp only [score,map_smul,real_inner_smul_right,RingHom.id_apply,← mul_add]
    rfl
  }

def body (D : Set X) (t : V) := C.proj H t '' D

def room (D : Set X) := interior (C.out H '' D)

abbrev down (Z : Type*) [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    [FiniteDimensional ℝ Z] := Upper.standard Z

omit [FiniteDimensional ℝ Y] [FiniteDimensional ℝ V] [FiniteDimensional ℝ Z] in
theorem right (t : V) (y : Vertical Z) :
    C.proj H t ((Frame.up (C.out_normal H)).emb y) = y := by
  change toLp 2 (C.B.proj (H.F.proj (H.F.join H.e (C.B.emb y.ofLp.1) y.ofLp.2)),
    C.score H t (H.F.join H.e (C.B.emb y.ofLp.1) y.ofLp.2)) = _
  rw [score,H.normal.first,H.normal.last,C.B.retract,C.perp,
    inner_zero_right,add_zero,Prod.mk.eta,WithLp.toLp_ofLp]

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ Y] in
theorem rounded (hd : Rounded D) (t : V) : Rounded (C.body H D t) :=
  round_image hd (G:=(Frame.up (C.out_normal H)).emb) (C.right H t)

omit [FiniteDimensional ℝ Y] [FiniteDimensional ℝ V] [FiniteDimensional ℝ Z] in
theorem sum (K L : Set X) (t : V) :
    C.body H (K+L) t = C.body H K t + C.body H L t :=
  Set.image_add (C.proj H t)

omit [FiniteDimensional ℝ Y] [FiniteDimensional ℝ V] in
theorem base (D : Set X) (t : V) : (down Z).base (C.body H D t) = C.room H D := by
  rw [Upper.base,body,image_image]
  rfl

omit [FiniteDimensional ℝ Y] [FiniteDimensional ℝ V] [FiniteDimensional ℝ X] in
theorem base_subset (hb : b₀ ∈ H.base D) : C.B.proj b₀ ∈ C.room H D := by
  have hh := (C.B.proj.isOpenMap_of_finiteDimensional C.B.surjective).image_interior_subset
    (H.F.proj '' D) (mem_image_of_mem _ hb)
  rw [image_image] at hh
  exact hh

end Planes

end Tilted

end Sections
end Paper
end
