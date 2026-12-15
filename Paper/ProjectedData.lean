module

public import Paper.LabelMargin
public import Paper.RayExpansion

@[expose] public section

open MeasureTheory Set Filter Topology ConvexVol
open scoped Pointwise RealInnerProductSpace ENNReal symmDiff
noncomputable section
namespace Paper
open ConvexVol.Caps ConvexVol.Tilt ConvexVol.Sharp

namespace FaceGrowth
open Real Scalar Compound SectionData Cells
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F G J : Set E} {x y z : E} {a b α β γ δ s t : ℝ} {p : ℕ}
    {I : Type*} [LinearOrder I] [Fintype I]
    {S : Set (ℝ × ℝ × E)} {ρ : (ℝ × ℝ × E) → ℝ} {A : (ℝ × ℝ × E) → Matrix I I ℝ}
    {ω : Idx I p → ℝ}

/-! ## Specializing the matrix estimates to the face coordinates of §6 -/

def point (a b : ℝ) (x : E) := (a,b,x)

def alongFace (f : ℝ × ℝ × E → ℝ) (a b : ℝ) (x : E) := f (point a b x)

def direction (f : ℝ × ℝ × E → ℝ) (x z : E) :=
  fderiv ℝ (logMass f) (point 1 0 x) (point 0 1 z)

/-- The regular data and the polynomial properties used by transport.
The polynomial for each weighted density extends across the boundary. -/
structure Data (S : Set (ℝ × ℝ × E)) (ρ : ℝ × ℝ × E → ℝ)
    (A : ℝ × ℝ × E → Matrix I I ℝ) : Prop extends Regular S ρ A where
  scalar : ContDiff ℝ 2 ρ
  smooth : ∀ {j : ℕ} (η : Idx I j → ℝ), j ≤ Fintype.card I →
    ∃ B : ℝ × ℝ × E → ℝ, ContDiff ℝ 2 B ∧ EqOn B (weighted ρ A η) S
  ray : ∀ {j : ℕ} (η : Idx I j → ℝ), j ≤ Fintype.card I →
    ∀ X ∈ S, ∀ V ∈ S, PositiveRay (fun t => weighted ρ A η (X+t • V))

/-- The two input faces with their linear chart. -/
structure Faces (S : Set (ℝ × ℝ × E)) (F G : Set E) : Prop where
  open_left : IsOpen F
  open_right : IsOpen G
  convex_left : Convex ℝ F
  convex_right : Convex ℝ G
  bound_left : Bornology.IsBounded F
  bound_right : Bornology.IsBounded G
  nonempty_left : F.Nonempty
  nonempty_right : G.Nonempty
  left : MapsTo (point 1 0) F S
  right : MapsTo (point 0 1) G S

omit [NormedSpace ℝ E] in
theorem point_add (x z : E) : point 1 0 x + point 0 1 z = point 1 1 (x+z) := by
  simp [point]

theorem point_mix (a b : ℝ) (x z : E) :
    a • point 1 0 x + b • point 0 1 z = point a b (a • x+b • z) := by
  simp [point]

theorem combo (α β a b : ℝ) (h : α+β=1) (x y : E) :
    α • point a b x + β • point a b y = point a b (α • x + β • y) := by
  simp [point,← add_mul,h]

theorem Faces.total (h : Faces S F G) (hs : Cone S) : MapsTo (point 1 1) (F+G) S := by
  rintro _ ⟨x,hx,z,hz,rfl⟩
  rw [← point_add]
  exact hs.add (h.left hx) (h.right hz)

theorem Faces.mix (h : Faces S F G) (hs : Cone S) (ha : 0 < a) (hb : 0 < b) :
    MapsTo (point a b) (a • F+b • G) S := by
  rintro _ ⟨_,⟨x,hx,rfl⟩,_,⟨z,hz,rfl⟩,rfl⟩
  rw [← point_mix]
  exact hs.add (hs.scale (h.left hx) ha) (hs.scale (h.right hz) hb)

theorem point_diff (a b : ℝ) (x : E) :
    HasFDerivAt (point a b) ((0 : E →L[ℝ] ℝ).prod
      ((0 : E →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ E))) x :=
  (hasFDerivAt_const _ _).prodMk ((hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _))

theorem along_deriv {f : ℝ × ℝ × E → ℝ} (hd : DifferentiableAt ℝ f (point a b x)) (y : E) :
    fderiv ℝ (alongFace f a b) x (y-x) =
      fderiv ℝ f (point a b x) (point a b y - point a b x) := by
  have h := hd.hasFDerivAt.comp x (point_diff a b x)
  change fderiv ℝ (f ∘ point a b) x (y-x) = _
  rw [h.fderiv]
  simp [point]

end FaceGrowth
end Paper
end
