module

public import Paper.SelectFace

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

namespace Coordinate
open WithLp Compound DirectionsLemma
variable {k m n : ℕ} {v : Fin k → X} {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [FiniteDimensional ℝ Y]
omit [MeasurableSpace X] [BorelSpace X]

/-! ## Horizontal coordinates and the residual vertical slice -/

abbrev Horizontal (k m : ℕ) := WithLp 2 (Rn k × Rn m)

structure Split (X : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (k m : ℕ) where
  A : Frame X (Rn k)
  B : Frame X (Rn m)
  e : X
  normalA : A.Normal e
  normalB : B.Normal e
  perp : ∀ y, A.proj (B.emb y) = 0
  dim : k+m+1 = Module.finrank ℝ X

namespace Split
variable (C : Split X k m)

section
omit [FiniteDimensional ℝ X]

theorem other (x : Rn k) : C.B.proj (C.A.emb x) = 0 := by
  apply ext_inner_left ℝ
  intro y
  rw [C.B.adj,real_inner_comm,← C.A.adj,C.perp,inner_zero_right,inner_zero_right]

def combine (x : Rn k) (y : Rn m) := C.A.emb x + C.B.emb y

theorem first (x : Rn k) (y : Rn m) : C.A.proj (C.combine x y) = x := by
  rw [combine,map_add,C.A.retract,C.perp,add_zero]

theorem second (x : Rn k) (y : Rn m) : C.B.proj (C.combine x y) = y := by
  rw [combine,map_add,C.B.retract,C.other,zero_add]

theorem norm (x : Rn k) (y : Rn m) : ‖C.combine x y‖ = ‖toLp 2 (x,y)‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,WithLp.prod_inner_apply]
  change ⟪C.A.emb x + C.B.emb y,C.combine x y⟫ = ⟪x,x⟫ + ⟪y,y⟫
  rw [inner_add_left,← C.A.adj,← C.B.adj,C.first,C.second]

def plane : Frame X (Horizontal k m) where
  emb := {
    toFun p := C.combine p.ofLp.1 p.ofLp.2
    map_add' p q := by
      simp only [combine,WithLp.ofLp_add,Prod.fst_add,Prod.snd_add,map_add]
      abel
    map_smul' r p := by
      change C.A.emb (r • p.ofLp.1) + C.B.emb (r • p.ofLp.2) = r • _
      rw [map_smul,map_smul,← smul_add]; rfl
    norm_map' _ := C.norm _ _
  }
  proj := {
    toFun x := toLp 2 (C.A.proj x,C.B.proj x)
    map_add' x y := by rw [map_add,map_add]; rfl
    map_smul' r x := by rw [map_smul,map_smul]; rfl
  }
  adj p x := by
    change ⟪p,toLp 2 (C.A.proj x,C.B.proj x)⟫ = ⟪C.combine p.ofLp.1 p.ofLp.2,x⟫
    rw [WithLp.prod_inner_apply,combine,inner_add_left]
    simp only [C.A.adj,C.B.adj]

theorem normal : C.plane.Normal C.e := by
  refine ⟨C.normalA.unit,?_⟩
  change toLp 2 (C.A.proj C.e,C.B.proj C.e) = (0:Horizontal k m)
  rw [C.normalA.perp,C.normalB.perp]
  rfl

def slice := Frame.up C.normalB

end

omit [FiniteDimensional ℝ X] in
include C in
theorem rank : Module.finrank ℝ (Horizontal k m)+1 = d := by
  rw [(WithLp.linearEquiv 2 ℝ (Rn k × Rn m)).finrank_eq,Module.finrank_prod,
    finrank_euclideanSpace_fin,finrank_euclideanSpace_fin]
  exact C.dim

theorem decompose (x : X) : C.A.emb (C.A.proj x) + C.slice.emb (C.slice.proj x) = x := by
  have h := C.normal.decompose C.rank x
  change C.A.emb (C.A.proj x) + C.B.emb (C.B.proj x) + ⟪C.e,x⟫ • C.e = x at h
  rw [add_assoc] at h
  exact h

end Split

end Coordinate

end Sections
end Paper
end
