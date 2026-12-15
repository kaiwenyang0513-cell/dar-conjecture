module

public import Paper.ProjectedBalls
public import Paper.ScalarRoots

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

/-! ## Coordinates adapted to the plane of a decomposable form -/

structure Planes (Y V Z : Type*) [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] where
  A : Frame Y V
  B : Frame Y Z
  perp : ∀ w, A.proj (B.emb w) = 0
  decomp : ∀ y, A.emb (A.proj y) + B.emb (B.proj y) = y

namespace Planes
variable (C : Planes Y V Z)
section
omit [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    [MeasurableSpace V] [BorelSpace V] [MeasurableSpace Z] [BorelSpace Z]

def along (E : Submodule ℝ Y) : Planes Y E Eᗮ where
  A := Frame.onto E
  B := Frame.onto Eᗮ
  perp w := Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr w.property
  decomp y := Submodule.starProjection_add_starProjection_orthogonal y

section
omit [FiniteDimensional ℝ Y] [FiniteDimensional ℝ V] [FiniteDimensional ℝ Z]

theorem other (t : V) : C.B.proj (C.A.emb t) = 0 := by
  apply ext_inner_left ℝ
  intro w
  rw [C.B.adj,real_inner_comm,← C.A.adj,C.perp,inner_zero_right,inner_zero_right]

def join (t : V) (q : Z) := C.A.emb t + C.B.emb q

theorem fst (t : V) (q : Z) : C.A.proj (C.join t q) = t := by
  rw [join,map_add,C.A.retract,C.perp,add_zero]

theorem snd (t : V) (q : Z) : C.B.proj (C.join t q) = q := by
  rw [join,map_add,C.other,C.B.retract,zero_add]

theorem join_proj (y : Y) : C.join (C.A.proj y) (C.B.proj y) = y := C.decomp y

theorem join_inner (t : V) (q : Z) (y : Y) :
    ⟪C.join t q,y⟫ = ⟪t,C.A.proj y⟫ + ⟪q,C.B.proj y⟫ := by
  rw [join,inner_add_left,C.A.adj,C.B.adj]

theorem join_cont : Continuous (Function.uncurry C.join) :=
  (C.A.emb.continuous.comp continuous_fst).add (C.B.emb.continuous.comp continuous_snd)

theorem join_right (t : V) : Continuous (C.join t) :=
  continuous_const.add C.B.emb.continuous

theorem join_left (q : Z) : Continuous (fun t => C.join t q) :=
  C.A.emb.continuous.add continuous_const

def chart : WithLp 2 (V × Z) ≃ₗᵢ[ℝ] Y where
  toFun p := C.join p.ofLp.1 p.ofLp.2
  invFun y := toLp 2 (C.A.proj y,C.B.proj y)
  left_inv p := by simp only [C.fst,C.snd,Prod.mk.eta,toLp_ofLp]
  right_inv := C.join_proj
  map_add' p r := by
    simp only [join,WithLp.ofLp_add,Prod.fst_add,Prod.snd_add,map_add]
    abel
  map_smul' a p := by
    change C.join (a • p.ofLp.1) (a • p.ofLp.2) = a • _
    rw [join,join,map_smul,map_smul,smul_add]
  norm_map' p := by
    change ‖C.join p.ofLp.1 p.ofLp.2‖ = ‖p‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq,WithLp.prod_inner_apply,C.join_inner,C.fst,C.snd]

end

end

def coords : (V × Z) ≃ᵐ Y :=
  (MeasurableEquiv.toLp 2 _).trans C.chart.toHomeomorph.toMeasurableEquiv

theorem preserving :
    MeasurePreserving C.coords volume volume :=
  C.chart.measurePreserving.comp (WithLp.volume_preserving_toLp _ _)

end Planes

end Tilted

end Sections
end Paper
end
