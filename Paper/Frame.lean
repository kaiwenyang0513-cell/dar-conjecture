module

public import Paper.BaseVariation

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

/-! ## Orthogonal projection in arbitrary orthonormal coordinates

The two maps let us keep the target space fixed while adjoining a
single orthogonal direction above it in the induction. -/

structure Frame (X Y : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] where
  emb : Y →ₗᵢ[ℝ] X
  proj : X →ₗ[ℝ] Y
  adj : ∀ y x, ⟪y,proj x⟫ = ⟪emb y,x⟫

abbrev Vertical (Y : Type*) := WithLp 2 (Y × ℝ)

namespace Frame

variable {F : Frame X Y} {e : X}

omit [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]

section algebra
omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]

theorem retract (F : Frame X Y) (y : Y) : F.proj (F.emb y) = y := by
  apply ext_inner_left ℝ
  intro v
  rw [F.adj,F.emb.inner_map_map]

theorem surjective (F : Frame X Y) : Function.Surjective F.proj :=
  fun y => ⟨F.emb y,F.retract _⟩

structure Normal (F : Frame X Y) (e : X) : Prop where
  unit : ‖e‖ = 1
  perp : F.proj e = 0

theorem Normal.orthogonal (he : F.Normal e) (y : Y) : ⟪F.emb y,e⟫ = 0 := by
  rw [← F.adj,he.perp,inner_zero_right]

def join (F : Frame X Y) (e : X) (y : Y) (s : ℝ) := F.emb y + s • e

theorem Normal.first (he : F.Normal e) (y : Y) (s : ℝ) :
    F.proj (F.join e y s) = y := by
  rw [join,map_add,map_smul,he.perp,smul_zero,add_zero,F.retract]

theorem Normal.last (he : F.Normal e) (y : Y) (s : ℝ) :
    ⟪e,F.join e y s⟫ = s := by
  rw [join,inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,he.unit,
    real_inner_comm _ e,he.orthogonal,one_pow,mul_one,zero_add]

theorem Normal.pythagoras (he : F.Normal e) (y : Y) (s : ℝ) :
    ‖F.join e y s‖ = ‖toLp 2 (y,s)‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,WithLp.prod_inner_apply]
  change ⟪F.emb y + s • e,F.join e y s⟫ = ⟪y,y⟫ + ⟪s,s⟫
  rw [inner_add_left,← F.adj,he.first,real_inner_smul_left,he.last]
  simp [sq]

def up (he : F.Normal e) : Frame X (Vertical Y) where
  emb :=
    { toFun p := F.join e p.ofLp.1 p.ofLp.2
      map_add' p q := by
        simp only [join,WithLp.ofLp_add,Prod.fst_add,Prod.snd_add,map_add,add_smul]
        abel
      map_smul' a p := by
        change F.emb (a • p.ofLp.1) + (a * p.ofLp.2) • e = a • (F.emb p.ofLp.1 + p.ofLp.2 • e)
        rw [map_smul,mul_smul,smul_add]
      norm_map' p := he.pythagoras _ _ }
  proj :=
    { toFun x := toLp 2 (F.proj x,⟪e,x⟫)
      map_add' x y := by rw [map_add,inner_add_right];rfl
      map_smul' a x := by rw [map_smul,real_inner_smul_right];rfl }
  adj p x := by
    change ⟪p,toLp 2 (F.proj x,⟪e,x⟫)⟫ = ⟪F.join e p.ofLp.1 p.ofLp.2,x⟫
    rw [WithLp.prod_inner_apply,join,inner_add_left,real_inner_smul_left]
    simp [F.adj,mul_comm]

def down (Y : Type*) [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] :
    Frame (Vertical Y) Y where
  emb :=
    { toFun y := toLp 2 (y,0)
      map_add' x y := by
        change toLp 2 (x+y,(0:ℝ)) = toLp 2 (x+y,0+0)
        rw [add_zero]
      map_smul' a x := by
        change toLp 2 (a • x,(0:ℝ)) = toLp 2 (a • x,a • (0:ℝ))
        rw [smul_zero]
      norm_map' y := by
        apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
        rw [← real_inner_self_eq_norm_sq,WithLp.prod_inner_apply]
        simp }
  proj :=
    { toFun p := p.ofLp.1
      map_add' x y := rfl
      map_smul' a x := rfl }
  adj y p := by
    change ⟪y,p.ofLp.1⟫ = ⟪toLp 2 (y,(0:ℝ)),p⟫
    rw [WithLp.prod_inner_apply]
    simp

theorem down_image (he : F.Normal e) (D : Set X) :
    (down Y).proj '' ((up he).proj '' D) = F.proj '' D := by
  rw [image_image]
  rfl

end algebra

omit [FiniteDimensional ℝ Y] in
def onto (E : Submodule ℝ X) : Frame X E where
  emb := E.subtypeₗᵢ
  proj := E.orthogonalProjectionOnto.toLinearMap
  adj := Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left

omit [FiniteDimensional ℝ X] in
theorem rank_vertical : Module.finrank ℝ (Vertical Y) = mY+1 := by
  rw [(WithLp.linearEquiv 2 ℝ (Y × ℝ)).finrank_eq,Module.finrank_prod,Module.finrank_self]

theorem normal (F : Frame X Y) (hr : mY < d) : ∃ e, F.Normal e := by
  obtain ⟨u,hu,hn⟩ := (LinearMap.ker F.proj).ne_bot_iff.mp
    (LinearMap.ker_ne_bot_of_finrank_lt hr)
  refine ⟨‖u‖⁻¹ • u,norm_smul_inv_norm (𝕜:=ℝ) hn,?_⟩
  rw [map_smul,LinearMap.mem_ker.mp hu,smul_zero]

theorem window (F : Frame X Y) (hd : Window D) : Window (F.proj '' D) := by
  have ho : IsOpenMap F.proj := F.proj.isOpenMap_of_finiteDimensional F.surjective
  have hz : (0:Y) ∈ interior (F.proj '' D) := ho.image_interior_subset _ ⟨0,hd.zero,map_zero _⟩
  exact ⟨⟨hd.compact.image F.proj.continuous_of_finiteDimensional,hd.convex.linear_image F.proj,
    ⟨_,hz⟩⟩,hz⟩

theorem iso (F : Frame X Y) (hr : mY = d) :
    ∃ g : Y ≃ₗᵢ[ℝ] X, (∀ y, g y = F.emb y) ∧ (∀ x, g.symm x = F.proj x) := by
  have hs : Function.Surjective F.emb :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hr).mp F.emb.injective
  let g := LinearIsometryEquiv.ofSurjective F.emb hs
  refine ⟨g,fun _ => rfl,fun x => ?_⟩
  obtain ⟨y,rfl⟩ := hs x
  exact (g.symm_apply_apply y).trans (F.retract y).symm

end Frame

end Paper
end
