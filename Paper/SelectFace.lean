module

public import Paper.CoordinateSelection
public import Paper.NonzeroMinor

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

/-! ## Choosing the nonsingular minor of a projected face -/

open Module
variable {G : Generators K L} {F : Frame X Y} {e : X}
    (b : OrthonormalBasis (Fin n) ℝ Y)

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] in
def block (F : Frame X Y) (s : Idx (Fin n) k) : Frame X (Rn k) :=
  F.next (frame (b.orthonormal.comp (pick s) (pick s).injective))

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] in
theorem block_apply (F : Frame X Y) (s : Idx (Fin n) k) (x : X) (i : Fin k) :
    (block b F s).proj x i = b.repr (F.proj x) (pick s i) := by
  rw [b.repr_apply_apply]
  rfl

omit [FiniteDimensional ℝ Y] in
theorem minor (V : Submodule ℝ X) (h : Function.Injective (F.proj.domRestrict V)) :
    ∃ s : Idx (Fin n) (finrank ℝ V),
      Function.Bijective ((block b F s).proj.domRestrict V) := by
  let T := (finBasis ℝ V).equivFun
  let B := b.toBasis.equivFun
  let M := B.toLinearMap.comp ((F.proj.domRestrict V).comp T.symm.toLinearMap)
  have hi : Function.Injective M := B.injective.comp (h.comp T.symm.injective)
  obtain ⟨s,hs⟩ := select_rows M hi
  refine ⟨s,?_⟩
  suffices hj : Function.Injective ((block b F s).proj.domRestrict V) from
    ⟨hj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [finrank_euclideanSpace_fin])).mp hj⟩
  intro x y he
  apply T.injective
  apply hs
  funext i
  change B (F.proj (T.symm (T x))) (pick s i) = B (F.proj (T.symm (T y))) (pick s i)
  rw [T.symm_apply_apply,T.symm_apply_apply]
  have eq : (block b F s).proj x = (block b F s).proj y := he
  simpa only [block_apply] using! congrArg (fun z => z i) eq

omit [FiniteDimensional ℝ X] in
theorem kills_tangent {D : Set X} {v : X} (hv : v ∈ tangent D u) : ⟪u,v⟫ = 0 := by
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_sub.mp hv
    rw [inner_sub_right,hx.2,hy.2,sub_self]
  | zero => exact inner_zero_right _
  | add x y _ _ hx hy => rw [inner_add_right,hx,hy,zero_add]
  | smul c x _ hx => rw [real_inner_smul_right,hx,mul_zero]

theorem horizontal (he : F.Normal e) (hr : finrank ℝ Y + 1 = d) (hu : 0 < ⟪u,e⟫)
    (G : Generators K L) : Function.Injective (F.proj.domRestrict (G.space u)) := by
  apply LinearMap.ker_eq_bot.mp
  refine LinearMap.ker_eq_bot'.mpr fun v hv => Subtype.ext ?_
  change F.proj v = 0 at hv
  have hh := kills_tangent (show v.val ∈ tangent K u by
    rw [(G.original u).1]; exact v.property)
  have hz := he.decompose hr v
  rw [Frame.join,hv,map_zero,zero_add] at hz
  rw [← hz,real_inner_smul_right] at hh
  have h₀ := (mul_eq_zero.mp hh).resolve_right hu.ne'
  exact hz.symm.trans (by rw [h₀,zero_smul]; rfl)

end Coordinate

end Sections
end Paper
end
