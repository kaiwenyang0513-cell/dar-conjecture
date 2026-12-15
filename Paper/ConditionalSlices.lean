module

public import Paper.CellTargets
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.Analysis.Calculus.Deriv.Inverse

@[expose] public section

open MeasureTheory Set Filter Topology ConvexVol
open scoped Pointwise RealInnerProductSpace ENNReal symmDiff
noncomputable section
namespace Paper
open ConvexVol.Caps ConvexVol.Tilt ConvexVol.Sharp

namespace Triangle
open Cells
open Real Scalar
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S F G : Set (E × ℝ)} {f g h : E × ℝ → ℝ} {x y : E} {u v t r a b c : ℝ} {k : ℕ}

/-! ## One-coordinate slices in triangular transport -/

def base (S : Set (E × ℝ)) := Prod.fst '' S
def vertical (S : Set (E × ℝ)) (x : E) := {t : ℝ | (x,t) ∈ S}
def slice (S : Set (E × ℝ)) (f : E × ℝ → ℝ) (x : E) (t : ℝ) :=
  S.indicator f (x,t)
def marginal (S : Set (E × ℝ)) (f : E × ℝ → ℝ) (x : E) :=
  ∫ t : ℝ, slice S f x t

variable (hs : Patch S f)
include hs

theorem base_open : IsOpen (base S) := isOpenMap_fst S hs.open_set
theorem base_convex : Convex ℝ (base S) := hs.convex.linear_image (LinearMap.fst ℝ E ℝ)
theorem base_bounded : Bornology.IsBounded (base S) :=
  LipschitzWith.prod_fst.isBounded_image hs.bounded

theorem vertical_open (x : E) : IsOpen (vertical S x) :=
  hs.open_set.preimage (continuous_const.prodMk continuous_id')

theorem vertical_convex (x : E) : Convex ℝ (vertical S x) := by
  intro u hu v hv a b ha hb hab
  have he := hs.convex (show (x,u) ∈ S from hu) (show (x,v) ∈ S from hv) ha hb hab
  change (a • x + b • x,a*u+b*v) ∈ S at he
  rwa [← add_smul,hab,one_smul] at he

theorem vertical_bounded (x : E) : Bornology.IsBounded (vertical S x) :=
  (LipschitzWith.prod_snd.isBounded_image hs.bounded).subset fun t ht => ⟨(x,t),ht,rfl⟩

omit hs [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem in_base : x ∈ base S ↔ (vertical S x).Nonempty := by
  constructor
  · rintro ⟨⟨y,t⟩,ht,rfl⟩
    exact ⟨t,ht⟩
  · rintro ⟨t,ht⟩
    exact ⟨(x,t),ht,rfl⟩

theorem vertical_patch (hx : x ∈ base S) :
    Patch (vertical S x) (fun t => f (x,t)) := by
  obtain ⟨M,hM⟩ := hs.bound
  exact ⟨vertical_open hs x,vertical_convex hs x,vertical_bounded hs x,in_base.mp hx,
    hs.cont.comp (continuous_const.prodMk continuous_id').continuousOn (fun _ h => h),
    fun _ ht => hs.pos _ ht,M,fun _ ht => hM _ ht⟩

theorem slice_int (x : E) : Integrable (slice S f x) volume := by
  have he : slice S f x = (vertical S x).indicator (fun t => f (x,t)) := rfl
  rw [he,integrable_indicator_iff (vertical_open hs x).measurableSet]
  by_cases hx : x ∈ base S
  · exact (vertical_patch hs hx).integrable volume
  · rw [not_nonempty_iff_eq_empty.mp (mt in_base.mpr hx)]
    simp

theorem slice_nonneg (x : E) (t : ℝ) : 0 ≤ slice S f x t :=
  Set.indicator_nonneg (fun _ h => (hs.pos _ h).le) _

theorem marginal_eq (x : E) :
    marginal S f x = ∫ t in vertical S x, f (x,t) := by
  rw [← integral_indicator (vertical_open hs x).measurableSet]
  rfl

theorem marginal_pos (hx : x ∈ base S) : 0 < marginal S f x := by
  rw [marginal_eq hs]
  exact (vertical_patch hs hx).total_pos volume

/-- A vertical section through an interior projection also sees
all the closure points above that projection. -/
theorem vertical_closure (hx : x ∈ base S) (ht : (x,t) ∈ closure S) :
    t ∈ closure (vertical S x) := by
  obtain ⟨u,hu⟩ := in_base.mp hx
  have h : openSegment ℝ u t ⊆ vertical S x := by
    rintro _ ⟨a,b,ha,hb,hab,rfl⟩
    have h₀ : (x,u) ∈ interior S := by rw [hs.open_set.interior_eq]; exact hu
    have h₁ : a • (x,u)+b • (x,t) ∈ S := interior_subset
      (hs.convex.openSegment_interior_closure_subset_interior h₀ ht ⟨a,b,ha,hb,hab,rfl⟩)
    change (a • x+b • x,a • u+b • t) ∈ S at h₁
    rwa [← add_smul,hab,one_smul] at h₁
  exact closure_mono h (by rw [closure_openSegment]; exact right_mem_segment _ _ _)

end Triangle
end Paper
end
