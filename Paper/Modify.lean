module

public import Paper.Adjust
public import Paper.Zonotope
public import Paper.Moving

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

namespace Zonoid
open Metric SupportSets
open scoped ContDiff Convolution

variable {N : ℕ} [NeZero N] {U : Rotation X N}
namespace Design
variable (A : Design U) (z : Fin A.n → X)

/-! ## A compact family of perturbed bodies -/

variable {a b : ℝ}

def modify (D : Set X) (a b : ℝ) := a • (D + b • A.body z)

theorem modify_shape (hd : Window D) (ha : 0 < a) (hb : 0 < b) :
    Window (A.modify z D a b) :=
  (hd.add ((A.shape z).smul hb)).smul ha

theorem modify_height (hd : Window D) (ha : 0 < a) (hb : 0 < b) (w : X) :
    ht (A.modify z D a b) w = a * (ht D w + b * ht (A.body z) w) := by
  have hs := (A.shape z).smul hb
  rw [modify,Face.height_scale (hd.add hs).toSolid ha.le,
    ConvexVol.Radial.height_sum hd.toSolid hs.toSolid,Face.height_scale (A.shape z).toSolid hb.le]

theorem modify_cont (hd : Window D) (ha : 0 < a) (hb : 0 < b) :
    Continuous (fun p : (Fin A.n → X) × X => ht (A.modify p.1 D a b) p.2) := by
  simp_rw [fun z w => A.modify_height z hd ha hb w]
  exact continuous_const.mul ((hd.continuous.comp continuous_snd).add
    (continuous_const.mul A.support_cont))

theorem modify_graph (hd : Window D) (ha : 0 < a) (hb : 0 < b) :
    IsClosed {p : (Fin A.n → X) × X × X | p.2.2 ∈ face (A.modify p.1 D a b) p.2.1} := by
  exact Face.moving (fun z => A.modify z D a b)
    (fun y => (A.modify_shape y hd ha hb).toSolid) (A.modify_cont hd ha hb)

theorem allowed_eq : {z | A.Allowed z} = closedBall (0:Fin A.n → X) A.χ.R := by
  ext z'
  rw [mem_closedBall_zero_iff,pi_norm_le_iff_of_nonneg A.χ.pos.le]
  rfl

theorem modify_bound (hd : Window D) (a b : ℝ) :
    ∃ B : Set X, IsCompact B ∧ ∀ z, A.Allowed z → A.modify z D a b ⊆ B := by
  obtain ⟨c,_,hc⟩ := A.uniform
  refine ⟨a • (D + b • closedBall (0:X) c),
    (hd.compact.add ((isCompact_closedBall _ _).smul b)).smul a,fun z hz => ?_⟩
  rintro _ ⟨_,⟨y,hy,_,⟨v,hv,rfl⟩,rfl⟩,rfl⟩
  exact mem_smul_set.mpr ⟨_,add_mem_add hy (mem_smul_set.mpr ⟨_,hc z hz hv,rfl⟩),rfl⟩

theorem modify_shift (hd : Window D) (ha : 0 < a) (hb : 0 < b)
    {z' : Fin A.n → X} (hz : A.Allowed z) (hz' : A.Allowed z') {i : Fin A.n}
    (he : ∀ j, j ≠ i → z' j = z j) {u : X} (hu : u ∈ (A.patch i).cell) {x : X}
    (hx : x ∈ face (A.modify z' D a b) u) :
    x - (a*b) • A.jump i (z' i-z i) ∈ face (A.modify z D a b) u := by
  have hh (y : Fin A.n → X) : face (A.modify y D a b) u =
      a • (face D u + b • face (A.body y) u) := by
    have hs := (A.shape y).smul hb
    rw [modify,Face.scale (hd.add hs).toSolid ha,Face.sum hd.toSolid hs.toSolid,
      Face.scale (A.shape y).toSolid hb]
  rw [hh,A.face_shift z hz hz' he hu] at hx
  rw [hh]
  obtain ⟨_,⟨y,hy,_,⟨_,⟨v,hv,rfl⟩,rfl⟩,rfl⟩,rfl⟩ := hx
  refine mem_smul_set.mpr ⟨y+b • v,add_mem_add hy (mem_smul_set.mpr ⟨v,hv,rfl⟩),?_⟩
  simp only [vadd_eq_add]
  module

end Design

end Zonoid

end Paper
end
