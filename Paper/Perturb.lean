module

public import Paper.Modify
public import Paper.Cyclic
public import Paper.SlicesNull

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

/-! ## Transversality by independent parameter perturbations -/

open DirectionsLemma
variable {a r ε : ℝ}

def exception (K L : Set X) (a r ε : ℝ) (i : Fin A.n) : Set (Fin A.n → X) :=
  {z | A.Allowed z ∧ ∃ u ∈ (A.patch i).cell,
    ∃ x ∈ face (A.modify z K a (r*ε)) u, x ∈ face (A.modify z L 1 ε) u}

theorem exception_compact (hk : Window K) (hl : Window L) (ha : 0 < a)
    (hr : 0 < r) (he : 0 < ε) (i : Fin A.n) : IsCompact (A.exception K L a r ε i) := by
  obtain ⟨B,hB,hb⟩ := A.modify_bound hk a (r*ε)
  have hA : IsCompact {z | A.Allowed z} := by rw [A.allowed_eq];exact isCompact_closedBall _ _
  exact Face.compact_event hA hB (A.patch i).compact hb
    (A.modify_graph hk ha (mul_pos hr he)) (A.modify_graph hl zero_lt_one he)

/-- The relative motion is the nonzero multiple ε(1-ar) of the signed sum. -/
theorem exception_diff (hk : Window K) (hl : Window L) (ha : 0 < a)
    (hr : 0 < r) (he : 0 < ε) (i : Fin A.n) (hz : A.Allowed z) {v : X}
    (h : z + Pi.single i v ∈ A.exception K L a r ε i) :
    (ε*(1-a*r)) • A.jump i v ∈ differences (A.modify z K a (r*ε)) (A.modify z L 1 ε) := by
  obtain ⟨hz',u,hu,x,hx,hy⟩ := h
  have hh (j : Fin A.n) (hj : j ≠ i) : (z + Pi.single i v : Fin A.n → X) j = z j := by
    simp [Pi.single_eq_of_ne hj]
  have hx' := A.modify_shift z hk ha (mul_pos hr he) hz hz' hh hu hx
  have hy' := A.modify_shift z hl zero_lt_one he hz hz' hh hu hy
  rw [Pi.add_apply,Pi.single_eq_same,add_sub_cancel_left] at hx' hy'
  refine ⟨(_, _),⟨u,mem_sphere_zero_iff_norm.mp hu.1,hx',hy'⟩,?_⟩
  dsimp only
  module

theorem exception_null (hk : Window K) (hl : Window L) (ha : 0 < a)
    (hr : 0 < r) (he : 0 < ε) (har : a*r < 1) (i : Fin A.n) :
    volume (A.exception K L a r ε i) = 0 := by
  apply slice_coordinate (A.exception_compact hk hl ha hr he i).measurableSet i
  intro y hy
  let T := U.signedEquiv (A.patch i).mixed
  let E := T.trans (LinearEquiv.smulOfNeZero ℝ X (ε*(1-a*r))
    (mul_pos he (sub_pos.mpr har)).ne')
  have hn := linear_null (DirectionsLemma.null volume (A.modify_shape y hk ha (mul_pos hr he))
    (A.modify_shape y hl zero_lt_one he)) E
  filter_upwards [hn] with v hv
  exact fun h => hv (A.exception_diff y hk hl ha hr he i hy.1 h)

theorem exists_transverse (hk : Window K) (hl : Window L) (ha : 0 < a)
    (hr : 0 < r) (he : 0 < ε) (har : a*r < 1) :
    ∃ z, A.Allowed z ∧ ∀ u : X, ‖u‖ = 1 →
      Disjoint (face (A.modify z K a (r*ε)) u) (face (A.modify z L 1 ε) u) := by
  have hg : ∀ᵐ z : Fin A.n → X, ∀ i, z ∉ A.exception K L a r ε i :=
    ae_all_iff.mpr fun i => measure_eq_zero_iff_ae_notMem.mp (A.exception_null hk hl ha hr he har i)
  have hp : volume {z | A.Allowed z} ≠ 0 := by
    rw [A.allowed_eq]
    exact (measure_closedBall_pos (volume : Measure (Fin A.n → X)) _ A.χ.pos).ne'
  obtain ⟨y,hy,hn⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hp (ae_restrict_of_ae hg)
  refine ⟨y,hy,fun u hu => disjoint_left.mpr ?_⟩
  obtain ⟨i,hi⟩ := A.cover u hu
  exact fun x hx hx' => hn i ⟨hy,u,hi,x,hx,hx'⟩

end Design

end Zonoid

end Paper
end
