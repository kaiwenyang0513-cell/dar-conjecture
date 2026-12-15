module

public import Paper.Symmetry
public import Paper.Hyperplane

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

namespace Rotation
variable {N : ℕ} [NeZero N] {U : Rotation X N}

open Metric

/-! ## A finite system of compact spherical patches with stable strict signs -/

structure Patch (U : Rotation X N) where
  center : X
  unit : ‖center‖ = 1
  v : X
  σ : ZMod N → ℚ
  signs : ∀ k, σ k = 1 ∨ σ k = -1
  mixed : ∃ i j, σ i ≠ σ j
  rad : ℝ
  pos : 0 < rad
  valid : ∀ w ∈ closedBall center (2*rad), ∀ z ∈ closedBall (0:X) (2*rad), ∀ k,
    0 < (σ k:ℝ)*⟪w,U.move k (v+z)⟫

def Patch.cell (A : Patch U) : Set X := sphere (0:X) 1 ∩ closedBall A.center A.rad

omit [MeasurableSpace X] [BorelSpace X] in
theorem Patch.compact (A : Patch U) : IsCompact A.cell :=
  (isCompact_sphere _ _).inter_right isClosed_closedBall

theorem separators (U : Rotation X N) {u : X} (hu : ‖u‖ = 1) :
    ∃ v : X, ∀ k, ⟪u,U.move k v⟫ ≠ 0 := by
  have hn : u ≠ 0 := norm_ne_zero_iff.mp (hu.trans_ne one_ne_zero)
  have hall : ∀ᵐ v : X, ∀ k, ⟪(U.move k).symm u,v⟫ ≠ 0 := by
    apply ae_all_iff.mpr
    intro k
    exact measure_eq_zero_iff_ae_notMem.mp (Graphs.hyperplane_null volume _
      ((map_ne_zero_iff _ (U.move k).symm.injective).mpr hn) 0)
  obtain ⟨v,hv⟩ := hall.exists
  refine ⟨v,fun k => ?_⟩
  have hi := (U.move k).inner_map_map ((U.move k).symm u) v
  rw [LinearIsometryEquiv.apply_symm_apply] at hi
  exact hi ▸ hv k

omit [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X] in
theorem mixed_signs (U : Rotation X N) {u v : X} {σ : ZMod N → ℚ}
    (hs : ∀ k, 0 < (σ k:ℝ)*⟪u,U.move k v⟫) :
    ∃ i j, σ i ≠ σ j := by
  by_contra! h
  have hp := Finset.sum_pos (s:=Finset.univ) (fun i _ => hs i) Finset.univ_nonempty
  simp_rw [fun i => h i 0] at hp
  rw [← Finset.mul_sum,← inner_sum,U.orbit_sum,inner_zero_right,mul_zero] at hp
  exact lt_irrefl _ hp

theorem patch_at (U : Rotation X N) {u : X} (hu : ‖u‖ = 1) :
    ∃ A : Patch U, A.center = u := by
  obtain ⟨v,hv⟩ := U.separators hu
  let σ : ZMod N → ℚ := fun k => if 0 < ⟪u,U.move k v⟫ then 1 else -1
  have hs (k) : 0 < (σ k:ℝ)*⟪u,U.move k v⟫ := by
    by_cases hk : 0 < ⟪u,U.move k v⟫
    · simp [σ,hk]
    simpa [σ,hk] using (lt_of_le_of_ne (le_of_not_gt hk) (hv k))
  let B : ZMod N → Set (X × X) := fun k => {a | 0 < (σ k:ℝ)*⟪a.1,U.move k (v+a.2)⟫}
  have ho : IsOpen (⋂ k, B k) := isOpen_iInter_of_finite fun k =>
    isOpen_lt continuous_const (continuous_const.mul (continuous_fst.inner
      ((U.move k).continuous.comp (continuous_const.add continuous_snd))))
  have hb : (u,(0:X)) ∈ ⋂ k, B k := mem_iInter.mpr (fun k => by simpa [B] using hs k)
  obtain ⟨r,hr,ht⟩ := nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hb)
  refine ⟨⟨u,hu,v,σ,fun k => by unfold σ; split <;> simp,U.mixed_signs hs,
    r/2,half_pos hr,?_⟩,rfl⟩
  intro w hw z hz k
  rw [mul_div_cancel₀ _ (two_ne_zero' ℝ)] at hw hz
  exact mem_iInter.mp (ht (show (w,z) ∈ closedBall (u,(0:X)) r from
    mem_closedBall.mpr (max_le (mem_closedBall.mp hw) (mem_closedBall.mp hz)))) k

theorem patches (U : Rotation X N) :
    ∃ n : ℕ, ∃ A : Fin n → Patch U, ∀ w : X, ‖w‖ = 1 → ∃ i, w ∈ (A i).cell := by
  let B : Patch U → Set X := fun a => ball a.center a.rad
  have h : sphere (0:X) 1 ⊆ ⋃ a, B a := by
    intro x hx
    obtain ⟨a,rfl⟩ := patch_at U (mem_sphere_zero_iff_norm.mp hx)
    exact mem_iUnion.mpr ⟨a,mem_ball_self a.pos⟩
  obtain ⟨T,hT⟩ := (isCompact_sphere (0:X) 1).elim_finite_subcover B (fun _ => isOpen_ball) h
  let E := (Fintype.equivFin (↥T)).symm
  refine ⟨_,fun i => (E i).val,fun w hw => ?_⟩
  have hs := mem_sphere_zero_iff_norm.mpr hw
  obtain ⟨a,ha⟩ := mem_iUnion.mp (hT hs)
  obtain ⟨ht,hb⟩ := mem_iUnion.mp ha
  obtain ⟨i,hi⟩ := E.surjective ⟨a,ht⟩
  exact ⟨i,by dsimp only;rw [hi];exact ⟨hs,ball_subset_closedBall hb⟩⟩

end Rotation

end Paper
end
