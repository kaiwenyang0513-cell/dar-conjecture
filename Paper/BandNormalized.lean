module

public import Paper.BandFamily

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

open Module
variable {G : Generators K L} {C : Split X k m}

namespace Band
variable (B : Band G)

open Homogeneous
open scoped MatrixOrder
variable {p q : Param B.k} {j : ℕ} {w : Rn B.m}

/-! ## Normalization at the sum of the section basis -/

def hub := ∑ i, B.base.val i

omit [BorelSpace X]

theorem hub_mem (hu : u ∈ B.M) : B.hub ∈ G.region u B.split.project := by
  suffices ∀ s : Finset (Fin (B.k+2)), s.Nonempty →
      ∑ i ∈ s, B.base.val i ∈ G.region u B.split.project from this _ Finset.univ_nonempty
  intro s
  induction s using Finset.induction_on with
  | empty => exact fun hn => (Finset.not_nonempty_empty hn).elim
  | @insert i s hi ih =>
    intro _
    rw [Finset.sum_insert hi]
    rcases s.eq_empty_or_nonempty with rfl|hs
    · simpa only [Finset.sum_empty,add_zero] using B.samples hu i
    exact (G.cone _ _).add (B.samples hu _) (ih hs)

theorem hub_coord : B.coordinates B.hub = 1 := by
  have he := B.base.val.equivFun.apply_symm_apply 1
  simpa only [Basis.equivFun_symm_apply,Pi.one_apply,one_smul] using! he

end Band
namespace Band.Series

variable {B : Band G} (S : B.Series)

theorem normalized : ∀ᵐ w ∂B.ref, (S.family w).mass B.hub = 1 := by
  let : IsFiniteMeasure B.ref := B.finite_ref S.nonempty
  let C := S.block 0 (Nat.zero_le _)
  let i := Family.nilSlot (Fin B.m)
  have hi := (C.all 1).entries i i
  have he : (fun w => C.atLabel w 1 i i) =ᵐ[B.ref] fun _ => (1:ℝ) := by
    apply Integrable.ae_eq_of_forall_setIntegral_eq _ _ hi (integrable_const _)
    intro T ht _
    have hM : MeasurableSet B.labels := B.label_set
    have hz : B.ref.restrict (T ∩ B.labels) = B.ref.restrict T := by
      rw [← Measure.restrict_restrict ht]
      conv => lhs; arg 1; unfold ref Upper.reference; rw [Measure.restrict_restrict_of_subset (Subset.refl _)]
      rfl
    rw [← hz,← (C.all 1).eq _ inter_subset_right (ht.inter hM),
      C.eq _ inter_subset_right (ht.inter hM) 1 (fun _ => zero_lt_one)]
    simp only [mix,Pi.one_apply,one_smul]
    have hr : Rounded (∑ i, B.fixed i) := B.total_regular S.nonempty
    rw [B.chart.zero B.frame hr (ht.inter hM),setIntegral_const,
      smul_eq_mul,mul_one,measureReal_def,ref,Upper.reference,Measure.restrict_eq_self _ inter_subset_right]
  filter_upwards [he] with w hw
  rw [Family.mass,S.mat w _ (Nat.zero_le _),B.hub_coord]
  exact hw

end Band.Series

end Coordinate

end Sections
end Paper
end
