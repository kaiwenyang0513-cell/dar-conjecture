module

public import Paper.BySegments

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

namespace Label
open Real Scalar
variable {s : ℝ} {m j : ℕ}

/-! ## Simultaneous approximation by generic segment sums

After all earlier generators have been fixed, almost every choice of
the next generator works for all three bodies. This gives the arbitrarily
small perturbations in the last paragraph of Proposition 4.2.
-/

open Zonoid DirectionsLemma Side
variable {n : ℕ} {δ : ℝ} {Z : Set X}

theorem next_ae (hk : Window K) (hl : Window L) {V : Fin n → X}
    (h : Generic (Frame.fullSpace X) s K L V) :
    ∀ᵐ v : X, Generic (Frame.fullSpace X) s K L (Fin.cons v V) := by
  let E := Frame.fullSpace X
  have h₁ := almost_clear volume (E.observed_shape hk (scale s left) V)
  have h₂ := almost_clear volume (E.observed_shape hl (scale s right) V)
  have h₃ := almost_clear volume (E.observed_shape (hk.add hl) (scale s total) V)
  filter_upwards [h₁,h₂,h₃] with v hv hv' hv''
  simp only [Generic,Frame.generic_step,Fin.cons_succ,Fin.cons_zero]
  exact ⟨⟨h.1,hv⟩,⟨h.2.1,hv'⟩,h.2.2,hv''⟩

theorem perturb (hk : Window K) (hl : Window L) (s : ℝ) (V : Fin n → X) (hδ : 0 < δ) :
    ∃ W : Fin n → X, Generic (Frame.fullSpace X) s K L W ∧
      ∀ u : X, ‖u‖ = 1 → |zonal W u - zonal V u| ≤ δ := by
  induction n generalizing δ with
  | zero =>
    refine ⟨V,?_,fun u _ => by rw [sub_self,abs_zero];exact hδ.le⟩
    exact ⟨Frame.full_lifts _,Frame.full_lifts _,Frame.full_lifts _⟩
  | succ n ih =>
    let T := fun i : Fin n => V i.succ
    obtain ⟨W,h₁,h₂⟩ := ih T (half_pos hδ)
    have hp := isOpen_ball.measure_pos volume (show (ball (V 0) (δ/2)).Nonempty from ⟨_,mem_ball_self (half_pos hδ)⟩)
    obtain ⟨v,hv,hv'⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hp.ne'
      (ae_restrict_of_ae (next_ae hk hl h₁))
    refine ⟨Fin.cons v W,hv',fun u hu => ?_⟩
    have he : abs (|⟪u,v⟫| - |⟪u,V 0⟫|) ≤ δ/2 := by
      apply (abs_abs_sub_abs_le _ _).trans
      rw [← inner_sub_right]
      apply (abs_real_inner_le_norm _ _).trans
      rw [hu,one_mul,← dist_eq_norm]
      exact (mem_ball.mp hv).le
    simp only [zonal,Fin.sum_univ_succ,Fin.cons_succ,Fin.cons_zero,add_sub_add_comm]
    exact (abs_add_le _ _).trans ((add_le_add he (h₂ u hu)).trans_eq (add_halves _))

structure Approximation (s : ℝ) (K L Z : Set X) where
  n : ℕ → ℕ
  v : ∀ i, Fin (n i) → X
  generic : ∀ i, Generic (Frame.fullSpace X) s K L (v i)
  estimate : ∀ i (u : X), |ht Z u - zonal (v i) u| ≤ 1/((i:ℝ)+1)*‖u‖

def Approximation.body (A : Approximation s K L Z) (i : ℕ) := poly (A.v i)

theorem approximates (hk : Window K) (hl : Window L) (s : ℝ) (hz : Solid Z)
    (h : Limit (ht Z)) : Nonempty (Approximation s K L Z) := by
  have h₀ (i : ℕ) : 0 < (1/((i:ℝ)+1))/2 := by positivity
  choose n V hv using fun i : ℕ => h _ (h₀ i)
  choose W hw hh using fun i : ℕ => perturb hk hl s (V i) (h₀ i)
  refine ⟨⟨n,W,hw,fun i => grow (fun _ ht w => hz.hom ht w) (poly_hom _) ?_⟩⟩
  intro u hu
  rw [← sub_add_sub_cancel (ht Z u) (zonal (V i) u) (zonal (W i) u)]
  apply (abs_add_le _ _).trans
  rw [abs_sub_comm (zonal (V i) u)]
  exact (add_le_add (hv i u hu) (hh i u hu)).trans_eq (add_halves _)

omit [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X] in
theorem Approximation.height (A : Approximation s K L Z) (i : ℕ) :
    ht (A.body i) = zonal (A.v i) := (poly_rep _).height

omit [MeasurableSpace X] [BorelSpace X] in
theorem Approximation.hausdorff (A : Approximation s K L Z) (hz : Solid Z) :
    Tendsto (fun i => hausdorffDist (A.body i) Z) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    tendsto_one_div_add_atTop_nhds_zero_nat (fun _ => hausdorffDist_nonneg) (fun i => ?_)
  exact distance_bound _ hz (by positivity) (fun u hu => (A.estimate i u).trans_eq (by rw [hu,mul_one]))

end Label

end Paper
end
