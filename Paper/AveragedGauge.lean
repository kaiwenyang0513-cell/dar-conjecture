module

public import Paper.GaugeBalls
public import Paper.AverageBounds

@[expose] public section

open MeasureTheory Set Filter Topology ConvexVol
open scoped Pointwise RealInnerProductSpace ENNReal symmDiff
noncomputable section
namespace Paper
open ConvexVol.Caps ConvexVol.Tilt ConvexVol.Sharp

open ConvexVol.Radial Metric SupportSets CutFamily
open scoped ContDiff
namespace Sections
namespace RegularGauge
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] {K L D : Set X} {u v x y : X} {s t r : ℝ}
variable {a b c d M C B η δ : ℝ} {z : X}

open Rotations
variable {I : Type*} [Fintype I] (e : OrthonormalBasis I ℝ X)

/-! ## The two approximation parameters can be chosen independently -/

theorem avg_upper (hd : Solid D) (hu : Upper (ht D) B) (n : ℕ) :
    Upper (avg e n (ht D)) B := by
  intro x v
  change (mean e n (sample D (x+v)) + mean e n (sample D (x-v)) -
    2 * mean e n (sample D x)) * ‖x‖ ≤ _
  rw [← mean_add e n (sample_cont hd _) (sample_cont hd _),
    show ∀ a b : ℝ, a - 2*b = a + b*(-2) by intros; ring,
    ← mean_mul,← mean_add e n (f:=fun g => sample D (x+v) g + sample D (x-v) g)
      (k:=fun g => sample D x g * (-2)) ((sample_cont hd _).add (sample_cont hd _))
      ((sample_cont hd _).mul continuous_const),← mean_mul,← mean_const e n (B*‖v‖^2)]
  apply mean_mono e n ((((sample_cont hd _).add (sample_cont hd _)).add
    ((sample_cont hd _).mul continuous_const)).mul continuous_const) continuous_const
  intro g
  change (ht D (act g⁻¹ (x+v)) + ht D (act g⁻¹ (x-v)) + ht D (act g⁻¹ x)*(-2)) * ‖x‖ ≤ B*‖v‖^2
  rw [map_add,map_sub]
  have h := hu (act g⁻¹ x) (act g⁻¹ v)
  rw [act_norm,act_norm] at h
  linarith

variable [Nontrivial X]

def approx (D : Set X) (n : ℕ) (η : ℝ) :=
  polarBody (regularAverage e (polarBody D) n η)

omit [Nontrivial X] in
theorem dual_window (hd : Window D) (hη : 0 < η) (n : ℕ) :
    Window (regularAverage e (polarBody D) n η) := by
  have hp := (polar_window hd).toSolid
  have hz : (0:X) ∈ window (avg e n (ht (polarBody D))) := by
    intro x
    rw [inner_zero_right]
    apply mean_nonneg
    exact fun _ => ht_nonneg (polar_window hd) _
  have hi := interior_sum (ball_window.smul hη).zero hz
  rw [zero_add] at hi
  exact ⟨regular_solid e hp n hη,hi⟩

omit [Nontrivial X] in
theorem approx_window (hd : Window D) (hη : 0 < η) (n : ℕ) : Window (approx e D n η) :=
  polar_window (dual_window e hd hη n)

theorem approx_rate (hd : Window D) (hη : 0 < η) (n : ℕ) :
    rate (approx e D n η) = fun x => η * ‖x‖ + avg e n (rate D) x := by
  rw [approx,rate_polar (dual_window e hd hη n),
    (regular_rep e (polar_window hd).toSolid n hη).height,height_polar hd]

theorem approx_upper (hd : Window D) (hη : 0 < η) (hη' : η ≤ 2) (n : ℕ)
    (hu : Upper (rate D) B) : Upper (rate (approx e D n η)) (B+2) := by
  rw [approx_rate e hd hη,← height_polar hd]
  rw [← height_polar hd] at hu
  intro x v
  have ha := avg_upper e (polar_window hd).toSolid hu n x v
  have hb := mul_le_mul_of_nonneg_left (norm_upper x v) hη.le
  linarith [mul_le_mul_of_nonneg_right hη' (sq_nonneg ‖v‖)]

theorem approx_smooth (hd : Window D) (hη : 0 < η) (hη' : η ≤ 2)
    (hB : 0 < B) (hu : Upper (rate D) B) (n : ℕ) :
    SmoothBody (approx e D n η) ∧ Padded (approx e D n η) (2*(B+2))⁻¹ := by
  have hw := approx_window e hd hη n
  have hp := balls hw (by positivity) (approx_upper e hd hη hη' n hu)
  refine ⟨⟨⟨hw.toSolid,_,hp⟩,fun u hu => ?_⟩,hp⟩
  rw [approx,height_polar (dual_window e hd hη n)]
  exact (regular_smooth e (polar_window hd).toSolid n hη).smooth_gauge
    (dual_window e hd hη n) hu

end RegularGauge
end Sections
end Paper
end
