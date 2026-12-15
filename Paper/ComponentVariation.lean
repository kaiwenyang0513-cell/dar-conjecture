module

public import Paper.TimeSecondTest

@[expose] public section

open MeasureTheory Set Filter Topology ConvexVol
open scoped Pointwise RealInnerProductSpace ENNReal symmDiff
noncomputable section
namespace Paper
open ConvexVol.Caps ConvexVol.Tilt ConvexVol.Sharp

namespace ScalarFlux
open Real intervalIntegral
variable {t s u v c r ε : ℝ} {f g : ℝ → ℝ}
variable {J : Type*} [Fintype J] {M : J → ℝ → ℝ} {a : J → ℝ} {b q w : ℝ}

/-! ## Componentwise first variation and its time integral -/

def primitive (f : ℝ → ℝ) (b t : ℝ) := ∫ s in b..t, f s

theorem derivative (hc : Continuous f) (b t : ℝ) : HasDerivAt (primitive f b) (f t) t :=
  integral_hasDerivAt_right (hc.intervalIntegrable b t)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

theorem motion (hc : Continuous f) (b t c q : ℝ) :
    HasDerivAt (fun z => primitive f b (t+z*c)) (f (t+q*c) * c) q := by
  simpa only [one_mul] using! (derivative hc b (t+q*c)).comp q
    (((hasDerivAt_id' q).mul_const c).const_add t)

theorem integral_motion (hc : Continuous f) (u v c q : ℝ) :
    HasDerivAt (fun z => ∫ t in u..v, f (t+z*c)) ((f (v+q*c)-f (u+q*c))*c) q := by
  rw [sub_mul]
  have ht := (motion hc 0 v c q).sub (motion hc 0 u c q)
  suffices he : (fun z => ∫ t in u..v, f (t+z*c)) =
      (fun z => primitive f 0 (v+z*c)) - (fun z => primitive f 0 (u+z*c)) by
    rw [he]
    exact ht
  funext z
  rw [integral_comp_add_right,Pi.sub_apply,primitive,primitive,
    integral_interval_sub_left (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]

def perturb (w b : ℝ) (M : J → ℝ → ℝ) (a : J → ℝ) (t q : ℝ) :=
  w + ∑ i, primitive (M i) b (t+q*a i)

def flux (M : J → ℝ → ℝ) (a : J → ℝ) (t q : ℝ) :=
  ∑ i, M i (t+q*a i) * a i

def quadratic (M : J → ℝ → ℝ) (a : J → ℝ) (t : ℝ) := ∑ i, M i t * (a i)^2

theorem vary (hc : ∀ i, Continuous (M i)) (w b : ℝ) (a : J → ℝ) (t q : ℝ) :
    HasDerivAt (perturb w b M a t) (flux M a t q) q := by
  unfold perturb flux
  apply HasDerivAt.const_add
  exact HasDerivAt.fun_sum fun i _ => motion (hc i) _ _ _ _

theorem primitive_continuous (hc : Continuous f) (b : ℝ) :
    Continuous (primitive f b) :=
  continuous_iff_continuousAt.mpr fun t => (derivative hc b t).continuousAt

theorem integrated_rate (hc : ∀ i, Continuous (M i)) (w b : ℝ) (a : J → ℝ) (u v : ℝ) :
    ∃ g, (∀ q, HasDerivAt (total (perturb w b M a) u v) (g q) q) ∧
      HasDerivAt g (quadratic M a v-quadratic M a u) 0 := by
  let P (i : J) := primitive (M i) b
  let G (i : J) (q : ℝ) := (P i (v+q*a i)-P i (u+q*a i))*a i
  have hp (i : J) : Continuous (P i) := primitive_continuous (hc i) b
  refine ⟨fun q => ∑ i, G i q,?_,?_⟩
  · intro q
    have hh : total (perturb w b M a) u v =
        fun z => (∫ _ in u..v, w) + ∑ i, ∫ t in u..v, P i (t+z*a i) := by
      funext z
      have hi (i : J) (_ : i ∈ Finset.univ) := (show Continuous
        (fun t => P i (t+z*a i)) from (hp i).comp (continuous_id.add continuous_const)
        ).intervalIntegrable u v (μ:=volume)
      have hj : IntervalIntegrable (fun t => ∑ i, P i (t+z*a i)) volume u v := by
        have HH := IntervalIntegrable.sum _ hi
        rw [show (∑ i, fun t => P i (t+z*a i)) = (fun t => ∑ i, P i (t+z*a i))
          from funext fun _ => Finset.sum_apply _ _ _] at HH
        exact HH
      change (∫ t in u..v, w + ∑ i, P i (t+z*a i)) = _
      rw [intervalIntegral.integral_add intervalIntegrable_const hj,
        intervalIntegral.integral_finsetSum hi]
    rw [hh]
    apply HasDerivAt.const_add
    exact HasDerivAt.fun_sum fun i _ => integral_motion (hp i) u v (a i) q
  unfold quadratic
  rw [← Finset.sum_sub_distrib]
  apply HasDerivAt.fun_sum
  intro i _
  have hd := ((motion (hc i) b v (a i) 0).sub (motion (hc i) b u (a i) 0)).mul_const (a i)
  simp only [zero_mul,add_zero,sub_mul,mul_assoc,← sq] at hd
  exact hd

end ScalarFlux
end Paper
end
