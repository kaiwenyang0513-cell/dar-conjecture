module

public import Paper.Roof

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

namespace Moments
open ConvexVol.Volumes

/-! ## The polynomial at every sufficiently large offset

The induction realizes j copies of [0,C + u(x)] above each x. Its
base case is the volume polynomial, including both endpoints.
-/

variable {A B : Set X} {u : Covector X} {R : ℝ}

omit [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X] in
theorem Room.lift (h : Room D u R) :
    Room (roof D u R) (u.comp (WithLp.fstL 2 ℝ X ℝ)) R :=
  fun _ hx => h _ hx.1

theorem shifted (j : ℕ) (μ : Measure X) [μ.IsAddHaarMeasure] (ha : Shape A) (hb : Shape B)
    (hr : Room A u R) (hs : Room B u R) :
    ∃ p : Polynomial ℝ, p.natDegree ≤ d+j ∧ ∀ t ∈ Icc (0:ℝ) 1,
      p.eval t = ∫ x in mix (1-t) t A B, (R+u x)^j ∂μ := by
  induction j generalizing X with
  | zero =>
    obtain ⟨p,hp,he⟩ := minkowski μ ha.ne hb.ne ha.compact hb.compact ha.convex hb.convex
    exact ⟨p,hp,fun t ht => by
      rw [he t ht]
      simp only [pow_zero,setIntegral_const,smul_eq_mul,mul_one]⟩
  | succ j ih =>
    obtain ⟨p,hp,he⟩ := ih (liftMeasure μ) (roof_shape ha hr) (roof_shape hb hs) hr.lift hs.lift
    have hd : Module.finrank ℝ (Above X) = Module.finrank ℝ X + 1 := by
      rw [(WithLp.linearEquiv 2 ℝ (X × ℝ)).finrank_eq,Module.finrank_prod,Module.finrank_self]
    rw [hd] at hp
    refine ⟨p,by omega,fun t ht => ?_⟩
    have h₀ := sub_nonneg.mpr ht.2
    have hc := compact_mix (1-t) t ha.compact hb.compact
    have h := he t ht
    rw [roof_mix hr hs h₀ ht.1 (sub_add_cancel _ _)] at h
    change p.eval t =
      ∫ z in roof (mix (1-t) t A B) u R, (R+u z.fst)^j ∂liftMeasure μ at h
    have hg : Continuous (fun x => (R+u x)^j) := (continuous_const.add u.continuous).pow _
    rw [roof_integral μ hc (hr.mix hs h₀ ht.1 (sub_add_cancel _ _)) hg] at h
    simpa only [pow_succ'] using h

end Moments

end Paper
end
