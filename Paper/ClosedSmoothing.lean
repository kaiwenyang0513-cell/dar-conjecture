module

public import Paper.LocalPairing

@[expose] public section

open Set Matrix Module Filter Topology
noncomputable section
namespace Paper
namespace Bochner
open Compound
variable {I J : Type*} [LinearOrder I] [LinearOrder J] [Fintype I] [Fintype J]
    {p : ℕ} {i j k : I} {A B C R : Matrix I I ℝ}

open DeRham
open scoped ContDiff
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

open scoped Matrix.Norms.Operator MatrixOrder
variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {x v : X} {f g : X → Y} {u w : Y} {c : X → ℝ} {r : ℝ}

namespace Field
open Jet
variable {F : Field X I} {a b : X → Total I} {α β : Total I}

open MeasureTheory
variable [Nonempty I] [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [μ.IsAddHaarMeasure] {S U : Set X} {d : X → ℝ}

open Quadratic Metric
variable [HasContDiffBump X]

/-! ## Smoothing weakly closed data preserves closedness in the interior -/

omit [Nonempty I] [LinearOrder I] in
theorem mixed_grade (ha : MemLp a 2 μ) (hp : ∀ᵐ y ∂μ, Grade p (a y)) (n : ℕ) (x : X) :
    Grade p (Blur.mix μ n a x) := by
  intro s hs
  let T : Total I →L[ℝ] ℝ := ContinuousLinearMap.proj s
  change T (Blur.mix μ n a x) = 0
  rw [Blur.through ha n T x,Blur.formula]
  apply integral_eq_zero_of_ae
  have ht := μ.measurePreserving_sub_left x
  rw [← ht.map_eq] at hp
  filter_upwards [ae_of_ae_map ht.measurable.aemeasurable hp] with z hz
  have he : T (a (x-z)) = 0 := hz s hs
  rw [he,smul_zero]
  rfl

omit [Nonempty I] [HasContDiffBump X] [FiniteDimensional ℝ X] [BorelSpace X]
    [μ.IsAddHaarMeasure] [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem eps_mem (ha : MemLp a 2 μ) (i : I) : MemLp (fun x => eps i (a x)) 2 μ :=
  ha.of_le_mul ((eps i).continuous.comp_aestronglyMeasurable ha.aestronglyMeasurable)
    (Eventually.of_forall fun _ => (eps i).le_opNorm _)

omit [Nonempty I] in
theorem Closed.mix (hc : F.Closed μ U a) (ha : MemLp a 2 μ) {n : ℕ}
    (hi : closedBall x (Blur.radius n) ⊆ U) : F.ext (Blur.mix μ n a) x = 0 := by
  have hh := Blur.Weak.mixed hc (eps_mem ha) hi
  have he (i : I) : Blur.mix μ n (fun y => eps i (a y)) =
      fun y => eps i (Blur.mix μ n a y) := funext fun _ => (Blur.through ha n (eps i) _).symm
  have ht := (Blur.mix_smooth (ha.locallyIntegrable (by norm_num)) n).contDiffAt (x:=x)
  have hd (i : I) := ((rate ht (F.e i)).linear (eps i)).eq
  simp_rw [he,hd] at hh
  exact hh

omit [Nonempty I] in
theorem Closed.local_mix (hc : F.Closed μ U a) (ha : MemLp a 2 μ)
    (hs : IsCompact S) (hu : IsOpen U) (hi : S ⊆ U) :
    ∀ᶠ n in atTop, ∀ x ∈ S, F.ext (Blur.mix μ n a) =ᶠ[𝓝 x] 0 := by
  filter_upwards [Blur.interior_margin hs hu hi] with n hn x hx
  exact (hn _ hx).mono fun _ hy => hc.mix ha hy

def WeakLocal (F : Field X I) (μ : Measure X) (U : Set X) (p : ℕ) (a : X → Total I) : Prop :=
  (∀ K : Set X, IsCompact K → K ⊆ U → MemLp a 2 (μ.restrict K)) ∧
  (∀ᵐ x ∂μ.restrict U, Grade p (a x)) ∧ F.Closed μ U a ∧ F.CoClosed μ U a

omit [Nonempty I] [HasContDiffBump X] [FiniteDimensional ℝ X] [μ.IsAddHaarMeasure] in
theorem WeakLocal.inside (h : F.WeakLocal μ U p a)
    (hk : IsCompact S) (hi : S ⊆ U) :
    MemLp (S.indicator a) 2 μ ∧ (∀ᵐ x ∂μ, Grade p (S.indicator a x)) ∧
    F.Closed μ (interior S) (S.indicator a) ∧
    F.CoClosed μ (interior S) (S.indicator a) := by
  refine ⟨(memLp_indicator_iff_restrict hk.measurableSet.nullMeasurableSet).mpr (h.1 S hk hi),?_,
    Blur.Weak.restrict h.2.2.1 (interior_subset.trans hi) ?_,
    Blur.Weak.restrict h.2.2.2 (interior_subset.trans hi) ?_⟩
  · have hu := ae_mono (Measure.restrict_mono hi (le_refl μ)) h.2.1
    filter_upwards [(ae_restrict_iff' hk.measurableSet).mp hu] with x hx
    by_cases he : x ∈ S
    · rw [indicator_of_mem he];exact hx he
    rw [indicator_of_notMem he]
    exact fun _ _ => rfl
  all_goals
    intro i x hx
    simp only [indicator_of_mem (interior_subset hx)]

end Field

end Bochner
end Paper
end
