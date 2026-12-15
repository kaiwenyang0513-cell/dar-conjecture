module

public import Paper.DiniMonotonicity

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

namespace Minimum
open MeasureTheory Quadratic Paper.Bochner.Field Paper.Barrier
variable {K U : Set X} {F : Field X I} {τ h d : X → ℝ} {ε : ℝ}
    {a b : X → Total I} {M : X → Op I} {S : Set (X → Total I)}
variable {u w : ℝ × X → ℝ} {P Q : ℝ × X → Op I} {s t C : ℝ}

/-! ## The comparison in the reverse direction -/

theorem Motion.coercive (H : Motion K u w P Q)
    (hp : ∀ x ∈ K, ∀ z : Total I, z ≠ 0 → 0 < z ⬝ᵥ P (0,x) z) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ x ∈ K, ∀ z : Total I,
      d * ‖z‖^2 ≤ z ⬝ᵥ P (s,x) z := by
  have hf : ContinuousOn (fun x => P (0,x)) K := fun x hx =>
    ((H.source x hx).continuousAt.comp (continuousAt_const.prodMk
      continuousAt_id)).continuousWithinAt
  obtain ⟨c,hc,hb⟩ := Bochner.coercive H.compact hf hp
  obtain ⟨A,hA,ha⟩ := cylinder_bound H.compact H.source
  let D := (Fintype.card (Finset I):ℝ)
  have hh : ∀ᶠ s in 𝓝 (0:ℝ), D*(A*s) < c/2 :=
    (show Continuous (fun s => D*(A*s)) by fun_prop).continuousAt.eventually
      (gt_mem_nhds (show D*(A*(0:ℝ)) < c/2 by simpa using half_pos hc))
  refine ⟨c/2,half_pos hc,?_⟩
  filter_upwards [ha,hh.filter_mono nhdsWithin_le_nhds] with s hs ht x hx z
  have he : z ⬝ᵥ P (0,x) z - z ⬝ᵥ P (s,x) z ≤ c/2*‖z‖^2 := by
    have hg := base_bound (fun y => P (0,y) - P (s,y)) (fun _ => z) x
    rw [base,_root_.sub_apply,dotProduct_sub,norm_sub_rev (P (0,x)) (P (s,x))] at hg
    exact (le_abs_self _).trans (hg.trans (mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left (hs.2.2 x hx) (Nat.cast_nonneg _)).trans ht.le) (sq_nonneg _)))
  linarith [hb x hx z]

variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X}

omit [NormedSpace ℝ X] in
theorem lower_energy (h : Uniform (μ.restrict U) M) (hu : IsOpen U)
    (ha : MemLp a 2 (μ.restrict U)) (hd : ∀ x ∈ U, ∀ z : Total I,
      C * ‖z‖^2 ≤ z ⬝ᵥ M x z) :
    C * size (μ.restrict U) a ≤ value (μ.restrict U) M a := by
  rw [size,← integral_const_mul]
  exact integral_mono_ae ((Quadratic.integrable ha).const_mul _) (h.integrable ha ha)
    ((ae_restrict_mem hu.measurableSet).mono fun x hx => hd x hx _)

theorem Motion.reverse_bound (H : Motion K u w P Q) (he : 0 < ε)
    (hp : ∀ x ∈ K, ∀ z : Total I, z ≠ 0 → 0 < z ⬝ᵥ P (0,x) z) (μ : Measure X) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ U : Set X, IsOpen U → U ⊆ K →
      (∀ x ∈ U, 0 < u (s,x)) → Uniform (μ.restrict U) (fun x => P (s,x)) →
      ∀ S : Set (X → Total I), Trials (μ.restrict U) S →
      ∀ m : ℝ, (∀ b ∈ S, m ≤ value (μ.restrict U)
        (Paper.Barrier.ratio ε u w s • fun x => Q (s,x)) b) →
      m ≤ (1+B*s)*least (μ.restrict U) (fun x => P (s,x)) S := by
  obtain ⟨d,hd,hd'⟩ := H.coercive hp
  obtain ⟨C,hC,hc⟩ := H.control he μ
  refine ⟨expense I C/d,by unfold expense; positivity,?_⟩
  filter_upwards [hd',hc] with s hs ht U ho hi hu hm S hS m hb
  obtain ⟨a,ha⟩ := minimize hm hS
  exact (ht.2 U ho hi hu).reverse hm ha hb hd
    (lower_energy hm ho ha.finite fun x hx => hs x (hi hx))

end Minimum

end Bochner
end Paper
end
