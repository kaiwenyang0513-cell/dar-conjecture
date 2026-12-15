module

public import Paper.EnergyTransport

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
variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

open scoped Matrix.Norms.Operator MatrixOrder
variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {x v : X} {f g : X → Y} {u w : Y} {c : X → ℝ} {r : ℝ}

namespace Minimum
open MeasureTheory Quadratic Paper.Bochner.Field Paper.Barrier
variable {K U : Set X} {F : Field X I} {τ h d : X → ℝ} {ε : ℝ}
    {a b : X → Total I} {M : X → Op I} {S : Set (X → Total I)}

variable {s t r σ : ℝ} {A : Set ℝ}

open Shift
namespace Family
variable {G : Family X I} {V : X → X} {E : X ≃ₜ X} {l : Basis I ℝ X}
    [FiniteDimensional ℝ X]
variable {δ : ℝ}

/-! ## Local control of the domains and of the transported class -/

def Stable (G : Family X I) (A : Set ℝ) (l : Basis I ℝ X) (t : ℝ) :=
  ∃ r : ℝ, 0 < r ∧ ∀ᶠ z in 𝓝 (t,t), z.1 ∈ A → z.2 ∈ A →
    ∀ W : X → X, ContDiff ℝ ∞ W → (∀ y, dist (W y) y ≤ r) →
      MapsTo W (G.domain z.2) (G.domain z.1) →
        ∀ a ∈ G.forms z.1, pullSlots l W a ∈ G.forms z.2

structure Corridor (G : Family X I) (A : Set ℝ) (t : ℝ) (K : Set X) : Prop where
  time : t ∈ A
  regular : G.SmoothNear t K
  transverse : G.Transverse t K
  tight : ∃ L : Set X, IsCompact L ∧ L ⊆ interior K ∧
    ∀ᶠ v in 𝓝 t, v ∈ A → G.domain v ⊆ L

omit [FiniteDimensional ℝ X] in
theorem Corridor.covers (H : G.Corridor A t K) : closure (G.domain t) ⊆ K := by
  obtain ⟨L,hL,hi,ht⟩ := H.tight
  exact (closure_minimal (ht.self_of_nhds H.time) hL.isClosed).trans (hi.trans interior_subset)

omit [FiniteDimensional ℝ X] in
theorem time_near (t σ : ℝ) : Tendsto (fun s => t+σ*s) (𝓝[>] (0:ℝ)) (𝓝 t) := by
  have hh : ContinuousAt (fun s : ℝ => t+σ*s) 0 := by fun_prop
  simpa using tendsto_nhdsWithin_of_tendsto_nhds (s:=Ioi 0) hh.tendsto

omit [FiniteDimensional ℝ X] in
theorem inverse_near (hk : HasCompactSupport V) (hv : ContDiff ℝ ∞ V) (hr : 0 < r) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ E, Change V s E → ∀ y, dist (E.symm y) y ≤ r := by
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuous hv.continuous
  have hh : ∀ᶠ s in 𝓝 (0:ℝ), ‖s‖*C < r :=
    (continuous_norm.mul continuous_const).continuousAt.eventually
      (gt_mem_nhds (show ‖(0:ℝ)‖*C < r by simpa using hr))
  filter_upwards [hh.filter_mono nhdsWithin_le_nhds] with s hs E he y
  have ht : E.symm y + s • V (E.symm y) = y := by
    have hu := E.apply_symm_apply y
    rwa [he.forward,push] at hu
  rw [dist_comm,dist_eq_norm,eq_sub_iff_add_eq.mpr (show s • V (E.symm y) + E.symm y = y by
    rw [add_comm]; exact ht) |>.symm,norm_smul]
  exact (mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)).trans hs.le

omit [FiniteDimensional ℝ X] in
theorem Corridor.preimage (H : G.Corridor A t K) (hk : HasCompactSupport V)
    (hv : ContDiff ℝ ∞ V) (σ : ℝ) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), t+σ*s ∈ A → G.domain (t+σ*s) ⊆ K ∧
      ∀ E, Change V s E → MapsTo E.symm (G.domain (t+σ*s)) K := by
  obtain ⟨L,hL,hi,ht⟩ := H.tight
  obtain ⟨r,hr,hb⟩ := hL.exists_cthickening_subset_open isOpen_interior hi
  filter_upwards [(time_near t σ).eventually ht,inverse_near hk hv hr] with s hs hh ha
  refine ⟨(hs ha).trans (hi.trans interior_subset),fun E he y hy => ?_⟩
  exact interior_subset (hb (Metric.mem_cthickening_of_dist_le _ y _ _ (hs ha hy) (hh E he y)))

theorem Corridor.pull (H : G.Corridor A t K) (ht : G.Stable A l t)
    (hk : HasCompactSupport V) (hv : ContDiff ℝ ∞ V)
    (ho : G.PointsOut l t σ δ K V) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), t+σ*s ∈ A → t+δ*s ∈ A →
      ∃ E, Change V s E ∧ MapsTo E.symm (G.domain (t+δ*s)) (G.domain (t+σ*s)) ∧
        ∀ a ∈ G.forms (t+σ*s), pullSlots l E.symm a ∈ G.forms (t+δ*s) := by
  obtain ⟨r,hr,hh⟩ := ht
  obtain ⟨c,hc,hb⟩ := (H.regular.outward hv ho).band H.regular.compact
  filter_upwards [hb,((time_near t σ).prodMk_nhds (time_near t δ)).eventually hh,
    H.preimage hk hv δ,inverse_near hk hv hr,(Shift.small hv hk).filter_mono nhdsWithin_le_nhds]
    with s hs hn hi hh' he ha hb'
  obtain ⟨E,hE⟩ := he
  have hm : MapsTo E.symm (G.domain (t+δ*s)) (G.domain (t+σ*s)) := by
    intro y hy
    have h₁ : 0 < G.pushed t δ V (s,E.symm y) := by
      change 0 < G.depth (_,push V s (E.symm y))
      rw [← hE.forward,E.apply_symm_apply]
      exact hy
    rcases hs _ ((hi hb').2 E hE hy) with h|h|h
    · exact hc.trans h
    · exact h₁.trans_le h
    exact False.elim (lt_asymm h₁ h)
  exact ⟨E,hE,hm,hn ha hb' E.symm hE.inverse (hh' E hE) hm⟩

end Family

end Minimum

end Bochner
end Paper
end
