module

public import Paper.ChartMotion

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

/-! ## Constructing a velocity at a transverse level -/

def normal (G : Family X I) (t : ℝ) (x : X) :=
  (InnerProductSpace.toDual ℝ X).symm
    ((fderiv ℝ G.depth (t,x)).comp (ContinuousLinearMap.inr ℝ ℝ X))

def Transverse (G : Family X I) (t : ℝ) (K : Set X) :=
  ∀ x ∈ K, G.depth (t,x) = 0 → x ∈ interior K ∧
    ∃ v : X, fderiv ℝ G.depth (t,x) (0,v) ≠ 0

theorem normal_apply (G : Family X I) (t : ℝ) (x v : X) :
    inner ℝ (G.normal t x) v = fderiv ℝ G.depth (t,x) (0,v) :=
  InnerProductSpace.toDual_symm_apply

theorem normal_ne (h : G.Transverse t K) (hx : x ∈ K) (h₀ : G.depth (t,x) = 0) :
    G.normal t x ≠ 0 := by
  obtain ⟨v,hv⟩ := (h x hx h₀).2
  intro he
  exact hv (by rw [← normal_apply,he,inner_zero_left])

omit [FiniteDimensional ℝ X] in
theorem smooth_depth_diff (hd : ContDiffAt ℝ ∞ G.depth (t,x)) :
    ContDiffAt ℝ ∞ (fun y => fderiv ℝ G.depth (t,y)) x :=
  (hd.fderiv_right (by simp)).comp x (contDiffAt_const.prodMk contDiffAt_id)

theorem normal_smooth (hd : ContDiffAt ℝ ∞ G.depth (t,x)) :
    ContDiffAt ℝ ∞ (G.normal t) x := by
  have hf := (smooth_depth_diff hd).clm_comp
    (contDiffAt_const (c:=ContinuousLinearMap.inr ℝ ℝ X))
  exact (InnerProductSpace.toDual ℝ X).symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp x hf

def velocity (G : Family X I) (t σ δ : ℝ) (x : X) :=
  ((fderiv ℝ G.depth (t,x) (σ-δ,0) - 1)/‖G.normal t x‖^2) • G.normal t x

theorem velocity_smooth (hd : ContDiffAt ℝ ∞ G.depth (t,x)) (hn : G.normal t x ≠ 0)
    (σ δ : ℝ) : ContDiffAt ℝ ∞ (G.velocity t σ δ) x :=
  ((((smooth_depth_diff hd).clm_apply (contDiffAt_const (c:=(σ-δ,0)))).sub
    contDiffAt_const).div ((contDiff_norm_sq ℝ).contDiffAt.comp x (normal_smooth hd))
      (sq_pos_of_pos (norm_pos_iff.mpr hn)).ne').smul (normal_smooth hd)

theorem velocity_level (l : Basis I ℝ X) (hn : G.normal t x ≠ 0) (σ δ : ℝ)
    (hv : V x = G.velocity t σ δ x) :
    (G.differential l t).level δ V x < (G.differential l t).level σ 0 x := by
  change fderiv ℝ G.depth (t,x) (δ,V x) < fderiv ℝ G.depth (t,x) (σ,(0:X))
  rw [hv,show (δ,G.velocity t σ δ x) = (δ,0)+(0,G.velocity t σ δ x) by simp,
    map_add,← normal_apply,velocity,real_inner_smul_right,real_inner_self_eq_norm_sq,
    div_mul_cancel₀ _ (sq_pos_of_pos (norm_pos_iff.mpr hn)).ne',
    show (σ-δ,(0:X)) = (σ,(0:X))-(δ,(0:X)) by simp,map_sub]
  linarith

theorem SmoothNear.choose_field (H : G.SmoothNear t K) (ht : G.Transverse t K)
    (l : Basis I ℝ X) (σ δ : ℝ) :
    ∃ V : X → X, ContDiff ℝ ∞ V ∧ HasCompactSupport V ∧
      ∀ x ∈ K, G.depth (t,x) = 0 →
        (G.differential l t).level δ V x < (G.differential l t).level σ 0 x := by
  let T := K ∩ (fun x => G.depth (t,x)) ⁻¹' {0}
  let O := interior K ∩ {x | G.normal t x ≠ 0}
  have hc : ContinuousOn (fun x => G.depth (t,x)) K := fun x hx =>
    ((H.depth x hx).continuousAt.comp (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  have hT : IsCompact T := H.compact.of_isClosed_subset
    (hc.preimage_isClosed_of_isClosed H.compact.isClosed isClosed_singleton) inter_subset_left
  have hO : IsOpen O := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    exact inter_mem (isOpen_interior.mem_nhds hx.1)
      ((normal_smooth (H.depth _ (interior_subset hx.1))).continuousAt.eventually
        (eventually_ne_nhds hx.2))
  have hi : T ⊆ O := fun x hx => ⟨(ht x hx.1 hx.2).1,normal_ne ht hx.1 hx.2⟩
  obtain ⟨c,hs,h₁,h₀,hk,_⟩ := DeRham.cutoff hT hO hi
  refine ⟨c • G.velocity t σ δ,?_,hk.smul_right,?_⟩
  · refine contDiff_iff_contDiffAt.mpr fun x => ?_
    by_cases hx : x ∈ O
    · exact hs.contDiffAt.smul (velocity_smooth (H.depth x (interior_subset hx.1)) hx.2 σ δ)
    apply (contDiffAt_const (c:=(0:X))).congr_of_eventuallyEq
    filter_upwards [h₀ x hx] with y hy
    change c y • G.velocity t σ δ y = _
    rw [hy,zero_smul]
  intro x hx h
  exact velocity_level l (normal_ne ht hx h) σ δ (by
    change c x • G.velocity t σ δ x = G.velocity t σ δ x
    rw [(h₁ x ⟨hx,h⟩).eq_of_nhds,one_smul])

end Family

end Minimum

end Bochner
end Paper
end
