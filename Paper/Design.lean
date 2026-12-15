module

public import Paper.SmoothBar
public import Paper.Segments
public import Paper.Patches
public import Paper.Unit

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

namespace Zonoid
open Metric SupportSets
open scoped ContDiff Convolution

/-! ## The invariant perturbation family of Lemma 4.1 -/

variable {N : ℕ} [NeZero N] {U : Rotation X N}

structure Design (U : Rotation X N) where
  n : ℕ
  patch : Fin n → U.Patch
  cover : ∀ w : X, ‖w‖ = 1 → ∃ i, w ∈ (patch i).cell
  χ : Density X
  small : ∀ i, χ.R ≤ (patch i).rad

theorem design (U : Rotation X N) : Nonempty (Design U) := by
  obtain ⟨n,A,hA⟩ := U.patches
  have h : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ i, r < (A i).rad :=
    eventually_all.mpr (fun i => (gt_mem_nhds (A i).pos).filter_mono nhdsWithin_le_nhds)
  obtain ⟨r,hr,h'⟩ := (h.and self_mem_nhdsWithin).exists
  obtain ⟨χ,hχ⟩ := density (X:=X) (show 0 < r from h')
  exact ⟨⟨n,A,hA,χ,fun i => hχ.trans_le (hr i).le⟩⟩

theorem Density.norm_limit [Nontrivial X] (χ : Density X) : Limit (fun w : X => ‖w‖) := by
  obtain ⟨c,hc,he⟩ := χ.isotropic
  have h := (χ.limit 0).scale (inv_pos.mpr hc)
  simpa only [he,mul_comm _ c,inv_mul_cancel_left₀ hc.ne'] using h

namespace Design

variable (A : Design U) (z : Fin A.n → X)

def Allowed := ∀ i, ‖z i‖ ≤ A.χ.R

def center (i : Fin A.n) (k : ZMod N) := U.move k ((A.patch i).v + z i)

def extra (w : X) := ∑ i, ∑ k, A.χ.bar (A.center z i k) w

def support (w : X) := ‖w‖ + A.extra z w

def body : Set X := ballRef X + window (A.extra z)

theorem extra_cont : Continuous (fun p : (Fin A.n → X) × X => A.extra p.1 p.2) := by
  refine continuous_finsetSum _ (fun i _ => continuous_finsetSum _ (fun k _ => ?_))
  exact A.χ.continuous.comp (((U.move k).continuous.comp
    (continuous_const.add ((continuous_apply i).comp continuous_fst))).prodMk continuous_snd)

theorem extra_hom : Hom (A.extra z) := by
  intro t ht w
  simp only [extra,fun a => A.χ.bar_hom a t ht w,Finset.mul_sum]

theorem extra_subadd : Pencil.subadd (A.extra z) := by
  intro u v
  simp only [extra,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => A.χ.bar_subadd _ u v

theorem extra_nonneg (w : X) : 0 ≤ A.extra z w := Finset.sum_nonneg fun i _ =>
  Finset.sum_nonneg fun k _ => A.χ.bar_nonneg (A.center z i k) w

theorem extra_rep : Represents (window (A.extra z)) (A.extra z) :=
  represent (A.extra_cont.comp (continuous_const.prodMk continuous_id))
    (A.extra_hom z) (A.extra_subadd z)

theorem rep : Represents (A.body z) (A.support z) := by
  have hb : Represents (ballRef X) (fun w => ‖w‖) := by
    simpa only [funext (ball_height (X:=X))] using (represents_solid ball_window.toSolid (X:=X))
  exact hb.sum (A.extra_rep z)

theorem contains : ballRef X ⊆ A.body z := by
  have hz : 0 ∈ window (A.extra z) := fun u => by rw [inner_zero_right];exact A.extra_nonneg z _
  intro x hx
  exact mem_add.mpr ⟨x,hx,0,hz,add_zero _⟩

theorem shape : Window (A.body z) := by
  have hz := interior_mono (A.contains z) ball_window.zero
  exact ⟨⟨(A.rep z).compact,(A.rep z).convex,0,hz⟩,hz⟩

theorem invariant_height (j : ZMod N) (w : X) :
    A.support z (U.move j w) = A.support z w := by
  unfold support extra
  rw [(U.move j).norm_map]
  congr 1
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← Equiv.sum_comp (Equiv.addLeft j) (fun k => A.χ.bar (A.center z i k) (U.move j w))]
  exact Finset.sum_congr rfl (fun k _ => by
    change A.χ.bar (U.move (j+k) _) (U.move j w) = _
    rw [U.add,A.χ.bar_iso]
    rfl)

theorem invariant : U.Invariant (A.body z) := by
  intro j
  rw [(A.rep z).eq_window]
  ext x
  rw [(U.move j).image_eq_preimage_symm,mem_preimage]
  constructor
  · intro h w
    have hi := h ((U.move j).symm w)
    have hs := A.invariant_height z j ((U.move j).symm w)
    rw [LinearIsometryEquiv.apply_symm_apply] at hs
    rw [← hs,← (U.move j).inner_map_map,LinearIsometryEquiv.apply_symm_apply,
      LinearIsometryEquiv.apply_symm_apply] at hi
    exact hi
  intro h w
  have hi := h (U.move j w)
  rw [A.invariant_height] at hi
  rw [← (U.move j).inner_map_map,LinearIsometryEquiv.apply_symm_apply]
  exact hi

theorem limit [Nontrivial X] : Limit (ht (A.body z)) := by
  rw [(A.rep z).height]
  exact A.χ.norm_limit.add (Limit.sum _ fun i _ => Limit.sum _ fun k _ =>
    A.χ.limit (A.center z i k))

theorem smooth {w : X} (hw : w ≠ 0) : ContDiffAt ℝ ∞ (ht (A.body z)) w := by
  rw [(A.rep z).height]
  exact (contDiffAt_id.norm ℝ hw).add (ContDiffAt.sum fun i _ => ContDiffAt.sum fun k _ =>
    A.χ.smooth_normal (A.center z i k) hw)

end Design

end Zonoid

end Paper
end
