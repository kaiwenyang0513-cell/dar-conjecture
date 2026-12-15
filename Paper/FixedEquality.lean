module

public import Paper.Faces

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

namespace Equality
open Scalar Real
variable {s r t : ℝ} {f g : X → ℝ} {P Q : Set X}

/-! ## Section 9. Equality at a fixed exponent -/

structure Pair (s : ℝ) (P Q : Set X) : Prop where
  left : Window P
  right : Window Q
  exponent : s ∈ Ioo (1:ℝ) 2
  exact_value : psi volume (P+Q)^s * psi volume (P ∩ Q)^(2-s) =
    coeff s^d * psi volume P * psi volume Q

theorem Pair.symm (h : Pair s P Q) : Pair s Q P := by
  refine ⟨h.right,h.left,h.exponent,?_⟩
  rw [add_comm Q P,inter_comm Q P,h.exact_value]
  ring

theorem Pair.sum (h : Pair s P Q) : Window (P+Q) := h.left.add h.right
theorem Pair.inter (h : Pair s P Q) : Window (P ∩ Q) := h.left.inter h.right
theorem Pair.parameter (h : Pair s P Q) : s-1 ∈ Ioo (0:ℝ) 1 :=
  ⟨sub_pos.mpr h.exponent.1,by linarith [h.exponent.2]⟩

section
variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]

theorem psi_isometry (e : X ≃ₗᵢ[ℝ] Y) (D : Set X) :
    psi volume (e '' D) = psi volume D := by
  unfold psi
  rw [← e.surjective.iInf_comp]
  apply iInf_congr
  intro a
  rw [e.measurePreserving.setIntegral_image_emb e.toHomeomorph.toMeasurableEquiv.measurableEmbedding]
  simp only [e.inner_map_map]

end

theorem optimized (b : TheoremB) (hd : d ≠ 0) (hk : Window K) (hl : Window L) :
    Optimized volume K L := by
  let e := (stdOrthonormalBasis ℝ X).repr
  have h := optimized_euclidean b (Nat.pos_of_ne_zero hd)
    (image_window e.toContinuousLinearEquiv hk.compact hk.convex hk.zero)
    (image_window e.toContinuousLinearEquiv hl.compact hl.convex hl.zero)
  change Optimized volume (e '' K) (e '' L) at h
  rw [Optimized,← image_inter e.injective,← image_add e] at h
  simp only [psi_isometry,finrank_euclideanSpace_fin] at h
  exact h

theorem fixed (b : TheoremB) (hd : d ≠ 0) (hk : Window K) (hl : Window L)
    (hs : s ∈ Ioo (1:ℝ) 2) : Fixed volume s K L :=
  (all_fixed_iff volume hd hk hl).mp (optimized b hd hk hl) s hs

theorem dichotomy (hd : d ≠ 0) (hk : Window K) (hl : Window L)
    (he : root d (psi volume (K+L)) =
      rhs d (psi volume K) (psi volume L) (psi volume (K ∩ L))) :
    K = L ∨ ∃ s, Pair s K L := by
  let v := root d (psi volume (K+L))
  let m := root d (psi volume (K ∩ L))
  have hm : 0 < m := root_pos d (psi_pos volume (hk.inter hl))
  have hv := psi_pos volume (hk.add hl)
  rcases (double_root volume hd hk hl).eq_or_lt with h|h
  · left
    have h₁ := congrArg (fun u : ℝ => u^d) h
    rw [mul_pow,root_pow hd (Tilt.nonneg _ _),root_pow hd (Tilt.nonneg _ _),
        ← Tilt.scale volume _ (by norm_num : (0:ℝ) < 2)] at h₁
    have h₂ := psi_rigid ((hk.inter hl).smul (by norm_num : (0:ℝ) < 2))
      (hk.add hl) (double_subset K L) h₁
    have hs (w : X) : ht K w = ht L w := by
      have h₃ := congrArg (fun A => ht A w) h₂
      rw [Face.height_scale (hk.inter hl).toSolid (by norm_num : (0:ℝ) ≤ 2),
        height_sum hk.toSolid hl.toSolid] at h₃
      linarith only [h₃,ht_mono (hk.inter hl).toSolid hk.toSolid inter_subset_left w,
        ht_mono (hk.inter hl).toSolid hl.toSolid inter_subset_right w]
    exact (represents_solid hk.toSolid).unique (by rw [funext hs];exact represents_solid hl.toSolid)
  right
  have hp : 0 < v-m := by change 2*m < v at h;linarith
  let s := 1 + m/(v-m)
  have hs : s ∈ Ioo (1:ℝ) 2 := by
    have hq : m/(v-m) < 1 := (div_lt_one hp).mpr (by change 2*m < v at h;linarith)
    exact ⟨lt_add_of_pos_right _ (div_pos hm hp),by dsimp only [s];linarith⟩
  refine ⟨s,hk,hl,hs,(equality_iff hd (psi_pos volume (hk.inter hl)) hv
    (Tilt.mono hk.compact inter_subset_left) (Tilt.mono hl.compact inter_subset_right)
    hs.1 he.ge).mpr ⟨he,?_⟩⟩
  change m = (1+m/(v-m)-1)*(v-m)
  rw [add_sub_cancel_left,div_mul_cancel₀ _ hp.ne']

end Equality

end Paper
end
