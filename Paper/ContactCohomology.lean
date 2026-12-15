module

public import Paper.SpherePeriods
public import Paper.GaugeCollar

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

namespace Collar
open Metric ConvexVol.Radial
open scoped ContDiff
variable {N : ℕ} [NeZero N] {U : Rotation X N} {x y c : X} {r a b ε : ℝ}
    {S : Set X} {f : X → ℝ}
omit [MeasurableSpace X] [BorelSpace X]

open DeRham Sections

/-! ## A nonzero reduced period on the open radial domain -/

theorem period {W : Set X} {p : ℕ} (h : Regular f) (hh : InteriorCycle p f S W) :
    ∃ (M : Set X) (β : Smooth X p) (T : Current X p),
      Period {x | ‖x‖ = 1 ∧ 0 < f x} W M β T := by
  obtain ⟨hs,hw,_,⟨β,A,hβ,hA,hb,hp⟩,hi⟩ := hh
  have hn : ∀ x ∈ S, x ≠ 0 := fun x hx => (hi x hx).1
  obtain ⟨g,hg,he⟩ := regular_unit hs hn
  refine ⟨g '' S,β,Current.push g hg A,hw,hβ,hs.image hg.continuous,?_,
    hb.pushforward hs hg,hb.spherical hg hn he,hA.pushforward hg,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    rw [(he _ hx).eq_of_nhds]
    exact ⟨unit (hn x hx),by rw [unitize,h.2.2 x (hn x hx)];exact (hi _ hx).2.1⟩
  change 0 < A (pull g hg β)
  rw [hA.straight hb hβ hg (fun x hx => by rw [(he x hx).eq_of_nhds];exact (hi _ hx).2.2)]
  exact hp

theorem domain (hk : Window K) (hl : Window L) :
    radialDomain K L = {x | ‖x‖ = 1 ∧ 0 < height K L x} := by
  ext x
  simp only [radialDomain,mem_ofPred_eq]
  exact and_congr_right fun hx => (positive hk hl (norm_ne_zero_iff.mp
    (hx.trans_ne one_ne_zero))).symm

variable [Nontrivial X]

/-- The two parametrizations of the same open domain. -/
def contactEquiv (hk : Window K) (hl : Window L) : radialDomain K L ≃ₜ Contact K L where
  toFun x := ⟨project K x.val,(Gauge.in_domain hk hl x.property.1).mp x.property⟩
  invFun y := ⟨unitize y.val,by
    have hn : y.val ≠ 0 := fun he => y.property.1.2 (he.symm ▸ hk.zero)
    apply (Gauge.in_domain hk hl (unit hn)).mpr
    rw [project_smul hk (inv_pos.mpr (norm_pos_iff.mpr hn)),Gauge.project_eq hk y.property.1]
    exact y.property⟩
  left_inv x := by
    apply Subtype.ext
    have hx := x.property.1
    have hn := norm_ne_zero_iff.mp (hx.trans_ne one_ne_zero)
    have hp := rate_pos hk hn
    change unitize (project K x.val) = x.val
    rw [unitize,project,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),hx,mul_one,
      inv_inv,smul_inv_smul₀ hp.ne']
  right_inv y := by
    apply Subtype.ext
    have hn : y.val ≠ 0 := fun he => y.property.1.2 (he.symm ▸ hk.zero)
    exact (project_smul hk (inv_pos.mpr (norm_pos_iff.mpr hn)) _).trans
      (Gauge.project_eq hk y.property.1)
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_iff_continuousAt.mpr fun x => (Gauge.continuous_project hk
      (norm_ne_zero_iff.mp (x.property.1.trans_ne one_ne_zero))).comp continuousAt_subtype_val
  continuous_invFun := by
    apply Continuous.subtype_mk
    refine continuous_iff_continuousAt.mpr fun y => ?_
    have hn : y.val ≠ 0 := fun he => y.property.1.2 (he.symm ▸ hk.zero)
    exact (continuousAt_subtype_val.norm.inv₀ (norm_ne_zero_iff.mpr hn)).smul continuousAt_subtype_val

def Cohomology (K L : Set X) (p : ℕ) : Prop :=
  ∃ (W M : Set X) (β : Smooth X p) (T : Current X p),
    (sphere 0 1 ∩ {x | rate L x ≤ rate K x}) ⊆ W ∧
    Period (radialDomain K L) W M β T ∧ ¬ ReducedExact (radialDomain K L) β

theorem cohomology (hd : 1 < d) (H : Candidate U K L)
    (hk : Window K) (hl : Window L) (ha : Padded K a) (hb : Padded L b)
    (ht : Transverse K L) (hn : (radialDomain K L).Nonempty) (hm : (radialDomain L K).Nonempty) :
    ∃ p < d-1, Cohomology K L p := by
  obtain ⟨u,hu,hu'⟩ := hn
  obtain ⟨v,hv,hv'⟩ := hm
  have h := regular_height hk hl ha hb ht
  have hu₀ := norm_ne_zero_iff.mp (hu.trans_ne one_ne_zero)
  have hv₀ := norm_ne_zero_iff.mp (hv.trans_ne one_ne_zero)
  obtain ⟨p,S,W,hc⟩ := lift U (invariant H hk hl) h (compact hk hl)
    ⟨u,hu, (nonneg hk hl hu₀).mpr hu'.le⟩
  have hh := lt_of_not_ge (mt (nonneg hk hl hv₀).mp hv'.not_ge)
  obtain ⟨M,β,T,hP⟩ := period h hc
  rw [← domain hk hl] at hP
  refine ⟨p,below_top h hd hv hh hc,W,M,β,T,?_,hP,hP.not_exact⟩
  rw [← closed_patch hk hl]
  exact hc.2.2.1

end Collar
end Paper
end
