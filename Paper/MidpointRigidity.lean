module

public import Paper.LevelDistribution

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

open ConvexVol.Radial Metric SupportSets CutFamily Sections
namespace Area
variable [Nontrivial X] {u x y z : X} {t s a b c r : ℝ}

namespace Cuts
variable {r₁ r₂ : ℝ}

/-! ## The common translation is fixed by the difference of centroids -/

omit [Nontrivial X] in
theorem first_moment (hk : Solid K) (hl : Solid L)
    (h : ∀ t, volume.real (below K u t) = volume.real (below L u (t-c))) :
    ⟪u,∫ x in K, x⟫ = ⟪u,∫ x in L, x⟫ + volume.real L * c := by
  let P (x : X) := ⟪u,x⟫
  let Q (x : X) := ⟪u,x⟫+c
  have hp : Continuous P := continuous_const.inner continuous_id
  have hq : Continuous Q := hp.add continuous_const
  have : IsFiniteMeasure (volume.restrict K) :=
    isFiniteMeasure_restrict.mpr hk.compact.measure_lt_top.ne
  have he : (volume.restrict K).map P = (volume.restrict L).map Q := by
    apply Measure.ext_of_Iic
    intro t
    rw [Measure.map_apply hp.measurable measurableSet_Iic,Measure.map_apply hq.measurable measurableSet_Iic,
      Measure.restrict_apply (hp.measurable measurableSet_Iic),
      Measure.restrict_apply (hq.measurable measurableSet_Iic)]
    have h₁ : P ⁻¹' Iic t ∩ K = below K u t := inter_comm _ _
    have h₂ : Q ⁻¹' Iic t ∩ L = below L u (t-c) := by
      ext x
      simp only [Q,below,mem_inter_iff,mem_preimage,mem_Iic,mem_ofPred_eq,
        le_sub_iff_add_le,and_comm]
    rw [h₁,h₂]
    exact (ENNReal.toReal_eq_toReal_iff' (compact hk u t).measure_lt_top.ne
      (compact hl u (t-c)).measure_lt_top.ne).mp (h t)
  have hi := congrArg (fun ν : Measure ℝ => ∫ t, id t ∂ν) he
  rw [integral_map hp.measurable.aemeasurable measurable_id.aestronglyMeasurable,
    integral_map hq.measurable.aemeasurable measurable_id.aestronglyMeasurable] at hi
  rw [← integral_inner (f:=fun x : X => x) (continuous_id.continuousOn.integrableOn_compact hk.compact),
    ← integral_inner (f:=fun x : X => x) (continuous_id.continuousOn.integrableOn_compact hl.compact)]
  change (∫ x in K, P x) = (∫ x in L, P x) + volume.real L*c
  refine hi.trans ?_
  change (∫ x in L, P x + c) = _
  rw [integral_add (hp.continuousOn.integrableOn_compact hl.compact)
    (continuousOn_const.integrableOn_compact hl.compact),setIntegral_const,smul_eq_mul]

theorem MidCase.rigid (h : MidCase K L D) : ∃ v : X, K = v +ᵥ L := by
  let v : X := (volume.real L)⁻¹ • ((∫ x in K, x)-(∫ x in L, x))
  refine ⟨v,?_⟩
  have he : ht K = ht (v +ᵥ L) := by
    funext u
    rw [translate_height h.right]
    by_cases hu : u = 0
    · rw [hu,inner_zero_left,zero_add]
      obtain ⟨_,_,he⟩ := h.left.attains 0
      obtain ⟨_,_,he'⟩ := h.right.attains 0
      rw [inner_zero_left] at he he'
      exact he.symm.trans he'
    obtain ⟨c,hc,hv⟩ := h.distribution hu
    have ht := first_moment h.left h.right hv
    unfold v
    rw [hc,add_comm,real_inner_smul_right,inner_sub_right,ht,
      add_sub_cancel_left,inv_mul_cancel_left₀ (h.right.pos volume).ne']
  exact (represents_solid h.left).unique
    (he.symm ▸ represents_solid (translate_solid h.right v))

end Cuts

end Area

end Paper
end
