module

public import Paper.AverageMinors

@[expose] public section

open Set Matrix Module Filter Topology
noncomputable section
namespace Paper
namespace Compound

variable {I J K : Type*} [LinearOrder I] [LinearOrder J] [LinearOrder K]
    [Fintype I] [Fintype J] [Fintype K] {p : ℕ}

open scoped MatrixOrder

/-! ## Removing the decomposability restriction in the differential inequality -/

def slope (F : ℝ → Matrix I I ℝ) (ω : Idx I p → ℝ) :=
  deriv (fun t => Real.log (energy (F t) ω)) 0

variable {F : ℝ → Matrix I I ℝ} {H : Matrix I I ℝ} {c : ℝ}

theorem reduce_pd (hp : (F 0).PosDef) (hd : DMat F H) (hh : H.IsHermitian)
    (hc : ∀ η : Idx I p → ℝ, Simple η → 0 < energy (F 0) η → c ≤ slope F η)
    {ω : Idx I p → ℝ} (hw : ω ≠ 0) : c ≤ slope F ω := by
  obtain ⟨T,v,ht,h₀,hv⟩ := simultaneous hp hh
  let G := fun t => Tᵀ * F t * T
  have hg : DMat G (diagonal v) := hv ▸ hd.congr T
  have hx (η : Idx I p → ℝ) :
      slope G η = slope F (lift p T *ᵥ η) := by
    unfold slope G
    simp_rw [energy_congruence]
  have hs (s : Idx I p) : c ≤ slope G (Pi.single s 1) := by
    rw [hx]
    apply hc _ ((single_simple s).map T)
    rw [← energy_congruence,h₀]
    apply energy_pos PosDef.one
    intro he
    simpa using congrFun he s
  let ξ := lift p T⁻¹ *ᵥ ω
  have hu : lift p T *ᵥ ξ = ω := by
    unfold ξ
    rw [mulVec_mulVec,← mul,unit_right ht,one,one_mulVec]
  have hξ : ξ ≠ 0 := fun h => hw (hu.symm.trans (by rw [h,mulVec_zero]))
  have h₁ : c ≤ slope G ξ := average_lower h₀ hg hs hξ
  rwa [hx,hu] at h₁

theorem reduce_image {N : Matrix I J ℝ} {M : Matrix J I ℝ} (hm : M*N = 1)
    (hr : ∀ᶠ t in 𝓝 0, (M*F t*Mᵀ).PosDef ∧ N*(M*F t*Mᵀ)*Nᵀ = F t)
    (hd : DMat F H)
    (hc : ∀ η : Idx I p → ℝ, Simple η → 0 < energy (F 0) η → c ≤ slope F η)
    {ω : Idx I p → ℝ} (hw : 0 < energy (F 0) ω) : c ≤ slope F ω := by
  let G := fun t => M * F t * Mᵀ
  have hG : DMat G (M*H*Mᵀ) := by
    simpa only [transpose_transpose] using hd.congr Mᵀ
  have hs := hG.hermitian (hr.mono fun _ hu => hu.1.isHermitian)
  have he (η : Idx I p → ℝ) :
      (fun t => energy (F t) η) =ᶠ[𝓝 0] (fun t => energy (G t) (lift p Nᵀ *ᵥ η)) := by
    filter_upwards [hr] with t ht
    rw [← energy_congruence,transpose_transpose]
    exact congrArg (fun A => energy A η) ht.2.symm
  have hx (η : Idx I p → ℝ) : slope F η = slope G (lift p Nᵀ *ᵥ η) :=
    Filter.EventuallyEq.deriv_eq ((he η).mono fun _ h => congrArg Real.log h)
  rw [hx]
  rw [show energy (F 0) ω = _ from (he ω).eq_of_nhds] at hw
  have hn : lift p Nᵀ *ᵥ ω ≠ 0 := fun h => hw.ne' (by rw [h,energy_zero])
  apply reduce_pd (F := G) hr.self_of_nhds.1 hG hs _ hn
  intro η hη hp
  have hy := hc _ (hη.map Mᵀ)
  rw [show energy (F 0) _ = _ from (he _).eq_of_nhds,hx,pullback_recover hm] at hy
  exact hy hp

end Compound
end Paper
end
