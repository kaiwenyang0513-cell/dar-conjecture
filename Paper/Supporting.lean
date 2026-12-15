module

public import Paper.Foundation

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

/-! ## A supporting functional at an interior point

For Jensen's inequality we only need a support at the barycenter.
The domain need not be closed, and its boundary may carry mass. -/

omit [MeasurableSpace X] [BorelSpace X]

theorem concave_support {f : X → ℝ} (hf : ConcaveOn ℝ D f) (h₀ : (0:X) ∈ interior D) :
    ∃ L : X →L[ℝ] ℝ, ∀ x ∈ D, f x ≤ f 0 + L x := by
  let H := {p : X × ℝ | p.1 ∈ D ∧ p.2 ≤ f p.1}
  let b : X × ℝ := (0,f 0)
  let a : X × ℝ := (0,f 0-1)
  have hc : Convex ℝ H := hf.convex_hypograph
  have hn : b ∉ interior H := by
    intro h
    have hv : Continuous (fun t : ℝ => ((0:X),f 0+t)) :=
      continuous_const.prodMk (continuous_const.add continuous_id)
    have h' := (hv.continuousWithinAt (x:=0) (s:=Ioi 0)).eventually
      (show ∀ᶠ p in 𝓝 ((0:X),f 0+(0:ℝ)), p ∈ H by
        rw [add_zero];exact mem_interior_iff_mem_nhds.mp h)
    obtain ⟨t,ht,ht'⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and h').exists
    exact (lt_add_of_pos_right (f 0) (show 0 < t from ht)).not_ge ht'.2
  have hi : a ∈ interior H := by
    have hh : ContinuousAt f a.1 :=
      hf.continuousOn_interior.continuousAt (isOpen_interior.mem_nhds h₀)
    have h₁ : ∀ᶠ p : X × ℝ in 𝓝 a, p.1 ∈ D :=
      continuousAt_fst.preimage_mem_nhds (mem_interior_iff_mem_nhds.mp h₀)
    have h₂ : ∀ᶠ p : X × ℝ in 𝓝 a, p.2 < f p.1 :=
      (continuousAt_snd.tendsto.eventually_lt (hh.tendsto.comp continuousAt_fst.tendsto)
        (sub_lt_self (f 0) zero_lt_one))
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [h₁,h₂] with p hp hp'
    exact ⟨hp,hp'.le⟩
  obtain ⟨g,hg⟩ := geometric_hahn_banach_open_point hc.interior isOpen_interior hn
  let c := g (0,1)
  let l := g.comp (ContinuousLinearMap.inl ℝ X ℝ)
  have hL (x : X) (t : ℝ) : g (x,t) = l x + t*c := by
    rw [show (x,t)=(x,(0:ℝ))+t • ((0:X),(1:ℝ)) by simp,map_add,map_smul]
    rfl
  have hp : 0 < c := by
    have hh := hg a hi
    dsimp only [a,b] at hh
    rw [hL,hL] at hh
    linarith
  have hH : H ⊆ {p | g p ≤ g b} := by
    have h' := closure_minimal (show interior H ⊆ {p | g p ≤ g b}
      from fun x hx => (hg x hx).le) (isClosed_le g.continuous continuous_const)
    rw [hc.closure_interior_eq_closure_of_nonempty_interior ⟨a,hi⟩] at h'
    exact subset_closure.trans h'
  refine ⟨-c⁻¹ • l,fun x hx => ?_⟩
  have hle : g (x,f x) ≤ g (0,f 0) := hH (show (x,f x) ∈ H from ⟨hx,le_rfl⟩)
  rw [hL,hL,map_zero,zero_add] at hle
  change f x ≤ f 0 + -c⁻¹ * l x
  rw [neg_mul,← sub_eq_add_neg,le_sub_comm,inv_mul_le_iff₀ hp]
  linarith only [hle]

omit [FiniteDimensional ℝ X] in
theorem concave_log {f : X → ℝ} (hf : ConcaveOn ℝ D f) (hp : ∀ x ∈ D, 0 < f x) :
    ConcaveOn ℝ D (fun x => Real.log (f x)) := by
  refine ⟨hf.1,fun {x} hx {y} hy {a b} ha hb hab => ?_⟩
  have h := strictConcaveOn_log_Ioi.concaveOn.2 (mem_Ioi.mpr (hp x hx)) (mem_Ioi.mpr (hp y hy))
    ha hb hab
  exact h.trans (Real.log_le_log
    ((convex_Ioi (0:ℝ)) (mem_Ioi.mpr (hp x hx)) (mem_Ioi.mpr (hp y hy)) ha hb hab)
    (hf.2 hx hy ha hb hab))

end Paper
end
