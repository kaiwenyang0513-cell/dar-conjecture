module

public import Paper.AreaWork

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

open Equality
variable {φ : X → ℝ} {σ τ : Measure X}

variable [IsFiniteMeasure σ] [IsFiniteMeasure τ]

open TopologicalSpace
variable {A B : ℕ → NonemptyCompacts X} {P Q : NonemptyCompacts X}
    {νs τs : ℕ → Measure X} [∀ n, IsFiniteMeasure (νs n)]

/-! ## Weak convergence of measures and uniform convergence of supports -/

def Weak (νs : ℕ → Measure X) (σ : Measure X) :=
  ∀ φ : X → ℝ, Continuous φ → Tendsto (fun k => ∫ u, φ u ∂νs k)
    atTop (𝓝 (∫ u, φ u ∂σ))

omit [Nontrivial X] [FiniteDimensional ℝ X] [BorelSpace X] [InnerProductSpace ℝ X] [IsFiniteMeasure σ]
  [∀ n, IsFiniteMeasure (νs n)] in
theorem Weak.subseq (h : Weak νs σ) {k : ℕ → ℕ} (hk : Tendsto k atTop atTop) :
    Weak (νs ∘ k) σ := fun _ hc => (h _ hc).comp hk

omit [Nontrivial X] [FiniteDimensional ℝ X] [BorelSpace X] [InnerProductSpace ℝ X] [IsFiniteMeasure σ]
  [∀ n, IsFiniteMeasure (νs n)] in
theorem Weak.mass (h : Weak νs σ) :
    Tendsto (fun k => (νs k).real univ) atTop (𝓝 (σ.real univ)) := by
  simpa only [integral_const,smul_eq_mul,mul_one] using h (fun _ => 1) continuous_const

omit [Nontrivial X] [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
theorem support_dist (hp : Solid (P : Set X)) (hq : Solid (Q : Set X)) (hu : ‖u‖ = 1) :
    ‖ht P u - ht Q u‖ ≤ dist P Q := by
  have aux {P Q : NonemptyCompacts X} (hp : Solid (P : Set X)) (hq : Solid (Q : Set X)) :
      ht P u - ht Q u ≤ dist P Q := by
    obtain ⟨x,hx,he⟩ := hp.attains u
    obtain ⟨y,hy,hz⟩ := Q.isCompact.exists_infDist_eq_dist Q.nonempty x
    have hh := infDist_le_hausdorffDist_of_mem hx
      (hausdorffEDist_ne_top_of_nonempty_of_bounded P.nonempty Q.nonempty
        P.isCompact.isBounded Q.isCompact.isBounded)
    rw [hz,dist_eq_norm] at hh
    have hi := real_inner_le_norm u (x-y)
    rw [hu,one_mul,inner_sub_right,he] at hi
    exact (sub_le_sub_left (hq.le _ hy) _).trans (hi.trans hh)
  rw [Real.norm_eq_abs,abs_le]
  exact ⟨by rw [neg_le,neg_sub,dist_comm]; exact aux hq hp,aux hp hq⟩

omit [Nontrivial X] [IsFiniteMeasure σ] in
theorem work_limit (ha : Tendsto A atTop (𝓝 P)) (hp : Solid (P : Set X))
    (hA : ∀ k, Solid (A k : Set X)) (hs : ∀ k, OnSphere (νs k)) (hw : Weak νs σ) :
    Tendsto (fun k => work (νs k) (A k)) atTop (𝓝 (work σ P)) := by
  have ht := (tendsto_iff_dist_tendsto_zero.mp ha).mul hw.mass
  rw [zero_mul] at ht
  have hh : Tendsto (fun k => work (νs k) (A k) - work (νs k) P) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => norm_nonneg _)
    intro k
    change ‖work (νs k) (A k) - work (νs k) P‖ ≤ _
    rw [work,work,← integral_sub ((hs k).int (hA k).continuous) ((hs k).int hp.continuous)]
    exact norm_integral_le_of_norm_le_const ((hs k).mono fun _ hu => support_dist (hA k) hp hu)
  simpa only [work,sub_add_cancel,zero_add] using hh.add (hw _ hp.continuous)

end Area

end Paper
end
