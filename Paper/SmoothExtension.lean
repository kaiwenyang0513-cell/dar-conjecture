module

public import Paper.DirectImage
public import Paper.BallPartition

@[expose] public section

open MeasureTheory Set Filter Topology ConvexVol
open scoped Pointwise RealInnerProductSpace ENNReal symmDiff
noncomputable section
namespace Paper
open ConvexVol.Caps ConvexVol.Tilt ConvexVol.Sharp

namespace DeRham
open ContinuousAlternatingMap
open scoped ContDiff
variable {X Y Z : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {p k : ℕ} {S U : Set X} {x y z : X}

/-! ## Extending smooth data near the support of a current -/

variable [FiniteDimensional ℝ X]

theorem cutoff (hs : IsCompact S) (hu : IsOpen U) (hi : S ⊆ U) :
    ∃ g : X → ℝ, ContDiff ℝ ∞ g ∧ (∀ x ∈ S, g =ᶠ[𝓝 x] fun _ => 1) ∧
      (∀ x ∉ U, g =ᶠ[𝓝 x] fun _ => 0) ∧ HasCompactSupport g ∧
      ∀ x, g x ∈ Icc (0:ℝ) 1 := by
  obtain ⟨B,hB,hb,hb'⟩ := exists_compact_between hs hu hi
  obtain ⟨A,hA,ha,ha'⟩ := exists_compact_between hs isOpen_interior hb
  obtain ⟨f,hf,hf₀,hf'⟩ := Nerve.Caps.cut (isOpen_interior (s:=B))
  obtain ⟨h,hh,hh₀,hh'⟩ := Nerve.Caps.cut hA.isClosed.isOpen_compl
  have hp (x) : 0 < f x + h x := by
    by_cases hx : x ∈ A
    · exact add_pos_of_pos_of_nonneg ((hf₀ x).lt_of_ne ((hf' x).mpr (ha' hx)).symm) (hh₀ x)
    exact add_pos_of_nonneg_of_pos (hf₀ x) ((hh₀ _).lt_of_ne ((hh' x).mpr hx).symm)
  let g := fun x => f x / (f x + h x)
  have hz (x) (hx : x ∉ B) : g x = 0 := by
    have he : f x = 0 := Classical.byContradiction fun he => hx (interior_subset ((hf' x).mp he))
    exact div_eq_zero_iff.mpr (Or.inl he)
  refine ⟨g,hf.div (hf.add hh) (fun x => (hp x).ne'),?_,?_,?_,?_⟩
  · intro x hx
    filter_upwards [isOpen_interior.mem_nhds (ha hx)] with y hy
    have he : h y = 0 := Classical.byContradiction fun he => (hh' y).mp he (interior_subset hy)
    unfold g
    rw [he,add_zero,div_self ((hf' y).mpr (ha' (interior_subset hy)))]
  · intro x hx
    filter_upwards [hB.isClosed.isOpen_compl.mem_nhds (mt (@hb' x) hx)] with y hy
    exact hz y hy
  · exact HasCompactSupport.intro hB hz
  intro x
  exact ⟨div_nonneg (hf₀ _) (hp _).le,(div_le_one (hp _)).mpr (le_add_of_nonneg_right (hh₀ _))⟩

theorem extension {f : X → Y} (hs : IsCompact S) (hu : IsOpen U) (hi : S ⊆ U)
    (hf : ∀ x ∈ U, ContDiffAt ℝ ∞ f x) :
    ∃ g : X → Y, ContDiff ℝ ∞ g ∧ ∀ x ∈ S, g =ᶠ[𝓝 x] f := by
  obtain ⟨b,hb,hb₁,hb₀,_,_⟩ := cutoff hs hu hi
  refine ⟨fun x => b x • f x,contDiff_iff_contDiffAt.mpr fun x => ?_,?_⟩
  · by_cases hx : x ∈ U
    · exact hb.contDiffAt.smul (hf x hx)
    apply (contDiffAt_const (c:=(0:Y))).congr_of_eventuallyEq
    filter_upwards [hb₀ x hx] with y hy
    exact (congrArg (· • f y) hy).trans (zero_smul _ _)
  intro x hx
  filter_upwards [hb₁ x hx] with y hy
  exact (congrArg (· • f y) hy).trans (one_smul _ _)

end DeRham
end Paper
end
