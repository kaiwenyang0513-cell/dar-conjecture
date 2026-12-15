module

public import Paper.SlabCoverage

@[expose] public section

open MeasureTheory Set Filter Topology ConvexVol
open scoped Pointwise RealInnerProductSpace ENNReal symmDiff
noncomputable section
namespace Paper
open ConvexVol.Caps ConvexVol.Tilt ConvexVol.Sharp

open ConvexVol.Radial Metric SupportSets CutFamily
open scoped ContDiff
open Sections Sections.SmoothBody Matrix Module
open scoped Matrix.Norms.Operator MatrixOrder
namespace NormalChart
variable {X Y I : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [LinearOrder I] [Fintype I]
    [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] {K L D : Set Y} {i j : I} {x v : X}
    {s t r : ℝ} {z : ℝ × X} {u w : Y}
variable {N : NormalChart X Y I}

variable [Nontrivial Y] {A : Set ℝ} {U T : Set X}

open Equality
variable {a b c d q : ℝ} {F G : Y → ℝ} {y : Y}

/-! ## Disjoint neighbourhoods of the closed contact components -/

/-- A scalar representative, extended off the contacts. -/
def LocalLabel (K L : Set Y) (t : ℝ) (F : Y → ℝ) :=
  ∀ u : Y, ‖u‖ = 1 → point K L t u ∈ L → ∀ᶠ w in 𝓝 u, F w = F u

def Separated (K L : Set Y) (a b : ℝ) (F : Y → ℝ) :=
  ∀ s ∈ Icc a b, ∀ r ∈ Icc a b, ∀ u w : Y, ‖u‖ = 1 → ‖w‖ = 1 →
    point K L s u ∈ L → F u ≠ F w → ⟪w,point K L s u⟫ ≤ level K L r w

namespace Pair
omit [Nontrivial Y]

theorem label_near (H : Pair K L) (ht : t ∈ Ioo (0:ℝ) 1) (hf : LocalLabel K L t F) :
    ∀ᶠ p in 𝓝 (t,t), ∀ z ∈ (sphere (0:Y) 1) ×ˢ (sphere (0:Y) 1),
      point K L p.1 z.1 ∈ L → F z.1 ≠ F z.2 →
      ⟪z.2,point K L p.1 z.1⟫ ≤ level K L p.2 z.2 := by
  apply Barrier.tube ((isCompact_sphere _ _).prod (isCompact_sphere _ _))
  rintro ⟨u,w⟩ ⟨hu,hw⟩
  have hu' : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu
  have hw' : ‖w‖ = 1 := mem_sphere_zero_iff_norm.mp hw
  let Z := (ℝ × ℝ) × (Y × Y)
  have h₁ : ContinuousAt (fun z : Z => point K L z.1.1 z.2.1) ((t,t),(u,w)) :=
    (H.point_smooth (norm_ne_zero_iff.mp (hu'.trans_ne one_ne_zero)) t).continuousAt.comp
      (f:=fun z : Z => (z.1.1,z.2.1)) (x:=((t,t),(u,w))) (by fun_prop)
  by_cases hh : point K L t u ∈ L
  · by_cases he : u = w
    · subst w
      have he₁ := hf u hu' hh
      have h₂ : Tendsto (fun z : Z => z.2.1) (𝓝 ((t,t),(u,u))) (𝓝 u) :=
        (continuous_snd.fst.tendsto _)
      have h₃ : Tendsto (fun z : Z => z.2.2) (𝓝 ((t,t),(u,u))) (𝓝 u) :=
        (continuous_snd.snd.tendsto _)
      filter_upwards [h₂.eventually he₁,h₃.eventually he₁] with z h₂ h₃
      exact fun _ h => (h (h₂.trans h₃.symm)).elim
    have hl := H.point_strict ht hu' hw' he
    have h₂ : ContinuousAt (fun z : Z => level K L z.1.2 z.2.2) ((t,t),(u,w)) :=
      (H.level_continuous.comp (f:=fun z : Z => (z.1.2,z.2.2)) (by fun_prop)).continuousAt
    have h₃ := ((continuous_snd.snd.continuousAt.inner h₁).eventually_lt h₂ hl)
    exact h₃.mono fun _ h _ _ => h.le
  exact (h₁.eventually (H.second.compact.isClosed.isOpen_compl.mem_nhds hh)).mono
    fun _ h h' _ => (h h').elim

theorem labels (H : Pair K L) (ht : t ∈ Ioo (0:ℝ) 1) (hf : LocalLabel K L t F) :
    ∃ a b, 0 < a ∧ b < 1 ∧ t ∈ Ioo a b ∧ Separated K L a b F := by
  obtain ⟨δ,hδ,h⟩ := Metric.eventually_nhds_iff.mp (H.label_near ht hf)
  obtain ⟨a,ha,h₁⟩ := exists_between (max_lt ht.1 (sub_lt_self t hδ))
  obtain ⟨b,h₂,hb⟩ := exists_between (lt_min ht.2 (lt_add_of_pos_right t hδ))
  have hd (s : ℝ) (hs : s ∈ Icc a b) : dist s t < δ := by
    rw [Real.dist_eq,abs_lt]
    constructor <;> linarith [(max_lt_iff.mp ha).2,(lt_min_iff.mp hb).2,hs.1,hs.2]
  refine ⟨a,b,(max_lt_iff.mp ha).1,(lt_min_iff.mp hb).1,⟨h₁,h₂⟩,?_⟩
  intro s hs r hr u w hu hw
  exact h (y:=(s,r)) (by rw [Prod.dist_eq,max_lt_iff]; exact ⟨hd _ hs,hd _ hr⟩)
    (u,w) ⟨mem_sphere_zero_iff_norm.mpr hu,mem_sphere_zero_iff_norm.mpr hw⟩

end Pair

end NormalChart
end Paper
end
