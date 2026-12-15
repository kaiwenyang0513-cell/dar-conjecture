module

public import Paper.ProjectedInteriors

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

namespace Sections
open ConvexVol.Radial Metric SupportSets CutFamily
variable {P Q R : Set X} {s γ ε η a b α β r : ℝ} {N : ℕ} [NeZero N] {U : Rotation X N}
    {u x y z : X}

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {F H : Set E} {v w z : E}

/-! ## Openness with respect to the two coefficients and the projected point -/

theorem inside_larger (hf : Convex ℝ F) (hh : Convex ℝ H) (hv : v ∈ F) (hw : w ∈ H)
    (ha : 0 < a) (hb : 0 < b) (hr : 0 < r) (h₁ : r*a ≤ α) (h₂ : r*b ≤ β)
    (hz : r⁻¹ • (z-((α-r*a) • v+(β-r*b) • w)) ∈ interior (a • F+b • H)) :
    z ∈ interior (α • F+β • H) := by
  let y := (α-r*a) • v+(β-r*b) • w
  have hx : z-y ∈ interior (r • (a • F+b • H)) := by
    rw [interior_smul₀ hr.ne']
    exact mem_smul_set.mpr ⟨_,hz,smul_inv_smul₀ hr.ne' _⟩
  have hy : y ∈ (α-r*a) • F + (β-r*b) • H :=
    add_mem_add (smul_mem_smul_set hv) (smul_mem_smul_set hw)
  have h := interior_sum hx hy
  rwa [sub_add_cancel,smul_add_sets,smul_smul,smul_smul,add_add_add_comm,
    ← hf.add_smul (mul_pos hr ha).le (sub_nonneg.mpr h₁),
    ← hh.add_smul (mul_pos hr hb).le (sub_nonneg.mpr h₂),add_sub_cancel,add_sub_cancel] at h

theorem shrink_inside (ha : 0 < a) (hb : 0 < b) (hz : z ∈ interior (a • F+b • H)) (v w : E) :
    ∃ r : ℝ, 0 < r ∧ r*a < a ∧ r*b < b ∧
      r⁻¹ • (z-((a-r*a) • v+(b-r*b) • w)) ∈ interior (a • F+b • H) := by
  let f (t : ℝ) := t⁻¹ • (z-((a-t*a) • v+(b-t*b) • w))
  have hc : ContinuousAt f 1 := by unfold f; fun_prop (disch := norm_num)
  have ht : ∀ᶠ t in 𝓝[<] (1:ℝ), f t ∈ interior (a • F+b • H) :=
    mem_nhdsWithin_of_mem_nhds (hc.preimage_mem_nhds (isOpen_interior.mem_nhds (by
      simpa [f] using hz)))
  obtain ⟨r,he,hr,h₁⟩ := (ht.and (Ioo_mem_nhdsLT zero_lt_one)).exists
  exact ⟨r,hr,mul_lt_of_lt_one_left ha h₁,mul_lt_of_lt_one_left hb h₁,he⟩

theorem open_sum {M : Type*} [TopologicalSpace M] {A B : M → ℝ} {p : M → E}
    (ha : Continuous A) (hb : Continuous B) (hp : Continuous p)
    (hf : Convex ℝ F) (hh : Convex ℝ H) (hn : F.Nonempty) (hm : H.Nonempty) :
    IsOpen {x | (0 < A x ∧ 0 < B x) ∧ p x ∈ interior (A x • F+B x • H)} := by
  obtain ⟨v,hv⟩ := hn
  obtain ⟨w,hw⟩ := hm
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨⟨h₁,h₂⟩,hz⟩
  obtain ⟨r,hr,ha',hb',he⟩ := shrink_inside h₁ h₂ hz v w
  have hc : Continuous (fun y => r⁻¹ • (p y-((A y-r*A x) • v+(B y-r*B x) • w))) := by
    fun_prop
  filter_upwards [(isOpen_lt continuous_const ha).mem_nhds ha',
    (isOpen_lt continuous_const hb).mem_nhds hb',
    hc.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds he)] with y hy hy' hy''
  exact ⟨⟨(mul_pos hr h₁).trans hy,(mul_pos hr h₂).trans hy'⟩,
    inside_larger hf hh hv hw h₁ h₂ hr (le_of_lt hy) (le_of_lt hy') hy''⟩

end Sections
end Paper
end
