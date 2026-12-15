module

public import Paper.TwoNormals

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

open ConvexVol.Pencil
namespace Pencil
variable {A : Pencil X} {a b z q : ℝ} {x u : X}

/-! ## The same normals determine every member of the pencil -/

omit [MeasurableSpace X] [BorelSpace X]

section
omit [FiniteDimensional ℝ X]

theorem between (ha : A.Good a) (hb : A.Good b) (h₁ : a < t) (h₂ : t < b) :
    t ∈ interior A.domain :=
  mem_interior_iff_mem_nhds.mpr (mem_of_superset (Ioo_mem_nhds h₁ h₂)
    fun _ h => interval ha hb (Ioo_subset_Icc_self h))

theorem around (ha : A.Good r) (hb : A.Good r⁻¹) (hr : r < 1) :
    (1:ℝ) ∈ interior A.domain :=
  between ha hb hr ((one_lt_inv₀ ha.1).mpr hr)

theorem partner (h : 1 ∈ interior A.domain) (t : ℝ) :
    ∃ y c : ℝ, A.Good y ∧ 0 ≤ c ∧ t+c*y = 1+c := by
  obtain ⟨a,b,hab,hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp (mem_interior_iff_mem_nhds.mp h)
  obtain ⟨u,hu,h₁⟩ := exists_between hab.1
  obtain ⟨v,h₂,hv⟩ := exists_between hab.2
  rcases le_total t 1 with ht | ht
  · refine ⟨v,(1-t)/(v-1),hs ⟨hab.1.trans h₂,hv⟩,div_nonneg (sub_nonneg.mpr ht)
      (sub_pos.mpr h₂).le,?_⟩
    have hn := sub_pos.mpr h₂
    field_simp
    ring
  refine ⟨u,(t-1)/(1-u),hs ⟨hu,h₁.trans hab.2⟩,
    div_nonneg (sub_nonneg.mpr ht) (sub_pos.mpr h₁).le,?_⟩
  have hn := sub_pos.mpr h₁
  field_simp
  ring

theorem mixed_height (A : Pencil X) {c y : ℝ} (he : t+c*y = 1+c) (v : X) :
    A.line t v + c*A.line y v = (1+c)*ht A.ref v := by
  rw [line,line,A.height]
  linear_combination A.f v * he

theorem disjoint (A : Pencil X) : Disjoint A.Γ₀ A.Γ₁ := by
  rw [disjoint_left]
  intro v hv hv'
  have hp := ht_pos A.base (norm_ne_zero_iff.mp (hv.1.trans_ne one_ne_zero))
  rw [A.height,hv.2,hv'.2,add_zero] at hp
  exact hp.false

end

theorem listed (h : 1 ∈ interior A.domain) (t : ℝ) {x : X}
    (hx : ∀ u ∈ A.Γ₀ ∪ A.Γ₁, ⟪u,x⟫ ≤ A.line t u) : x ∈ A.body t := by
  obtain ⟨y,c,hy,hc,he⟩ := partner h t
  have hp : 0 < 1+c := by positivity
  have hm (w) (hw : w ∈ A.body y) : (1+c)⁻¹ • (x+c • w) ∈ A.ref := by
    apply A.determines
    intro v hv hv'
    have hu : v ∈ A.Γ₀ ∪ A.Γ₁ := hv'.imp (And.intro hv) (And.intro hv)
    rw [real_inner_smul_right,inv_mul_le_iff₀ hp,inner_add_right,real_inner_smul_right,
      ← A.mixed_height he]
    exact add_le_add (hx v hu) (mul_le_mul_of_nonneg_left (hy.rep.upper _ w hw) hc)
  intro v
  obtain ⟨w,hw,hh⟩ := hy.rep.attains v
  have hh' := A.base.le v (hm w hw)
  rw [real_inner_smul_right,inv_mul_le_iff₀ hp,inner_add_right,real_inner_smul_right,hh,
    ← A.mixed_height he] at hh'
  exact le_of_add_le_add_right hh'

theorem body_iff (h : 1 ∈ interior A.domain) (t : ℝ) (x : X) :
    x ∈ A.body t ↔ ∀ u ∈ A.Γ₀ ∪ A.Γ₁, ⟪u,x⟫ ≤ A.line t u :=
  ⟨fun hx u _ => hx u,listed h t⟩

theorem segment (ha : A.Good a) (hb : A.Good b) (ht : t ∈ Icc (0:ℝ) 1) :
    A.body ((1-t)*a+t*b) = blend (A.body a) (A.body b) t := by
  have hh := (ha.rep.scale (sub_nonneg.mpr ht.2)).sum (hb.rep.scale ht.1)
  have he := funext (A.interpolate a b t)
  rw [body,he]
  exact hh.eq_window.symm

end Pencil

end Equality

end Paper
end
