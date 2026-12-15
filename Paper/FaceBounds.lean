module

public import Paper.ChartSmooth

@[expose] public section

open MeasureTheory Set Filter Topology ConvexVol
open scoped Pointwise RealInnerProductSpace ENNReal symmDiff
noncomputable section
namespace Paper
open ConvexVol.Caps ConvexVol.Tilt ConvexVol.Sharp

namespace FaceGrowth
open Real Scalar Compound SectionData Cells
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F G J : Set E} {x y z : E} {a b α β γ δ s t : ℝ} {p : ℕ}
    {I : Type*} [LinearOrder I] [Fintype I]
    {S : Set (ℝ × ℝ × E)} {ρ : (ℝ × ℝ × E) → ℝ} {A : (ℝ × ℝ × E) → Matrix I I ℝ}
    {ω : Idx I p → ℝ}

/-! ## Inserting the section, the two labels and the three face maps -/

namespace Faces

variable [FiniteDimensional ℝ E]
    (e : Faces S F G) (h : Data S ρ A)

include e h

theorem first : Patch F (alongFace ρ 1 0) :=
  h.base_patch e.open_left e.convex_left e.bound_left e.nonempty_left e.left

theorem second : Patch G (alongFace ρ 0 1) :=
  h.base_patch e.open_right e.convex_right e.bound_right e.nonempty_right e.right

theorem both : Patch (F+G) (alongFace ρ 1 1) :=
  h.base_patch e.open_left.add_right (e.convex_left.add e.convex_right)
    (e.bound_left.add e.bound_right) (e.nonempty_left.add e.nonempty_right) (e.total h.cone)

theorem output (ha : 0 < a) (hb : 0 < b) (hp : p ≤ Fintype.card I)
    (hw : ∀ X ∈ S, 0 < energy (A X) ω)
    (ho : IsOpen J) (hc : Convex ℝ J) (hn : J.Nonempty) (hs : J ⊆ F) :
    Patch (a • J+b • G) (alongFace (weighted ρ A ω) a b) :=
  h.weighted_patch hp hw (ho.smul₀ ha.ne').add_right
    ((hc.smul a).add (e.convex_right.smul b))
    (((e.bound_left.subset hs).smul₀ _).add (e.bound_right.smul₀ _))
    (hn.smul_set.add e.nonempty_right.smul_set)
    ((e.mix h.cone ha hb).mono_left (Set.add_subset_add_right (smul_set_mono hs)))

omit [FiniteDimensional ℝ E] in
theorem matrix_input (hs : s ∈ Ioo (1:ℝ) 2) (hw : ∀ X ∈ S, 0 < energy (A X) ω)
    (hx : x ∈ F) (hy : y ∈ F) (hz : z ∈ G) :
    Growth.balance s (Fintype.card I) (alongFace ρ 1 0 y) (alongFace ρ 0 1 z)
        (alongFace ρ 1 1 (y+z)) (alongFace ρ 1 0 x) ≤
      (2-s)*(direction (weighted ρ A ω) x z - Fintype.card I + p -
        fderiv ℝ (alongFace (logWeight A ω) 1 0) x (y-x)) := by
  have he := cell_bound h.toRegular (e.left hx) (e.left hy) (e.right hz) hs (hw _ (e.left hx))
  rw [SectionData.gap,point_add] at he
  rw [along_deriv (h.toRegular.dWeight (e.left hx) (hw _ (e.left hx)))]
  exact he

omit [FiniteDimensional ℝ E] in
theorem polynomial_input (ha : 0 < a) (hb : 0 < b)
    (hp : p ≤ Fintype.card I) (hl : p < Fintype.card I + Module.finrank ℝ E)
    (hw : ∀ X ∈ S, 0 < energy (A X) ω) (hx : x ∈ F) (hz : z ∈ G)
    (d : Fin (Module.finrank ℝ E) → ℝ) (hd : ∀ i, 0 < d i) :
    let l := Fintype.card I + Module.finrank ℝ E - p
    alongFace (weighted ρ A ω) 1 0 x *
        (a^l + b*a^(l-1)*((∑ i, d i)+direction (weighted ρ A ω) x z)) ≤
      alongFace (weighted ρ A ω) a b (a • x + b • z) * ∏ i, (a+b*d i) := by
  have he := transported_floor (l:=Fintype.card I+Module.finrank ℝ E-p)
    (d:=Fintype.card I-p) (by omega) (by omega) h.cone (e.left hx) (e.right hz)
    (h.toRegular.weighted_diff (e.left hx) ω)
    (mul_pos (h.positive _ (e.left hx)) (hw _ (e.left hx)))
    (h.toRegular.weighted_scale hp ω) (h.ray ω hp _ (e.left hx) _ (e.right hz)) hd ha hb
  rw [point_mix] at he
  exact he

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

theorem growth (ha : 0 < a) (hb : 0 < b) (hs : s ∈ Ioo (1:ℝ) 2)
    (hp : p ≤ Fintype.card I) (hl : p < Fintype.card I + Module.finrank ℝ E)
    (hw : ∀ X ∈ S, 0 < energy (A X) ω)
    (ho : IsOpen J) (hc : Convex ℝ J) (hn : J.Nonempty) (hj : J ⊆ F)
    (hm : Margin μ J F G (alongFace ρ 1 0) (alongFace ρ 0 1) (alongFace ρ 1 1) s δ
      (Fintype.card I)) :
    let l := Fintype.card I + Module.finrank ℝ E - p
    (∫ x in J, alongFace (weighted ρ A ω) 1 0 x ∂μ) *
      (a^l + b*a^(l-1)*((l:ℝ)+δ)) ≤
        ∫ z in a • J+b • G, alongFace (weighted ρ A ω) a b z ∂μ := by
  have hi := h.weighted_patch hp hw ho hc (e.bound_left.subset hj) hn (e.left.mono_left hj)
  have he : Estimates μ J F G (alongFace ρ 1 0) (alongFace ρ 0 1) (alongFace ρ 1 1)
      (alongFace (weighted ρ A ω) 1 0) (alongFace (weighted ρ A ω) a b)
      (alongFace (logWeight A ω) 1 0) (direction (weighted ρ A ω)) s δ a b (Fintype.card I)
      (Fintype.card I+Module.finrank ℝ E-p) p :=
    ⟨hs,e.first h,e.second h,e.both h,hi,e.output h ha hb hp hw ho hc hn hj,hj,
      by rw [Nat.cast_sub hl.le,Nat.cast_add],
      h.direction_cont hp hw (e.left.mono_left hj) G,ha,hb,hm,
      fun _ hx _ hy _ hz => e.matrix_input h hs hw (hj hx) hy hz,
      fun _ hx _ hz => e.polynomial_input h ha hb hp hl hw (hj hx) hz⟩
  exact he.whole (h.log_convex e.convex_left e.left e.nonempty_left hw) (h.log_smooth hp hw e.left)

end Faces

end FaceGrowth
end Paper
end
