module

public import Paper.Descent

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

open WithLp
variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
local notation "mY" => Module.finrank ℝ Y

/-! ## Simultaneous induction over all orthogonal projections -/

variable {p q l : ℝ} {j : ℕ} {O : Set X} {B : Set Y}
open Test

def Frame.good (F : Frame X Y) (K O : Set X) := (F.proj '' (K \ O))ᶜ

omit [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y] [FiniteDimensional ℝ Y] in
theorem Frame.good_open (F : Frame X Y) (hk : IsCompact K) (ho : IsOpen O) :
    IsOpen (F.good K O) :=
  ((hk.diff ho).image F.proj.continuous_of_finiteDimensional).isClosed.isOpen_compl

variable [Nontrivial X] [Nontrivial Y]

theorem ProjectionInequality.isometry (h : ProjectionInequality p q l j K L O)
    (hk : Window K) (hl : Window L) (u : X ≃ₗᵢ[ℝ] Y)
    (he : ∀ x ∈ K, x ∈ O ↔ u x ∈ B) :
    ProjectionInequality p q l j (u '' K) (u '' L) B := by
  intro f g h' hf hg hh hs
  have hnon {f : Test Y} (hf : f.Nonneg) : (f.rotate u).Nonneg :=
    fun x hx y => hf _ ((u.norm_map _).trans hx) _
  have hcomp : Compatible K L (f.rotate u) (g.rotate u) (h'.rotate u) := by
    intro w hw x hx y hy
    change h' (u w) (u (x+y)) ≤ f (u w) (u x) + g (u w) (u y)
    rw [map_add]
    exact hs _ ((u.norm_map _).trans hw) _ (mem_image_of_mem _ hx) _ (mem_image_of_mem _ hy)
  rw [← image_add,← Motion.surface u (hk.add hl),← Motion.surface u hk,← Motion.surface u hk,
    ← Motion.surface u hl]
  have ht : surface volume K (fun w x => (B.indicator
      (fun z => f (u w) z ^ (j+1))) (u x)) =
      surface volume K (fun w => O.indicator (fun x => f (u w) (u x) ^ (j+1))) := by
    apply surface_congr hk
    intro w _ x hx
    by_cases ho : x ∈ O
    · rw [indicator_of_mem ((he x hx).mp ho),indicator_of_mem ho]
    rw [indicator_of_notMem (mt (he x hx).mpr ho),indicator_of_notMem ho]
  rw [ht]
  exact h _ _ _ (hnon hf) (hnon hg) (hnon hh) hcomp

theorem ProjectionInequality.all (h : ProjectionInequality p q l 0 K L O)
    (hk : Window K) (hl : Window L) (h₀ : 0 ≤ l) (ho : IsOpen O)
    (j : ℕ) (F : Frame X Y) (hr : mY + j = d) :
    ProjectionInequality p q l j (F.proj '' K) (F.proj '' L) (F.good K O) := by
  induction j generalizing Y with
  | zero =>
    rw [add_zero] at hr
    obtain ⟨u,_,he⟩ := F.iso hr
    have hep : ⇑F.proj = ⇑u.symm := (funext he).symm
    rw [hep]
    refine h.isometry hk hl u.symm ?_
    intro x hx
    rw [Frame.good,mem_compl_iff,hep]
    constructor
    · rintro ho' ⟨y,hy,he'⟩
      exact hy.2 ((u.symm.injective he').symm ▸ ho')
    exact fun hne => by_contra fun hnx => hne ⟨x,⟨hx,hnx⟩,rfl⟩
  | succ j ih =>
    obtain ⟨e,he⟩ := F.normal (by omega)
    let G := Frame.up he
    have hr' : Module.finrank ℝ (Vertical Y)+j = d := by rw [Frame.rank_vertical];omega
    have H := ih G hr'
    obtain ⟨v,hv⟩ := (Frame.down Y).normal (by rw [Frame.rank_vertical];omega)
    have hh : ∀ x ∈ G.proj '' K, (Frame.down Y).proj x ∈ F.good K O → x ∈ G.good K O := by
      rintro x _ hgood ⟨y,hy,rfl⟩
      exact hgood ⟨y,hy,rfl⟩
    have hstep := hv.descend Frame.rank_vertical.symm (G.window hk) (G.window hl) h₀
      (G.good_open hk.compact ho).measurableSet (F.good_open hk.compact ho) hh H
    rwa [Frame.down_image he,Frame.down_image he] at hstep

omit [Nontrivial Y] [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y] in
theorem ProjectionInequality.restrict (h : ProjectionInequality p q l j K L O)
    (hk : Window K) :
    ProjectionInequality p q l j K L (K ∩ O) := by
  intro f g h' hf hg hh hs
  have he : surface volume K (fun w => (K ∩ O).indicator (fun x => f w x ^ (j+1))) =
      surface volume K (fun w => O.indicator (fun x => f w x ^ (j+1))) := by
    apply surface_congr hk
    intro u _ x hx
    by_cases ho : x ∈ O
    · rw [indicator_of_mem (show x ∈ K ∩ O from ⟨hx,ho⟩),indicator_of_mem ho]
    rw [indicator_of_notMem (show x ∉ K ∩ O from fun h => ho h.2),indicator_of_notMem ho]
  rw [he]
  exact h f g h' hf hg hh hs

variable {N : ℕ} [NeZero N] {U : Rotation X N} {s : ℝ}

/-- Proposition 3.1. The integral over O is restricted to the projected
body minus the projection of the points outside the other interior. -/
theorem proposition_3_1 (H : Extremal U s K L)
    (E : Submodule ℝ X) [Nontrivial E] (j : ℕ) (hr : Module.finrank ℝ E + j = d) :
    let π := E.orthogonalProjectionOnto
    ProjectionInequality (p₀ s K L) (q₀ s K L) (L₀ s K L) j
      (π '' K) (π '' L) ((π '' K) \ (π '' (K \ interior L))) := by
  let F := Frame.onto E
  have hk := H.windows.1
  have hl := H.windows.2
  have h := H.base.all hk hl (pos_coefficients H.exponent hk hl).2.2.le isOpen_interior j F hr
  exact h.restrict (F.window hk)

end Paper
end
