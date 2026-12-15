module

public import Paper.Shell
public import Paper.Unit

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

/-! ## Section 3. Simultaneous constraints with a position argument

The compact label space may in particular be a finite disjoint union
of spheres. The body can also be specified by fewer constraints. -/

open ConvexVol.Radial Metric

structure CutFamily (X : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (ι : Type*) [TopologicalSpace ι] where
  u : ι → X
  b : ι → ℝ
  F : ι → X → ℝ
  unit : ∀ i, ‖u i‖ = 1
  pos : ∀ i, 0 < b i
  normal_cont : Continuous u
  height_cont : Continuous b
  test_cont : Continuous (Function.uncurry F)
  convex : ∀ i, ConvexOn ℝ univ (F i)
  sign : ∀ i, (∀ x, 0 ≤ F i x) ∨ (∀ x, F i x = F i 0)

namespace CutFamily
variable {ι : Type*} [TopologicalSpace ι] [CompactSpace ι] [Nonempty ι]
    (A : CutFamily X ι)

def body (A : CutFamily X ι) := {x | ∀ i, ⟪A.u i,x⟫ ≤ A.b i}
def slack (A : CutFamily X ι) (x : X) (i : ι) := A.b i - ⟪A.u i,x⟫
def tight (A : CutFamily X ι) (x : X) := {i | A.slack x i = 0}
def speed (A : CutFamily X ι) (x : X) := sSup ((fun i => A.F i x) '' A.tight x)
def gap (A : CutFamily X ι) (T : ℝ) (x : X) :=
  sSup ((fun i => A.F i x - T * A.slack x i) '' univ)
def region (A : CutFamily X ι) (T : ℝ) := {x | A.gap T x ≤ 0}
def residual (A : CutFamily X ι) (t : ℝ) (x : X) :=
  sSup ((fun i => ⟪A.u i,x⟫ - A.b i + t*A.F i x) '' univ)
def perturb (A : CutFamily X ι) (t : ℝ) := {x | A.residual t x ≤ 0}

section compact
omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]

section Regularity
omit [CompactSpace ι] [Nonempty ι]

theorem slack_cont (x : X) : Continuous (A.slack x) :=
  A.height_cont.sub (A.normal_cont.inner continuous_const)

theorem test_at (x : X) : Continuous (fun i => A.F i x) :=
  A.test_cont.comp (continuous_id.prodMk continuous_const)

theorem test_of (i : ι) : Continuous (A.F i) :=
  A.test_cont.comp (continuous_const.prodMk continuous_id)

end Regularity

theorem hit (T : ℝ) (x : X) :
    ∃ i, A.gap T x = A.F i x - T * A.slack x i := by
  obtain ⟨i,hi,hm⟩ := isCompact_univ.exists_isMaxOn univ_nonempty
    ((A.test_at x).sub (continuous_const.mul (A.slack_cont x)) :
      Continuous (fun i => A.F i x - T * A.slack x i)).continuousOn
  exact ⟨i,IsGreatest.csSup_eq ⟨mem_image_of_mem _ hi,forall_mem_image.mpr fun _ h => hm h⟩⟩

omit [Nonempty ι] in
theorem below (T : ℝ) (x : X) (i : ι) :
    A.F i x - T * A.slack x i ≤ A.gap T x :=
  le_csSup (isCompact_univ.bddAbove_image
    (show Continuous (fun i => A.F i x - T * A.slack x i) from
      (A.test_at x).sub (continuous_const.mul (A.slack_cont x))).continuousOn)
      (mem_image_of_mem _ (mem_univ i))

omit [Nonempty ι] in
theorem gap_cont (T : ℝ) : Continuous (A.gap T) := by
  apply isCompact_univ.continuous_sSup (f:=fun x i => A.F i x-T*A.slack x i)
  exact (A.test_cont.comp continuous_swap).sub (continuous_const.mul
    ((A.height_cont.comp continuous_snd).sub ((A.normal_cont.comp continuous_snd).inner continuous_fst)))

theorem gap_eq {T : ℝ} (ht : 0 < T) (x : X) :
    A.gap T x = T * A.residual T⁻¹ x := by
  let f := fun i => ⟪A.u i,x⟫ - A.b i + T⁻¹ * A.F i x
  have hc : Continuous f := ((A.normal_cont.inner continuous_const).sub A.height_cont).add
    (continuous_const.mul (A.test_at x))
  have he (i : ι) : A.F i x - T * A.slack x i = T*f i := by
    unfold f slack
    rw [mul_add,mul_inv_cancel_left₀ ht.ne']
    ring
  apply le_antisymm
  · obtain ⟨i,hi⟩ := A.hit T x
    rw [hi,he]
    exact mul_le_mul_of_nonneg_left (le_csSup (isCompact_univ.bddAbove_image hc.continuousOn)
      (mem_image_of_mem f (mem_univ i))) ht.le
  obtain ⟨i,hi,hm⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hc.continuousOn
  have hh : A.residual T⁻¹ x = f i :=
    IsGreatest.csSup_eq ⟨mem_image_of_mem f hi,forall_mem_image.mpr fun _ h => hm h⟩
  rw [hh,← he]
  exact A.below _ _ _

theorem perturb_eq {T : ℝ} (ht : 0 < T) : A.perturb T⁻¹ = A.region T := by
  ext x
  change _ ≤ _ ↔ A.gap T x ≤ 0
  rw [A.gap_eq ht]
  exact ⟨mul_nonpos_of_nonneg_of_nonpos ht.le,fun h => nonpos_of_mul_nonpos_right h ht⟩

theorem mem_iff (T : ℝ) (x : X) :
    x ∈ A.region T ↔ ∀ i, A.F i x ≤ T * A.slack x i := by
  constructor
  · exact fun hx i => sub_nonpos.mp ((A.below _ _ _).trans hx)
  intro h
  obtain ⟨i,hi⟩ := A.hit T x
  exact hi.trans_le (sub_nonpos.mpr (h i))

theorem gap_convex (T : ℝ) : ConvexOn ℝ univ (A.gap T) := by
  refine ⟨convex_univ,?_⟩
  intro x _ y _ a b ha hb hab
  obtain ⟨i,hi⟩ := A.hit T (a • x+b • y)
  have h := (A.convex i).2 (mem_univ x) (mem_univ y) ha hb hab
  have h₁ := mul_le_mul_of_nonneg_left (A.below T x i) ha
  have h₂ := mul_le_mul_of_nonneg_left (A.below T y i) hb
  rw [hi]
  simp only [slack,inner_add_right,real_inner_smul_right,smul_eq_mul] at h h₁ h₂ ⊢
  linarith only [h,h₁,h₂,congrArg (fun z => T*A.b i*z) hab]

omit [Nonempty ι] in
theorem closed (T : ℝ) : IsClosed (A.region T) :=
  isClosed_le (A.gap_cont T) continuous_const

theorem convex_region (T : ℝ) : Convex ℝ (A.region T) := by
  intro x hx y hy a b ha hb hab
  have h := (A.gap_convex T).2 (mem_univ x) (mem_univ y) ha hb hab
  exact h.trans (add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha hx)
    (mul_nonpos_of_nonneg_of_nonpos hb hy))

end compact

end CutFamily

end Paper
end
