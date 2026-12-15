module

public import Paper.OpenLayer
public import Paper.OptimizedVariation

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

/-! ## A single list of support inequalities with a test on the sphere -/

abbrev Directions (X : Type*) [NormedAddCommGroup X] := ↥(sphere (0:X) 1)

instance directionsNonempty (X : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [Nontrivial X] : Nonempty (Directions X) :=
  (show (sphere (0:X) 1).Nonempty from NormedSpace.sphere_nonempty.mpr zero_le_one).to_subtype

structure Test (X : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X] where
  val : X → X → ℝ
  cont : Continuous (fun p : Directions X × X => val p.1 p.2)
  convex : ∀ u, ‖u‖ = 1 → ConvexOn ℝ univ (val u)
  sign : ∀ u, ‖u‖ = 1 → (∀ x, 0 ≤ val u x) ∨ (∀ x, val u x = val u 0)

instance : CoeFun (Test X) (fun _ => X → X → ℝ) := ⟨Test.val⟩

namespace Test
variable {f g h : Test X}

def Nonneg (f : Test X) := ∀ u, ‖u‖ = 1 → ∀ x, 0 ≤ f u x

def Compatible (K L : Set X) (f g h : Test X) :=
  ∀ u, ‖u‖ = 1 → ∀ x ∈ K, ∀ y ∈ L, h u (x+y) ≤ f u x + g u y

def cut (f : Test X) (hd : Window D) : CutFamily X (Directions X) where
  u := Subtype.val
  b u := ht D u
  F u := f u
  unit u := mem_sphere_zero_iff_norm.mp u.property
  pos u := ht_pos hd (norm_pos_iff.mp
    (zero_lt_one.trans_eq (mem_sphere_zero_iff_norm.mp u.property).symm))
  normal_cont := continuous_subtype_val
  height_cont := hd.continuous.comp continuous_subtype_val
  test_cont := f.cont
  convex u := f.convex u (mem_sphere_zero_iff_norm.mp u.property)
  sign u := f.sign u (mem_sphere_zero_iff_norm.mp u.property)

section units
omit [MeasurableSpace X] [BorelSpace X]

omit [FiniteDimensional ℝ X] in
theorem eval_cont (f : Test X) {Y : Type*} [TopologicalSpace Y] {u x : Y → X}
    (hu : Continuous u) (hx : Continuous x) (hn : ∀ y, ‖u y‖ = 1) :
    Continuous (fun y => f (u y) (x y)) :=
  f.cont.comp ((hu.subtype_mk fun y => mem_sphere_zero_iff_norm.mpr (hn y)).prodMk hx)

omit [FiniteDimensional ℝ X] in
theorem bound (f : Test X) (hd : IsCompact D) [CompactSpace (Directions X)] :
    ∃ M, ∀ u, ‖u‖ = 1 → ∀ x ∈ D, ‖f u x‖ ≤ M := by
  obtain ⟨M,hM⟩ := (isCompact_univ.prod hd).exists_bound_of_continuousOn f.cont.continuousOn
  exact ⟨M,fun u hu x hx => hM (⟨u,mem_sphere_zero_iff_norm.mpr hu⟩,x) ⟨mem_univ _,hx⟩⟩

theorem body (f : Test X) (hd : Window D) : (f.cut hd).body = D := by
  apply Subset.antisymm
  · intro x hx
    rw [(represents_solid hd.toSolid).eq_window]
    intro u
    by_cases h : u = 0
    · rw [h,inner_zero_left,ht_zero hd.toSolid]
    let v := ‖u‖⁻¹ • u
    have hu := norm_pos_iff.mpr h
    have hv : ‖v‖ = 1 := norm_smul_inv_norm (𝕜:=ℝ) h
    have hie : ⟪v,x⟫ ≤ ht D v := hx ⟨v,mem_sphere_zero_iff_norm.mpr hv⟩
    have he : ‖u‖ • v = u := smul_inv_smul₀ hu.ne' _
    conv => lhs;rw [← he,real_inner_smul_left]
    conv => rhs;rw [← he,hd.hom hu.le]
    exact mul_le_mul_of_nonneg_left hie hu.le
  exact fun _ hx u => hd.le _ hx

theorem base (f : Test X) (hd : Window D) : Window (f.cut hd).body := by
  rwa [body]

variable [Nontrivial X]

theorem cut_iff (f : Test X) (hd : Window D) (t : ℝ) (x : X) :
    x ∈ (f.cut hd).perturb t ↔ ∀ u, ‖u‖ = 1 → ⟪u,x⟫ + t*f u x ≤ ht D u := by
  rw [CutFamily.perturb_iff]
  exact ⟨fun h u hu => h ⟨u,mem_sphere_zero_iff_norm.mpr hu⟩,
    fun h u => h u (mem_sphere_zero_iff_norm.mp u.property)⟩

theorem Nonneg.subset (hf : f.Nonneg) (hd : Window D) {t : ℝ} (ht : 0 ≤ t) :
    (f.cut hd).perturb t ⊆ D := by
  intro x hx
  have h : x ∈ (f.cut hd).body := by
    intro u
    have hu := mem_sphere_zero_iff_norm.mp u.property
    exact (le_add_of_nonneg_right (mul_nonneg ht (hf u hu x))).trans
      ((f.cut_iff hd t x).mp hx u hu)
  rwa [body] at h

theorem Compatible.inclusion (h₀ : Compatible K L f g h) (hk : Window K) (hl : Window L)
    (hf : f.Nonneg) (hg : g.Nonneg) {t : ℝ} (ht : 0 ≤ t) :
    (f.cut hk).perturb t + (g.cut hl).perturb t ⊆ (h.cut (hk.add hl)).perturb t := by
  rintro _ ⟨x,hx,y,hy,rfl⟩
  apply (h.cut_iff _ _ _).mpr
  intro u hu
  have h1 := (f.cut_iff _ _ _).mp hx u hu
  have h2 := (g.cut_iff _ _ _).mp hy u hu
  have h3 := mul_le_mul_of_nonneg_left (h₀ u hu x (hf.subset hk ht hx) y
    (hg.subset hl ht hy)) ht
  rw [height_sum hk.toSolid hl.toSolid,inner_add_right]
  linarith

theorem speed (f : Test X) (hd : Window D) {x w : X}
    (h : (f.cut hd).Regular x w) : (f.cut hd).speed x = f w x := by
  obtain ⟨i,hi,he⟩ := h.maximizer (f.base hd)
  rw [he,← (h.common (f.base hd) hi).1]
  rfl

end units

end Test

end Paper
end
