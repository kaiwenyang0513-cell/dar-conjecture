module

public import Paper.Symmetry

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

/-! ## Section 2. Brunn--Minkowski on fibers -/

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

def Fibers (F : Y → Set X) : Prop :=
  ∀ y z : Y, ∀ a b : ℝ, 0 < a → 0 < b → a+b=1 →
    a • F y + b • F z ⊆ F (a • y + b • z)

/-- The section volumes have a concave d-th root on their positive set. -/
theorem root_concave (μ : Measure X) [μ.IsAddHaarMeasure] (hd : d ≠ 0)
    {F : Y → Set X} (hf : Fibers F) (hc : ∀ y, IsCompact (F y)) :
    ConcaveOn ℝ {y | 0 < μ.real (F y)} (fun y => root d (μ.real (F y))) := by
  have h₁ : ∀ x y : Y, 0 < μ.real (F x) → 0 < μ.real (F y) →
      ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a+b=1 →
        a*root d (μ.real (F x)) + b*root d (μ.real (F y)) ≤
          root d (μ.real (F (a • x+b • y))) := by
    intro x y hx hy a b ha hb hab
    rcases ha.eq_or_lt with he|ha
    · rw [← he,zero_add] at hab
      rw [← he,hab,zero_mul,zero_add,one_mul,zero_smul,zero_add,one_smul]
    rcases hb.eq_or_lt with he|hb
    · rw [← he,add_zero] at hab
      rw [← he,hab,zero_mul,add_zero,one_mul,zero_smul,add_zero,one_smul]
    have ne (u : Y) (hu : 0 < μ.real (F u)) : (F u).Nonempty :=
      Set.nonempty_iff_ne_empty.mpr (fun he => by simp [he] at hu)
    have ht := Brunn.compact_bm μ hd ha hb (hc x) (hc y) (ne _ hx) (ne _ hy)
    rw [image_mix] at ht
    exact ht.trans (root_mono d measureReal_nonneg
      (measureReal_mono (hf x y a b ha hb hab) (hc _).measure_lt_top.ne))
  refine ⟨?_,fun {x} hx {y} hy {a b} ha hb hab => h₁ x y hx hy a b ha hb hab⟩
  intro x hx y hy a b ha hb hab
  have hh := h₁ x y hx hy a b ha hb hab
  have hx' := root_pos d (show 0 < μ.real (F x) from hx)
  have hy' := root_pos d (show 0 < μ.real (F y) from hy)
  have hp : 0 < root d (μ.real (F (a • x+b • y))) := by
    rcases ha.eq_or_lt with he|hlt
    · rw [← he,zero_add] at hab
      simp only [← he,hab,zero_smul,one_smul,zero_add]
      exact hy'
    exact (add_pos_of_pos_of_nonneg (mul_pos hlt hx') (mul_nonneg hb hy'.le)).trans_le hh
  apply lt_of_le_of_ne measureReal_nonneg
  intro he
  rw [← root_pow hd (measureReal_nonneg (μ:=μ) (s:=F _))] at he
  exact (pow_pos hp d).ne he

omit [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X] in
theorem intersection_fibers (hk : Convex ℝ K) (hl : Convex ℝ L) :
    Fibers (fun y : X => K ∩ (y +ᵥ L)) := by
  intro y z a b ha hb hab x hx
  obtain ⟨_,⟨u,hu,rfl⟩,_,⟨v,hv,rfl⟩,rfl⟩ := mem_add.mp hx
  refine ⟨hk hu.1 hv.1 ha.le hb.le hab,?_⟩
  obtain ⟨u',hu',eu⟩ := mem_vadd_set.mp hu.2
  obtain ⟨v',hv',ev⟩ := mem_vadd_set.mp hv.2
  refine mem_vadd_set.mpr ⟨_,hl hu' hv' ha.le hb.le hab,?_⟩
  simp only [← eu,← ev,vadd_eq_add,smul_add]
  abel

theorem overlap_concave (μ : Measure X) [μ.IsAddHaarMeasure] (hd : d ≠ 0)
    (hk : Solid K) (hl : Solid L) :
    ConcaveOn ℝ {v : X | 0 < μ.real (K ∩ (v +ᵥ L))}
      (fun v => root d (μ.real (K ∩ (v +ᵥ L)))) :=
  root_concave μ hd (intersection_fibers hk.convex hl.convex)
    (fun _ => hk.compact.inter (hl.compact.vadd _))

theorem Rotation.Invariant.maximal {N : ℕ} [NeZero N] {U : Rotation X N}
    (h : U.Invariant K) (g : U.Invariant L) (hd : d ≠ 0) (hk : Solid K) (hl : Solid L) :
    overlap volume K L = volume.real (K ∩ L) := by
  obtain ⟨z,hz⟩ := maximum volume hk hl
  obtain ⟨hp,_,_⟩ := overlap_limits volume hk.compact hl.compact hk.full hl.full
  have hc := (overlap_concave volume hd hk hl).convex_ge (root d (overlap volume K L))
  have ho := U.orbit_convex (x:=z) hc (fun i => by
    simp only [mem_ofPred_eq,h.overlap_image g,hz,and_iff_right hp,le_refl])
  have hn := ho.2
  simp only [zero_vadd] at hn
  exact (le_of_not_gt (fun hlt => (root_strict hd measureReal_nonneg hlt).not_ge hn)).antisymm
    (inter_le_overlap _ hk.compact _)

end Paper
end
