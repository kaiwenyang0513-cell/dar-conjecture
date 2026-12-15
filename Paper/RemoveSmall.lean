module

public import Paper.Comparison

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

/-! ## Small subtractions in the two generating directions -/

theorem interior_sum {E : Type*} [NormedAddCommGroup E] {S T : Set E} {x y : E}
    (hx : x ∈ interior S) (hy : y ∈ T) : x+y ∈ interior (S+T) :=
  interior_maximal (add_subset_add interior_subset (Subset.refl _))
    isOpen_interior.add_right (add_mem_add hx hy)

omit [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X]

theorem remove_small (hk : Window K) (ha : 0 < a) (h : Summand K (a • L)) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∃ A, Window A ∧ K = A + t • L := by
  obtain ⟨C,hc,hv,⟨c,hc'⟩,he⟩ := h
  let f (t : ℝ) := (1-t/a)⁻¹ • (-(t/a) • c)
  have hf : ContinuousAt f 0 := by unfold f; fun_prop (disch := simp [ha.ne'])
  have hm : ∀ᶠ t in 𝓝[>] (0:ℝ), f t ∈ interior K :=
    mem_nhdsWithin_of_mem_nhds (hf.preimage_mem_nhds
      (isOpen_interior.mem_nhds (by simpa [f] using hk.zero)))
  filter_upwards [hm,Ioo_mem_nhdsGT ha] with t ht hta
  let z := t/a
  have hz : 0 < z := div_pos hta.1 ha
  have hl : 0 < 1-z := sub_pos.mpr ((div_lt_one ha).mpr hta.2)
  have ho : (0:X) ∈ interior ((1-z) • K + z • C) := by
    have h₁ : (1-z) • f t ∈ interior ((1-z) • K) := by
      rw [interior_smul₀ hl.ne']
      exact smul_mem_smul_set ht
    have h₂ := interior_sum h₁ (show z • c ∈ z • C from smul_mem_smul_set hc')
    change (1-z) • ((1-z)⁻¹ • (-z • c)) + z • c ∈ _ at h₂
    rwa [smul_inv_smul₀ hl.ne',neg_smul,neg_add_cancel] at h₂
  refine ⟨(1-z) • K + z • C,⟨⟨(hk.compact.smul _).add (hc.smul _),
    (hk.convex.smul _).add (hv.smul _),⟨0,ho⟩⟩,ho⟩,?_⟩
  have hh : z • K = t • L + z • C := by
    rw [he,smul_add_sets,smul_smul,show z*a=t from div_mul_cancel₀ t ha.ne']
  rw [add_assoc,add_comm (z • C),← hh,← hk.convex.add_smul hl.le hz.le,sub_add_cancel,one_smul]

theorem remove_padded (hk : Window K) (hr : Window R) (hp : Padded R 1)
    (ha : 0 < a) (hb : 0 < b) (hα' : 0 < α) (h : Summand K (a • L)) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∃ A, Window A ∧ (∃ r, Padded A r) ∧
      K + b • R = A + t • (L + α • R) := by
  have hi : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < b-t*α :=
    mem_nhdsWithin_of_mem_nhds ((isOpen_lt continuous_const
      (show Continuous fun t : ℝ => b-t*α by fun_prop)).mem_nhds (by simpa using hb))
  filter_upwards [hi, remove_small hk ha h,eventually_mem_nhdsWithin] with t h₀ hA ht'
  obtain ⟨A,hA,he⟩ := hA
  have hα : 0 ≤ t*α := mul_nonneg (le_of_lt ht') hα'.le
  refine ⟨A + (b-t*α) • R,hA.add (hr.smul h₀),⟨_,(hp.smul h₀).add hA.toSolid⟩,?_⟩
  rw [he,smul_add_sets,smul_smul,add_add_add_comm A ((b-t*α) • R),
    ← hr.convex.add_smul h₀.le hα,sub_add_cancel]

end Sections
end Paper
end
