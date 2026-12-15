module

public import Paper.StraightLineForms
public import Paper.FormCurrents

@[expose] public section

open MeasureTheory Set Filter Topology ConvexVol
open scoped Pointwise RealInnerProductSpace ENNReal symmDiff
noncomputable section
namespace Paper
open ConvexVol.Caps ConvexVol.Tilt ConvexVol.Sharp

namespace DeRham
open ContinuousAlternatingMap
open scoped ContDiff
variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {p k : ℕ} {S U : Set X} {x y z : X}

namespace Current
variable {A B : Current X p}

/-! ## Filling a reduced cycle without leaving its compact convex carrier -/

variable [FiniteDimensional ℝ X]

def fill (a : X) (A : Current X p) : Current X (p+1) := A.comp (contract a)

omit [FiniteDimensional ℝ X] in
theorem sub_const (A : Current X p) (f g : Smooth X p) (c : ℝ) (hg : A g = 0) :
    A (f - c • g) = A f := by
  have hh : A (c • g) = c • A g := A.map_smul c g
  rw [hg,smul_zero] at hh
  have hs : A (f - c • g) = A f - A (c • g) := by
    rw [← _root_.map_sub]
  exact hs.trans (by rw [hh,sub_zero])

theorem fill_boundary (h : A.Cycle) (a : X) (f : Smooth X p) :
    fill a A (exterior f) = A f := by
  change A (contract a (exterior f)) = _
  cases p with
  | zero =>
    change A (one X) = 0 at h
    rw [← poincare_zero]
    exact sub_const A f (one X) _ h
  | succ p =>
    change ∀ g : Smooth X p, A (exterior g) = 0 at h
    have he := congrArg A (poincare a f)
    rw [_root_.map_add,h,add_zero] at he
    exact he.symm

theorem fill_bound (h : A.BoundedOn S) (hs : IsCompact S) (hc : Convex ℝ S) (ha : x ∈ S) :
    (fill x A).BoundedOn S := by
  obtain ⟨M,hm,he⟩ := h
  obtain ⟨N,hn,hf⟩ := transit_bound (line_smooth x) hs p
  refine ⟨M*N,mul_nonneg hm hn,?_⟩
  intro f c h₁ h₂
  rw [mul_assoc]
  exact he _ _ (mul_nonneg hn h₁) (hf f c h₁
    (fun z hz t ht => h₂ _ (hc.add_smul_sub_mem ha hz ht)))

theorem fill_zero (x : X) : fill x (0 : Current X p) = 0 := rfl

end Current

end DeRham
end Paper
end
