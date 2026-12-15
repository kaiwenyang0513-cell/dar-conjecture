module

public import Paper.FaceSections
public import Paper.OpenFaces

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

open DirectionsLemma
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {G : Generators K L} {π : X →L[ℝ] E} {F H : Set E}

omit [MeasurableSpace X] [BorelSpace X]

namespace Generators

/-! ## The open cone of section parameters at a fixed normal -/

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ E]
variable (G u π)

def closedFace (a b : ℝ) := π '' face (G.body a b) u

def region : Set (ℝ × ℝ × E) :=
  {p | G.inside p.1 p.2.1 ∧ p.2.2 ∈ interior (G.closedFace u π p.1 p.2.1)}

theorem formula (h : G.inside a b) :
    G.closedFace u π a b = (a+G.η*b) • (π '' face G.A u) + (b+G.η*a) • (π '' face G.B u) := by
  rw [closedFace,G.exposed h,Set.image_add,project_scale,project_scale]

theorem inside_add (h : G.inside a b) (g : G.inside α β) :
    G.inside (a+α) (b+β) := by
  unfold inside at *
  rw [mul_add,mul_add]
  constructor <;> linarith

theorem inside_smul (h : G.inside a b) (hr : 0 < r) :
    G.inside (r*a) (r*b) := by
  unfold inside
  rw [mul_left_comm G.η r,mul_left_comm G.η r,← mul_add,← mul_add]
  exact ⟨mul_pos hr h.1,mul_pos hr h.2⟩

theorem sum (h : G.inside a b) (g : G.inside α β) :
    G.closedFace u π (a+α) (b+β) = G.closedFace u π a b + G.closedFace u π α β := by
  have hf : Convex ℝ (π '' face G.A u) := (Face.convex G.left.convex u).linear_image π.toLinearMap
  have hh : Convex ℝ (π '' face G.B u) := (Face.convex G.right.convex u).linear_image π.toLinearMap
  rw [G.formula u π (G.inside_add h g),G.formula u π h,G.formula u π g,
    show a+α+G.η*(b+β) = (a+G.η*b)+(α+G.η*β) by ring,
    show b+β+G.η*(a+α) = (b+G.η*a)+(β+G.η*α) by ring,
    hf.add_smul h.1.le g.1.le,hh.add_smul h.2.le g.2.le,add_add_add_comm]

theorem scale (h : G.inside a b) (hr : 0 < r) :
    G.closedFace u π (r*a) (r*b) = r • G.closedFace u π a b := by
  rw [G.formula u π (G.inside_smul h hr),G.formula u π h,smul_add_sets,smul_smul,smul_smul,
    mul_left_comm G.η r,mul_left_comm G.η r,← mul_add,← mul_add]

theorem isOpen : IsOpen (G.region u π) := by
  have he : G.region u π = {x : ℝ × ℝ × E | (0 < x.1+G.η*x.2.1 ∧ 0 < x.2.1+G.η*x.1) ∧
      x.2.2 ∈ interior ((x.1+G.η*x.2.1) • (π '' face G.A u) +
        (x.2.1+G.η*x.1) • (π '' face G.B u))} := by
    ext x
    exact and_congr_right fun h => by rw [G.formula u π h]
  obtain ⟨x,hx,hx'⟩ := G.left.attains u
  obtain ⟨y,hy,hy'⟩ := G.right.attains u
  rw [he]
  exact open_sum (by fun_prop) (by fun_prop) (by fun_prop)
    ((Face.convex G.left.convex u).linear_image π.toLinearMap)
    ((Face.convex G.right.convex u).linear_image π.toLinearMap)
    ⟨_,mem_image_of_mem π (show x ∈ face G.A u from ⟨hx,hx'⟩)⟩
    ⟨_,mem_image_of_mem π (show y ∈ face G.B u from ⟨hy,hy'⟩)⟩

end Generators

end Sections
end Paper
end
