module

public import Paper.Generators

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

namespace Generators
variable (G : Generators K L)
omit [MeasurableSpace X] [BorelSpace X]

/-! ## Linear support functions throughout the open sector -/

def inside (a b : ℝ) : Prop := 0 < a + G.η*b ∧ 0 < b + G.η*a

def body (a b : ℝ) := (a+G.η*b) • G.A + (b+G.η*a) • G.B

omit [FiniteDimensional ℝ X] in
theorem positive (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a+b) : G.inside a b := by
  rcases ha.eq_or_lt with he|ha
  · subst a
    simp only [zero_add] at hab
    exact ⟨by simpa using mul_pos G.range.1 hab,by simpa using hab⟩
  exact ⟨add_pos_of_pos_of_nonneg ha (mul_nonneg G.range.1.le hb),
    add_pos_of_nonneg_of_pos hb (mul_pos G.range.1 ha)⟩

omit [FiniteDimensional ℝ X] in
theorem window (h : G.inside a b) : Window (G.body a b) :=
  (G.left.smul h.1).add (G.right.smul h.2)

omit [FiniteDimensional ℝ X] in
theorem padded (h : G.inside a b) : ∃ r, Padded (G.body a b) r := by
  obtain ⟨r,hr⟩ := G.padded_left
  obtain ⟨s,hs⟩ := G.padded_right
  exact ⟨_,(hr.smul h.1).add_padded (hs.smul h.2)⟩

omit [FiniteDimensional ℝ X] in
theorem first_body : G.body 1 0 = K := by simpa [body] using G.first.symm

omit [FiniteDimensional ℝ X] in
theorem second_body : G.body 0 1 = L := by simpa [body,add_comm] using G.second.symm

omit [FiniteDimensional ℝ X] in
theorem actual (ha : 0 ≤ a) (hb : 0 ≤ b) :
    G.body a b = a • K + b • L := by
  have he := congrArg₂ (fun D E : Set X => a • D + b • E) G.first G.second
  refine Eq.trans ?_ he.symm
  rw [body,G.left.convex.add_smul ha (mul_nonneg G.range.1.le hb),
    G.right.convex.add_smul hb (mul_nonneg G.range.1.le ha),smul_add_sets,
    smul_add_sets,smul_smul,smul_smul,mul_comm a,mul_comm b]
  ac_rfl

omit [FiniteDimensional ℝ X] in
theorem support (h : G.inside a b) (u : X) :
    ht (G.body a b) u = a * ht K u + b * ht L u := by
  have h₁ : ht K u = ht G.A u + G.η * ht G.B u := by
    simpa only [← G.first,Face.height_scale G.right.toSolid G.range.1.le] using
      height_sum G.left.toSolid (G.right.smul G.range.1).toSolid u
  have h₂ : ht L u = ht G.B u + G.η * ht G.A u := by
    simpa only [← G.second,Face.height_scale G.left.toSolid G.range.1.le] using
      height_sum G.right.toSolid (G.left.smul G.range.1).toSolid u
  rw [body,height_sum (G.left.smul h.1).toSolid (G.right.smul h.2).toSolid,
    Face.height_scale G.left.toSolid h.1.le,Face.height_scale G.right.toSolid h.2.le,h₁,h₂]
  ring

omit [FiniteDimensional ℝ X] in
theorem exposed (h : G.inside a b) (u : X) : face (G.body a b) u =
    (a+G.η*b) • face G.A u + (b+G.η*a) • face G.B u := by
  rw [body,Face.sum (G.left.smul h.1).toSolid (G.right.smul h.2).toSolid,
    Face.scale G.left.toSolid h.1,Face.scale G.right.toSolid h.2]

end Generators

end Sections
end Paper
end
