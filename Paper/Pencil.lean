module

public import Paper.Determination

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

/-! ## The affine family of support functions in the proof of Theorem C -/

open ConvexVol.Pencil

structure Pencil (X : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X] where
  f : X → ℝ
  g : X → ℝ
  f_nonneg : ∀ u, 0 ≤ f u
  g_nonneg : ∀ u, 0 ≤ g u
  f_cont : Continuous f
  g_cont : Continuous g
  f_hom : Hom f
  g_hom : Hom g
  ref : Set X
  base : Window ref
  height : ∀ u, ht ref u = g u + f u
  determines : ∀ x, (∀ u, ‖u‖ = 1 → f u = 0 ∨ g u = 0 → ⟪u,x⟫ ≤ ht ref u) → x ∈ ref

namespace Pencil

def line (A : Pencil X) (t : ℝ) (u : X) := A.g u + t*A.f u
def body (A : Pencil X) (t : ℝ) := window (A.line t)
def Good (A : Pencil X) (t : ℝ) := 0 < t ∧ subadd (A.line t)
def domain (A : Pencil X) := {t | A.Good t}
def Γ₀ (A : Pencil X) := {u | ‖u‖ = 1 ∧ A.f u = 0}
def Γ₁ (A : Pencil X) := {u | ‖u‖ = 1 ∧ A.g u = 0}

variable {A : Pencil X} {a b : ℝ}
omit [MeasurableSpace X] [BorelSpace X]

section
omit [FiniteDimensional ℝ X]

theorem one (A : Pencil X) : A.line 1 = ht A.ref := by
  ext u
  rw [A.height,line,one_mul]

theorem at_one (A : Pencil X) : A.Good 1 :=
  ⟨zero_lt_one,by rw [A.one];exact A.base.subadd⟩

theorem line_cont (A : Pencil X) (t : ℝ) : Continuous (A.line t) :=
  A.g_cont.add (continuous_const.mul A.f_cont)

theorem hom (A : Pencil X) (t : ℝ) : Hom (A.line t) := by
  intro c hc u
  rw [line,line,A.g_hom c hc,A.f_hom c hc]
  ring

theorem line_pos (A : Pencil X) (ht : 0 < t) {u : X} (hu : u ≠ 0) : 0 < A.line t u := by
  have h := ht_pos A.base hu
  rw [A.height] at h
  unfold line
  rcases (A.f_nonneg u).eq_or_lt with he | he
  · simpa only [← he,mul_zero,add_zero] using h
  exact add_pos_of_nonneg_of_pos (A.g_nonneg _) (mul_pos ht he)

theorem level_cont (A : Pencil X) (u : X) : Continuous (fun t => A.line t u) :=
  continuous_const.add (continuous_id.mul continuous_const)

theorem interpolate (A : Pencil X) (a b t : ℝ) (u : X) :
    A.line ((1-t)*a+t*b) u = (1-t)*A.line a u + t*A.line b u := by
  unfold line
  ring

theorem interval (ha : A.Good a) (hb : A.Good b) (ht : t ∈ Icc a b) : A.Good t := by
  refine ⟨ha.1.trans_le ht.1,fun u v => ?_⟩
  have h₁ := ha.2 u v
  have h₂ := hb.2 u v
  simp only [line] at h₁ h₂ ⊢
  by_cases h : A.f u + A.f v ≤ A.f (u+v)
  · linarith only [h₂,mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr h)]
  linarith only [h₁,mul_nonneg (sub_nonneg.mpr ht.1) (sub_nonneg.mpr (le_of_not_ge h))]

theorem relatively_closed (A : Pencil X) :
    IsClosed {t | subadd (A.line t)} := by
  simp only [subadd,ofPred_forall]
  exact isClosed_iInter fun u => isClosed_iInter fun v =>
    isClosed_le (A.level_cont _) ((A.level_cont _).add (A.level_cont _))

end

theorem Good.rep (h : A.Good t) : Represents (A.body t) (A.line t) :=
  represent (A.line_cont _) (A.hom _) h.2

theorem Good.window (h : A.Good t) : Window (A.body t) := by
  have hh := h.rep
  have hs : min 1 t • A.ref ⊆ A.body t := by
    rintro _ ⟨x,hx,rfl⟩ u
    rw [real_inner_smul_right]
    refine (mul_le_mul_of_nonneg_left (A.base.le _ hx) (le_min zero_le_one h.1.le)).trans ?_
    rw [A.height,mul_add,line]
    exact add_le_add (mul_le_of_le_one_left (A.g_nonneg u) (min_le_left _ _))
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (A.f_nonneg u))
  have hz := interior_mono hs (A.base.smul (lt_min zero_lt_one h.1)).zero
  exact ⟨⟨hh.compact,hh.convex,0,hz⟩,hz⟩

theorem realizes (A : Pencil X) (ht₀ : 0 < t) (hd : Solid D) (he : A.line t = ht D) :
    A.Good t ∧ A.body t = D := by
  have hg : A.Good t := ⟨ht₀,by rw [he];exact hd.subadd⟩
  exact ⟨hg,hg.rep.unique (by rw [he];exact represents_solid hd)⟩

end Pencil

end Equality

end Paper
end
