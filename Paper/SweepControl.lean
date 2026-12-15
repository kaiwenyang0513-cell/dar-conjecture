module

public import Paper.TimeSupports

@[expose] public section

open MeasureTheory Set Filter Topology ConvexVol
open scoped Pointwise RealInnerProductSpace ENNReal symmDiff
noncomputable section
namespace Paper
open ConvexVol.Caps ConvexVol.Tilt ConvexVol.Sharp

open ConvexVol.Radial Metric SupportSets CutFamily
open scoped ContDiff
open Sections Sections.SmoothBody Matrix Module
open scoped Matrix.Norms.Operator MatrixOrder

open Equality Sections.Windows
namespace Sweep
variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    {K L D : Set Y} {a b c d s t r T M : ℝ} {u v w x y z : Y}
    {P Z : ℕ → Set Y} {q : ℕ → Y} {τ : ℕ → ℝ}

/-! ## Uniform geometric bounds on the joint graphs -/

structure Control (K L : Set Y) (T a c M : ℝ) : Prop extends Tube K L T where
  ballPart : Padded K a
  speed_pos : 0 < c
  margin : Margin K L T c
  size_pos : 0 < M
  outerK : ∀ x ∈ K, ‖x‖ ≤ M
  outerL : ∀ x ∈ L, ‖x‖ ≤ M

theorem uniform (hP : Limit P K) (hZ : Limit Z L) (ht' : T ∈ Ioo (0:ℝ) 1)
    (ha : Transverse K L) (hp : ∀ i, Padded (P i) a) (hs : Separated K L T) :
    ∃ c M, 0 < c ∧ 0 < M ∧ ∀ᶠ i in atTop, Control (P i) (Z i) T a c M := by
  obtain ⟨c,hc,hm⟩ := margin_limit hP hZ ht'.2 hs
  obtain ⟨D,hD,h⟩ := hP.bounded
  obtain ⟨E,hE,h'⟩ := hZ.bounded
  obtain ⟨M,hM⟩ := (hD.union hE).exists_bound_of_continuousOn (continuous_id (X:=Y)).continuousOn
  have he : M ≤ |M| + 1 := (le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)
  refine ⟨c,|M|+1,hc,by positivity,?_⟩
  filter_upwards [hm,hP.transverse hZ ha] with i hi hu
  exact ⟨⟨hP.each i,hZ.each i,hu,⟨a,hp i⟩,ht'⟩,hp i,hc,hi,by positivity,
    fun x hx => (hM x (Or.inl (h i hx))).trans he,
    fun x hx => (hM x (Or.inr (h' i hx))).trans he⟩

theorem Tube.control (h : Tube K L T) (hs : Separated K L T) :
    ∃ a c M, Control K L T a c M := by
  obtain ⟨a,ha⟩ := h.rolling
  obtain ⟨c,M,_,_,he⟩ := uniform (constant h.first) (constant h.second)
    h.duration h.apart (fun _ => ha) hs
  exact ⟨a,c,M,he.exists.choose_spec⟩

namespace Tube
variable (h : Tube K L T)
include h
omit [FiniteDimensional ℝ Y]

theorem faces (ht' : t ∈ Ioo (0:ℝ) 1) (u : Y) :
    face (blend K L t) u = (1-t) • face K u + t • face L u := by
  rw [blend,Face.sum (h.first.smul (sub_pos.mpr ht'.2)).toSolid (h.second.smul ht'.1).toSolid,
    Face.scale h.first.toSolid (sub_pos.mpr ht'.2),Face.scale h.second.toSolid ht'.1]

theorem translate_face (ht' : t ∈ Ioo (0:ℝ) 1) (hy : y ∈ face (blend K L t) u) :
    ∃ x ∈ face K u, ∃ z ∈ face L u, y = (1-t) • x + t • z := by
  rw [h.faces ht'] at hy
  rcases hy with ⟨_,⟨x,hx,rfl⟩,_,⟨z,hz,rfl⟩,rfl⟩
  exact ⟨x,hx,z,hz,rfl⟩

theorem carry (hx : x ∈ face K u) (hz : z ∈ face L u) (ht' : t ∈ Ioo (0:ℝ) 1) :
    (1-t) • x + t • z ∈ face (blend K L t) u := by
  rw [h.faces ht']
  exact add_mem_add (smul_mem_smul_set hx) (smul_mem_smul_set hz)

end Tube

end Sweep
end Paper
end
