module

public import Paper.GeometricMean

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

open ConvexVol.Pencil
namespace Pencil
variable {A : Pencil X} {a b z q : ℝ} {x u : X}

/-! ## Logarithmic coordinates and the midpoint inequality -/

def onLog (A : Pencil X) (x : ℝ) := log (A.mass (exp x))

omit [MeasurableSpace X] [BorelSpace X] in
theorem sandwich (ha : A.Good a) (hb : A.Good b) :
    min 1 (b/a) • A.body a ⊆ A.body b ∧ A.body b ⊆ max 1 (b/a) • A.body a := by
  have hp := div_pos hb.1 ha.1
  constructor
  · apply by_height (ha.window.smul (lt_min zero_lt_one hp)).toSolid hb.window.toSolid
    intro u
    rw [Face.height_scale ha.window.toSolid (le_min zero_le_one hp.le),ha.rep.height,hb.rep.height,
      line,line,mul_add,← mul_assoc _ a]
    apply add_le_add (mul_le_of_le_one_left (A.g_nonneg u) (min_le_left _ _))
    exact mul_le_mul_of_nonneg_right ((le_div_iff₀ ha.1).mp (min_le_right _ _)) (A.f_nonneg _)
  apply by_height hb.window.toSolid (ha.window.smul (zero_lt_one.trans_le (le_max_left _ _))).toSolid
  intro u
  rw [Face.height_scale ha.window.toSolid (zero_le_one.trans (le_max_left _ _)),ha.rep.height,
    hb.rep.height,line,line,mul_add,← mul_assoc _ a]
  apply add_le_add (le_mul_of_one_le_left (A.g_nonneg u) (le_max_left _ _))
  exact mul_le_mul_of_nonneg_right ((div_le_iff₀ ha.1).mp (le_max_right _ _)) (A.f_nonneg _)

theorem mass_bound (ha : A.Good a) (hb : A.Good b) :
    min 1 (b/a)^d*A.mass a ≤ A.mass b ∧ A.mass b ≤ max 1 (b/a)^d*A.mass a := by
  obtain ⟨h₁,h₂⟩ := sandwich ha hb
  have hp := lt_min zero_lt_one (div_pos hb.1 ha.1)
  unfold mass
  rw [← Tilt.scale volume _ hp,← Tilt.scale volume _ (zero_lt_one.trans_le (le_max_left _ _))]
  exact ⟨Tilt.mono hb.window.compact h₁,Tilt.mono (ha.window.compact.smul _) h₂⟩

theorem mass_cont (A : Pencil X) : ContinuousOn A.mass A.domain := by
  intro a ha
  have h₀ := (show A.Good a from ha).1
  have ht : Tendsto (fun b => b/a) (𝓝[A.domain] a) (𝓝 1) := by
    have hh := (continuousWithinAt_id (s:=A.domain) (x:=a)).tendsto.div_const a
    rwa [id_eq,div_self h₀.ne'] at hh
  have hl := (((tendsto_const_nhds (x:=(1:ℝ))).min ht).pow d).mul_const (A.mass a)
  have hu := (((tendsto_const_nhds (x:=(1:ℝ))).max ht).pow d).mul_const (A.mass a)
  simp only [min_self,max_self,one_pow,one_mul] at hl hu
  have he : ∀ᶠ u in 𝓝[A.domain] a, A.Good u := self_mem_nhdsWithin
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
    (he.mono fun _ hb => (mass_bound ha hb).1)
    (he.mono fun _ hb => (mass_bound ha hb).2)

theorem log_cont {l r : ℝ} (hl : A.Good (exp l)) (hr : A.Good (exp r)) :
    ContinuousOn A.onLog (Icc l r) := by
  have he : MapsTo exp (Icc l r) A.domain := fun _ hx =>
    interval hl hr ⟨exp_le_exp.mpr hx.1,exp_le_exp.mpr hx.2⟩
  exact (A.mass_cont.comp continuous_exp.continuousOn he).log
    (fun x hx => (Good.pos (he hx)).ne')

theorem midpoint [Nontrivial X] (H : TheoremB) (h : 1 ∈ interior A.domain)
    {l r : ℝ} (hl : A.Good (exp l)) (hr : A.Good (exp r)) (hlt : l < r) :
    A.onLog l + A.onLog r ≤ 2*A.onLog ((l+r)/2) := by
  let q := exp ((l-r)/2)
  have hq : q ∈ Ioo (0:ℝ) 1 := ⟨exp_pos _,exp_lt_one_iff.mpr (by linarith)⟩
  have h₁ : exp l = q*exp ((l+r)/2) := by unfold q;rw [← exp_add];congr 1;ring
  have h₂ : exp ((l+r)/2) = q*exp r := by unfold q;rw [← exp_add];congr 1;ring
  have hm := geometric_bound H h hl hr hq h₁ h₂
  have hh := log_le_log (mul_pos hl.pos hr.pos) hm
  rw [log_mul hl.pos.ne' hr.pos.ne',log_pow,Nat.cast_ofNat] at hh
  exact hh

end Pencil

end Equality

end Paper
end
