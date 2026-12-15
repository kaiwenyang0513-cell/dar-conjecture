module

public import Paper.ConeBounds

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

namespace Label
open Real Scalar
variable {s : ℝ} {m j : ℕ}

namespace Approximation
open Side TopologicalSpace Zonoid Exterior
open scoped ContDiff
variable {Z O : Set X} {a : ℝ} {x u : X} {w : X → ℝ}

variable [Nontrivial X] (A : Approximation s K L Z)
    {o : Side} {g : X → ℝ} {J : Set X}

/-! ## Almost every ray is simultaneously regular for this countable sequence -/

theorem jac_limit (hd : Window D) (hz : Window Z) (ha : 0 < a)
    (hx : x ≠ 0) (hr : Regular (D+a • Z) (project (D+a • Z) x) (dir (hd.add (hz.smul ha)) x))
    (h : ∀ i, Regular (D+a • A.body i) (project (D+a • A.body i) x)
      (dir (A.windows hd a i) x)) :
    Tendsto (fun i => jacobian (unitNormals volume (A.windows hd a i)) x) atTop
      (𝓝 (jacobian (unitNormals volume (hd.add (hz.smul ha))) x)) := by
  have hn := A.normal_limit hd hz ha hx hr h
  have hp := A.limit_project hd hz ha hx
  have ht := hn.inner (𝕜:=ℝ) hp
  have he := hr.1.2
  rw [he] at ht
  have h₀ := ht_pos (hd.add (hz.smul ha)) (norm_ne_zero_iff.mp (hr.2.1.trans_ne one_ne_zero))
  exact tendsto_const_nhds.div (ht.congr (fun i => (h i).1.2)) h₀.ne'

/-- Only rays meeting the prescribed part of the limiting body are kept.
This minorizes the marked integrals without asserting convergence on
the boundary of the open mark. -/
def kept (hd : Window D) (a : ℝ) (w g : X → ℝ) (J : Set X) (i : ℕ) :=
  (project (D+a • Z) ⁻¹' J).indicator (A.sample hd a w g i)

def finalTest (a : ℝ) (Z : Set X) (w g : X → ℝ) (J : Set X) (u : X) :=
  J.indicator (fun x => w u * g (x - a • Face.point Z u))

set_option maxHeartbeats 700000 in
theorem kept_limit (hd : Window D) (hz : Window Z) (ha : 0 < a)
    (hf : ∀ u : X, u ≠ 0 → DifferentiableAt ℝ (ht Z) u)
    (hw : Continuous w) (hg : Continuous g) (ho : IsOpen O)
    (hm : ∀ y z, z ∈ Z → y+a • z ∈ J → y ∈ O) :
    ∀ᵐ y, Tendsto (fun i => A.kept hd a w (O.indicator g) J i y) atTop
      (𝓝 (rayTest (hd.add (hz.smul ha)) (finalTest a Z w g J) y)) := by
  let hp := hd.add (hz.smul ha)
  let hi := A.windows hd a
  have hr := ae_all_iff.mpr (fun i => regular (hi i))
  have hn : ∀ᵐ y, y ≠ (0:X) := measure_eq_zero_iff_ae_notMem.mp (measure_singleton _)
  have he : ∀ᵐ y, ∀ᶠ i in atTop, y ∈ D+a • A.body i ↔ y ∈ D+a • Z :=
    Selection.membership (A.sums hd hz ha) (fun i => (hi i).toSolid)
  filter_upwards [hr,regular hp,hn,he] with y hy hy' hny hey
  by_cases hb : y ∈ D+a • Z
  · rw [rayTest,indicator_of_mem hb,liftTest,finalTest]
    by_cases hj : project (D+a • Z) y ∈ J
    · rw [indicator_of_mem hj]
      let u := dir hp y
      let p := project (D+a • Z) y
      have hv := A.normal_limit hd hz ha hny hy' hy
      have h₀ : u ≠ 0 := norm_ne_zero_iff.mp (hy'.2.1.trans_ne one_ne_zero)
      have ht := A.record_limit hd hz.toSolid ha (hf u h₀) hy'.2.1 hv
        (A.limit_project hd hz ha hny) (fun i => ⟨(hy i).2.1,(hy i).1⟩)
      have hmem : Face.point Z u ∈ Z := by
        obtain ⟨z,hz',he'⟩ := hz.attains u
        rw [Face.point_eq hz.toSolid (hf u h₀) ⟨hz',he'⟩,show ‖u‖ = 1 from hy'.2.1,one_smul]
        exact hz'
      have hx : p-a • Face.point Z u ∈ O :=
        hm _ _ hmem (by rw [sub_add_cancel];exact hj)
      have hl := (A.jac_limit hd hz ha hny hy' hy).mul
        ((hw.continuousAt.tendsto.comp hv).mul (hg.continuousAt.tendsto.comp ht))
      apply hl.congr'
      filter_upwards [ht.eventually (ho.mem_nhds hx),hey] with i hi' he'
      rw [kept,indicator_of_mem (mem_preimage.mpr hj),sample,rayTest,indicator_of_mem (he'.mpr hb),
        liftTest,indicator_of_mem hi']
      rfl
    rw [indicator_of_notMem hj,mul_zero]
    exact tendsto_const_nhds.congr (fun i => (indicator_of_notMem
      (show y ∉ project (D+a • Z) ⁻¹' J from hj) _).symm)
  rw [rayTest,indicator_of_notMem hb]
  apply tendsto_const_nhds.congr'
  filter_upwards [hey] with i he'
  by_cases hj : y ∈ project (D+a • Z) ⁻¹' J
  · rw [kept,indicator_of_mem hj,sample,rayTest,indicator_of_notMem (mt he'.mp hb)]
  rw [kept,indicator_of_notMem hj]

end Approximation

end Label

end Paper
end
