module

public import Paper.InitialRecords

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

namespace Exterior
variable {x y u v : X} {t T : ℝ}

/-! ## First variation of an outer parallel volume

A bounded measurable weight need only have a limit from the outside at
each regular point. This allows the translated patches and the new side
of a segment sum to be measured with their actual positions.
-/

def expand (D : Set X) (t : ℝ) := D + t • ballRef X
def layer (D : Set X) (t : ℝ) := expand D t \ D

def Regular (D : Set X) (x u : X) :=
  x ∈ face D u ∧ ‖u‖ = 1 ∧ ∀ v : X, ‖v‖ = 1 → x ∈ face D v → v = u

def Trace (D : Set X) (a : X → ℝ) (f : X → X → ℝ) :=
  ∀ x u, Regular D x u → Tendsto a (𝓝[Dᶜ] x) (𝓝 (f u x))

def outer (X : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X] : Test X :=
  Test.direction (fun _ => -1) continuous_const

section
omit [MeasurableSpace X] [BorelSpace X]

omit [FiniteDimensional ℝ X] in
theorem Regular.boundary (h : Regular D x u) (hd : Solid D) : x ∈ frontier D :=
  Gauge.boundary hd h.1 (norm_ne_zero_iff.mp (h.2.1.trans_ne one_ne_zero))

omit [FiniteDimensional ℝ X] in
theorem subset (D : Set X) (t : ℝ) : D ⊆ expand D t := by
  intro x hx
  exact mem_add.mpr ⟨x,hx,0,mem_smul_set.mpr ⟨0,mem_closedBall_self zero_le_one,smul_zero _⟩,add_zero _⟩

theorem shape (hd : Window D) (ht : 0 < t) : Window (expand D t) :=
  hd.add (ball_window.smul ht)

theorem height (hd : Window D) (ht₀ : 0 < t) (u : X) :
    ht (expand D t) u = ht D u + t * ‖u‖ := by
  rw [expand,height_sum hd.toSolid (ball_window.smul ht₀).toSolid,
    Face.height_scale ball_window.toSolid ht₀.le,ball_height]

variable [Nontrivial X]

theorem outer_eq (hd : Window D) (ht : 0 < t) : ((outer X).cut hd).perturb t = expand D t := by
  ext x
  rw [Test.cut_iff,Frame.all_heights (shape hd ht)]
  refine forall_congr' fun u => forall_congr' fun hu => ?_
  rw [height hd ht u,hu]
  change ⟪u,x⟫ + t*(-1) ≤ _ ↔ _
  rw [mul_neg_one,mul_one,← sub_eq_add_neg,sub_le_iff_le_add]

theorem outside_ray (hd : Window D) {s : ℝ} (hs : s < 0) (hx : x ≠ 0) :
    Tendsto (fun T => inward d T s • project D x) atTop (𝓝[Dᶜ] (project D x)) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_,?_⟩
  · simpa only [one_smul] using (inward_tendsto d s).smul_const (project D x)
  filter_upwards [eventually_gt_atTop (0:ℝ)] with T ht
  exact fun h => hs.not_ge (by
    have hh := (coordinate_nn hd ht _).mpr h
    rwa [coordinate_at hd ht (hs.trans ht).le hx] at hh)

omit [Nontrivial X] in
theorem of_cut (hd : Window D) (h : ((outer X).cut hd).Regular x u) : Regular D x u := by
  rw [CutFamily.Regular,Test.body] at h
  exact ⟨⟨h.1,h.2.2.1⟩,h.2.1,fun v hv hh => h.2.2.2 v hv hh.2⟩

theorem trace (hd : Window D) {a : X → ℝ} {f : X → X → ℝ}
    (h : Trace D a f) : ((outer X).cut hd).RayTrace a change f := by
  let A := (outer X).cut hd
  intro x u hx s hn
  have hp := of_cut hd hx
  have he := (outer X).speed hd hx
  have hz : x ≠ 0 := by
    intro hh
    have hm := hp.1.2
    rw [hh,project,smul_zero,inner_zero_right] at hm
    exact (ht_pos hd (norm_ne_zero_iff.mp (hp.2.1.trans_ne one_ne_zero))).ne hm
  have hlim := hx.inward_limit ((outer X).base hd) s
  rcases lt_or_ge s 0 with hs|hs
  · have hw := h _ _ hp
    rw [Test.body] at hw
    have hi := hw.comp (outside_ray hd hs hz)
    rw [← (outer X).body hd] at hi
    exact hi.mul ((change_mode.cont _ _ hn).tendsto.comp hlim)
  have hh : A.speed (project A.body x) - ht A.body u / d * s < 0 := by
    have h₁ : 0 ≤ ht A.body u / d * s :=
      mul_nonneg (div_nonneg (ht_nonneg ((outer X).base hd) _) (Nat.cast_nonneg _)) hs
    have h₂ : A.speed (project A.body x) = -1 := he
    linarith
  rw [change,step_one hs,step_one (neg_nonneg.mpr hh.le),sub_self,mul_zero]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hlim.eventually (gt_mem_nhds hh)] with T hT
  simp only [rayFn,change,step_one hs,step_one (neg_nonneg.mpr (le_of_lt hT)),sub_self,mul_zero]

end

end Exterior

end Paper
end
