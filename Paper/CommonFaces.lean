module

public import Paper.ThinPatches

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

namespace DirectionsLemma

/-! ## Same-normal differences form a null set

We prove the particular consequence of the directions theorem used in
Lemma 4.1 by the preceding packing argument. It also applies to two
copies of the same body, as needed for the exceptional lines.
-/

theorem layer_bound (μ : Measure X) [μ.IsAddHaarMeasure] (hk : Window K) (hl : Window L)
    {t : ℝ} (ht : 0 < t) (hs : t < 1/2) :
    (1-t)^d * μ.real (differences K L) ≤
      8^d * (μ.real (K+L) - (1-2*t)^d * μ.real (K+L)) := by
  have h₁ : 0 < 1-t := by linarith
  have h₂ : 0 < 1-2*t := by linarith
  let D := K+L
  have hd : Window D := hk.add hl
  let T := (1-t) • differences K L
  let U := D \ ((1-2*t) • D)
  have ht' : μ T < ∞ :=
    ((differences_compact hk.toSolid hl.toSolid).smul _).measure_lt_top
  have hu : μ U < ∞ := measure_lt_top_mono sdiff_subset hd.compact.measure_lt_top
  let X₁ := fun z : ↥(paired K L) => (1-t) • z.val.1
  let X₂ := fun z : ↥(paired K L) => (1-t) • z.val.2
  let B := fun i => patch D (X₁ i + X₂ i)
  let C := fun i => enlarged D (X₁ i) (X₂ i)
  let p := fun i => X₁ i - X₂ i
  have sub (i j) : X₁ i + X₂ j ∈ D := by
    obtain ⟨_,_,hx,_⟩ := i.property
    obtain ⟨_,_,_,hy⟩ := j.property
    exact add_mem_add (shrink hk h₁.le (by linarith) (mem_smul_set.mpr ⟨_,hx.1,rfl⟩))
      (shrink hl h₁.le (by linarith) (mem_smul_set.mpr ⟨_,hy.1,rfl⟩))
  have hs' (i : ↥(paired K L)) : ∃ u, ‖u‖ = 1 ∧ i.val.1 + i.val.2 ∈ face D u := by
    obtain ⟨u,h,hx,hy⟩ := i.property
    exact ⟨u,h,Face.add_mem hk.toSolid hl.toSolid hx hy⟩
  have hb (i) : B i = patch D ((1-t) • (i.val.1 + i.val.2)) := by
    simp only [B,X₁,X₂,smul_add]
  obtain ⟨a,ha,hlow⟩ := uniform_lower μ hd ht (by linarith)
  have hlow' (i) : a ≤ μ.real (B i) := by
    obtain ⟨_,_,hx⟩ := hs' i
    rw [hb]
    exact hlow _ hx.1
  have hv : μ.real U = μ.real (K+L) - (1-2*t)^d * μ.real (K+L) := by
    rw [show U = _ from rfl,measureReal_sdiff (shrink hd h₂.le (by linarith))
      (hd.compact.smul _).measurableSet hd.compact.measure_lt_top.ne,scaled_volume μ _ h₂.le]
  rw [← scaled_volume μ _ h₁.le,← hv]
  refine packing μ T U B C p ha ht' hu (fun i => (patch_compact hd.toSolid _).measurableSet)
    (fun i => (enlarged_compact hd.toSolid _ _).measure_lt_top) hlow'
    (fun i => (enlarged_volume μ D (X₁ i) (X₂ i)).le) ?_ ?_ (by positivity)
  · rintro _ ⟨_,⟨z,hz,rfl⟩,rfl⟩
    let i : ↥(paired K L) := ⟨z,hz⟩
    refine ⟨i,by simp only [p,X₁,X₂,i,smul_sub],?_⟩
    obtain ⟨u,hu',hp⟩ := hs' i
    rw [hb]
    exact patch_thin hd hp (norm_ne_zero_iff.mp (hu'.trans_ne one_ne_zero)) ht hs
  exact fun i j h => cross hd.convex (sub j i) (sub i j) h

theorem null (μ : Measure X) [μ.IsAddHaarMeasure] (hk : Window K) (hl : Window L) :
    μ (differences K L) = 0 := by
  have hc := (differences_compact hk.toSolid hl.toSolid).measure_lt_top (μ:=μ)
  apply (measureReal_eq_zero_iff hc.ne).mp
  refine le_antisymm ?_ measureReal_nonneg
  let f (t : ℝ) := (1-t)^d * μ.real (differences K L)
  let g (t : ℝ) := 8^d * (μ.real (K+L) - (1-2*t)^d * μ.real (K+L))
  have hf : Continuous f := by unfold f;fun_prop
  have hg : Continuous g := by unfold g;fun_prop
  have h : f ≤ᶠ[𝓝[>] 0] g := by
    filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds (by norm_num : (0:ℝ) < 1/2)).filter_mono
      (nhdsWithin_le_nhds (s:=Ioi 0))] with t ht hh
    exact layer_bound μ hk hl ht hh
  simpa [f,g] using le_of_tendsto_of_tendsto (hf.continuousWithinAt (x:=0) (s:=Ioi 0))
    (hg.continuousWithinAt (x:=0) (s:=Ioi 0)) h

end DirectionsLemma

end Paper
end
