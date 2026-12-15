module

public import Paper.MovingGauges

@[expose] public section

open MeasureTheory Set Filter Topology ConvexVol
open scoped Pointwise RealInnerProductSpace ENNReal symmDiff
noncomputable section
namespace Paper
open ConvexVol.Caps ConvexVol.Tilt ConvexVol.Sharp

open ConvexVol.Radial Metric SupportSets CutFamily
open scoped ContDiff
namespace Sections
open TopologicalSpace RegularGauge
namespace Windows
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] {K L D : Set X} {u v x y : X} {s t r : ℝ}
variable {a b c d M C B η δ : ℝ} {z : X}

variable {A B₀ : ℕ → Set X} {w : ℕ → X} {k : ℕ → ℕ}

/-! ## Stability of transversality and convergence of the first derivatives -/

open Equality Label.Approximation
variable {q : ℕ → X} {s₀ : ℕ → ℝ}

omit [FiniteDimensional ℝ X] in
theorem Limit.on_face (h : Limit A D) (hu : Tendsto w atTop (𝓝 u))
    (hx : Tendsto q atTop (𝓝 x)) (hf : ∀ n, q n ∈ face (A n) (w n)) : x ∈ face D u :=
  Selection.limit_face (A:=fun i => packed (h.each i).toSolid) (P:=packed h.target.toSolid)
    h.near hx hu hf

theorem Limit.transverse (hk : Limit A K) (hl : Limit B₀ L) (ht : Transverse K L) :
    ∀ᶠ i in atTop, Transverse (A i) (B₀ i) := by
  by_contra hn
  obtain ⟨k,hk',hf⟩ := exists_seq_forall_of_frequently (not_eventually.mp hn)
  simp only [Transverse,not_forall,not_disjoint_iff] at hf
  choose w hw q hq hq' using hf
  obtain ⟨S,hS,ha⟩ := hk.bounded
  obtain ⟨⟨u,x⟩,⟨hu,_⟩,φ,hφ,h⟩ := ((isCompact_sphere (0:X) 1).prod hS).tendsto_subseq
    (x:=fun i => (w i,q i)) (fun i =>
      ⟨mem_sphere_zero_iff_norm.mpr (hw i),ha _ (hq i).1⟩)
  have hw' : Tendsto (w ∘ φ) atTop (𝓝 u) := (continuous_fst.tendsto (u,x)).comp h
  have hq₀ : Tendsto (q ∘ φ) atTop (𝓝 x) := (continuous_snd.tendsto (u,x)).comp h
  refine disjoint_left.mp (ht u (mem_sphere_zero_iff_norm.mp hu)) (show x ∈ face K u from ?_) ?_
  · exact (hk.subseq (hk'.comp hφ.tendsto_atTop)).on_face (w:=w ∘ φ) (q:=q ∘ φ)
      hw' hq₀ (fun i => hq (φ i))
  exact (hl.subseq (hk'.comp hφ.tendsto_atTop)).on_face (w:=w ∘ φ) (q:=q ∘ φ)
    hw' hq₀ (fun i => hq' (φ i))

theorem Limit.mixture (hk : Limit A K) (hl : Limit B₀ L) (hs : ∀ i, s₀ i ∈ Icc (0:ℝ) 1)
    (ht : Tendsto s₀ atTop (𝓝 t)) : Limit (fun i => blend (A i) (B₀ i) (s₀ i)) (blend K L t) := by
  have hm := isClosed_Icc.mem_of_tendsto ht (Eventually.of_forall hs)
  apply of_heights (fun i => blend_window (hk.each i) (hl.each i) (hs i))
    (blend_window hk.target hl.target hm)
  intro k h w hw y _ hy
  simp only [blend_height (hk.each _) (hl.each _) (hs _),blend_height hk.target hl.target hm]
  have hu := ht.comp h
  exact ((tendsto_const_nhds.sub hu).mul ((hk.subseq h).height hw hy)).add
    (hu.mul ((hl.subseq h).height hw hy))

variable [Nontrivial X]

theorem Limit.projected (h : Limit A D) (hv : Tendsto w atTop (𝓝 v)) (hn : v ≠ 0) :
    Tendsto (fun i => project (A i) (w i)) atTop (𝓝 (project D v)) :=
  ((h.gauge hv).inv₀ (rate_pos h.target hn).ne').smul hv

theorem Limit.normal (h : Limit A D) (hp : Padded D a) (hv : Tendsto w atTop (𝓝 v))
    (hw : ∀ i, w i ≠ 0) (hn : v ≠ 0) :
    Tendsto (fun i => Gauge.normal (A i) (w i)) atTop (𝓝 (Gauge.normal D v)) := by
  have he := Gauge.normal_spec h.target hn
  have hr : Exterior.Regular D (project D v) (Gauge.normal D v) :=
    ⟨he.2,he.1,fun _ hu hx => hp.unique h.target.toSolid hu he.1 hx he.2⟩
  exact Selection.normal_limit (A:=fun i => packed (h.each i).toSolid)
    (P:=packed h.target.toSolid) (u:=fun i => Gauge.normal (A i) (w i))
    h.near (h.projected hv hn) hr (fun i => Gauge.normal_spec (h.each i) (hw i))

theorem Limit.gradient (h : Limit A D) (hp : Padded D a) (hv : Tendsto w atTop (𝓝 v))
    (hw : ∀ i, w i ≠ 0) (hn : v ≠ 0) :
    Tendsto (fun i => Gauge.gradient (A i) (w i)) atTop (𝓝 (Gauge.gradient D v)) := by
  have hu := h.normal hp hv hw hn
  exact ((h.height (fun i => Gauge.unit (h.each i) (hw i)) hu).inv₀
    (ht_pos h.target (Gauge.normal_ne h.target hn)).ne').smul hu

end Windows
end Sections
end Paper
end
