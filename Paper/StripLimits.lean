module

public import Paper.StripNormals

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

open WithLp
variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
local notation "mY" => Module.finrank ℝ Y

variable {F : Frame X Y} {e : X} {b r : ℝ}

variable {a : X → ℝ} {f g : X → X → ℝ} {k : Y → Y → ℝ}

section
omit [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]

theorem regular_end [Nontrivial X] (hd : Window D) (hb : 0 < b) (hx : Regular D x u)
    (ht : r ∈ Icc (-b) b) (hy : x + r • e ∈ frontier (extrude D e b)) :
    Regular (extrude D e b) (x+r • e) u := by
  have hh := extrude_shape hd e hb
  have hu (w : X) (hw : ‖w‖ = 1) (h : x+r • e ∈ face (extrude D e b) w) : w = u :=
    hx.2.2 w hw (old_face hd.toSolid hh.toSolid hx.1.1 ht h)
  obtain ⟨w,hw,h⟩ := Gauge.exposed hh hy
  exact ⟨hu w hw h ▸ h,hx.2.1,hu⟩

theorem trace_end [Nontrivial X] (hd : Window D) (hb : 0 < b) (hx : Regular D x u)
    (h : Trace (extrude D e b) a f) (hg : Carries D e b f g) (ht : r ∈ Icc (-b) b)
    {S : Set ℝ} (hs : S ∈ 𝓝 (g u x)) :
    ∀ᶠ y in 𝓝 x, y+r • e ∉ extrude D e b → a (y+r • e) ∈ S := by
  have hc : Continuous (fun y => y + r • e) := continuous_id.add continuous_const
  by_cases hh : x+r • e ∈ interior (extrude D e b)
  · filter_upwards [(hc.tendsto x).eventually (mem_interior_iff_mem_nhds.mp hh)] with y hy
    exact fun hm => (hm hy).elim
  have hy : x+r • e ∈ frontier (extrude D e b) :=
    ⟨subset_closure (add_mem_add hx.1.1 (strip_mem e ht)),hh⟩
  have hz := regular_end hd hb hx ht hy
  have ha := h _ _ hz
  rw [hg x hx.1.1 u hx.2.1 r ht hz.1] at ha
  have he : ∀ᶠ y in 𝓝[(extrude D e b)ᶜ] (x+r • e), a y ∈ S := ha hs
  exact (hc.tendsto x).eventually (eventually_nhdsWithin_iff.mp he)

theorem trace_send [Nontrivial X] (he : F.Normal e) (hr : mY+1 = d)
    (hd : Window D) (hb : 0 < b) (h : Trace (extrude D e b) a f) (hg : Carries D e b f g) :
    Trace D (fun y => a (send F e hd b y)) g := by
  intro x u hx S hS
  change ∀ᶠ y in 𝓝[Dᶜ] x, a (send F e hd b y) ∈ S
  have hs := neg_le_self hb.le
  have h₁ := trace_end hd hb hx h hg (show b ∈ Icc (-b) b from ⟨hs,le_rfl⟩) hS
  have h₂ := trace_end hd hb hx h hg (show -b ∈ Icc (-b) b from ⟨le_rfl,hs⟩) hS
  filter_upwards [self_mem_nhdsWithin,(h₁.and h₂).filter_mono nhdsWithin_le_nhds] with y hy hh
  have ho := send_out he hr hd b hy
  unfold send at ho ⊢
  by_cases hy' : center F e hd (F.proj y) < ⟪e,y⟫
  · rw [ite_eq_left hy'] at ho ⊢
    exact hh.1 ho
  rw [ite_eq_right hy'] at ho ⊢
  exact hh.2 ho

theorem anchor_limit [Nontrivial Y] (he : F.Normal e) (hr : mY+1 = d)
    (hd : Window D) (h : F.Lifts D) {y : Y} (hy : y ∈ frontier (F.proj '' D)) :
    Tendsto (anchor F e hd) (𝓝[(F.proj '' D)ᶜ] y) (𝓝 (F.record D 0 y)) := by
  have hP := F.window hd
  have hy' := (frontier_subset_closure.trans_eq hP.compact.isClosed.closure_eq) hy
  have hp : Tendsto (foot hP.toSolid) (𝓝[(F.proj '' D)ᶜ] y) (𝓝[frontier (F.proj '' D)] y) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have hh := (foot_continuous hP.toSolid).continuousWithinAt (x:=y) (s:=(F.proj '' D)ᶜ)
      rwa [ContinuousWithinAt,inside hP.toSolid hy'] at hh
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact foot_boundary hP.toSolid hz
  have hc := (h.identifies hd).continuous hd.compact
    (show IsCompact (0:Set X) from isCompact_singleton)
  rw [F.observed_zero] at hc
  have ht := (hc y hy).tendsto.comp hp
  have hk : Tendsto (fun z => center F e hd z) (𝓝[(F.proj '' D)ᶜ] y)
      (𝓝 ⟪e,F.record D 0 y⟫) := by
    refine ((tendsto_const_nhds (x:=e)).inner (𝕜:=ℝ) ht).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    let q := foot hP.toSolid z
    have hq : q ∈ frontier (F.proj '' D) := foot_boundary hP.toSolid hz
    have hh := h.unique hd hq
    have hi := hh.unique (F.record_zero_spec hP.compact hq)
      (show F.join e q (center F e hd z) ∈ D ∧ F.proj (F.join e q (center F e hd z)) = q
        from ⟨(center_greatest he hr hd _).1,he.first _ _⟩)
    exact (congrArg (fun x => ⟪e,x⟫) hi).trans (he.last _ _)
  have h₀ := he.decompose hr (F.record D 0 y)
  rw [(F.record_zero_spec hP.compact hy).2] at h₀
  have ha := (F.emb.continuous.continuousWithinAt (x:=y)
    (s:=(F.proj '' D)ᶜ)).tendsto.add (hk.smul_const e)
  exact h₀ ▸ (show Tendsto (anchor F e hd) (𝓝[(F.proj '' D)ᶜ] y)
    (𝓝 (F.join e y ⟪e,F.record D 0 y⟫)) from ha)

end

end Exterior

end Paper
end
