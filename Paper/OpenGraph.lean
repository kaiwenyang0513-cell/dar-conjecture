module

public import Paper.Domination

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

open WithLp
variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
local notation "mY" => Module.finrank ℝ Y

namespace Frame
variable {F : Frame X Y} {e : X}

/-! ## Surface tests on the part above an open subset -/

variable [Nontrivial X]

theorem Normal.above (he : F.Normal e) (hr : mY+1 = d) (hd : Window D)
    {B : Set Y} (hb : IsOpen B) :
    surface volume D (fun u => (F.proj ⁻¹' B).indicator (fun _ => cosine e u)) =
      volume.real ((F.proj '' D) ∩ B) := by
  obtain ⟨χ,hc,hb',hz,ho⟩ := cutoffs hb
  have hF := F.proj.continuous_of_finiteDimensional
  let M := unitNormals volume hd
  let g (u : X) (_ : X) := cosine e u
  have hi : BoundaryInt M g := (segment e).integrable M
  have hχ := cutoff_limit M (O:=F.proj ⁻¹' B) (χ:=fun n y => χ n (F.proj y)) hi
    (fun n => (hc n).comp hF) (fun n _ => hb' n _) (fun n _ => hz n _) (fun _ => ho _)
  have hv := cutoff_volume (F.window hd).compact hb hc hb' hz ho (continuous_const (y:=(1:ℝ))) volume
  simp only [mul_one,setIntegral_const,smul_eq_mul] at hv
  rw [surface_eq M]
  refine tendsto_nhds_unique_of_eventuallyEq hχ hv (Eventually.of_forall fun n => ?_)
  have hh := he.upper hr hd (hc n)
  rw [surface_eq M] at hh
  exact hh

end Frame

theorem project_avoids (μ : Measure X) [μ.IsAddHaarMeasure] (hd : Window D)
    (hn : 2 ≤ d) (z : X) : ∀ᵐ y ∂μ, project D y ≠ z := by
  let E := Submodule.span ℝ ({z}:Set X)
  have he : E ≠ ⊤ := by
    have hi : Module.finrank ℝ E ≤ 1 := by
      simpa [E] using (finrank_span_le_card (R:=ℝ) ({z}:Set X))
    intro h
    rw [h,finrank_top] at hi
    omega
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp (μ.addHaar_submodule E he)] with y hy
  intro h
  exact hy (Submodule.mem_span_singleton.mpr ⟨rate D y,h ▸ reconstruct hd y⟩)

variable [Nontrivial X]

theorem surface_add (hd : Window D) {f g : X → X → ℝ}
    (hf : BoundaryInt (unitNormals μ hd) f) (hg : BoundaryInt (unitNormals μ hd) g) :
    surface μ D (fun u x => f u x + g u x) = surface μ D f + surface μ D g := by
  let N := unitNormals μ hd
  rw [surface_eq N,surface_eq N,surface_eq N,boundary,boundary,boundary]
  simp_rw [mul_add]
  exact integral_add hf hg

namespace Plane

def axis {u : X} (hu : ‖u‖ = 1) : Frame X ℝ where
  emb :=
    { toFun r := r • u
      map_add' a b := add_smul _ _ _
      map_smul' a b := mul_smul _ _ _
      norm_map' r := by change ‖r • u‖ = ‖r‖;rw [norm_smul,hu,mul_one] }
  proj := (innerSL ℝ u).toLinearMap
  adj r x := by
    change ⟪r,⟪u,x⟫⟫ = ⟪r • u,x⟫
    rw [real_inner_smul_left,Real.inner_apply]

def after (u z : X) := {x : X | ⟪u,z⟫ < ⟪u,x⟫}

def arc (u e z : X) (w : X) := (after u z).indicator (fun _ => Frame.cosine e w)

omit [Nontrivial X] [FiniteDimensional ℝ X] [BorelSpace X] [MeasurableSpace X] in
theorem open_after (u z : X) : IsOpen (after u z) :=
  isOpen_lt continuous_const (continuous_const.inner continuous_id)

theorem int_arc (hd : Window D) (u e z : X) :
    BoundaryInt (unitNormals volume hd) (arc u e z) :=
  restricted_integrable _ ((Frame.segment e).integrable _) (open_after _ _).measurableSet

theorem arc_identity (hd : Window D) (hn : d = 2) {u e z : X}
    (hu : ‖u‖ = 1) (he : ‖e‖ = 1) (ho : ⟪u,e⟫ = 0) (hz : z ∈ D) :
    surface volume D (arc u e z) = ht D u - ⟪u,z⟫ := by
  let F := axis hu
  have hm : F.Normal e := ⟨he,ho⟩
  have hr : Module.finrank ℝ ℝ + 1 = d := by rw [Module.finrank_self,hn]
  have h := hm.above hr hd (isOpen_Ioi (a:=⟪u,z⟫))
  have hi : F.proj '' D ∩ Ioi ⟪u,z⟫ = Ioc ⟪u,z⟫ (ht D u) := by
    obtain ⟨x,hx,hx'⟩ := hd.attains u
    have h0 : ⟪u,z⟫ ∈ F.proj '' D := ⟨z,hz,rfl⟩
    have h1 : ht D u ∈ F.proj '' D := ⟨x,hx,hx'⟩
    have hh := (F.window hd).convex.ordConnected.out h0 h1
    apply Subset.antisymm
    · rintro _ ⟨⟨y,hy,rfl⟩,hs⟩
      exact ⟨hs,hd.le _ hy⟩
    exact fun _ hs => ⟨hh ⟨hs.1.le,hs.2⟩,hs.1⟩
  rw [hi,Real.volume_real_Ioc_of_le (hd.le u hz)] at h
  exact h

end Plane

end Paper
end
