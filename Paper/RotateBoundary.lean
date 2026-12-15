module

public import Paper.Loss
public import Paper.Parameters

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

/-! ## Cyclic invariance of the surface integral -/

namespace Motion
variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
    (e : X ≃ₗᵢ[ℝ] Y)

section linear
omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]

theorem normals (D : Set X) : e '' sectionOf D = sectionOf (e '' D) := by
  apply Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    exact (John.rotated_height e D x).trans hx
  intro y
  obtain ⟨x,rfl⟩ := e.surjective y
  exact fun hy => ⟨x,(John.rotated_height e D x).symm.trans hy,rfl⟩

theorem project (D : Set X) (x : X) :
    Radial.project (e '' D) (e x) = e (Radial.project D x) := by
  unfold Radial.project Radial.rate
  rw [← normals,John.rotated_height,map_smul]

end linear

theorem normal (M : Normals volume D (ballRef X)) (N : Normals volume (e '' D) (ballRef Y)) :
    ∀ᵐ x ∂volume, N.dir (e x) = e (M.dir x) := by
  filter_upwards [M.normal,e.measurePreserving.quasiMeasurePreserving.ae N.normal] with x hx hy
  have hu : e (M.dir x) ∈ sectionOf (ballRef Y) :=
    (ball_height _).trans ((e.norm_map _).trans (dir_unit M x))
  symm
  apply (hy _ hu).mp
  rw [project,e.inner_map_map,John.rotated_height]
  exact (hx _ (M.unit x)).mpr rfl

theorem surface [Nontrivial X] [Nontrivial Y] (hd : Window D) (f : Y → Y → ℝ) :
    Paper.surface volume D (fun u x => f (e u) (e x)) = Paper.surface volume (e '' D) f := by
  have he : Window (e '' D) := image_window e.toContinuousLinearEquiv hd.compact hd.convex hd.zero
  let M := unitNormals volume hd
  let N := unitNormals volume he
  rw [surface_eq M,surface_eq N]
  have hi := e.measurePreserving.setIntegral_image_emb
    e.toHomeomorph.toMeasurableEquiv.measurableEmbedding (liftTest N f) D
  refine Eq.trans ?_ hi.symm
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (normal e M N)] with x hx
  simp only [liftTest,jacobian,hx,John.rotated_height,project,e.toLinearEquiv.finrank_eq]

end Motion

namespace Rotation
variable {N : ℕ} [NeZero N] {U : Rotation X N}

section geometry
omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]

theorem Invariant.iff (h : U.Invariant D) (i : ZMod N) (x : X) :
    U.move i x ∈ D ↔ x ∈ D := by
  constructor
  · intro hx
    simpa only [← U.add,neg_add_cancel,U.zero] using h.mem (-i) hx
  exact h.mem i

theorem Invariant.interior (h : U.Invariant D) : U.Invariant (interior D) := by
  intro i
  exact ((U.move i).toHomeomorph.image_interior D).trans (congrArg _root_.interior (h i))

theorem Invariant.height (h : U.Invariant D) (i : ZMod N) (x : X) :
    ht D (U.move i x) = ht D x := by
  have he := John.rotated_height (U.move i) D x
  rwa [h i] at he

end geometry

variable [Nontrivial X]

theorem Invariant.surface (h : U.Invariant D) (hd : Window D) (f : X → X → ℝ)
    (i : ZMod N) :
    Paper.surface volume D (fun u x => f (U.move i u) (U.move i x)) =
      Paper.surface volume D f := by
  have he := Motion.surface (U.move i) hd f
  rwa [h i] at he

end Rotation

end Paper
end
