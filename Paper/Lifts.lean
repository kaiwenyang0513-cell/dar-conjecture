module

public import Paper.LiftDirections
public import Paper.Gauge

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

open DirectionsLemma
variable {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

/-! ## Unique lifts over the entire boundary and injectivity on face directions -/

def Lifts (F : Frame X Y) (D : Set X) :=
  ∀ u : Y, ‖u‖ = 1 → InjOn F.proj (face D (F.emb u))

def fullSpace (X : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X] : Frame X X where
  emb := LinearIsometry.id
  proj := LinearMap.id
  adj _ _ := rfl

def next (F : Frame X Y) (G : Frame Y Z) : Frame X Z where
  emb := F.emb.comp G.emb
  proj := G.proj.comp F.proj
  adj u x := (G.adj u (F.proj x)).trans (F.adj _ _)

section
omit [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]

section
omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]

theorem full_lifts (D : Set X) : (fullSpace X).Lifts D := fun _ _ _ _ _ _ h => h

theorem next_image (F : Frame X Y) (G : Frame Y Z) (D : Set X) :
    (F.next G).proj '' D = G.proj '' (F.proj '' D) := by rw [image_image];rfl

theorem face_image (F : Frame X Y) (u : Y) :
    face (F.proj '' D) u = F.proj '' face D (F.emb u) := by
  ext y
  constructor
  · rintro ⟨⟨x,hx,rfl⟩,he⟩
    rw [F.adj,F.height] at he
    exact ⟨x,⟨hx,he⟩,rfl⟩
  rintro ⟨x,hx,rfl⟩
  exact ⟨mem_image_of_mem _ hx.1,by rw [F.adj,F.height,hx.2]⟩

theorem lift_face (F : Frame X Y) {u : Y} {x : X} (hx : x ∈ D)
    (hy : F.proj x ∈ face (F.proj '' D) u) : x ∈ face D (F.emb u) :=
  ⟨hx,by rw [← F.adj,hy.2,F.height]⟩

theorem Lifts.next {G : Frame Y Z} (h : F.Lifts D) (g : G.Lifts (F.proj '' D)) :
    (F.next G).Lifts D := by
  intro u hu x hx y hy he
  apply h (G.emb u) ((G.emb.norm_map _).trans hu) hx hy
  apply g u hu _ _ he
  · rw [F.face_image]
    exact mem_image_of_mem _ hx
  rw [F.face_image]
  exact mem_image_of_mem _ hy

theorem Lifts.ker (h : F.Lifts D) (hd : Solid D) (u : Y) (hu : ‖u‖ = 1)
    {v : X} (hv : v ∈ tangent D (F.emb u)) (he : F.proj v = 0) : v = 0 := by
  obtain ⟨t,ht,hs⟩ := (((small hd (F.emb u) hv).filter_mono
    (nhdsWithin_le_nhds (s:=Ioi 0))).and self_mem_nhdsWithin).exists
  obtain ⟨x,hx,y,hy,hxy⟩ := Set.mem_sub.mp ht
  have hp : F.proj x = F.proj y := by
    rw [← sub_eq_zero,← map_sub,hxy,map_smul,he,smul_zero]
  have ht' : t • v = 0 := hxy.symm.trans (sub_eq_zero.mpr (h u hu hx hy hp))
  exact (smul_eq_zero.mp ht').resolve_left (ne_of_gt (show 0 < t from hs))

/-- A single linear inverse works for every label on this pair of faces. -/
theorem Lifts.inverse (h : F.Lifts D) (hd : Solid D) (u : Y) (hu : ‖u‖ = 1) :
    ∃ I : Y →ₗ[ℝ] X, ∀ v ∈ tangent D (F.emb u), I (F.proj v) = v := by
  let V := tangent D (F.emb u)
  let f := F.proj.domRestrict V
  have hf : LinearMap.ker f = ⊥ := LinearMap.ker_eq_bot'.mpr fun v hv =>
    Subtype.ext (h.ker hd u hu v.property hv)
  obtain ⟨g,hg⟩ := f.exists_leftInverse_of_injective hf
  refine ⟨V.subtype.comp g,fun v hv => ?_⟩
  exact congrArg Subtype.val (DFunLike.congr_fun hg (⟨v,hv⟩ : V))

end

theorem Lifts.unique [Nontrivial Y] (h : F.Lifts D) (hd : Window D) {y : Y}
    (hy : y ∈ frontier (F.proj '' D)) : ∃! x, x ∈ D ∧ F.proj x = y := by
  obtain ⟨u,hu,hh⟩ := Gauge.exposed (F.window hd) hy
  obtain ⟨x,hx,rfl⟩ := hh.1
  refine ⟨x,⟨hx,rfl⟩,?_⟩
  rintro z ⟨hz,he⟩
  exact h u hu (F.lift_face hz (he.symm ▸ hh)) (F.lift_face hx hh) he

theorem Normal.lifts (h : F.Normal e) (hr : mY+1 = d) (he : Clear D e) : F.Lifts D := by
  intro u hu x hx y hy hxy
  let t := ⟪e,x-y⟫
  have hh := h.decompose hr (x-y)
  rw [map_sub,hxy,sub_self,join,map_zero,zero_add] at hh
  rcases eq_or_ne t 0 with ht|ht
  · exact sub_eq_zero.mp (hh.symm.trans (by rw [show ⟪e,x-y⟫ = 0 from ht,zero_smul]))
  have hm : e ∈ tangent D (F.emb u) := by
    have hv := (tangent D (F.emb u)).smul_mem t⁻¹ (DirectionsLemma.sub_mem hx hy)
    rwa [← hh,inv_smul_smul₀ ht] at hv
  exact (he _ ((F.emb.norm_map _).trans hu) hm).elim

theorem drop (v : X) (hv : v ≠ 0) :
    let E := (ℝ ∙ v)ᗮ
    Module.finrank ℝ E + 1 = d ∧ (Frame.onto E).Normal (‖v‖⁻¹ • v) := by
  have hh := (ℝ ∙ v).finrank_add_finrank_orthogonal
  rw [finrank_span_singleton hv,add_comm] at hh
  refine ⟨hh,norm_smul_inv_norm (𝕜:=ℝ) hv,?_⟩
  change (ℝ ∙ v)ᗮ.orthogonalProjectionOnto _ = 0
  rw [Submodule.orthogonalProjectionOnto_eq_zero_iff,Submodule.orthogonal_orthogonal]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

end
theorem generic (hd : Window D) :
    ∀ᵐ v : X, (Frame.onto (ℝ ∙ v)ᗮ).Lifts D := by
  filter_upwards [almost_clear volume hd] with v hv
  rcases eq_or_ne v 0 with rfl|hn
  · intro u hu x hx y hy he
    exact (hv _ (((Frame.onto (ℝ ∙ (0:X))ᗮ).emb.norm_map u).trans hu)
      (Submodule.zero_mem _)).elim
  exact (drop v hn).2.lifts (drop v hn).1 (hv.smul (inv_ne_zero (norm_ne_zero_iff.mpr hn)))

omit [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
  [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] in
theorem Lifts.summands (h : F.Lifts (K+L)) (hk : Solid K) (hl : Solid L) :
    F.Lifts K ∧ F.Lifts L := by
  constructor
  · intro u hu x hx y hy he
    obtain ⟨z,hz,hh⟩ := hl.attains (F.emb u)
    have hm : z ∈ face L (F.emb u) := ⟨hz,hh⟩
    exact add_right_cancel (h u hu (Face.add_mem hk hl hx hm) (Face.add_mem hk hl hy hm)
      (by rw [map_add,map_add,he]))
  intro u hu x hx y hy he
  obtain ⟨z,hz,hh⟩ := hk.attains (F.emb u)
  have hm : z ∈ face K (F.emb u) := ⟨hz,hh⟩
  exact add_left_cancel (h u hu (Face.add_mem hk hl hm hx) (Face.add_mem hk hl hm hy)
    (by rw [map_add,map_add,he]))

end Frame

end Paper
end
