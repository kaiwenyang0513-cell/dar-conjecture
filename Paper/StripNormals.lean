module

public import Paper.StripVolume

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

/-! ## Normals on the two translated parts and along the new fibers -/

def Carries (D : Set X) (e : X) (b : ℝ) (f g : X → X → ℝ) :=
  ∀ x ∈ D, ∀ u : X, ‖u‖ = 1 → ∀ r ∈ Icc (-b) b, x+r • e ∈ face (extrude D e b) u →
    f u (x+r • e) = g u x

def Along (F : Frame X Y) (D : Set X) (e : X) (b : ℝ) (f : X → X → ℝ) (k : Y → Y → ℝ) :=
  ∀ x ∈ D, ∀ u : Y, ‖u‖ = 1 → F.proj x ∈ face (F.proj '' D) u →
    ∀ r ∈ Ioo (-b) b, f (F.emb u) (x+r • e) = k u (F.proj x)

omit [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]

section
omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]

theorem strip_mem (e : X) (hr : r ∈ Icc (-b) b) : r • e ∈ strip e b := ⟨r,hr,rfl⟩

theorem old_face (hd : Solid D) (he : Solid (extrude D e b))
    (hx : x ∈ D) (ht : r ∈ Icc (-b) b) (hy : x+r • e ∈ face (extrude D e b) u) :
    x ∈ face D u := by
  obtain ⟨w,hw,hh⟩ := hd.attains u
  have hm := he.le u (add_mem_add hw (strip_mem e ht))
  rw [← hy.2,inner_add_right,inner_add_right,hh] at hm
  exact ⟨hx,(hd.le u hx).antisymm (le_of_add_le_add_right hm)⟩

theorem vertical_zero (hd : Solid (extrude D e b)) (hx : x ∈ D) (ht : r ∈ Ioo (-b) b)
    (hy : x+r • e ∈ face (extrude D e b) u) : ⟪u,e⟫ = 0 := by
  have h₁ : -b ≤ b := ht.1.le.trans ht.2.le
  have h₂ := hd.le u (add_mem_add hx (strip_mem e (show b ∈ Icc (-b) b from ⟨h₁,le_rfl⟩)))
  have h₃ := hd.le u (add_mem_add hx (strip_mem e (show -b ∈ Icc (-b) b from ⟨le_rfl,h₁⟩)))
  rw [← hy.2,inner_add_right,inner_add_right,real_inner_smul_right,real_inner_smul_right] at h₂ h₃
  rcases lt_trichotomy ⟪u,e⟫ 0 with h|h|h
  · linarith [mul_lt_mul_of_neg_right ht.1 h]
  · exact h
  linarith [mul_lt_mul_of_pos_right ht.2 h]

theorem embedded_face (he : F.Normal e) (hd : Solid (F.proj '' D))
    (hv : Solid (extrude D e b)) {u : Y} (hx : x ∈ D)
    (hu : F.proj x ∈ face (F.proj '' D) u) (ht : r ∈ Icc (-b) b) :
    x+r • e ∈ face (extrude D e b) (F.emb u) := by
  have hi : x+r • e ∈ extrude D e b := add_mem_add hx (strip_mem e ht)
  refine ⟨hi,(hv.le _ hi).antisymm ?_⟩
  obtain ⟨_,⟨z,hz,_,⟨s,_,rfl⟩,rfl⟩,hs⟩ := hv.attains (F.emb u)
  have hh := hd.le u (mem_image_of_mem F.proj hz)
  simp only [inner_add_right,real_inner_smul_right,he.orthogonal,mul_zero,add_zero] at hs ⊢
  rwa [← hs,← F.adj,← F.adj,hu.2]

end

theorem regular_side (he : F.Normal e) (hr : mY+1 = d) (hd : Window D)
    (hb : 0 < b) {u : Y} (hx : x ∈ D) (hu : Regular (F.proj '' D) (F.proj x) u)
    (ht : r ∈ Ioo (-b) b) : Regular (extrude D e b) (x+r • e) (F.emb u) := by
  have hm := (extrude_shape hd e hb).toSolid
  have hs := Ioo_subset_Icc_self ht
  refine ⟨embedded_face he (F.window hd).toSolid hm hx hu.1 hs,
    (F.emb.norm_map _).trans hu.2.1,fun v hv h => ?_⟩
  have hi := vertical_zero hm hx ht h
  have heq : F.emb (F.proj v) = v := by
    have hh := he.decompose hr v
    rwa [Frame.join,real_inner_comm,hi,zero_smul,add_zero] at hh
  have hv' : ‖F.proj v‖ = 1 := by rw [← F.emb.norm_map,heq,hv]
  have hh' : F.proj x ∈ face (F.proj '' D) (F.proj v) := by
    rw [F.face_image,heq]
    exact mem_image_of_mem _ (old_face hd.toSolid hm hx hs h)
  rw [← heq,hu.2.2 _ hv' hh']

end Exterior

end Paper
end
