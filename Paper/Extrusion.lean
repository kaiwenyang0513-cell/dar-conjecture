module

public import Paper.IntervalSplit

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

/-! ## Segment addition and projections -/

def strip (e : X) (b : ℝ) := (fun s : ℝ => s • e) '' Icc (-b) b
def extrude (D : Set X) (e : X) (b : ℝ) := D + strip e b

omit [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]

section
omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]

theorem strip_zero (e : X) (hb : 0 ≤ b) : 0 ∈ strip e b :=
  ⟨0,⟨neg_nonpos.mpr hb,hb⟩,zero_smul ..⟩

theorem strip_eq (e : X) (hb : 0 < b) : strip e b = Zonoid.rod (b • e) := by
  ext z
  constructor
  · rintro ⟨s,hs,rfl⟩
    refine ⟨s/b,⟨(le_div_iff₀ hb).mpr ?_,(div_le_iff₀ hb).mpr ?_⟩,?_⟩
    · simpa using hs.1
    · simpa using hs.2
    simp only [smul_smul,div_mul_cancel₀ _ hb.ne']
  rintro ⟨s,hs,rfl⟩
  have ht := mul_le_mul_of_nonneg_right hs.1 hb.le
  have hu := mul_le_mul_of_nonneg_right hs.2 hb.le
  exact ⟨s*b,⟨by linarith,by linarith⟩,(smul_smul ..).symm⟩

theorem extrude_shape (hd : Window D) (e : X) (hb : 0 < b) : Window (extrude D e b) := by
  have hc := Zonoid.rod_rep (b • e)
  rw [← strip_eq e hb] at hc
  have hs : D ⊆ extrude D e b := fun x hx => ⟨x,hx,0,strip_zero e hb.le,add_zero _⟩
  have hz := interior_mono hs hd.zero
  exact ⟨⟨hd.compact.add hc.compact,hd.convex.add hc.convex,0,hz⟩,hz⟩

theorem extrude_expand (D : Set X) (e : X) (t b : ℝ) :
    expand (extrude D e b) t = extrude (expand D t) e b := add_right_comm _ _ _

theorem fiber_extrude (F : Frame X Y) (D : Set X) (e : X) (b : ℝ) (y : Y) :
    F.fiber e (extrude D e b) y = F.fiber e D y + Icc (-b) b := by
  ext s
  constructor
  · rintro ⟨x,hx,_,⟨t,ht,rfl⟩,he⟩
    refine ⟨s-t,?_,t,ht,sub_add_cancel _ _⟩
    change x + t • e = F.join e y s at he
    change F.join e y (s-t) ∈ D
    rw [Frame.join,sub_smul,← add_sub_assoc,← Frame.join,← he,add_sub_cancel_right]
    exact hx
  rintro ⟨r,hr,t,ht,rfl⟩
  change F.join e y (r+t) ∈ D + strip e b
  rw [Frame.join,add_smul,← add_assoc]
  exact add_mem_add hr (show t • e ∈ strip e b from ⟨t,ht,rfl⟩)

theorem smul_image (F : Frame X Y) (D : Set X) (b : ℝ) :
    F.proj '' (b • D) = b • (F.proj '' D) := by
  rw [← image_smul,← image_smul,image_image,image_image]
  simp only [map_smul]

end

theorem project_ball (F : Frame X Y) : F.proj '' ballRef X = ballRef Y := by
  have h : ht (F.proj '' ballRef X) = ht (ballRef Y) := by
    funext y
    rw [F.height,ball_height,ball_height,F.emb.norm_map]
  have hi := represents_solid (F.window ball_window).toSolid
  rw [h] at hi
  exact hi.unique (represents_solid ball_window.toSolid)

theorem project_expand (F : Frame X Y) (D : Set X) (t : ℝ) :
    F.proj '' expand D t = expand (F.proj '' D) t := by
  rw [expand,expand,image_add,smul_image,project_ball]

theorem interval_ne (he : F.Normal e) (hr : mY+1 = d) {y : Y} (hy : y ∈ F.proj '' D) :
    (F.fiber e D y).Nonempty := by
  obtain ⟨x,hx,rfl⟩ := hy
  exact ⟨⟪e,x⟫,show F.join e (F.proj x) ⟪e,x⟫ ∈ D from (he.decompose hr x).symm ▸ hx⟩

end Exterior

end Paper
end
