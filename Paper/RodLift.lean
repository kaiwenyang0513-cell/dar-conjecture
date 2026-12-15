module

public import Paper.SegmentArea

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

open DirectionsLemma Zonoid Exterior
variable {n : ℕ} {a : ℝ} {v : X}

/-! ## Keeping the lifting property when a generator is projected -/

section
omit [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]

theorem rod_zero (v : X) : 0 ∈ rod v := ⟨0,by simp,zero_smul ..⟩

theorem with_rod (hd : Window D) (v : X) : Window (D+rod v) := by
  have hz : (0:X) ∈ interior (D+rod v) := interior_mono
    (show D ⊆ D+rod v from fun x hx => ⟨x,hx,0,rod_zero v,add_zero _⟩) hd.zero
  exact ⟨⟨hd.compact.add (rod_rep v).compact,hd.convex.add (rod_rep v).convex,0,hz⟩,hz⟩

theorem add_rod (hd : Solid D) {x w u : X} (hx : x ∈ face D u) (hw : w ∈ rod v)
    (he : ⟪u,w⟫ = |⟪u,v⟫|) : x+w ∈ face (D+rod v) u := by
  refine ⟨add_mem_add hx.1 hw,?_⟩
  rw [inner_add_right,hx.2,he,((represents_solid hd).sum (rod_rep v)).height]

theorem Lifts.before (hd : Solid D) (h : F.Lifts (D+rod v)) : F.Lifts D := by
  intro u hu x hx y hy hh
  obtain ⟨w,hw,he⟩ := (rod_rep v).attains (F.emb u)
  exact add_right_cancel (h u hu (add_rod hd hx hw he) (add_rod hd hy hw he)
    (by rw [map_add,map_add,hh]))

/-- If projection removed an active segment direction, two decompositions
could cancel against a short part of that segment. -/
theorem descend_clear (hd : Solid D) (hp : Solid (F.proj '' D)) (hv : Clear D v)
    (h : F.Lifts (D+rod v)) : Clear (F.proj '' D) (F.proj v) := by
  intro u hu hm
  have ha := (small hp u hm).filter_mono (nhdsWithin_le_nhds (s:=Ioi 0))
  obtain ⟨t,ht,hh⟩ := (ha.and (Ioc_mem_nhdsGT (show (0:ℝ) < 1 by norm_num))).exists
  obtain ⟨x,hx,y,hy,he⟩ := Set.mem_sub.mp ht
  have he' : ⟪u,F.proj v⟫ = 0 := by
    apply (mul_left_cancel₀ hh.1.ne')
    rw [mul_zero,← real_inner_smul_right,← he,inner_sub_right,hx.2,hy.2,sub_self]
  rw [F.adj] at he'
  rw [F.face_image] at hx hy
  obtain ⟨p,hp',rfl⟩ := hx
  obtain ⟨q,hq',rfl⟩ := hy
  have h₁ := add_rod hd hp' (rod_zero v) (by rw [he',inner_zero_right,abs_zero])
  have hr : t • v ∈ rod v := ⟨t,⟨by linarith [hh.1],hh.2⟩,rfl⟩
  have h₂ := add_rod hd hq' hr (by rw [real_inner_smul_right,he',mul_zero,abs_zero])
  have heq := h u hu h₁ h₂ (by
    rw [map_add,map_add,map_zero,add_zero,map_smul,← he,add_sub_cancel])
  rw [add_zero] at heq
  have hs := DirectionsLemma.sub_mem hp' hq'
  rw [heq,add_sub_cancel_left] at hs
  exact hv.smul hh.1.ne' _ ((F.emb.norm_map u).trans hu) hs

theorem rod_image (F : Frame X Y) (v : X) : F.proj '' rod v = rod (F.proj v) := by
  simp only [rod,image_image,map_smul]

theorem rod_scale (v : X) (a : ℝ) : a • rod v = rod (a • v) := by
  rw [rod,← image_smul,image_image]
  simp only [rod,smul_comm a]

theorem poly_zero (V : Fin 0 → X) : poly V = 0 := by simp [poly]

theorem poly_step (V : Fin (n+1) → X) :
    poly V = poly (fun i => V i.succ) + rod (V 0) := by
  rw [poly,Fin.sum_univ_succ,add_comm]
  rfl

theorem observe_step (F : Frame X Y) (D : Set X) (a : ℝ) (V : Fin (n+1) → X) :
    F.observed D (a • poly V) =
      F.observed D (a • poly (fun i => V i.succ)) + rod (a • F.proj (V 0)) := by
  rw [poly_step,smul_add_sets,rod_scale,observed,← add_assoc,image_add,rod_image,map_smul]
  rfl

theorem poly_shape (hd : Window D) (a : ℝ) (V : Fin n → X) : Window (D+a • poly V) := by
  induction n with
  | zero => rwa [poly_zero,smul_zero,add_zero]
  | succ n ih =>
    rw [poly_step,smul_add_sets,rod_scale,← add_assoc]
    exact with_rod (ih _) _

end

end Frame

end Paper
end
