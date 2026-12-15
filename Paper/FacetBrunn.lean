module

public import Paper.AreaAtom
public import Paper.Lifts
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

open ConvexVol.Radial Metric SupportSets CutFamily Sections
namespace Area
variable [Nontrivial X] {u x y z : X} {t s a b c r : ℝ}

/-! ## Brunn–Minkowski at a single facet normal -/

variable {m : ℕ}

theorem atom_bm (hk : Window K) (hl : Window L)
    (hr : m + 1 = d) (hm : 0 < m) (hu : ‖u‖ = 1) :
    root m ((marginal K).real {u}) + root m ((marginal L).real {u}) ≤
      root m ((marginal (K+L)).real {u}) := by
  let Y := (ℝ ∙ u)ᗮ
  let F := Frame.onto Y
  obtain ⟨hr',hn⟩ := Frame.drop u (norm_ne_zero_iff.mp (hu.trans_ne one_ne_zero))
  have hf : F.Normal u := by simpa only [hu,inv_one,one_smul] using hn
  let H : Upper X Y := ⟨F,u,hf,hr'⟩
  have he : Module.finrank ℝ Y = m := Nat.add_right_cancel (hr'.trans hr.symm)
  have h (D : Set X) (hd : Window D) :
      (marginal D).real {u} = volume.real (F.proj '' face D u) :=
    congrArg ENNReal.toReal (H.atom hd)
  rw [h K hk,h L hl,h _ (hk.add hl),Face.sum hk.toSolid hl.toSolid,Set.image_add]
  obtain ⟨x,hx⟩ := hk.toSolid.attains u
  obtain ⟨y,hy⟩ := hl.toSolid.attains u
  have hb := Brunn.compact_bm (volume : Measure Y) (show Module.finrank ℝ Y ≠ 0 by omega)
    zero_lt_one zero_lt_one ((Face.compact hk.compact u).image F.proj.continuous_of_finiteDimensional)
    ((Face.compact hl.compact u).image F.proj.continuous_of_finiteDimensional)
    (Set.Nonempty.image _ ⟨x,hx⟩) (Set.Nonempty.image _ ⟨y,hy⟩)
  rw [one_mul,one_mul,image_mix,one_smul,one_smul,he] at hb
  exact hb

end Area

end Paper
end
