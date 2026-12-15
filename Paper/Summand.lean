module

public import Paper.PlaneLines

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

/-! ## From all two-planes to Minkowski summands -/

def Summand (K L : Set X) := ∃ A : Set X, IsCompact A ∧ Convex ℝ A ∧ A.Nonempty ∧ K = L + A

section geometry
omit [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] in
theorem Frame.height (F : Frame X Y) (D : Set X) (w : Y) :
    ht (F.proj '' D) w = ht D (F.emb w) := by
  rw [ht,ht,image_image]
  simp_rw [F.adj]

theorem extend_rank (E : Submodule ℝ X) (n : ℕ) (hn : Module.finrank ℝ E + n ≤ d) :
    ∃ F : Submodule ℝ X, E ≤ F ∧ Module.finrank ℝ F = Module.finrank ℝ E + n := by
  induction n with
  | zero => exact ⟨E,le_rfl,rfl⟩
  | succ n ih =>
    obtain ⟨F,hF,hr⟩ := ih (by omega)
    obtain ⟨v,hv⟩ := F.exists_of_finrank_lt (by omega)
    have hh : v ∉ F := by simpa using hv 1 one_ne_zero
    refine ⟨F ⊔ Submodule.span ℝ {v},hF.trans le_sup_left,?_⟩
    rw [Submodule.finrank_sup_span_singleton hh,hr,Nat.add_assoc]

theorem in_plane (hn : 2 ≤ d) (x y : X) :
    ∃ E : Submodule ℝ X, Module.finrank ℝ E = 2 ∧ x ∈ E ∧ y ∈ E := by
  classical
  let E := Submodule.span ℝ ({x,y} : Set X)
  have he : Module.finrank ℝ E ≤ 2 := by
    apply (finrank_span_le_card (R:=ℝ) ({x,y} : Set X)).trans
    rcases eq_or_ne x y with rfl|h
    · simp
    simp [h]
  obtain ⟨F,hF,hr⟩ := extend_rank E (2-Module.finrank ℝ E) (by omega)
  exact ⟨F,by omega,hF (Submodule.subset_span (mem_insert _ _)),
    hF (Submodule.subset_span (mem_insert_of_mem _ (mem_singleton _)))⟩

omit [FiniteDimensional ℝ X] in
theorem Summand.substitute {p : ℝ} (h : Summand K (p • (K+L))) (hk : IsCompact K)
    (hv : Convex ℝ K) (hn : K.Nonempty) : Summand K (p • L) := by
  obtain ⟨D,hc,hd,he,hs⟩ := h
  refine ⟨p • K+D,(hk.smul _).add hc,(hv.smul _).add hd,(show (p • K).Nonempty from hn.smul_set).add he,?_⟩
  exact hs.trans (by rw [smul_add_sets,add_comm (p • K),add_assoc])

omit [FiniteDimensional ℝ Y] in
theorem summand_of_subadd {p : ℝ} (hk : Window K) (hd : Window D) (hp : 0 ≤ p)
    (hs : Pencil.subadd (Plane.diff K D p)) : Summand K (p • D) := by
  have h := represent (Plane.diff_cont hk.toSolid hd.toSolid p)
    (Plane.diff_hom hk.toSolid hd.toSolid p) hs
  refine ⟨_,h.compact,h.convex,h.ne,?_⟩
  have hh := ((represents_solid hd.toSolid).scale hp).sum h
  have he : (fun w => p*ht D w + Plane.diff K D p w) = ht K :=
    funext fun w => by rw [Plane.diff,add_sub_cancel]
  rw [he] at hh
  exact (represents_solid hk.toSolid).unique hh

end geometry

variable {p q l : ℝ} {O : Set X}

theorem summand_of_planes (hn : 2 ≤ d) (hk : Window K) (hd : Window D) (hp : 0 ≤ p)
    (hc : ∀ (E : Submodule ℝ X) [Nontrivial E], Module.finrank ℝ E = 2 →
      Dominates (E.orthogonalProjectionOnto '' K) (E.orthogonalProjectionOnto '' D) p) :
    Summand K (p • D) := by
  apply summand_of_subadd hk hd hp
  intro x y
  obtain ⟨E,hE,hx,hy⟩ := in_plane hn x y
  let : Nontrivial E := Module.nontrivial_of_finrank_pos (by rw [hE];decide : 0 < Module.finrank ℝ E)
  let F := Frame.onto E
  have h := Plane.subadditive hE (F.window hk) (F.window hd) (hc E hE)
    ⟨x,hx⟩ ⟨y,hy⟩
  simp only [Plane.diff,F.height,map_add] at h
  exact h

theorem ProjectionInequality.summands [Nontrivial X] (h : ProjectionInequality p q l 0 K L O)
    (hn : 2 ≤ d) (hk : Window K) (hl : Window L)
    (hp : 0 < p) (hq : 0 < q) (hl₀ : 0 ≤ l) (ho : IsOpen O) :
    Summand K (p • (K+L)) ∧ Summand L (q • (K+L)) ∧
    Summand K (p • L) ∧ Summand L (q • K) := by
  have h₁ : Summand K (p • (K+L)) := summand_of_planes hn hk (hk.add hl) hp.le
    (fun E _ _ => (h.projected_dominance hk hl hp hq hl₀ ho E).1)
  have h₂ : Summand L (q • (K+L)) := summand_of_planes hn hl (hk.add hl) hq.le
    (fun E _ _ => (h.projected_dominance hk hl hp hq hl₀ ho E).2)
  refine ⟨h₁,h₂,h₁.substitute hk.compact hk.convex hk.ne,?_⟩
  rw [add_comm] at h₂
  exact h₂.substitute hl.compact hl.convex hl.ne

/-- Corollary 3.2. The constants are the ones in the projection estimate. -/
theorem corollary_3_2 {N : ℕ} [NeZero N] {U : Rotation X N} {s : ℝ}
    (H : Extremal U s K L) :
    0 < p₀ s K L ∧ 0 < q₀ s K L ∧
      Summand K (p₀ s K L • L) ∧ Summand L (q₀ s K L • K) := by
  let : Nontrivial X := Module.nontrivial_of_finrank_pos
    ((by decide : 0 < 3).trans_le H.dim)
  obtain ⟨hp,hq,hl⟩ := pos_coefficients H.exponent H.windows.1 H.windows.2
  exact ⟨hp,hq,(H.base.summands (le_trans (by decide : 2 ≤ 3) H.dim)
    H.windows.1 H.windows.2 hp hq hl.le isOpen_interior).2.2⟩

end Paper
end
