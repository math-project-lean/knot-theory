import KnotHolonomy.Unknotting.DiagramEquivalence.TripleFreezingExistence
import KnotHolonomy.Unknotting.DiagramEquivalence.ActualEventWindowBridge

/-!
# Actual generic triple moves

One common coordinate package and its buffered motions are constructed
internally from the actual generic event. The proved actual exterior freezing
then supplies scaled endpoint FreeEquiv. Finite actual critical-time isolation
constructs arbitrarily close regular anchors, and actual eventless intervals
extend these to the exact punctured bridge required by finite movie assembly.

No common chart, buffered motion, ambient freezing, selected node certificate,
local attachment, desired equivalence, or critical global Diagram is an input.
-/

noncomputable section
open Set Function Filter Topology Manifold
open scoped Manifold ContDiff
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.Unknotting.DiagramEquivalence.ActualTripleMove

open PlanarMovieJets GenericPlanarMovie PlanarMovieSeparation PlanarMovieFiniteness
  CommonTripleCoordinates TripleBufferedMotion Reidemeister

/-- Actual generic RIII data construct the scaled diagram equivalence, with
no supplied common coordinates or buffered family. -/
theorem exists_scaled_freeEquiv {H : Homotopy}
    (hH : ContMDiff (𝓘(ℝ,ℝ).prod (𝓡 1)) 𝓘(ℝ,Space) ∞ H)
    {a : Param} (hg : GoodSeparated H a) (x : AngleConfig 3)
    (hx : x ∈ domain 3) (hz : test tripleTest H (a,x) = 0)
    (hemb : ∀ t ∈ Icc (0 : ℝ) 1, IsSmoothEmbedding (𝓡 1) 𝓘(ℝ,Space) ∞ (perturb H a t)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ δ, 0 < δ → δ < ε → ∀ Qb Qa : Diagram,
      (∀ z, Qb.curve z = planeFamily H a (x.1+δ*beforeTime) z) →
      CompatibleHeight Qb (fun z => perturb H a (x.1+δ*beforeTime) z 2) →
      (∀ z, Qa.curve z = planeFamily H a (x.1+δ*afterTime) z) →
      CompatibleHeight Qa (fun z => perturb H a (x.1+δ*afterTime) z 2) → FreeEquiv Qb Qa := by
  obtain ⟨D,εB,hεB,hB⟩ := generic_triple_buffered_motion hH hg.base x hx hz
    (univ : Set PlanarMovieJets.Plane) isOpen_univ (mem_univ _)
  obtain ⟨εF,hεF,hF⟩ := TripleFreezingExistence.exists_scaled_freeEquiv hH hg x hx hz hemb D
  refine ⟨min εB εF,lt_min hεB hεF,?_⟩
  intro δ hδ hsmall Qb Qa hQb hhQb hQa hhQa
  obtain ⟨B⟩ := hB δ hδ (lt_of_lt_of_le hsmall (min_le_left _ _))
  exact hF δ hδ (lt_of_lt_of_le hsmall (min_le_right _ _)) B Qb Qa hQb hhQb hQa hhQa

/-- Finite actual critical-time isolation chooses genuine regular symmetric
anchors, arbitrarily close to the actual triple. Their equivalence is derived
from the constructed scaled triple move. -/
theorem exists_arbitrarily_close_anchors {H : Homotopy}
    (hH : ContMDiff (𝓘(ℝ,ℝ).prod (𝓡 1)) 𝓘(ℝ,Space) ∞ H)
    {a : Param} (hg : GoodSeparated H a) (h0 : RegularSlice H a 0) (h1 : RegularSlice H a 1)
    (x : AngleConfig 3) (hx : x ∈ domain 3) (hz : test tripleTest H (a,x) = 0)
    (hemb : ∀ t ∈ Icc (0 : ℝ) 1, IsSmoothEmbedding (𝓡 1) 𝓘(ℝ,Space) ∞ (perturb H a t))
    (Q : ℝ → Diagram)
    (hcurve : ∀ t ∈ Icc (0 : ℝ) 1, t ∉ criticalTimes H a → ∀ z,
      (Q t).curve z = planeFamily H a t z)
    (hheight : ∀ t ∈ Icc (0 : ℝ) 1, t ∉ criticalTimes H a →
      CompatibleHeight (Q t) (fun z => perturb H a t z 2)) :
    ∀ ε : ℝ, 0 < ε → ∃ l r : ℝ, l ∈ Ioo (x.1-ε) x.1 ∧ r ∈ Ioo x.1 (x.1+ε) ∧
      FreeEquiv (Q l) (Q r) := by
  obtain ⟨εF,hεF,hF⟩ := exists_scaled_freeEquiv hH hg x hx hz hemb
  obtain ⟨η,hη,hleft,hright,hiso⟩ := ActualEventWindowBridge.exists_isolated_window
    (finite_criticalTimes hH hg h0 h1) hx.1.1 hx.1.2
  intro ε hε
  let m := min εF (min (4*ε) (4*η))
  have hm : 0 < m := lt_min hεF (lt_min (mul_pos (by norm_num) hε) (mul_pos (by norm_num) hη))
  let δ := m/2
  have hδ : 0 < δ := half_pos hm
  have hδm : δ < m := half_lt_self hm
  have hδF : δ < εF := lt_of_lt_of_le hδm (min_le_left _ _)
  have hδε : δ < 4*ε := lt_of_lt_of_le hδm ((min_le_right _ _).trans (min_le_left _ _))
  have hδη : δ < 4*η := lt_of_lt_of_le hδm ((min_le_right _ _).trans (min_le_right _ _))
  let l := x.1+δ*beforeTime
  let r := x.1+δ*afterTime
  have hl : l ∈ Ioo (x.1-ε) x.1 := by
    dsimp [l,beforeTime]
    constructor <;> nlinarith
  have hr : r ∈ Ioo x.1 (x.1+ε) := by
    dsimp [r,afterTime]
    constructor <;> nlinarith
  have hlwin : l ∈ Icc (x.1-η) (x.1+η) := by
    dsimp [l,beforeTime]
    constructor <;> nlinarith
  have hrwin : r ∈ Icc (x.1-η) (x.1+η) := by
    dsimp [r,afterTime]
    constructor <;> nlinarith
  have hli : l ∈ Icc (0 : ℝ) 1 := ⟨le_trans hleft.le hlwin.1,
    le_trans hlwin.2 hright.le⟩
  have hri : r ∈ Icc (0 : ℝ) 1 := ⟨le_trans hleft.le hrwin.1,le_trans hrwin.2 hright.le⟩
  have hln : l ∉ criticalTimes H a := by
    intro hc
    have he := hiso l hlwin hc
    exact (ne_of_lt hl.2) he
  have hrn : r ∉ criticalTimes H a := by
    intro hc
    have he := hiso r hrwin hc
    exact (ne_of_gt hr.1) he
  refine ⟨l,r,hl,hr,?_⟩
  exact hF δ hδ hδF (Q l) (Q r) (hcurve l hli hln) (hheight l hli hln)
    (hcurve r hri hrn) (hheight r hri hrn)

/-- The exact actual RIII punctured bridge consumed by finite movie assembly.
Every local equivalence is constructed from actual generic event data. -/
theorem exists_punctured_freeEquiv {H : Homotopy}
    (hH : ContMDiff (𝓘(ℝ,ℝ).prod (𝓡 1)) 𝓘(ℝ,Space) ∞ H)
    {a : Param} (hg : GoodSeparated H a) (h0 : RegularSlice H a 0) (h1 : RegularSlice H a 1)
    (x : AngleConfig 3) (hx : x ∈ domain 3) (hz : test tripleTest H (a,x) = 0)
    (hemb : ∀ t ∈ Icc (0 : ℝ) 1, IsSmoothEmbedding (𝓡 1) 𝓘(ℝ,Space) ∞ (perturb H a t))
    (Q : ℝ → Diagram)
    (hcurve : ∀ t ∈ Icc (0 : ℝ) 1, t ∉ criticalTimes H a → ∀ z,
      (Q t).curve z = planeFamily H a t z)
    (hheight : ∀ t ∈ Icc (0 : ℝ) 1, t ∉ criticalTimes H a →
      CompatibleHeight (Q t) (fun z => perturb H a t z 2)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ u v,
      u ∈ Icc (0 : ℝ) 1 → u ∉ criticalTimes H a →
      v ∈ Icc (0 : ℝ) 1 → v ∉ criticalTimes H a →
      u ∈ Ioo (x.1-ε) x.1 → v ∈ Ioo x.1 (x.1+ε) → FreeEquiv (Q u) (Q v) :=
  ActualEventWindowBridge.exists_punctured_freeEquiv_of_arbitrarily_close_anchors
    hH hg h0 h1 x.1 hx.1 hemb Q hcurve hheight
    (exists_arbitrarily_close_anchors hH hg h0 h1 x hx hz hemb Q hcurve hheight)

end KnotHolonomy.Unknotting.DiagramEquivalence.ActualTripleMove

