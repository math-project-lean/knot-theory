import KnotHolonomy.Unknotting.DiagramEquivalence.DiagramMoves
import Mathlib.Geometry.Manifold.ContMDiff.Basic
import Mathlib.Geometry.Manifold.Algebra.Structures

/-!
# Smooth zero extension from the actual source arcs

A compact parameter collar strictly inside an actual smooth source chart gives
an explicit globally smooth extension by zero. This is a proved construction,
not a gluing or height-existence hypothesis in the Reidemeister generator.
-/

noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff

namespace KnotHolonomy.Unknotting.DiagramEquivalence.Reidemeister
namespace SourceArc

attribute [local instance] Classical.propDecidable

variable {E : Type*} [NormedAddCommGroup E]

/-- A fixed compact source collar well inside the attachment chart. -/
def compactCore (a : SourceArc) : Set Circle := a.chart '' Icc (-2 : ℝ) 2

theorem core_parameter_mem_source (a : SourceArc) {s : ℝ} (hs : s ∈ Icc (-2 : ℝ) 2) :
    s ∈ a.chart.source := by
  rw [a.source_eq]
  constructor <;> linarith [hs.1, hs.2]

theorem compactCore_isCompact (a : SourceArc) : IsCompact a.compactCore :=
  isCompact_Icc.image_of_continuousOn
    (a.chart.continuousOn.mono (fun _ hs => a.core_parameter_mem_source hs))

theorem compactCore_subset_target (a : SourceArc) : a.compactCore ⊆ a.chart.target := by
  rintro x ⟨s, hs, rfl⟩
  exact a.chart.map_source (a.core_parameter_mem_source hs)

/-- Explicit extension by zero, with time retained as an ordinary parameter. -/
def extendFamily (a : SourceArc) (f : ℝ × ℝ → E) (p : ℝ × Circle) : E :=
  if p.2 ∈ a.chart.target then f (p.1, a.chart.symm p.2) else 0

@[simp] theorem extendFamily_chart_apply (a : SourceArc) (f : ℝ × ℝ → E)
    (u s : ℝ) (hs : s ∈ a.chart.source) :
    a.extendFamily f (u, a.chart s) = f (u, s) := by
  simp only [extendFamily, a.chart.map_source hs, ite_true, a.chart.left_inv hs]

@[simp] theorem extendFamily_eq_zero_off_target (a : SourceArc) (f : ℝ × ℝ → E)
    (u : ℝ) (x : Circle) (hx : x ∉ a.chart.target) :
    a.extendFamily f (u, x) = 0 := by
  simp only [extendFamily, hx, ite_false]

/-- A uniform compact collar controls the support of every time slice. -/
theorem extendFamily_eq_zero_off_core (a : SourceArc) (f : ℝ × ℝ → E)
    (hzero : ∀ u s, 2 ≤ |s| → f (u, s) = 0)
    (u : ℝ) (x : Circle) (hx : x ∉ a.compactCore) :
    a.extendFamily f (u, x) = 0 := by
  by_cases hxt : x ∈ a.chart.target
  · simp only [extendFamily, hxt, ite_true]
    apply hzero
    by_contra hbound
    have hs : a.chart.symm x ∈ Icc (-2 : ℝ) 2 :=
      abs_le.mp (le_of_lt (lt_of_not_ge hbound))
    exact hx ⟨a.chart.symm x, hs, a.chart.right_inv hxt⟩
  · exact a.extendFamily_eq_zero_off_target f u x hxt

variable [NormedSpace ℝ E]

/-- Smooth chart data which vanish on a fixed parameter collar extend to a
jointly smooth function on time times the whole Circle. The compact image is
closed, so the extension is locally identically zero at every chart-boundary point. -/
theorem extendFamily_contMDiff (a : SourceArc) (f : ℝ × ℝ → E)
    (hf : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E) ∞ f
      ((univ : Set ℝ) ×ˢ a.chart.source))
    (hzero : ∀ u s, 2 ≤ |s| → f (u, s) = 0) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, E) ∞ (a.extendFamily f) := by
  intro p
  by_cases hx : p.2 ∈ a.chart.target
  · have hinv : ContMDiffAt (𝓡 1) 𝓘(ℝ, ℝ) ∞ a.chart.symm p.2 :=
      a.inverse_smooth.contMDiffAt (a.chart.open_target.mem_nhds hx)
    have hpair : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 1))
        (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞
        (fun q : ℝ × Circle => (q.1, a.chart.symm q.2)) p :=
      contMDiffAt_fst.prodMk (hinv.comp p contMDiffAt_snd)
    have hlocal : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, E) ∞
        (fun q : ℝ × Circle => f (q.1, a.chart.symm q.2)) p :=
      (hf.contMDiffAt ((isOpen_univ.prod a.chart.open_source).mem_nhds
        ⟨mem_univ _, a.chart.map_target hx⟩)).comp p hpair
    apply hlocal.congr_of_eventuallyEq
    filter_upwards [continuous_snd.continuousAt.eventually (a.chart.open_target.mem_nhds hx)]
      with q hq
    dsimp only [extendFamily]
    exact ite_eq_left hq
  · have hcore : p.2 ∉ a.compactCore := fun h => hx (a.compactCore_subset_target h)
    apply contMDiffAt_const.congr_of_eventuallyEq
    filter_upwards [continuous_snd.continuousAt.eventually
      (a.compactCore_isCompact.isClosed.isOpen_compl.mem_nhds hcore)] with q hq
    exact a.extendFamily_eq_zero_off_core f hzero q.1 q.2 hq

end SourceArc

section Patch

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {n : ℕ}

/-- A finite, explicit sum of corrections on the actual disjoint source arcs. -/
def patchFamily (arcs : Fin n → SourceArc) (base : Circle → E)
    (correction : Fin n → ℝ × ℝ → E) (p : ℝ × Circle) : E :=
  base p.2 + ∑ i, (arcs i).extendFamily (correction i) p

theorem patchFamily_contMDiff (arcs : Fin n → SourceArc) (base : Circle → E)
    (correction : Fin n → ℝ × ℝ → E)
    (hbase : ContMDiff (𝓡 1) 𝓘(ℝ, E) ∞ base)
    (hcorrection : ∀ i, ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E) ∞
      (correction i) ((univ : Set ℝ) ×ˢ (arcs i).chart.source))
    (hzero : ∀ i u s, 2 ≤ |s| → correction i (u, s) = 0) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, E) ∞
      (patchFamily arcs base correction) := by
  have hsum (S : Finset (Fin n)) :
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, E) ∞
        (fun p : ℝ × Circle => ∑ i ∈ S, (arcs i).extendFamily (correction i) p) := by
    induction S using Finset.induction_on with
    | empty => simpa using (contMDiff_const (c := (0 : E)))
    | @insert i S hi ih =>
        convert ((arcs i).extendFamily_contMDiff (correction i) (hcorrection i) (hzero i)).add ih using 1
        funext p
        simp only [Finset.sum_insert hi, Pi.add_apply]
  exact (hbase.comp contMDiff_snd).add (hsum Finset.univ)

omit [NormedSpace ℝ E] in
/-- On any one source arc the sum reduces to precisely its own correction. -/
theorem patchFamily_chart_apply (arcs : Fin n → SourceArc) (base : Circle → E)
    (correction : Fin n → ℝ × ℝ → E)
    (hdisjoint : ∀ i j, i ≠ j → Disjoint (arcs i).chart.target (arcs j).chart.target)
    (i : Fin n) (u s : ℝ) (hs : s ∈ (arcs i).chart.source) :
    patchFamily arcs base correction (u, (arcs i).chart s) =
      base ((arcs i).chart s) + correction i (u, s) := by
  unfold patchFamily
  rw [Finset.sum_eq_single i]
  · rw [(arcs i).extendFamily_chart_apply _ _ _ hs]
  · intro j _ hji
    apply (arcs j).extendFamily_eq_zero_off_target
    intro hj
    exact Set.disjoint_left.mp (hdisjoint j i hji) hj ((arcs i).chart.map_source hs)
  · intro hi
    exact False.elim (hi (Finset.mem_univ i))

omit [NormedSpace ℝ E] in
/-- Away from the finite compact source collars, the base map is unchanged. -/
theorem patchFamily_eq_base_off_cores (arcs : Fin n → SourceArc) (base : Circle → E)
    (correction : Fin n → ℝ × ℝ → E)
    (hzero : ∀ i u s, 2 ≤ |s| → correction i (u, s) = 0)
    (u : ℝ) (x : Circle) (hx : ∀ i, x ∉ (arcs i).compactCore) :
    patchFamily arcs base correction (u, x) = base x := by
  have hs : ∑ i, (arcs i).extendFamily (correction i) (u, x) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    exact (arcs i).extendFamily_eq_zero_off_core (correction i) (hzero i) u x (hx i)
  simp only [patchFamily, hs, add_zero]

end Patch

section Heights

variable {n : ℕ}

/-- The correction interpolates to the prescribed local height only in the
crossing core, and vanishes on the common outer attachment collar. -/
def heightCorrection (arcs : Fin n → SourceArc) (base : Circle → ℝ)
    (localHeight : Fin n → ℝ → ℝ) (i : Fin n) (p : ℝ × ℝ) : ℝ :=
  cutoff p.2 * (localHeight i p.2 - base ((arcs i).chart p.2))

theorem heightCorrection_contMDiffOn (arcs : Fin n → SourceArc) (base : Circle → ℝ)
    (localHeight : Fin n → ℝ → ℝ)
    (hbase : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ base)
    (hlocal : ∀ i, ContDiff ℝ ∞ (localHeight i)) (i : Fin n) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (heightCorrection arcs base localHeight i)
      ((univ : Set ℝ) ×ˢ (arcs i).chart.source) := by
  have hchart : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡 1) ∞
      (fun p : ℝ × ℝ => (arcs i).chart p.2)
      ((univ : Set ℝ) ×ˢ (arcs i).chart.source) :=
    (arcs i).smooth.comp contMDiff_snd.contMDiffOn (fun _ hp => hp.2)
  exact (cutoff_smooth.contMDiff.comp contMDiff_snd).contMDiffOn.mul
    (((hlocal i).contMDiff.comp contMDiff_snd).contMDiffOn.sub
      (hbase.comp_contMDiffOn hchart))

theorem heightCorrection_eq_zero (arcs : Fin n → SourceArc) (base : Circle → ℝ)
    (localHeight : Fin n → ℝ → ℝ) (i : Fin n) (u s : ℝ) (hs : 2 ≤ |s|) :
    heightCorrection arcs base localHeight i (u, s) = 0 := by
  simp only [heightCorrection, cutoff_zero (by linarith : 3 / 2 ≤ |s|), zero_mul]

/-- An explicit globally smooth height, built from the supplied smooth base
and elementary local heights by a finite sum; no height-existence field is used. -/
def patchHeight (arcs : Fin n → SourceArc) (base : Circle → ℝ)
    (localHeight : Fin n → ℝ → ℝ) (x : Circle) : ℝ :=
  patchFamily arcs base (heightCorrection arcs base localHeight) (0, x)

theorem patchHeight_contMDiff (arcs : Fin n → SourceArc) (base : Circle → ℝ)
    (localHeight : Fin n → ℝ → ℝ)
    (hbase : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ base)
    (hlocal : ∀ i, ContDiff ℝ ∞ (localHeight i)) :
    ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ (patchHeight arcs base localHeight) :=
  (patchFamily_contMDiff arcs base (heightCorrection arcs base localHeight) hbase
    (heightCorrection_contMDiffOn arcs base localHeight hbase hlocal)
    (heightCorrection_eq_zero arcs base localHeight)).comp
      (contMDiff_const.prodMk contMDiff_id)

/-- In every crossing core, the constructed height is exactly the requested
local height, independently of what the smooth base height does there. -/
theorem patchHeight_chart_core (arcs : Fin n → SourceArc) (base : Circle → ℝ)
    (localHeight : Fin n → ℝ → ℝ)
    (hdisjoint : ∀ i j, i ≠ j → Disjoint (arcs i).chart.target (arcs j).chart.target)
    (i : Fin n) (s : ℝ) (hs : s ∈ (arcs i).chart.source) (hcore : |s| ≤ 1) :
    patchHeight arcs base localHeight ((arcs i).chart s) = localHeight i s := by
  rw [patchHeight, patchFamily_chart_apply arcs base _ hdisjoint i 0 s hs]
  simp only [heightCorrection, cutoff_one hcore, one_mul]
  ring

theorem patchHeight_eq_base_off_cores (arcs : Fin n → SourceArc) (base : Circle → ℝ)
    (localHeight : Fin n → ℝ → ℝ) (x : Circle)
    (hx : ∀ i, x ∉ (arcs i).compactCore) :
    patchHeight arcs base localHeight x = base x :=
  patchFamily_eq_base_off_cores arcs base (heightCorrection arcs base localHeight)
    (heightCorrection_eq_zero arcs base localHeight) 0 x hx

end Heights
end KnotHolonomy.Unknotting.DiagramEquivalence.Reidemeister






