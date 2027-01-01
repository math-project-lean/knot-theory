import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC01
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC20
import KnotHolonomy.ContractRevision20261109.SourceCapFilledDeckSmooth
import KnotHolonomy.ContractRevision20261109.SourceCapFilledDeckPeriod
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Topology Filter
open scoped ContDiff Manifold Topology Simplicial
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC22Deck
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapBranchedCarrier SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open SourceCapFullDiskTransition
open SourceActualCapInteriorModel SourceCapFilledDeckSmooth
open KnotHolonomy.ContractRevision20261114.SourceCapInteriorPositiveDeckHomeomorphism074
open KnotHolonomy.ContractRevision20261114.SourceCapFilledPositiveDeckHomeomorphism074
open SC01 GC01

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

theorem positiveDeck_boundary_iff (p : Filled x d n) :
    capFilledPositiveDeck x d n p ∈ actualBoundary x d n hn ↔
      p ∈ actualBoundary x d n hn := by
  change (¬ capFilledPositiveDeck x d n p ∈ capInteriorOpen x d n hn) ↔
    (¬ p ∈ capInteriorOpen x d n hn)
  exact not_congr (capFilledPositiveDeck_mem_interior_iff x d n hn p)

theorem positiveDeck_SC20_boundary_iff (p : Filled x d n) :
    capFilledPositiveDeck x d n p ∈ SC20Actual.filledBoundary x d n hn ↔
      p ∈ SC20Actual.filledBoundary x d n hn :=
  positiveDeck_boundary_iff x d n hn p

def positiveBoundary (p : Boundary x d n hn) : Boundary x d n hn :=
  ⟨capFilledPositiveDeck x d n p.val,
    (positiveDeck_boundary_iff x d n hn p.val).mpr p.property⟩

theorem positiveBoundary_continuous : Continuous (positiveBoundary x d n hn) :=
  ((capFilledPositiveDeck_continuous x d n hn).comp continuous_subtype_val).subtype_mk _

/-- Smoothness of a map into the actual original boundary follows from
smoothness of its literal inclusion into F, using GC01's actual chart readback. -/
theorem boundaryLift_contMDiffAt
    {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] [TopologicalSpace N] [ChartedSpace H' N]
    (J : ModelWithCorners ℝ E' H') (g : N → Boundary x d n hn) (z : N)
    (hf : letI := capFilledChartedSpace x d n hn
      ContMDiffAt J (𝓡∂4) ∞ (fun y => (g y).val) z) :
    letI := actualBoundaryChartedSpace x d n hn
    ContMDiffAt J 𝓘(ℝ,Fin 3 → ℝ) ∞ g z := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  letI := actualBoundaryChartedSpace x d n hn
  letI := actualBoundary_smoothAtlas x d n hn
  let q := g z
  let e := actualBoundaryPartialChart x d n hn q
  have hq : q ∈ e.source := actualBoundaryPartialChart_center x d n hn q
  have hg : ContinuousAt g z := tendsto_subtype_rng.mpr hf.continuousAt
  apply (contMDiffAt_iff_target_of_mem_source hq).mpr
  refine ⟨hg, ?_⟩
  have hc : ContMDiffAt J 𝓘(ℝ,E4) ∞
      (fun y => extChartAt (𝓡∂4) q.val (g y).val) z :=
    (contMDiffAt_extChartAt (I := 𝓡∂4) (n := ∞) (x := q.val)).comp z hf
  have hp : ContMDiffAt J 𝓘(ℝ,Fin 3 → ℝ) ∞
      (fun y => tangentialProjectCLM4 (extChartAt (𝓡∂4) q.val (g y).val)) z :=
    tangentialProjectCLM4.contDiff.contMDiff.contMDiffAt.comp z hc
  apply hp.congr_of_eventuallyEq
  filter_upwards [hg (e.open_source.mem_nhds hq)] with y hy
  change actualBoundaryPartialChart x d n hn q (g y) = _
  funext i
  exact actualBoundaryPartialChart_forward x d n hn q (g y) hy i

theorem positiveBoundary_smooth :
    letI := actualBoundaryChartedSpace x d n hn
    ContMDiff 𝓘(ℝ,Fin 3 → ℝ) 𝓘(ℝ,Fin 3 → ℝ) ∞
      (positiveBoundary x d n hn) := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  letI := actualBoundaryChartedSpace x d n hn
  letI := actualBoundary_smoothAtlas x d n hn
  intro z
  apply boundaryLift_contMDiffAt x d n hn _ _ z
  exact (capFilledPositiveDeck_smooth x d n hn).contMDiffAt.comp z
    (actualBoundary_inclusion_smooth x d n hn).contMDiffAt

def positiveFilledPullback (k : ℕ) :
    OmegaF x d n hn k →ₗ[ℂ] OmegaF x d n hn k := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  exact nativeSmoothPullback (𝓡∂4) (𝓡∂4)
    (capFilledPositiveDeck_smooth x d n hn) k

theorem positiveFilledPullback_d (k : ℕ) :
    (dFilled x d n hn k).comp (positiveFilledPullback x d n hn k) =
      (positiveFilledPullback x d n hn (k+1)).comp (dFilled x d n hn k) := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  exact nativeD_pullback (𝓡∂4) (𝓡∂4) (capFilledPositiveDeck_smooth x d n hn) k

def positiveBoundaryPullback (k : ℕ) :
    OmegaB x d n hn k →ₗ[ℂ] OmegaB x d n hn k := by
  letI := actualBoundaryChartedSpace x d n hn
  letI := actualBoundary_smoothAtlas x d n hn
  exact nativeSmoothPullback 𝓘(ℝ,Fin 3 → ℝ) 𝓘(ℝ,Fin 3 → ℝ)
    (positiveBoundary_smooth x d n hn) k

theorem positiveDeck_trace (k : ℕ) (a : OmegaF x d n hn k) :
    tangentialTrace x d n hn k (positiveFilledPullback x d n hn k a) =
      positiveBoundaryPullback x d n hn k (tangentialTrace x d n hn k a) := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  letI := actualBoundaryChartedSpace x d n hn
  letI := actualBoundary_smoothAtlas x d n hn
  apply Subtype.ext
  funext p
  apply ContinuousAlternatingMap.ext
  intro v
  let inc := (Subtype.val : Boundary x d n hn → Filled x d n)
  let P := capFilledPositiveDeck x d n
  let B := positiveBoundary x d n hn
  have hf := (capFilledPositiveDeck_smooth x d n hn).mdifferentiable (by simp)
  have hi := (actualBoundary_inclusion_smooth x d n hn).mdifferentiable (by simp)
  have hb := (positiveBoundary_smooth x d n hn).mdifferentiable (by simp)
  have h1 := mfderiv_comp p (hf p.val) (hi p)
  have h2 := mfderiv_comp p (hi (B p)) (hb p)
  have he : (P ∘ inc) = (inc ∘ B) := rfl
  have hchain :
      (mfderiv (𝓡∂4) (𝓡∂4) P p.val).comp
        (mfderiv 𝓘(ℝ,Fin 3 → ℝ) (𝓡∂4) inc p) =
      (mfderiv 𝓘(ℝ,Fin 3 → ℝ) (𝓡∂4) inc (B p)).comp
        (mfderiv 𝓘(ℝ,Fin 3 → ℝ) 𝓘(ℝ,Fin 3 → ℝ) B p) := by
    exact h1.symm.trans ((mfderiv_congr he).trans h2)
  change a.val (P p.val) (fun i =>
      mfderiv (𝓡∂4) (𝓡∂4) P p.val
        (mfderiv 𝓘(ℝ,Fin 3 → ℝ) (𝓡∂4) inc p (v i))) =
    a.val (P p.val) (fun i =>
      mfderiv 𝓘(ℝ,Fin 3 → ℝ) (𝓡∂4) inc (B p)
        (mfderiv 𝓘(ℝ,Fin 3 → ℝ) 𝓘(ℝ,Fin 3 → ℝ) B p (v i)))
  apply congrArg (a.val (P p.val))
  funext i
  exact congrArg (fun L => L (v i)) hchain

def positiveRelativePullback (k : ℕ) :
    Erel x d n hn k →ₗ[ℂ] Erel x d n hn k :=
  ((positiveFilledPullback x d n hn k).comp (Erel x d n hn k).subtype).codRestrict
    (Erel x d n hn k) (by
      intro a
      change tangentialTrace x d n hn k (positiveFilledPullback x d n hn k a.val) = 0
      rw [positiveDeck_trace]
      have ha : tangentialTrace x d n hn k a.val = 0 := a.property
      rw [ha, map_zero])

#print axioms positiveDeck_boundary_iff
#print axioms positiveBoundary_smooth
#print axioms positiveFilledPullback_d
#print axioms positiveDeck_trace
#print axioms positiveRelativePullback
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC22Deck
