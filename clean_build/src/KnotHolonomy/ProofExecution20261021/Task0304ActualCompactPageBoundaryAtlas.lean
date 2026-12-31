import KnotHolonomy.ProofExecution20261021.Task0304ActualPacketRegularBoundarySafeCircle
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import KnotHolonomy.Unknotting.SphereChart
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Topology.OpenPartialHomeomorph.Composition
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Complex.Circle
import Mathlib.Topology.Constructions
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Analysis.Normed.Module.RCLike.Basic
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Algebra.GroupWithZero.Action.Units
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Geometry.Manifold.ContMDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import KnotHolonomy.ProofExecution20261021.Task0304ActualRegularZeroAmbientChart
import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import KnotHolonomy.ProofExecution20261021.Task0304SigmaProductBoundaryManifold
import KnotHolonomy.ProofExecution20261021.Task0304BallSafeDependentPacket
import Mathlib.Analysis.Normed.Group.Basic

/-! M500 SOURCE_ONLY candidate. Same literal topology and ONE retained M442 bundle.
Original C2/orientation/H2/fixed Gauss remain open. No native/kernel claim. -/
set_option maxRecDepth 4096
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
universe u v w
open Set Function Filter CategoryTheory AlgebraicTopology unitInterval Module InnerProductSpace
open MeasureTheory MeasureTheory.Measure
open scoped Manifold ContDiff _root_.Topology InnerProductSpace RealInnerProductSpace BigOperators
open KnotHolonomy.Unknotting
open KnotHolonomy.Geometry
open SurfaceLocalGeometry
open KnotHolonomy.Handoff20261011.ClassicalGenusComparison
open KnotHolonomy.Handoff20261011.TargetConvention
open KnotHolonomy.Handoff20261011.IntegralSingularLoopClass
open KnotHolonomy.ProofExecution20261021.Task0304BallSafeDependentPacket
open KnotHolonomy.ProofExecution20261021.Task0304BallSafeNormalTransitions
open KnotHolonomy.ProofExecution20261021.Task0304ActualGeometricPathAvoidance
open KnotHolonomy.ProofExecution20261021.Task0304ActualLocalMeridianFunctional
open KnotHolonomy.ProofExecution20261021.Task0304ActualProductBallMeridianIso
open KnotHolonomy.ProofExecution20261021.Task0304ActualWholeOverlapRelativeAgreement
open KnotHolonomy.ProofExecution20261021.Task0304ActualGlobalMeridianFunctional
open KnotHolonomy.ProofExecution20261021.Task0304ActualGlobalMeridianMonodromy
open KnotHolonomy.ProofExecution20261021.Task0304ActualConvexMeridianCocycle
open KnotHolonomy.ProofExecution20261021.Task0304ActualCechPartitionCircle
open KnotHolonomy.ProofExecution20261021.Task0304ActualCircleCharacterRealization
open KnotHolonomy.ProofExecution20261021.Task0304ActualPacketCircleMeridianMap
open KnotHolonomy.ProofExecution20261021.Task0304ActualSameCirclePatchLog
open KnotHolonomy.ProofExecution20261021.Task0304ActualCutoffCircleHomotopy
open KnotHolonomy.ProofExecution20261021.Task0304ActualPacketNormalPlanes
open KnotHolonomy.ProofExecution20261021.Task0304ActualNormalTotalSpace
open KnotHolonomy.Topology.CircleFundamentalGroup
open KnotHolonomy.Topology.ComplexLinearLocalWinding
open KnotHolonomy.Handoff20261011.IntegralHurewiczBackward
open KnotHolonomy.Handoff20261011.IntegralHurewiczEquiv
open KnotHolonomy.ProofExecution20261021.Task0304BallSafePositiveNormalCircle
open KnotHolonomy.Topology.FourPuncturedPlaneSinglePoint
open KnotHolonomy.Unknotting.SphereChart
open KnotHolonomy.ProofExecution20261021.Task0304ActualSmoothNormalProjector
open KnotHolonomy.ProofExecution20261021.Task0304ActualPacketSmoothNormalFrame
open KnotHolonomy.ProofExecution20261021.Task0304ActualPacketCoherentPolarComparison
open KnotHolonomy.ProofExecution20261021.Task0304ActualPacketPolarCircleGerm
open KnotHolonomy.ProofExecution20261021.Task0304ActualPacketBoundarySafeCircle


/- M500 source-only private integration from AtlasBoundaryBuilderFragment.lean. -/
/-!
M480 SOURCE ONLY private consumer-integration fragment. No native Lean/import/
printer/probe/tests/registration or kernel claim. The topology of X is the GIVEN
one; the charts below are actual open partial homeomorphisms for that topology.

The only analytic inputs are explicit ambient physical inverses Ve and forwards
Fd with actual ContDiffOn domains and pointwise physical identities. Transition
smoothness is DERIVED on the exact manifold-constructor domain, including the
range-I3 boundary. No smooth-transition/desired-atlas provider is assumed.

Actual W chart families, their physical extensions/identities, global boundary
coverage/ENTIRE boundary=Sigma, orientation/H2/Gauss/core work remain future
supplier duties. This generic internal assembler is not a new original-P premise.
-/
open Set Function
open scoped Topology Manifold ContDiff
open KnotHolonomy.Unknotting

namespace KnotHolonomy.ProofExecution20261021.M480AmbientHalfspaceAtlasGlue

private abbrev I3 :
    ModelWithCorners ℝ SphereChart.E3 (EuclideanHalfSpace 3) := 𝓡∂ 3

private def halfspaceTransitionSource
    {X : Type u} [TopologicalSpace X]
    (e d : OpenPartialHomeomorph X (EuclideanHalfSpace 3)) : Set SphereChart.E3 :=
  I3.symm ⁻¹' (e.symm.trans d).source ∩ Set.range I3

/-- Range-restricted right-inverse use is explicit. No cancellation of the model
clamp is made at arbitrary ambient points outside range I3. -/
private theorem ambient_halfspace_transition_domains
    (X : Type u) [TopologicalSpace X] (i : X → SphereChart.E4)
    (e d : OpenPartialHomeomorph X (EuclideanHalfSpace 3))
    (Ve : SphereChart.E3 → SphereChart.E4) (De : Set SphereChart.E3)
    (Fd : SphereChart.E4 → SphereChart.E3) (Gd : Set SphereChart.E4)
    (hTarget : I3 '' e.target ⊆ De)
    (hInverse : ∀ y ∈ e.target, i (e.symm y) = Ve (I3 y))
    (hSource : i '' d.source ⊆ Gd)
    (hForward : ∀ x ∈ d.source, I3 (d x) = Fd (i x)) :
    halfspaceTransitionSource e d ⊆ De ∧
      MapsTo Ve (halfspaceTransitionSource e d) Gd ∧
      EqOn (I3 ∘ (e.symm.trans d) ∘ I3.symm) (Fd ∘ Ve)
        (halfspaceTransitionSource e d) := by
  have hOverlap (z : SphereChart.E3) (hz : z ∈ halfspaceTransitionSource e d) :
      I3.symm z ∈ e.target ∧ e.symm (I3.symm z) ∈ d.source := by
    have h := hz.1
    rw [OpenPartialHomeomorph.trans_source,OpenPartialHomeomorph.symm_source] at h
    exact h
  have hPhysical (z : SphereChart.E3) (hz : z ∈ halfspaceTransitionSource e d) :
      Ve z = i (e.symm (I3.symm z)) := by
    have hRight : I3 (I3.symm z) = z := I3.right_inv hz.2
    calc
      Ve z = Ve (I3 (I3.symm z)) := congrArg Ve hRight.symm
      _ = i (e.symm (I3.symm z)) := (hInverse _ (hOverlap z hz).1).symm
  have hDe : halfspaceTransitionSource e d ⊆ De := by
    intro z hz
    exact hTarget ⟨I3.symm z,(hOverlap z hz).1,I3.right_inv hz.2⟩
  have hMap : MapsTo Ve (halfspaceTransitionSource e d) Gd := by
    intro z hz
    exact hSource ⟨e.symm (I3.symm z),(hOverlap z hz).2,(hPhysical z hz).symm⟩
  refine ⟨hDe,hMap,?_⟩
  intro z hz
  change I3 (d (e.symm (I3.symm z))) = Fd (Ve z)
  calc
    I3 (d (e.symm (I3.symm z))) = Fd (i (e.symm (I3.symm z))) :=
      hForward _ (hOverlap z hz).2
    _ = Fd (Ve z) := congrArg Fd (hPhysical z hz).symm

/-- Smoothness on De/Gd is sufficient: neither is assumed open. The actual
source inclusion and MapsTo proof are derived above, not supplied as transition
data or strengthened to a false global clamped extension statement. -/
private theorem ambient_halfspace_transition_contDiffOn
    (X : Type u) [TopologicalSpace X] (i : X → SphereChart.E4)
    (e d : OpenPartialHomeomorph X (EuclideanHalfSpace 3))
    (Ve : SphereChart.E3 → SphereChart.E4) (De : Set SphereChart.E3)
    (Fd : SphereChart.E4 → SphereChart.E3) (Gd : Set SphereChart.E4)
    (hVe : ContDiffOn ℝ ∞ Ve De) (hFd : ContDiffOn ℝ ∞ Fd Gd)
    (hTarget : I3 '' e.target ⊆ De)
    (hInverse : ∀ y ∈ e.target, i (e.symm y) = Ve (I3 y))
    (hSource : i '' d.source ⊆ Gd)
    (hForward : ∀ x ∈ d.source, I3 (d x) = Fd (i x)) :
    ContDiffOn ℝ ∞ (I3 ∘ (e.symm.trans d) ∘ I3.symm)
      (halfspaceTransitionSource e d) := by
  obtain ⟨hDe,hMap,hEq⟩ :=
    ambient_halfspace_transition_domains X i e d Ve De Fd Gd hTarget hInverse hSource hForward
  exact (hFd.comp (hVe.mono hDe) hMap).congr hEq

/-- Actual topological chart family on the existing topology. No topology from
ChartedSpaceCore is installed, and empty X requires no additional witness. -/
private def actualHalfspaceFamilyChartedSpace
    (X : Type u) [TopologicalSpace X]
    (e : X → OpenPartialHomeomorph X (EuclideanHalfSpace 3))
    (hSource : ∀ x : X, x ∈ (e x).source) :
    ChartedSpace (EuclideanHalfSpace 3) X where
  atlas := Set.range e
  chartAt := e
  mem_chart_source := hSource
  chart_mem_atlas := fun x => ⟨x,rfl⟩

/-- The SAME constructed cs has atlas=range e and chartAt=e. Pairwise analytic
compatibility is obtained by calling the physical ambient composition lemma for
Ve(p) and Fd(q) in EVERY ordered pair. It is not an extra provider premise. -/
private theorem actual_ambient_halfspace_family_manifold
    (X : Type u) [TopologicalSpace X] (i : X → SphereChart.E4)
    (e : X → OpenPartialHomeomorph X (EuclideanHalfSpace 3))
    (hSource : ∀ x : X, x ∈ (e x).source)
    (Ve : X → SphereChart.E3 → SphereChart.E4) (De : X → Set SphereChart.E3)
    (Fd : X → SphereChart.E4 → SphereChart.E3) (Gd : X → Set SphereChart.E4)
    (hVe : ∀ p : X, ContDiffOn ℝ ∞ (Ve p) (De p))
    (hFd : ∀ p : X, ContDiffOn ℝ ∞ (Fd p) (Gd p))
    (hTarget : ∀ p : X, I3 '' (e p).target ⊆ De p)
    (hInverse : ∀ p : X, ∀ y ∈ (e p).target,
      i ((e p).symm y) = Ve p (I3 y))
    (hAmbientSource : ∀ p : X, i '' (e p).source ⊆ Gd p)
    (hForward : ∀ p : X, ∀ x ∈ (e p).source,
      I3 ((e p) x) = Fd p (i x)) :
    ∃ cs : ChartedSpace (EuclideanHalfSpace 3) X,
      cs.atlas = Set.range e ∧ cs.chartAt = e ∧
      letI : ChartedSpace (EuclideanHalfSpace 3) X := cs
      IsManifold I3 ∞ X := by
  let cs := actualHalfspaceFamilyChartedSpace X e hSource
  refine ⟨cs,rfl,rfl,?_⟩
  letI : ChartedSpace (EuclideanHalfSpace 3) X := cs
  apply isManifold_of_contDiffOn I3 ∞ X
  intro f g hf hg
  change f ∈ Set.range e at hf
  change g ∈ Set.range e at hg
  rcases hf with ⟨p,rfl⟩
  rcases hg with ⟨q,rfl⟩
  exact ambient_halfspace_transition_contDiffOn X i (e p) (e q)
    (Ve p) (De p) (Fd q) (Gd q) (hVe p) (hFd q)
    (hTarget p) (hInverse p) (hAmbientSource q) (hForward q)

end KnotHolonomy.ProofExecution20261021.M480AmbientHalfspaceAtlasGlue


/-!
M500 SOURCE ONLY: inclusion and ENTIRE intrinsic-boundary assembly.
The M480 private declarations above are embedded in this same file. No import
of a private declaration is assumed. This adds no premise to the original P.
-/

namespace KnotHolonomy.ProofExecution20261021.M480AmbientHalfspaceAtlasGlue

private abbrev I4 : ModelWithCorners ℝ SphereChart.E4 SphereChart.E4 :=
  𝓘(ℝ, SphereChart.E4)

/-- The physical inverse is smooth on a relative neighborhood in range I3.
Neither De nor X is required to be an open subset of a normed space. -/
private theorem actual_halfspace_family_inclusion_contMDiff
    (X : Type u) [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 3) X]
    (i : X → SphereChart.E4)
    (e : X → OpenPartialHomeomorph X (EuclideanHalfSpace 3))
    (hx : ∀ p : X, p ∈ (e p).source)
    (hChart : ∀ p : X, chartAt (EuclideanHalfSpace 3) p = e p)
    (Ve : X → SphereChart.E3 → SphereChart.E4)
    (De : X → Set SphereChart.E3)
    (hVe : ∀ p : X, ContDiffOn ℝ ∞ (Ve p) (De p))
    (hTarget : ∀ p : X, I3 '' (e p).target ⊆ De p)
    (hInverse : ∀ p : X, ∀ y ∈ (e p).target,
      i ((e p).symm y) = Ve p (I3 y)) :
    ContMDiff I3 I4 ∞ i := by
  intro p
  let S : Set SphereChart.E3 := I3 '' (e p).target
  have hpTarget : (e p) p ∈ (e p).target :=
    (e p).map_source (hx p)
  have hpS : I3 ((e p) p) ∈ S :=
    ⟨(e p) p, hpTarget, rfl⟩
  have hSnhds : S ∈ 𝓝[Set.range I3] (I3 ((e p) p)) := by
    exact I3.image_mem_nhdsWithin ((e p).open_target.mem_nhds hpTarget)
  have hEq :
      EqOn (i ∘ (extChartAt I3 p).symm) (Ve p) S := by
    rintro z ⟨y, hy, rfl⟩
    simpa only [Function.comp_apply, extChartAt_coe_symm,
      hChart p, I3.left_inv] using hInverse p y hy
  have hSmoothS :
      ContDiffOn ℝ ∞ (i ∘ (extChartAt I3 p).symm) S :=
    ((hVe p).mono (hTarget p)).congr hEq
  have hWithin :
      ContDiffWithinAt ℝ ∞ (i ∘ (extChartAt I3 p).symm)
        (Set.range I3) (I3 ((e p) p)) :=
    (hSmoothS.contDiffWithinAt hpS).mono_of_mem_nhdsWithin hSnhds
  apply (contMDiffAt_iff_source («I» := I3) (I' := I4)).2
  apply contMDiffWithinAt_iff_contDiffWithinAt.mpr
  simpa only [extChartAt_coe, Function.comp_apply, hChart p] using hWithin

/-- All of the intrinsic boundary is identified, using the actual preferred
chart at each point. No extended-target-frontier/range-frontier substitution
and no smooth-manifold or desired-boundary provider is assumed. -/
private theorem actual_halfspace_family_entire_boundary
    (X : Type u) [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 3) X]
    (i : X → SphereChart.E4) (K : Set SphereChart.E4)
    (e : X → OpenPartialHomeomorph X (EuclideanHalfSpace 3))
    (hx : ∀ p : X, p ∈ (e p).source)
    (hChart : ∀ p : X, chartAt (EuclideanHalfSpace 3) p = e p)
    (hBoundary : ∀ p x : X, x ∈ (e p).source →
      (I3 ((e p) x) ∈ frontier (Set.range I3) ↔ i x ∈ K)) :
    ModelWithCorners.boundary («I» := I3) X = {x : X | i x ∈ K} := by
  ext x
  change I3.IsBoundaryPoint x ↔ i x ∈ K
  rw [ModelWithCorners.isBoundaryPoint_iff]
  simpa only [extChartAt_coe, Function.comp_apply, hChart x] using
    hBoundary x x (hx x)

/-- SAME topology, SAME chosen atlas/chartAt, actual physical inclusion smooth,
and ENTIRE intrinsic boundary. The analytic family data is exactly M480's.
The boundary identity is local chart data to be supplied from actual formulas,
not a new exported premise for the original problem. -/
private theorem actual_ambient_halfspace_family_manifold_inclusion_boundary
    (X : Type u) [TopologicalSpace X] (i : X → SphereChart.E4)
    (e : X → OpenPartialHomeomorph X (EuclideanHalfSpace 3))
    (hx : ∀ x : X, x ∈ (e x).source)
    (Ve : X → SphereChart.E3 → SphereChart.E4) (De : X → Set SphereChart.E3)
    (Fd : X → SphereChart.E4 → SphereChart.E3) (Gd : X → Set SphereChart.E4)
    (hVe : ∀ p : X, ContDiffOn ℝ ∞ (Ve p) (De p))
    (hFd : ∀ p : X, ContDiffOn ℝ ∞ (Fd p) (Gd p))
    (hTarget : ∀ p : X, I3 '' (e p).target ⊆ De p)
    (hInverse : ∀ p : X, ∀ y ∈ (e p).target,
      i ((e p).symm y) = Ve p (I3 y))
    (hAmbientSource : ∀ p : X, i '' (e p).source ⊆ Gd p)
    (hForward : ∀ p : X, ∀ x ∈ (e p).source,
      I3 ((e p) x) = Fd p (i x))
    (K : Set SphereChart.E4)
    (hBoundary : ∀ p x : X, x ∈ (e p).source →
      (I3 ((e p) x) ∈ frontier (Set.range I3) ↔ i x ∈ K)) :
    ∃ cs : ChartedSpace (EuclideanHalfSpace 3) X,
      cs.atlas = Set.range e ∧ cs.chartAt = e ∧
      letI : ChartedSpace (EuclideanHalfSpace 3) X := cs
      IsManifold I3 ∞ X ∧ ContMDiff I3 I4 ∞ i ∧
        ModelWithCorners.boundary («I» := I3) X = {x : X | i x ∈ K} := by
  obtain ⟨cs, hAtlas, hChosen, hManifold⟩ :=
    actual_ambient_halfspace_family_manifold X i e hx Ve De Fd Gd
      hVe hFd hTarget hInverse hAmbientSource hForward
  refine ⟨cs, hAtlas, hChosen, ?_⟩
  letI : ChartedSpace (EuclideanHalfSpace 3) X := cs
  letI : IsManifold I3 ∞ X := hManifold
  have hChart (p : X) : chartAt (EuclideanHalfSpace 3) p = e p := by
    change cs.chartAt p = e p
    exact congrFun hChosen p
  refine ⟨hManifold, ?_, ?_⟩
  · exact actual_halfspace_family_inclusion_contMDiff X i e hx hChart
      Ve De hVe hTarget hInverse
  · exact actual_halfspace_family_entire_boundary X i K e hx hChart hBoundary

end KnotHolonomy.ProofExecution20261021.M480AmbientHalfspaceAtlasGlue

/- M500 source-only private integration from ActualCompactPageCarrierFragment.lean. -/
/-!
M461 SOURCE ONLY private integration fragment. No native Lean/printer/probe/import
execution, registration, canonical or kernel claim. Every body is an unelaborated
complete candidate for an eventual actual consumer, not a new public module.

The SAME actual packet permits norm(i p)=1 at Contact. Accordingly the main
hypothesis is K subset CLOSED unit ball. The carrier is contained in that CLOSED
ball, and only its off-K part is contained in the OPEN ball. No strict-K provider
or deletion of Contact is used. K compactness follows from closedness and this
bound; it need not be assumed separately.

This is the literal union K with the entire Circle 1-fibre. No equality with the
closure of the off-K page, boundary chart/collar, ENTIRE boundary=Sigma,
orientation, homology, Gauss or W-completion is claimed.
-/
open Set Function
open scoped Topology
open KnotHolonomy.Unknotting

namespace KnotHolonomy.ProofExecution20261021.M461ActualCompactPageCarrierFragment

private def actualPageCarrier (K : Set SphereChart.E4) (psi : C(↥(Kᶜ),Circle)) :
    Set SphereChart.E4 :=
  K ∪ {x : SphereChart.E4 | ∃ hx : x ∈ Kᶜ, psi ⟨x,hx⟩ = 1}

/-- The relative closed fibre together with the removed CLOSED set is ambient
closed. This never extends psi continuously across K. -/
private theorem actualPageCarrier_isClosed
    (K : Set SphereChart.E4) (hK : IsClosed K) (psi : C(↥(Kᶜ),Circle)) :
    IsClosed (actualPageCarrier K psi) := by
  let B : Set ↥(Kᶜ) := {x | psi x ≠ 1}
  have hB : IsOpen B := by
    exact (isClosed_singleton.preimage psi.continuous).isOpen_compl
  have hEq : (actualPageCarrier K psi)ᶜ = (Subtype.val : ↥(Kᶜ) → SphereChart.E4) '' B := by
    ext x
    constructor
    · intro hx
      have hxK : x ∈ Kᶜ := fun hxK => hx (Or.inl hxK)
      refine ⟨⟨x,hxK⟩,?_,rfl⟩
      exact fun hpsi => hx (Or.inr ⟨hxK,hpsi⟩)
    · rintro ⟨y,hy,rfl⟩ hx
      rcases hx with hxK | ⟨hxK,hpsi⟩
      · exact y.property hxK
      · exact hy hpsi
  have hOpen : IsOpen (actualPageCarrier K psi)ᶜ := by
    rw [hEq]
    exact hK.isOpen_compl.isOpenMap_subtype_val _ hB
  simpa only [compl_compl] using hOpen.isClosed_compl

private theorem actualPageCarrier_compact_bounds
    (K : Set SphereChart.E4) (hK : IsClosed K)
    (hKBall : K ⊆ Metric.closedBall (0 : SphereChart.E4) 1)
    (psi : C(↥(Kᶜ),Circle))
    (hAvoid : ∀ x : ↥(Kᶜ), 1 ≤ ‖x.val‖ → psi x ≠ 1) :
    IsClosed (actualPageCarrier K psi) ∧ IsCompact (actualPageCarrier K psi) ∧
      actualPageCarrier K psi ⊆ Metric.closedBall (0 : SphereChart.E4) 1 ∧
      actualPageCarrier K psi \ K ⊆ Metric.ball (0 : SphereChart.E4) 1 := by
  have hClosed := actualPageCarrier_isClosed K hK psi
  have hOffBall : actualPageCarrier K psi \ K ⊆ Metric.ball (0 : SphereChart.E4) 1 := by
    rintro x ⟨hxS,hxK⟩
    rcases hxS with hxK' | ⟨hxO,hpsi⟩
    · exact (hxK hxK').elim
    · have hnorm : ‖x‖ < 1 := by
        by_contra hn
        exact hAvoid ⟨x,hxO⟩ (le_of_not_gt hn) hpsi
      simpa only [Metric.mem_ball,dist_eq_norm,sub_zero] using hnorm
  have hBall : actualPageCarrier K psi ⊆ Metric.closedBall (0 : SphereChart.E4) 1 := by
    intro x hx
    by_cases hxK : x ∈ K
    · exact hKBall hxK
    · have hnorm : ‖x‖ < 1 := by
        simpa only [Metric.mem_ball,dist_eq_norm,sub_zero] using hOffBall ⟨hx,hxK⟩
      simpa only [Metric.mem_closedBall,dist_eq_norm,sub_zero] using hnorm.le
  exact ⟨hClosed,(isCompact_closedBall (0 : SphereChart.E4) 1).of_isClosed_subset
    hClosed hBall,hBall,hOffBall⟩

/-- The entire off-K carrier, not a selected component or a smaller local page. -/
private theorem actualPageCarrier_offK_eq_zeroSet
    (K : Set SphereChart.E4) (psi : C(↥(Kᶜ),Circle))
    (V : Set SphereChart.E4) (hVO : V ⊆ Kᶜ)
    (hFibre : ∀ x : ↥(Kᶜ), psi x = 1 → x.val ∈ V)
    (fReg : SphereChart.E4 → ℝ)
    (hZero : ∀ (x : SphereChart.E4) (hx : x ∈ V),
      fReg x = 0 ↔ psi ⟨x,hVO hx⟩ = 1) :
    actualPageCarrier K psi \ K = {x : SphereChart.E4 | x ∈ V ∧ fReg x = 0} := by
  ext x
  constructor
  · rintro ⟨hx,hxK⟩
    rcases hx with hxK' | ⟨hxO,hpsi⟩
    · exact (hxK hxK').elim
    · have hxV := hFibre ⟨x,hxO⟩ hpsi
      exact ⟨hxV,(hZero x hxV).mpr hpsi⟩
  · rintro ⟨hxV,hf⟩
    exact ⟨Or.inr ⟨hVO hxV,(hZero x hxV).mp hf⟩,hVO hxV⟩

/-- Both sides carry their existing subtype topologies; the maps preserve the
literal ambient point in both directions. No manifold topology is substituted. -/
private def actualOffKScalarHomeomorph
    {E : Type*} [TopologicalSpace E]
    (S K V : Set E) (f : E → ℝ)
    (hSet : S \ K = {x : E | x ∈ V ∧ f x = 0}) :
    {x : S // x.val ∉ K} ≃ₜ {x : E // x ∈ V ∧ f x = 0} := by
  have hmem (x : E) : (x ∈ S ∧ x ∉ K) ↔ (x ∈ V ∧ f x = 0) :=
    Set.ext_iff.mp hSet x
  exact
    { toFun := fun x =>
        ⟨x.val.val,(hmem x.val.val).1 ⟨x.val.property,x.property⟩⟩
      invFun := fun y =>
        ⟨⟨y.val,((hmem y.val).2 y.property).1⟩,((hmem y.val).2 y.property).2⟩
      left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ => Subtype.ext rfl
      continuous_toFun :=
        (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := by
        have hinner : Continuous
            (fun y : {x : E // x ∈ V ∧ f x = 0} =>
              (⟨y.val,((hmem y.val).2 y.property).1⟩ : S)) :=
          continuous_subtype_val.subtype_mk _
        exact hinner.subtype_mk _ }

private theorem actual_compact_page_carrier_scalar_presentation
    (K : Set SphereChart.E4) (hK : IsClosed K)
    (hKBall : K ⊆ Metric.closedBall (0 : SphereChart.E4) 1)
    (psi : C(↥(Kᶜ),Circle))
    (hAvoid : ∀ x : ↥(Kᶜ), 1 ≤ ‖x.val‖ → psi x ≠ 1)
    (V : Set SphereChart.E4) (hVO : V ⊆ Kᶜ)
    (hFibre : ∀ x : ↥(Kᶜ), psi x = 1 → x.val ∈ V)
    (fReg : SphereChart.E4 → ℝ)
    (hZero : ∀ (x : SphereChart.E4) (hx : x ∈ V),
      fReg x = 0 ↔ psi ⟨x,hVO hx⟩ = 1) :
    let S := actualPageCarrier K psi
    IsClosed S ∧ IsCompact S ∧ S ⊆ Metric.closedBall (0 : SphereChart.E4) 1 ∧
      S \ K ⊆ Metric.ball (0 : SphereChart.E4) 1 ∧
      S \ K = {x : SphereChart.E4 | x ∈ V ∧ fReg x = 0} ∧
      ∃ H : {x : S // x.val ∉ K} ≃ₜ
          {x : SphereChart.E4 // x ∈ V ∧ fReg x = 0},
        (∀ x, (H x).val = x.val.val) ∧
          ∀ y, (H.symm y).val.val = y.val := by
  dsimp only
  obtain ⟨hClosed,hCompact,hBall,hOffBall⟩ :=
    actualPageCarrier_compact_bounds K hK hKBall psi hAvoid
  have hSet := actualPageCarrier_offK_eq_zeroSet K psi V hVO hFibre fReg hZero
  refine ⟨hClosed,hCompact,hBall,hOffBall,hSet,
    actualOffKScalarHomeomorph (actualPageCarrier K psi) K V fReg hSet,?_,?_⟩
  · intro x
    rfl
  · intro y
    rfl

private def actualCircleMapDown
    (K : Set SphereChart.E4) (PsiReg : C(ULift.{u} ↥(Kᶜ),Circle)) : C(↥(Kᶜ),Circle) :=
  ⟨fun x => PsiReg (ULift.up x),PsiReg.continuous.comp continuous_uliftUp⟩

/-- Exact ULift-to-ordinary-complement adapter for the SAME PsiReg/V/fReg
outputs of ONE actual M442 bundle selection. No whole32922 contract is copied. -/
private theorem actual_lifted_compact_page_carrier
    (K : Set SphereChart.E4) (hK : IsClosed K)
    (hKBall : K ⊆ Metric.closedBall (0 : SphereChart.E4) 1)
    (PsiReg : C(ULift.{u} ↥(Kᶜ),Circle))
    (hAvoid : ∀ x : ↥(Kᶜ), 1 ≤ ‖x.val‖ → PsiReg (ULift.up x) ≠ 1)
    (V : Set SphereChart.E4) (hVO : V ⊆ Kᶜ)
    (hFibre : ∀ x : ↥(Kᶜ), PsiReg (ULift.up x) = 1 → x.val ∈ V)
    (fReg : SphereChart.E4 → ℝ)
    (hZero : ∀ (x : SphereChart.E4) (hx : x ∈ V),
      fReg x = 0 ↔ PsiReg (ULift.up (⟨x,hVO hx⟩ : ↥(Kᶜ))) = 1) :
    let psi := actualCircleMapDown K PsiReg
    let S := actualPageCarrier K psi
    IsClosed S ∧ IsCompact S ∧ S ⊆ Metric.closedBall (0 : SphereChart.E4) 1 ∧
      S \ K ⊆ Metric.ball (0 : SphereChart.E4) 1 ∧
      S \ K = {x : SphereChart.E4 | x ∈ V ∧ fReg x = 0} ∧
      ∃ H : {x : S // x.val ∉ K} ≃ₜ
          {x : SphereChart.E4 // x ∈ V ∧ fReg x = 0},
        (∀ x, (H x).val = x.val.val) ∧
          ∀ y, (H.symm y).val.val = y.val := by
  exact actual_compact_page_carrier_scalar_presentation K hK hKBall
    (actualCircleMapDown K PsiReg) hAvoid V hVO hFibre fReg hZero

end KnotHolonomy.ProofExecution20261021.M461ActualCompactPageCarrierFragment

/- M500 source-only private integration from ActualPositivePageCollarFragment.lean. -/
/-! M465 SOURCE ONLY. 실제 tube/ray 출력 소비용 private collar 초안.
위상은 모두 literal subtype 위상이다. halfspace chart/W/orientation은 만들지 않는다. -/
open Set Function
open scoped Topology
open KnotHolonomy.Unknotting
open KnotHolonomy.Unknotting.SphereChart (E4)

namespace M465ActualPositivePageCollarFragment

variable {X : Type u} [TopologicalSpace X]

private abbrev actualNormalTotal (N : X → Submodule ℝ E4) :=
  {z : X × E4 // z.2 ∈ N z.1}

private def actualTubeDisk (N : X → Submodule ℝ E4) (eps : ℝ) :
    Set (actualNormalTotal N) := {z | ‖z.val.2‖ < eps}

private def actualSmallTube (i : X → E4) (N : X → Submodule ℝ E4) (sigma : ℝ) :
    Set E4 :=
  (fun z : X × E4 => i z.1 + z.2) '' {z | z.2 ∈ N z.1 ∧ ‖z.2‖ < sigma}

private def actualPageCarrier (K : Set SphereChart.E4) (psi : C(↥(Kᶜ),Circle)) :
    Set SphereChart.E4 :=
  K ∪ {x : SphereChart.E4 | ∃ hx : x ∈ Kᶜ, psi ⟨x,hx⟩ = 1}

private theorem actual_positive_page_collar
    (i : X → E4) (N : X → Submodule ℝ E4) (K : Set E4)
    (psi : C(↥(Kᶜ),Circle)) (nu : X → E4)
    (hi : Continuous i) (hnu : Continuous nu)
    (hnuN : ∀ p, nu p ∈ N p) (hnuNorm : ∀ p, ‖nu p‖ = 1)
    (hK : Set.range i = K) (eps sigma : ℝ)
    (hSigma : 0 < sigma) (hSigmaEps : sigma < eps)
    (U : TopologicalSpace.Opens E4) (H : ↥(actualTubeDisk N eps) ≃ₜ U)
    (hH : ∀ z : ↥(actualTubeDisk N eps),
      (H z).val = i z.val.val.1 + z.val.val.2)
    (hOff : ∀ z : ↥(actualTubeDisk N eps), z.val.val.2 ≠ 0 → (H z).val ∉ K)
    (hSmallOpen : IsOpen (actualSmallTube i N sigma))
    (hRay : ∀ (p : X) (r : ℝ), 0 < r → r < sigma →
      ∀ (v : E4), v ∈ N p → ‖v‖ = 1 →
      ∀ hx : i p + r • v ∈ Kᶜ,
        psi ⟨i p + r • v,hx⟩ = 1 ↔ v = nu p) :
    let S := actualPageCarrier K psi
    let Usigma := actualSmallTube i N sigma
    IsOpen {x : S | x.val ∈ Usigma} ∧ K ⊆ Usigma ∧
    ∃ C : (X × {r : ℝ // 0 ≤ r ∧ r < sigma}) ≃ₜ {x : S // x.val ∈ Usigma},
      (∀ pr, (C pr).val.val = i pr.1 + pr.2.val • nu pr.1) ∧
      (∀ p : X, (C (p,⟨0,⟨le_refl 0,hSigma⟩⟩)).val.val = i p) ∧
      (∀ pr, (C pr).val.val ∈ K ↔ pr.2.val = 0) ∧
      ∀ y : {x : S // x.val ∈ Usigma}, ∃ hy : y.val.val ∈ U,
        let z := H.symm ⟨y.val.val,hy⟩
        (C.symm y).1 = z.val.val.1 ∧ (C.symm y).2.val = ‖z.val.val.2‖ := by
  classical
  let S := actualPageCarrier K psi
  let Usigma := actualSmallTube i N sigma
  let B := X × {r : ℝ // 0 ≤ r ∧ r < sigma}
  let V := {x : S // x.val ∈ Usigma}
  have hip (p : X) : i p ∈ K := by
    rw [← hK]
    exact ⟨p,rfl⟩
  have hsub : Usigma ⊆ U := by
    rintro x ⟨⟨p,w⟩,⟨hw,hr⟩,he⟩
    let z : ↥(actualTubeDisk N eps) := ⟨⟨(p,w),hw⟩,hr.trans hSigmaEps⟩
    have heq : (H z).val = x := (hH z).trans he
    exact heq ▸ (H z).property
  let intoTube : V → U := fun y => ⟨y.val.val,hsub y.property⟩
  have hInto : Continuous intoTube :=
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  let coords : V → ↥(actualTubeDisk N eps) := H.symm ∘ intoTube
  have hCoords : Continuous coords := H.symm.continuous.comp hInto
  have hBound (y : V) : ‖(coords y).val.val.2‖ < sigma := by
    rcases y.property with ⟨⟨p,w⟩,⟨hw,hr⟩,he⟩
    let z : ↥(actualTubeDisk N eps) := ⟨⟨(p,w),hw⟩,hr.trans hSigmaEps⟩
    have heq : H z = intoTube y := Subtype.ext ((hH z).trans he)
    have hz : coords y = z := by
      dsimp [coords]
      rw [← heq, H.symm_apply_apply]
    simpa [hz,z] using hr
  let g : V → B := fun y =>
    ((coords y).val.val.1,⟨‖(coords y).val.val.2‖,⟨norm_nonneg _,hBound y⟩⟩)
  have hProd : Continuous (fun y : V => (coords y).val.val) :=
    continuous_subtype_val.comp (continuous_subtype_val.comp hCoords)
  have hg : Continuous g := hProd.fst.prodMk (hProd.snd.norm.subtype_mk _)
  let raw : B → E4 := fun pr => i pr.1 + pr.2.val • nu pr.1
  have hRaw : Continuous raw :=
    (hi.comp continuous_fst).add
      ((continuous_subtype_val.comp continuous_snd).smul (hnu.comp continuous_fst))
  have hNorm (pr : B) : ‖pr.2.val • nu pr.1‖ = pr.2.val := by
    rw [norm_smul, hnuNorm, mul_one, Real.norm_eq_abs,
      abs_of_nonneg pr.2.property.1]
  let diskRay : B → ↥(actualTubeDisk N eps) := fun pr =>
    ⟨⟨(pr.1,pr.2.val • nu pr.1),(N pr.1).smul_mem _ (hnuN pr.1)⟩,
      by
        change ‖pr.2.val • nu pr.1‖ < eps
        rw [hNorm pr]
        exact pr.2.property.2.trans hSigmaEps⟩
  have hRawSmall (pr : B) : raw pr ∈ Usigma := by
    exact ⟨(pr.1,pr.2.val • nu pr.1),
      ⟨(N pr.1).smul_mem _ (hnuN pr.1),by rw [hNorm pr]; exact pr.2.property.2⟩,rfl⟩
  have hRawOff (pr : B) (hr : 0 < pr.2.val) : raw pr ∉ K := by
    have hn : (diskRay pr).val.val.2 ≠ 0 := by
      apply norm_ne_zero_iff.mp
      change ‖pr.2.val • nu pr.1‖ ≠ 0
      rw [hNorm pr]
      exact ne_of_gt hr
    have hh := hOff (diskRay pr) hn
    rwa [hH] at hh
  have hRawPage (pr : B) : raw pr ∈ S := by
    change raw pr ∈ K ∨ ∃ hx : raw pr ∈ Kᶜ, psi ⟨raw pr,hx⟩ = 1
    by_cases hr : pr.2.val = 0
    · left
      simpa [raw,hr] using hip pr.1
    · right
      have hpos : 0 < pr.2.val := lt_of_le_of_ne pr.2.property.1 (Ne.symm hr)
      have hx : raw pr ∈ Kᶜ := hRawOff pr hpos
      refine ⟨hx,?_⟩
      exact (hRay pr.1 pr.2.val hpos pr.2.property.2 (nu pr.1)
        (hnuN pr.1) (hnuNorm pr.1) hx).mpr rfl
  let F : B → V := fun pr => ⟨⟨raw pr,hRawPage pr⟩,hRawSmall pr⟩
  have hF : Continuous F := (hRaw.subtype_mk _).subtype_mk _
  have hCF (pr : B) : coords (F pr) = diskRay pr := by
    have heq : H (diskRay pr) = intoTube (F pr) := Subtype.ext (hH (diskRay pr))
    dsimp [coords]
    rw [← heq,H.symm_apply_apply]
  have hGF (pr : B) : g (F pr) = pr := by
    apply Prod.ext
    · change (coords (F pr)).val.val.1 = pr.1
      rw [hCF]
    · apply Subtype.ext
      change ‖(coords (F pr)).val.val.2‖ = pr.2.val
      rw [hCF]
      exact hNorm pr
  have hFG (y : V) : F (g y) = y := by
    apply Subtype.ext
    apply Subtype.ext
    let p := (coords y).val.val.1
    let w := (coords y).val.val.2
    have hrec : i p + w = y.val.val :=
      (hH (coords y)).symm.trans (congrArg Subtype.val (H.apply_symm_apply (intoTube y)))
    change i p + ‖w‖ • nu p = y.val.val
    by_cases hw : w = 0
    · simpa [hw] using hrec
    · have hx : y.val.val ∈ Kᶜ := by
        have hh := hOff (coords y) hw
        have heq : (H (coords y)).val = y.val.val :=
          congrArg Subtype.val (H.apply_symm_apply (intoTube y))
        rwa [heq] at hh
      have hlevel : psi ⟨y.val.val,hx⟩ = 1 := by
        rcases y.val.property with hy | ⟨hy,hpsi⟩
        · exact False.elim (hx hy)
        · exact hpsi
      let v : E4 := ‖w‖⁻¹ • w
      have hvN : v ∈ N p := (N p).smul_mem _ (coords y).val.property
      have hvNorm : ‖v‖ = 1 := by simpa [v] using (norm_smul_inv_norm (𝕜 := ℝ) hw)
      have hrestore : ‖w‖ • v = w := smul_inv_smul₀ (norm_ne_zero_iff.mpr hw) w
      have hvPoint : i p + ‖w‖ • v = y.val.val := by rw [hrestore]; exact hrec
      have hxv : i p + ‖w‖ • v ∈ Kᶜ := hvPoint.symm ▸ hx
      have hlevelv : psi ⟨i p + ‖w‖ • v,hxv⟩ = 1 := by
        have heq : (⟨i p + ‖w‖ • v,hxv⟩ : ↥(Kᶜ)) = ⟨y.val.val,hx⟩ := Subtype.ext hvPoint
        rw [heq]
        exact hlevel
      have hv : v = nu p := (hRay p ‖w‖ (norm_pos_iff.mpr hw) (hBound y)
        v hvN hvNorm hxv).mp hlevelv
      rw [hv] at hrestore
      rw [hrestore]
      exact hrec
  let C : B ≃ₜ V :=
    { toFun := F
      invFun := g
      left_inv := hGF
      right_inv := hFG
      continuous_toFun := hF
      continuous_invFun := hg }
  have hKSmall : K ⊆ Usigma := by
    intro x hx
    rw [← hK] at hx
    rcases hx with ⟨p,rfl⟩
    exact ⟨(p,0),⟨(N p).zero_mem,by simpa using hSigma⟩,by simp⟩
  refine ⟨hSmallOpen.preimage continuous_subtype_val,hKSmall,C,?_,?_,?_,?_⟩
  · intro pr
    rfl
  · intro p
    change i p + (0 : ℝ) • nu p = i p
    simp only [zero_smul, add_zero]
  · intro pr
    change raw pr ∈ K ↔ pr.2.val = 0
    constructor
    · intro hk
      by_contra hn
      exact hRawOff pr (lt_of_le_of_ne pr.2.property.1 (Ne.symm hn)) hk
    · intro hz
      simpa [raw,hz] using hip pr.1
  · intro y
    refine ⟨hsub y.property,?_⟩
    exact ⟨rfl,rfl⟩

end M465ActualPositivePageCollarFragment

/- M500 source-only private integration from SignedCollarForwardCoordinatesFragment.lean. -/
/-! M474 source-only private integration fragment.
N의 global manifold 구조를 선택하지 않는다. 실제 retained tube의 base/vector C∞만 쓴다.
0에서 norm이 smooth라고 주장하지 않으며, signed radial은 inner product로 정의한다. -/
open Set Function
open scoped Manifold ContDiff Topology InnerProductSpace
open KnotHolonomy.Unknotting.SphereChart (E4)

namespace M474SignedCollarForwardCoordinates

variable {Sigma : Type u} [TopologicalSpace Sigma]
variable {Eb : Type v} [NormedAddCommGroup Eb] [NormedSpace ℝ Eb]
variable {Hb : Type w} [TopologicalSpace Hb] [ChartedSpace Hb Sigma]

private abbrev NormalTotal (N : Sigma → Submodule ℝ E4) :=
  {z : Sigma × E4 // z.2 ∈ N z.1}

private def TubeDisk (N : Sigma → Submodule ℝ E4) (eps : ℝ) :
    Set (NormalTotal N) := {z | ‖z.val.2‖ < eps}

private def normalSigned (N : Sigma → Submodule ℝ E4) (nu : Sigma → E4)
    (z : NormalTotal N) : ℝ := ⟪z.val.2,nu z.val.1⟫_ℝ

private theorem normalSigned_on_all_real_rays
    (N : Sigma → Submodule ℝ E4) (nu : Sigma → E4)
    (hnuN : ∀ p, nu p ∈ N p) (hnuNorm : ∀ p, ‖nu p‖ = 1)
    (p : Sigma) (r : ℝ) :
    normalSigned N nu ⟨(p,r • nu p),(N p).smul_mem r (hnuN p)⟩ = r := by
  change ⟪r • nu p,nu p⟫_ℝ = r
  rw [real_inner_smul_left, real_inner_self_eq_norm_sq, hnuNorm]
  simp

private def tubeBase (N : Sigma → Submodule ℝ E4) (eps : ℝ)
    (U : TopologicalSpace.Opens E4) (H : ↥(TubeDisk N eps) ≃ₜ U) : U → Sigma :=
  fun x => (H.symm x).val.val.1

private def tubeVector (N : Sigma → Submodule ℝ E4) (eps : ℝ)
    (U : TopologicalSpace.Opens E4) (H : ↥(TubeDisk N eps) ≃ₜ U) : U → E4 :=
  fun x => (H.symm x).val.val.2

private def tubeSigned (N : Sigma → Submodule ℝ E4) (nu : Sigma → E4) (eps : ℝ)
    (U : TopologicalSpace.Opens E4) (H : ↥(TubeDisk N eps) ≃ₜ U) : U → ℝ :=
  fun x => normalSigned N nu (H.symm x).val

private theorem tubeSigned_contMDiff
    («I» : ModelWithCorners ℝ Eb Hb)
    (N : Sigma → Submodule ℝ E4) (nu : Sigma → E4) (eps : ℝ)
    (U : TopologicalSpace.Opens E4) (H : ↥(TubeDisk N eps) ≃ₜ U)
    (hPi : ContMDiff 𝓘(ℝ,E4) «I» ∞ (tubeBase N eps U H))
    (hVector : ContMDiff 𝓘(ℝ,E4) 𝓘(ℝ,E4) ∞ (tubeVector N eps U H))
    (hNu : ContMDiff «I» 𝓘(ℝ,E4) ∞ nu) :
    ContMDiff 𝓘(ℝ,E4) 𝓘(ℝ) ∞ (tubeSigned N nu eps U H) := by
  have hp : ContMDiff 𝓘(ℝ,E4) 𝓘(ℝ,E4 × E4) ∞
      (fun x : U => (tubeVector N eps U H x,nu (tubeBase N eps U H x))) :=
    hVector.prodMk_space (hNu.comp hPi)
  have hInner : ContDiff ℝ ∞ (fun p : E4 × E4 => ⟪p.1,p.2⟫_ℝ) := by
    exact contDiff_inner (𝕜 := ℝ) (E := E4)
  change ContMDiff 𝓘(ℝ,E4) 𝓘(ℝ) ∞
    (fun x : U => ⟪tubeVector N eps U H x,nu (tubeBase N eps U H x)⟫_ℝ)
  exact hInner.comp_contMDiff hp

private def tubeForward («I» : ModelWithCorners ℝ Eb Hb)
    (N : Sigma → Submodule ℝ E4) (nu : Sigma → E4) (eps : ℝ)
    (U : TopologicalSpace.Opens E4) (H : ↥(TubeDisk N eps) ≃ₜ U)
    (base : Sigma) : U → Eb × ℝ :=
  fun x => (extChartAt «I» base (tubeBase N eps U H x),tubeSigned N nu eps U H x)

private theorem tubeForward_contMDiffOn
    («I» : ModelWithCorners ℝ Eb Hb) [IsManifold «I» ∞ Sigma]
    (N : Sigma → Submodule ℝ E4) (nu : Sigma → E4) (eps : ℝ)
    (U : TopologicalSpace.Opens E4) (H : ↥(TubeDisk N eps) ≃ₜ U)
    (hPi : ContMDiff 𝓘(ℝ,E4) «I» ∞ (tubeBase N eps U H))
    (hVector : ContMDiff 𝓘(ℝ,E4) 𝓘(ℝ,E4) ∞ (tubeVector N eps U H))
    (hNu : ContMDiff «I» 𝓘(ℝ,E4) ∞ nu) (base : Sigma) :
    ContMDiffOn 𝓘(ℝ,E4) 𝓘(ℝ,Eb × ℝ) ∞ (tubeForward «I» N nu eps U H base)
      ((tubeBase N eps U H) ⁻¹' (chartAt Hb base).source) := by
  have hb : ContMDiffOn 𝓘(ℝ,E4) 𝓘(ℝ,Eb) ∞
      (fun x : U => extChartAt «I» base (tubeBase N eps U H x))
      ((tubeBase N eps U H) ⁻¹' (chartAt Hb base).source) :=
    (contMDiffOn_extChartAt («I» := «I») (x := base)).comp hPi.contMDiffOn (fun _ hx => hx)
  have hs := tubeSigned_contMDiff «I» N nu eps U H hPi hVector hNu
  exact hb.prodMk_space hs.contMDiffOn

private theorem tube_coordinates_on_signed_ray
    (N : Sigma → Submodule ℝ E4) (nu : Sigma → E4) (eps : ℝ)
    (U : TopologicalSpace.Opens E4) (H : ↥(TubeDisk N eps) ≃ₜ U)
    (hnuN : ∀ p, nu p ∈ N p) (hnuNorm : ∀ p, ‖nu p‖ = 1)
    (p : Sigma) (r : ℝ) (hr : ‖r • nu p‖ < eps) :
    let z : ↥(TubeDisk N eps) := ⟨⟨(p,r • nu p),(N p).smul_mem r (hnuN p)⟩,hr⟩
    tubeBase N eps U H (H z) = p ∧ tubeSigned N nu eps U H (H z) = r := by
  dsimp only
  constructor
  · simp [tubeBase]
  · change normalSigned N nu (H.symm (H _)).val = r
    rw [H.symm_apply_apply]
    exact normalSigned_on_all_real_rays N nu hnuN hnuNorm p r

private theorem tubeForward_on_physical_signed_ray
    («I» : ModelWithCorners ℝ Eb Hb)
    (N : Sigma → Submodule ℝ E4) (i nu : Sigma → E4) (eps : ℝ)
    (U : TopologicalSpace.Opens E4) (H : ↥(TubeDisk N eps) ≃ₜ U)
    (hH : ∀ z : ↥(TubeDisk N eps), (H z).val = i z.val.val.1 + z.val.val.2)
    (hnuN : ∀ p, nu p ∈ N p) (hnuNorm : ∀ p, ‖nu p‖ = 1)
    (base p : Sigma) (r : ℝ) (hr : ‖r • nu p‖ < eps)
    (hp : p ∈ (chartAt Hb base).source) (y : U)
    (hy : y.val = i p + r • nu p) :
    y ∈ (tubeBase N eps U H) ⁻¹' (chartAt Hb base).source ∧
      tubeForward «I» N nu eps U H base y = (extChartAt «I» base p,r) := by
  let z : ↥(TubeDisk N eps) := ⟨⟨(p,r • nu p),(N p).smul_mem r (hnuN p)⟩,hr⟩
  have heq : H z = y := Subtype.ext ((hH z).trans hy.symm)
  obtain ⟨hb,hs⟩ := tube_coordinates_on_signed_ray N nu eps U H hnuN hnuNorm p r hr
  have hbase : tubeBase N eps U H y = p := by rwa [heq] at hb
  have hsigned : tubeSigned N nu eps U H y = r := by rwa [heq] at hs
  constructor
  · change tubeBase N eps U H y ∈ (chartAt Hb base).source
    rwa [hbase]
  · change (extChartAt «I» base (tubeBase N eps U H y),tubeSigned N nu eps U H y) = _
    rw [hbase,hsigned]

end M474SignedCollarForwardCoordinates

/- M500 source-only private integration from OpenSubsetAmbientSmoothExtensionFragment.lean. -/
/-! M489 SOURCE ONLY. Zero outside an actual open ambient set, with smoothness
ONLY within the ambient image of D. D may be arbitrary. Its actual openness
is used only by the last corollary to return an OPEN ambient image.
No global smoothness, support vanishing, extension provider, W or transition
is assumed. The standard open-subtype chart/topology is unchanged. -/
open Set Function
open scoped Manifold ContDiff Topology

namespace M489OpenSubsetAmbientSmoothExtension
open KnotHolonomy.Unknotting.SphereChart (E4)

variable {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]

private def ambientZeroExtension (U : TopologicalSpace.Opens E4)
    (f : U → F) (x : E4) : F := by
  classical
  exact if hx : x ∈ U then f ⟨x,hx⟩ else 0

private theorem ambientZeroExtension_agrees
    (U : TopologicalSpace.Opens E4) (f : U → F) (x : U) :
    ambientZeroExtension U f x.val = f x := by
  classical
  simp only [ambientZeroExtension,dif_pos x.property]

private theorem ambientZeroExtension_contDiffOn_image
    (U : TopologicalSpace.Opens E4) (f : U → F) (D : Set U)
    (hf : ContMDiffOn 𝓘(ℝ,E4) 𝓘(ℝ,F) ∞ f D) :
    ContDiffOn ℝ ∞ (ambientZeroExtension U f) ((Subtype.val : U → E4) '' D) := by
  classical
  rintro x ⟨y,hy,rfl⟩
  let G : Set E4 := (Subtype.val : U → E4) '' D
  have hyG : y.val ∈ G := ⟨y,hy,rfl⟩
  let lift : E4 → U := fun z => if hz : z ∈ U then ⟨z,hz⟩ else y
  have hleft (z : U) : lift z.val = z := by
    apply Subtype.ext
    simp only [lift,dif_pos z.property]
  have hval : ∀ z ∈ G, (lift z).val = z := by
    rintro z ⟨w,hw,rfl⟩
    rw [hleft w]
  have hmaps : MapsTo lift G D := by
    rintro z ⟨w,hw,rfl⟩
    simpa only [hleft w] using hw
  have hid : ContMDiffWithinAt 𝓘(ℝ,E4) 𝓘(ℝ,E4) ∞ (id : E4 → E4) G y.val :=
    contMDiffWithinAt_id
  have hvalSmooth : ContMDiffWithinAt 𝓘(ℝ,E4) 𝓘(ℝ,E4) ∞
      (Subtype.val ∘ lift) G y.val :=
    hid.congr_of_mem (fun z hz => hval z hz) hyG
  have hlift : ContMDiffWithinAt 𝓘(ℝ,E4) 𝓘(ℝ,E4) ∞ lift G y.val :=
    (ContMDiffWithinAt.subtypeVal_comp_iff
      («I» := 𝓘(ℝ,E4)) (I' := 𝓘(ℝ,E4)) U lift G y.val).mp hvalSmooth
  have hfy : ContMDiffWithinAt 𝓘(ℝ,E4) 𝓘(ℝ,F) ∞ f D (lift y.val) := by
    rw [hleft y]
    exact hf y hy
  have hcomp : ContMDiffWithinAt 𝓘(ℝ,E4) 𝓘(ℝ,F) ∞ (f ∘ lift) G y.val :=
    hfy.comp y.val hlift hmaps
  have heq : ∀ z ∈ G, ambientZeroExtension U f z = (f ∘ lift) z := by
    rintro z ⟨w,hw,rfl⟩
    change ambientZeroExtension U f w.val = f (lift w.val)
    rw [hleft w]
    exact ambientZeroExtension_agrees U f w
  have hambient : ContMDiffWithinAt 𝓘(ℝ,E4) 𝓘(ℝ,F) ∞
      (ambientZeroExtension U f) G y.val :=
    hcomp.congr_of_mem heq hyG
  exact hambient.contDiffWithinAt

private theorem ambientZeroExtension_contDiffOn_open_image
    (U : TopologicalSpace.Opens E4) (f : U → F) (D : Set U)
    (hD : IsOpen D)
    (hf : ContMDiffOn 𝓘(ℝ,E4) 𝓘(ℝ,F) ∞ f D) :
    IsOpen ((Subtype.val : U → E4) '' D) ∧
      ContDiffOn ℝ ∞ (ambientZeroExtension U f) ((Subtype.val : U → E4) '' D) ∧
      (∀ x : U, ambientZeroExtension U f x.val = f x) := by
  exact ⟨U.isOpen.isOpenMap_subtype_val D hD,
    ambientZeroExtension_contDiffOn_image U f D hf,ambientZeroExtension_agrees U f⟩

end M489OpenSubsetAmbientSmoothExtension

/- M500 source-only private integration from PositiveInteriorHalfspaceChartFragment.lean. -/
/-! M488 source-only private helper. X에는 기존 위상만 사용한다.
M482의 실제 점별 chart/physical inverse/ambient k를 소비한다.
W의 manifold/transition provider를 새 입력으로 받지 않는다. -/
open Set Function
open scoped ContDiff Manifold Topology
open KnotHolonomy.Unknotting.SphereChart (E4)

namespace M488PositiveInteriorHalfspaceChartFragment

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev H3 := EuclideanHalfSpace 3
private abbrev I3 : ModelWithCorners ℝ E3 H3 := 𝓡∂ 3
private def e0 : E3 := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)

private lemma e0_first : e0 0 = 1 := by simp [e0,EuclideanSpace.single]

private lemma shift_add_first (z : E3) : (z + e0) 0 = z 0 + 1 := by
  change z 0 + e0 0 = z 0 + 1
  rw [e0_first]

private lemma shift_sub_first (z : E3) : (z - e0) 0 = z 0 - 1 := by
  change z 0 - e0 0 = z 0 - 1
  rw [e0_first]

private def positiveInteriorShift : OpenPartialHomeomorph E3 H3 where
  toFun z := I3.symm (z + e0)
  invFun y := I3 y - e0
  source := {z | -1 < z 0}
  target := {y | 0 < y.val 0}
  map_source' := by
    intro z hz
    change (-1 : ℝ) < z 0 at hz
    have hpos : 0 < (z + e0) 0 := by rw [shift_add_first]; linarith
    rw [modelWithCornersEuclideanHalfSpace_symm_apply_of_le hpos.le]
    exact hpos
  map_target' := by
    intro y hy
    change -1 < (I3 y - e0) 0
    rw [shift_sub_first]
    change 0 < y.val 0 at hy
    change -1 < y.val 0 - 1
    linarith
  left_inv' := by
    intro z hz
    change (-1 : ℝ) < z 0 at hz
    have hpos : 0 ≤ (z + e0) 0 := by rw [shift_add_first]; linarith
    change I3 (I3.symm (z + e0)) - e0 = z
    rw [modelWithCornersEuclideanHalfSpace_symm_apply_of_le hpos]
    change z + e0 - e0 = z
    exact add_sub_cancel_right z e0
  right_inv' := by
    intro y hy
    change I3.symm (I3 y - e0 + e0) = y
    rw [sub_add_cancel]
    change I3.symm y.val = y
    rw [modelWithCornersEuclideanHalfSpace_symm_apply_of_le y.property] <;> rfl
  open_source := by
    have hc : Continuous (fun z : E3 => z 0) :=
      @PiLp.continuous_apply 2 (Fin 3) (fun _ => ℝ) _ 0
    exact isOpen_lt continuous_const hc
  open_target := by
    have hc : Continuous (fun z : E3 => z 0) :=
      @PiLp.continuous_apply 2 (Fin 3) (fun _ => ℝ) _ 0
    exact isOpen_lt continuous_const (hc.comp continuous_subtype_val)
  continuousOn_toFun :=
    (I3.continuous_symm.comp (continuous_id.add continuous_const)).continuousOn
  continuousOn_invFun :=
    (continuous_subtype_val.sub continuous_const).continuousOn

private lemma positiveInteriorShift_model_apply (z : E3)
    (hz : z ∈ positiveInteriorShift.source) :
    I3 (positiveInteriorShift z) = z + e0 := by
  have hpos : 0 ≤ (z + e0) 0 := by
    change -1 < z 0 at hz
    rw [shift_add_first]
    linarith
  change I3 (I3.symm (z + e0)) = z + e0
  rw [modelWithCornersEuclideanHalfSpace_symm_apply_of_le hpos] <;> rfl

private theorem actual_positive_interior_halfspace_chart
    {X : Type u} [TopologicalSpace X] (i : X → E4) (p : X)
    (chi : OpenPartialHomeomorph X E3) (hp : p ∈ chi.source) (hzero : chi p = 0)
    (hInv : ContDiffOn ℝ ∞ (fun z : E3 => i (chi.symm z)) chi.target)
    (hInj : ∀ z ∈ chi.target,
      Injective (fderiv ℝ (fun w : E3 => i (chi.symm w)) z))
    (k : E4 → E3) (hk : ContDiff ℝ ∞ k)
    (hForward : ∀ x ∈ chi.source, chi x = k (i x)) :
    let c := chi.trans positiveInteriorShift
    let W : Set E3 := {z | z - e0 ∈ chi.target}
    let V : E3 → E4 := fun z => i (chi.symm (z - e0))
    p ∈ c.source ∧ c p = I3.symm e0 ∧
    (∀ y ∈ c.target, 0 < y.val 0) ∧
    ContDiff ℝ ∞ (fun x : E4 => k x + e0) ∧
    (∀ x ∈ c.source, I3 (c x) = k (i x) + e0) ∧
    ContDiffOn ℝ ∞ V W ∧
    (∀ z ∈ W, Injective (fderiv ℝ V z)) ∧
    I3 '' c.target ⊆ W ∧ ContDiffOn ℝ ∞ V (I3 '' c.target) ∧
    ∀ y ∈ c.target, i (c.symm y) = V (I3 y) := by
  let c := chi.trans positiveInteriorShift
  let W : Set E3 := {z | z - e0 ∈ chi.target}
  let V : E3 → E4 := fun z => i (chi.symm (z - e0))
  have hSource (x : X) (hx : x ∈ c.source) :
      x ∈ chi.source ∧ chi x ∈ positiveInteriorShift.source := by
    change x ∈ (chi.trans positiveInteriorShift).source at hx
    rw [OpenPartialHomeomorph.trans_source] at hx
    exact hx
  have hTarget (y : H3) (hy : y ∈ c.target) :
      y ∈ positiveInteriorShift.target ∧ positiveInteriorShift.symm y ∈ chi.target := by
    change y ∈ (chi.trans positiveInteriorShift).target at hy
    rw [OpenPartialHomeomorph.trans_target] at hy
    exact hy
  have hpShift : chi p ∈ positiveInteriorShift.source := by
    change -1 < (chi p) 0
    rw [hzero]
    norm_num
  have hpC : p ∈ c.source := by
    change p ∈ (chi.trans positiveInteriorShift).source
    rw [OpenPartialHomeomorph.trans_source]
    exact ⟨hp,hpShift⟩
  have hV : ContDiffOn ℝ ∞ V W :=
    hInv.comp (contDiff_id.sub contDiff_const).contDiffOn (fun _ hz => hz)
  have hDV (z : E3) (hz : z ∈ W) : Injective (fderiv ℝ V z) := by
    have hAt : ContDiffAt ℝ ∞ (fun w : E3 => i (chi.symm w)) (z - e0) :=
      hInv.contDiffAt (chi.open_target.mem_nhds hz)
    have hD := (hAt.differentiableAt (by simp)).hasFDerivAt
    have hTranslation : HasFDerivAt (fun w : E3 => w - e0)
        (ContinuousLinearMap.id ℝ E3) z := hasFDerivAt_sub_const e0
    have hComp := hD.comp z hTranslation
    have hEq : fderiv ℝ V z =
        fderiv ℝ (fun w : E3 => i (chi.symm w)) (z - e0) := by
      simpa only [Function.comp_def, ContinuousLinearMap.comp_id] using hComp.fderiv
    rw [hEq]
    exact hInj (z - e0) hz
  have hImage : I3 '' c.target ⊆ W := by
    rintro z ⟨y,hy,rfl⟩
    change I3 y - e0 ∈ chi.target
    exact (hTarget y hy).2
  refine ⟨hpC,?_,?_,hk.add contDiff_const,?_,hV,hDV,hImage,hV.mono hImage,?_⟩
  · change positiveInteriorShift (chi p) = I3.symm e0
    rw [hzero]
    change I3.symm (0 + e0) = I3.symm e0
    rw [zero_add]
  · intro y hy
    exact (hTarget y hy).1
  · intro x hx
    change I3 (positiveInteriorShift (chi x)) = k (i x) + e0
    rw [positiveInteriorShift_model_apply (chi x) (hSource x hx).2,
      hForward x (hSource x hx).1]
  · intro y hy
    change i (chi.symm (I3 y - e0)) = i (chi.symm (I3 y - e0))
    rfl

end M488PositiveInteriorHalfspaceChartFragment

/- M500 source-only private integration from InteriorChartBuilderFragment.lean. -/
/-!
M500 source-only integration candidate. Paste this declaration after the
unchanged M488 source fragment in the SAME file, so its private E3/H3/I3/e0,
positiveInteriorShift and actual_positive_interior_halfspace_chart are in scope.
M461 supplies the actual J and both physical identities in the caller.
No native/import/printer/probe/test execution or manifold-provider premise.
-/
open Set Function
open scoped ContDiff Manifold Topology
open KnotHolonomy.Unknotting.SphereChart (E4)

namespace M488PositiveInteriorHalfspaceChartFragment.M500ActualInteriorChartBuilder

/-- Transport the actual regular zero chart through the SAME physical off-K
homeomorphism, shift it into positive half-space, then lift through the actual
open subtype inclusion. S has only its literal subtype topology. -/
private theorem actual_offK_interior_chart_builder
    (S K V : Set E4) (hK : IsClosed K)
    (fReg : E4 → ℝ) (hV : IsOpen V)
    (hf : ContDiffOn ℝ ∞ fReg V)
    (hdf : ∀ x ∈ V, fReg x = 0 → fderiv ℝ fReg x ≠ 0)
    (J : {x : S // x.val ∉ K} ≃ₜ {x : E4 // x ∈ V ∧ fReg x = 0})
    (hJ : ∀ x, (J x).val = x.val.val)
    (hJinv : ∀ y, (J.symm y).val.val = y.val)
    (p : S) (hp : p.val ∉ K) :
    ∃ (c : OpenPartialHomeomorph S H3) (De : Set E3)
      (Ve : E3 → E4) (k : E4 → E3),
      let Fd : E4 → E3 := fun x => k x + e0
      p ∈ c.source ∧ c p = I3.symm e0 ∧
      (∀ y ∈ c.target, 0 < y.val 0) ∧
      (∀ x ∈ c.source, x.val ∉ K) ∧
      IsOpen De ∧ ContDiffOn ℝ ∞ Ve De ∧
      (∀ z ∈ De, Injective (fderiv ℝ Ve z)) ∧
      I3 '' c.target ⊆ De ∧ ContDiffOn ℝ ∞ Ve (I3 '' c.target) ∧
      (∀ y ∈ c.target, (c.symm y).val = Ve (I3 y)) ∧
      ContDiff ℝ ∞ k ∧ ContDiff ℝ ∞ Fd ∧
      (∀ x ∈ c.source, I3 (c x) = Fd x.val) ∧
      ∀ x ∈ c.source, Ve (I3 (c x)) = x.val := by
  let A : Type := {x : S // x.val ∉ K}
  let iA : A → E4 := fun x => x.val.val
  let pA : A := ⟨p,hp⟩
  obtain ⟨e,hpE,hEZero,hInvE,hInjE,k,hk,hForwardE⟩ :=
    KnotHolonomy.ProofExecution20261021.Task0304ActualRegularZeroAmbientChart.actual_regular_zero_ambient_chart
      fReg V hV hf hdf (J pA)
  let chi : OpenPartialHomeomorph A E3 := J.toOpenPartialHomeomorph.trans e
  have hChiSource (x : A) (hx : x ∈ chi.source) : J x ∈ e.source := by
    change x ∈ (J.toOpenPartialHomeomorph.trans e).source at hx
    rw [OpenPartialHomeomorph.trans_source] at hx
    exact hx.2
  have hpChi : pA ∈ chi.source := by
    change pA ∈ (J.toOpenPartialHomeomorph.trans e).source
    rw [OpenPartialHomeomorph.trans_source]
    exact ⟨Set.mem_univ _,hpE⟩
  have hChiZero : chi pA = 0 := by
    change e (J pA) = 0
    exact hEZero
  have hChiTarget (z : E3) (hz : z ∈ chi.target) : z ∈ e.target := by
    change z ∈ (J.toOpenPartialHomeomorph.trans e).target at hz
    rw [OpenPartialHomeomorph.trans_target] at hz
    exact hz.1
  have hPhysicalInv :
      (fun z : E3 => iA (chi.symm z)) = (fun z : E3 => (e.symm z).val) := by
    funext z
    change (J.symm (e.symm z)).val.val = (e.symm z).val
    exact hJinv (e.symm z)
  have hInvChi : ContDiffOn ℝ ∞ (fun z : E3 => iA (chi.symm z)) chi.target := by
    rw [hPhysicalInv]
    exact hInvE.mono (fun z hz => hChiTarget z hz)
  have hInjChi : ∀ z ∈ chi.target,
      Injective (fderiv ℝ (fun w : E3 => iA (chi.symm w)) z) := by
    intro z hz
    rw [hPhysicalInv]
    exact hInjE z (hChiTarget z hz)
  have hForwardChi : ∀ x ∈ chi.source, chi x = k (iA x) := by
    intro x hx
    change e (J x) = k x.val.val
    rw [hForwardE (J x) (hChiSource x hx),hJ x]
  let cA : OpenPartialHomeomorph A H3 := chi.trans positiveInteriorShift
  let De : Set E3 := {z | z - e0 ∈ chi.target}
  let Ve : E3 → E4 := fun z => iA (chi.symm (z - e0))
  have hHalf := actual_positive_interior_halfspace_chart
    iA pA chi hpChi hChiZero hInvChi hInjChi k hk hForwardChi
  rcases hHalf with
    ⟨hpARaw,hCenterRaw,hPositiveRaw,hFdSmooth,hForwardRaw,
      hVeSmoothRaw,hVeInjRaw,hImageRaw,hVeImageRaw,hInverseRaw⟩
  have hpA_source : pA ∈ cA.source := hpARaw
  have hCenterA : cA pA = I3.symm e0 := hCenterRaw
  have hPositiveA : ∀ y ∈ cA.target, 0 < y.val 0 := hPositiveRaw
  have hForwardA : ∀ x ∈ cA.source, I3 (cA x) = k (iA x) + e0 := hForwardRaw
  have hVeSmooth : ContDiffOn ℝ ∞ Ve De := hVeSmoothRaw
  have hVeInj : ∀ z ∈ De, Injective (fderiv ℝ Ve z) := hVeInjRaw
  have hImageA : I3 '' cA.target ⊆ De := hImageRaw
  have hVeImageA : ContDiffOn ℝ ∞ Ve (I3 '' cA.target) := hVeImageRaw
  have hInverseA : ∀ y ∈ cA.target, iA (cA.symm y) = Ve (I3 y) := hInverseRaw
  have hDeOpen : IsOpen De :=
    chi.open_target.preimage (continuous_id.sub continuous_const)
  have hAOpen : IsOpen {x : S | x.val ∉ K} :=
    hK.isOpen_compl.preimage continuous_subtype_val
  have hι : Topology.IsOpenEmbedding (Subtype.val : A → S) :=
    hAOpen.isOpenEmbedding_subtypeVal
  letI : Nonempty H3 := ⟨I3.symm (0 : E3)⟩
  let c : OpenPartialHomeomorph S H3 := cA.lift_openEmbedding hι
  have hSource : c.source = (Subtype.val : A → S) '' cA.source :=
    cA.lift_openEmbedding_source hι
  have hTarget : c.target = cA.target := cA.lift_openEmbedding_target hι
  have hApply (a : A) : c a.val = cA a := cA.lift_openEmbedding_apply hι
  have hPhysicalSymm (y : H3) : (c.symm y).val = iA (cA.symm y) := rfl
  have hpC : p ∈ c.source := by
    rw [hSource]
    exact ⟨pA,hpA_source,rfl⟩
  have hCenterC : c p = I3.symm e0 := by
    change c pA.val = I3.symm e0
    rw [hApply pA]
    exact hCenterA
  have hPositiveC : ∀ y ∈ c.target, 0 < y.val 0 := by
    intro y hy
    exact hPositiveA y (by simpa only [hTarget] using hy)
  have hNoKSource : ∀ x ∈ c.source, x.val ∉ K := by
    intro x hx
    rw [hSource] at hx
    rcases hx with ⟨a,ha,rfl⟩
    exact a.property
  have hImageC : I3 '' c.target ⊆ De := by
    rw [hTarget]
    exact hImageA
  have hVeImageC : ContDiffOn ℝ ∞ Ve (I3 '' c.target) := by
    rw [hTarget]
    exact hVeImageA
  have hInverseC : ∀ y ∈ c.target, (c.symm y).val = Ve (I3 y) := by
    intro y hy
    exact (hPhysicalSymm y).trans (hInverseA y (by simpa only [hTarget] using hy))
  have hForwardC : ∀ x ∈ c.source, I3 (c x) = k x.val + e0 := by
    intro x hx
    rw [hSource] at hx
    rcases hx with ⟨a,ha,rfl⟩
    rw [hApply a]
    exact hForwardA a ha
  have hRightPhysical : ∀ x ∈ c.source, Ve (I3 (c x)) = x.val := by
    intro x hx
    have hi := hInverseC (c x) (c.map_source hx)
    rw [c.left_inv hx] at hi
    exact hi.symm
  exact ⟨c,De,Ve,k,hpC,hCenterC,hPositiveC,hNoKSource,hDeOpen,hVeSmooth,
    hVeInj,hImageC,hVeImageC,hInverseC,hk,hFdSmooth,hForwardC,hRightPhysical⟩

end M488PositiveInteriorHalfspaceChartFragment.M500ActualInteriorChartBuilder

/- M500 source-only private integration from ActualBoundaryChartBuilderFragment.lean. -/
/-! M500 SOURCE ONLY: embed this fragment AFTER the unchanged M465, M474 and
M489 private fragments in the SAME Lean source file. Their private declarations
are referred to by their source namespace aliases below. This file is a complete
candidate script, not a compiled module and not a new provider assumption.

The carrier S is literally M465.actualPageCarrier K psi. C, H, epsilon, sigma,
Sigma and its charted/manifold instances are inputs retained by the actual main
consumer. There is no reselection of a tube, collar, normal field, or manifold
structure. Ambient extensions are smooth ONLY on their explicitly open Gd.
No signed-negative-radius inverse identity or derivative-rank assertion is made.
-/
open Set Function
open scoped Manifold ContDiff Topology
open KnotHolonomy.Unknotting.SphereChart (E4)

namespace M500ActualBoundaryChartBuilder

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev H3 := EuclideanHalfSpace 3
private abbrev I2 := 𝓘(ℝ,E2)
private abbrev I3 := 𝓡∂ 3
private abbrev I4 := 𝓘(ℝ,E4)

open M465ActualPositivePageCollarFragment
open M474SignedCollarForwardCoordinates
open M489OpenSubsetAmbientSmoothExtension
open KnotHolonomy.ProofExecution20261021.Task0304SigmaProductBoundaryManifold

/-- The radius occupies coordinate zero; the two existing surface-chart
coordinates occupy the successor coordinates. -/
private def radiusFirstLinear : (E2 × ℝ) →ₗ[ℝ] E3 where
  toFun v := WithLp.toLp 2 (Fin.cases v.2 (fun j : Fin 2 => v.1 j))
  map_add' v w := by
    ext j
    refine Fin.cases ?_ (fun k => ?_) j <;> rfl
  map_smul' r v := by
    ext j
    refine Fin.cases ?_ (fun k => ?_) j <;> rfl

private def tailLinear : E3 →ₗ[ℝ] E2 where
  toFun z := WithLp.toLp 2 (fun j : Fin 2 => z j.succ)
  map_add' z w := by ext j; rfl
  map_smul' r z := by ext j; rfl

private def radialLinear : E3 →ₗ[ℝ] ℝ where
  toFun z := z 0
  map_add' z w := rfl
  map_smul' r z := rfl

private def radiusFirst : (E2 × ℝ) →L[ℝ] E3 :=
  radiusFirstLinear.toContinuousLinearMap

private def tail : E3 →L[ℝ] E2 := tailLinear.toContinuousLinearMap
private def radial : E3 →L[ℝ] ℝ := radialLinear.toContinuousLinearMap

private theorem radiusFirst_zero (v : E2 × ℝ) : radiusFirst v 0 = v.2 := rfl
private theorem radiusFirst_succ (v : E2 × ℝ) (j : Fin 2) :
    radiusFirst v j.succ = v.1 j := rfl
private theorem tail_apply (z : E3) (j : Fin 2) : tail z j = z j.succ := rfl
private theorem radial_apply (z : E3) : radial z = z 0 := rfl

private def physicalInverse {Sigma : Type u} [TopologicalSpace Sigma]
    (e : OpenPartialHomeomorph Sigma E2) (i nu : Sigma → E4) (z : E3) : E4 :=
  i (e.symm (tail z)) + radial z • nu (e.symm (tail z))

private theorem physicalInverse_contDiffOn
    {Sigma : Type u} [TopologicalSpace Sigma]
    (e : OpenPartialHomeomorph Sigma E2) (i nu : Sigma → E4)
    (hi : ContDiffOn ℝ ∞ (fun a : E2 => i (e.symm a)) e.target)
    (hnu : ContDiffOn ℝ ∞ (fun a : E2 => nu (e.symm a)) e.target) :
    ContDiffOn ℝ ∞ (physicalInverse e i nu) (tail ⁻¹' e.target) := by
  have ht : ContDiffOn ℝ ∞ tail (tail ⁻¹' e.target) := tail.contDiff.contDiffOn
  have hi' := hi.comp ht (fun _ hz => hz)
  have hn' := hnu.comp ht (fun _ hz => hz)
  have hr : ContDiffOn ℝ ∞ radial (tail ⁻¹' e.target) := radial.contDiff.contDiffOn
  exact (hi'.add (hr.smul hn')).congr (fun _ _ => rfl)

/-- This data records an ACTUAL local chart and its two physical coordinate
extensions. It asserts no atlas compatibility, rank, or manifold instance. -/
private structure ActualBoundaryChart (S K : Set E4) where
  chart : OpenPartialHomeomorph S H3
  De : Set E3
  De_open : IsOpen De
  Ve : E3 → E4
  Ve_smooth : ContDiffOn ℝ ∞ Ve De
  target_subset_De : I3 '' chart.target ⊆ De
  inverse_physical : ∀ y ∈ chart.target, (chart.symm y).val = Ve (I3 y)
  Gd : Set E4
  Gd_open : IsOpen Gd
  Fd : E4 → E3
  Fd_smooth : ContDiffOn ℝ ∞ Fd Gd
  source_subset_Gd : (Subtype.val : S → E4) '' chart.source ⊆ Gd
  forward_physical : ∀ x ∈ chart.source, I3 (chart x) = Fd x.val
  radial_zero_iff : ∀ x ∈ chart.source, I3 (chart x) 0 = 0 ↔ x.val ∈ K
  frontier_iff : ∀ x ∈ chart.source,
    I3 (chart x) ∈ frontier (Set.range I3) ↔ x.val ∈ K

private theorem actual_boundary_chart_at_base
    (Sigma : Type u) [TopologicalSpace Sigma] [ChartedSpace E2 Sigma]
    [IsManifold I2 ∞ Sigma]
    (i nu : Sigma → E4) (N : Sigma → Submodule ℝ E4)
    (K : Set E4) (psi : C(↥(Kᶜ),Circle))
    (hi : ContMDiff I2 I4 ∞ i) (hnu : ContMDiff I2 I4 ∞ nu)
    (hnuN : ∀ p, nu p ∈ N p) (hnuNorm : ∀ p, ‖nu p‖ = 1)
    (eps sigma : ℝ) (hSigma : 0 < sigma) (hSigmaEps : sigma < eps)
    (U : TopologicalSpace.Opens E4) (H : ↥(TubeDisk N eps) ≃ₜ U)
    (hH : ∀ z : ↥(TubeDisk N eps), (H z).val = i z.val.val.1 + z.val.val.2)
    (hPi : ContMDiff I4 I2 ∞ (tubeBase N eps U H))
    (hVector : ContMDiff I4 I4 ∞ (tubeVector N eps U H))
    (hVOpen : IsOpen {x : actualPageCarrier K psi | x.val ∈ actualSmallTube i N sigma})
    (C : (Sigma × Set.Ico (0 : ℝ) sigma) ≃ₜ
      {x : actualPageCarrier K psi // x.val ∈ actualSmallTube i N sigma})
    (hC : ∀ b, (C b).val.val = i b.1 + b.2.val • nu b.1)
    (hCK : ∀ b, (C b).val.val ∈ K ↔ b.2.val = 0)
    (base : Sigma) :
    ∃ d : ActualBoundaryChart (actualPageCarrier K psi) K,
      (C (base,⟨0,⟨le_refl 0,hSigma⟩⟩)).val ∈ d.chart.source := by
  classical
  let S := actualPageCarrier K psi
  let B := Sigma × Set.Ico (0 : ℝ) sigma
  let Bplus := Sigma × Set.Ici (0 : ℝ)
  let V := {x : S // x.val ∈ actualSmallTube i N sigma}
  let e : OpenPartialHomeomorph Sigma E2 := chartAt E2 base
  let b0 : B := (base,⟨0,⟨le_refl 0,hSigma⟩⟩)
  letI : Nonempty B := ⟨b0⟩
  have hiE : ContDiffOn ℝ ∞ (fun a : E2 => i (e.symm a)) e.target := by
    intro a ha
    exact (hi.contMDiffAt.comp a
      (contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas base) ha)).contDiffAt.contDiffWithinAt
  have hnE : ContDiffOn ℝ ∞ (fun a : E2 => nu (e.symm a)) e.target := by
    intro a ha
    exact (hnu.contMDiffAt.comp a
      (contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas base) ha)).contDiffAt.contDiffWithinAt
  obtain ⟨c0,hc0Source,hc0Radial,hc0Tail,_⟩ :=
    sigma_physical_boundary_parametrization Sigma e i nu hiE hnE

  have hsub : Set.Ico (0 : ℝ) sigma ⊆ Set.Ici (0 : ℝ) := fun _ hr => hr.1
  let incR : Set.Ico (0 : ℝ) sigma → Set.Ici (0 : ℝ) := Set.inclusion hsub
  have hrel : (Subtype.val : Set.Ici (0 : ℝ) → ℝ) ⁻¹' Set.Ico (0 : ℝ) sigma =
      (Subtype.val : Set.Ici (0 : ℝ) → ℝ) ⁻¹' Set.Iio sigma := by
    ext r
    constructor
    · intro hr; exact hr.2
    · intro hr; exact ⟨r.property,hr⟩
  have hIncR : Topology.IsOpenEmbedding incR := by
    apply Topology.IsOpenEmbedding.inclusion hsub
    change IsOpen ((Subtype.val : Set.Ici (0 : ℝ) → ℝ) ⁻¹' Set.Ico (0 : ℝ) sigma)
    rw [hrel]
    exact (isOpen_Iio : IsOpen (Set.Iio sigma)).preimage continuous_subtype_val
  let inc : B → Bplus := Prod.map (id : Sigma → Sigma) incR
  have hId : Topology.IsOpenEmbedding (id : Sigma → Sigma) := .id
  have hInc : Topology.IsOpenEmbedding inc := hId.prodMap hIncR
  let j := hInc.toOpenPartialHomeomorph inc
  let cB : OpenPartialHomeomorph B H3 := j.trans c0
  let cV : OpenPartialHomeomorph V H3 := (cB.symm.transHomeomorph C).symm
  let c : OpenPartialHomeomorph S H3 := cV.lift_openEmbedding hVOpen.isOpenEmbedding_subtypeVal
  have hcBSource (b : B) : b ∈ cB.source ↔ b.1 ∈ e.source := by
    change (b ∈ Set.univ ∧ inc b ∈ c0.source) ↔ b.1 ∈ e.source
    simpa only [Set.mem_univ,true_and,inc,Prod.map,id] using hc0Source (inc b)
  have hcTarget (y : H3) (hy : y ∈ c.target) : y ∈ cB.target := hy
  have hcTarget0 (y : H3) (hy : y ∈ cB.target) : y ∈ c0.target := by
    change y ∈ c0.target ∩ c0.symm ⁻¹' j.target at hy
    exact hy.1
  have hIncInverse (y : H3) (hy : y ∈ cB.target) :
      inc (cB.symm y) = c0.symm y := by
    change y ∈ c0.target ∩ c0.symm ⁻¹' j.target at hy
    exact j.right_inv hy.2
  have hcApply (b : B) : c (C b).val = c0 (inc b) := by
    change (cV.lift_openEmbedding hVOpen.isOpenEmbedding_subtypeVal) (Subtype.val (C b)) = _
    rw [OpenPartialHomeomorph.lift_openEmbedding_apply]
    change cB (C.symm (C b)) = c0 (inc b)
    rw [C.symm_apply_apply]
    rfl
  have hcSourceRep (x : S) (hx : x ∈ c.source) :
      ∃ b : B, b ∈ cB.source ∧ (C b).val = x := by
    change x ∈ (Subtype.val : V → S) '' cV.source at hx
    rcases hx with ⟨y,hy,rfl⟩
    refine ⟨C.symm y,hy,?_⟩
    exact congrArg Subtype.val (C.apply_symm_apply y)
  have hcCoord (b : B) : I3 (c (C b).val) = radiusFirst (e b.1,b.2.val) := by
    rw [hcApply]
    ext k
    refine Fin.cases ?_ (fun j => ?_) k
    · exact hc0Radial (inc b)
    · exact hc0Tail (inc b) j
  have hb0Source : b0 ∈ cB.source :=
    (hcBSource b0).mpr (mem_chart_source E2 base)
  have hcBase : (C b0).val ∈ c.source := by
    change (C b0).val ∈ (Subtype.val : V → S) '' cV.source
    refine ⟨C b0,?_,rfl⟩
    change C.symm (C b0) ∈ cB.source
    simpa only [C.symm_apply_apply] using hb0Source

  let De : Set E3 := tail ⁻¹' e.target
  let Ve : E3 → E4 := physicalInverse e i nu
  have hDeOpen : IsOpen De := e.open_target.preimage tail.continuous
  have hVeSmooth : ContDiffOn ℝ ∞ Ve De := physicalInverse_contDiffOn e i nu hiE hnE
  have hTargetCoords (y : H3) (hy : y ∈ c0.target) :
      tail (I3 y) = e (c0.symm y).1 ∧ radial (I3 y) = (c0.symm y).2.val := by
    constructor
    · ext j
      exact (congrArg (fun z : H3 => I3 z j.succ) (c0.right_inv hy)).symm.trans
        (hc0Tail (c0.symm y) j)
    · exact (congrArg (fun z : H3 => I3 z 0) (c0.right_inv hy)).symm.trans
        (hc0Radial (c0.symm y))
  have hTargetDe : I3 '' c.target ⊆ De := by
    rintro z ⟨y,hy,rfl⟩
    have hy0 := hcTarget0 y (hcTarget y hy)
    have hq := (hc0Source (c0.symm y)).mp (c0.map_target hy0)
    change tail (I3 y) ∈ e.target
    rw [(hTargetCoords y hy0).1]
    exact e.map_source hq
  have hVeInverse (y : H3) (hy : y ∈ c.target) : (c.symm y).val = Ve (I3 y) := by
    have hyB := hcTarget y hy
    have hy0 := hcTarget0 y hyB
    have hq := (hc0Source (c0.symm y)).mp (c0.map_target hy0)
    have heInv : e.symm (tail (I3 y)) = (c0.symm y).1 := by
      rw [(hTargetCoords y hy0).1]
      exact e.left_inv hq
    have hinc := hIncInverse y hyB
    have hbase := congrArg (fun q : Bplus => q.1) hinc
    change (cB.symm y).1 = (c0.symm y).1 at hbase
    have hrad := congrArg (fun q : Bplus => q.2.val) hinc
    change (cB.symm y).2.val = (c0.symm y).2.val at hrad
    change (C (cB.symm y)).val.val = physicalInverse e i nu (I3 y)
    rw [hC]
    change i (cB.symm y).1 + (cB.symm y).2.val • nu (cB.symm y).1 =
      i (e.symm (tail (I3 y))) + radial (I3 y) • nu (e.symm (tail (I3 y)))
    rw [hbase,hrad,heInv,(hTargetCoords y hy0).2]

  have hSmallU : actualSmallTube i N sigma ⊆ U := by
    rintro x ⟨⟨p,w⟩,⟨hw,hr⟩,he⟩
    let z : ↥(TubeDisk N eps) := ⟨⟨(p,w),hw⟩,hr.trans hSigmaEps⟩
    have heq : (H z).val = x := (hH z).trans he
    exact heq ▸ (H z).property
  let D : Set U := (tubeBase N eps U H) ⁻¹' e.source
  let fLocal : U → E3 := fun x => radiusFirst (tubeForward I2 N nu eps U H base x)
  have hDOpen : IsOpen D := e.open_source.preimage hPi.continuous
  have hfLocal : ContMDiffOn I4 𝓘(ℝ,E3) ∞ fLocal D :=
    radiusFirst.contDiff.contMDiff.comp_contMDiffOn
      (tubeForward_contMDiffOn I2 N nu eps U H hPi hVector hnu base)
  let Gd : Set E4 := (Subtype.val : U → E4) '' D
  let Fd : E4 → E3 := ambientZeroExtension U fLocal
  obtain ⟨hGdOpen,hFdSmooth,hFdAgrees⟩ :=
    ambientZeroExtension_contDiffOn_open_image U fLocal D hDOpen hfLocal
  have hNormRay (b : B) : ‖b.2.val • nu b.1‖ = b.2.val := by
    rw [norm_smul,hnuNorm,mul_one,Real.norm_eq_abs,abs_of_nonneg b.2.property.1]
  have hTubeRay (b : B) (hb : b.1 ∈ e.source) :
      let y : U := ⟨(C b).val.val,hSmallU (C b).property⟩
      y ∈ D ∧ tubeForward I2 N nu eps U H base y = (e b.1,b.2.val) := by
    have hr : ‖b.2.val • nu b.1‖ < eps := by
      rw [hNormRay]
      exact b.2.property.2.trans hSigmaEps
    have hh := tubeForward_on_physical_signed_ray I2 N i nu eps U H hH
      hnuN hnuNorm base b.1 b.2.val hr hb
      ⟨(C b).val.val,hSmallU (C b).property⟩ (hC b)
    exact hh
  have hSourceGd : (Subtype.val : S → E4) '' c.source ⊆ Gd := by
    rintro z ⟨x,hx,rfl⟩
    obtain ⟨b,hb,hbx⟩ := hcSourceRep x hx
    refine ⟨⟨(C b).val.val,hSmallU (C b).property⟩,
      (hTubeRay b ((hcBSource b).mp hb)).1,?_⟩
    exact congrArg Subtype.val hbx
  have hForward (x : S) (hx : x ∈ c.source) : I3 (c x) = Fd x.val := by
    obtain ⟨b,hb,rfl⟩ := hcSourceRep x hx
    let y : U := ⟨(C b).val.val,hSmallU (C b).property⟩
    have hray := (hTubeRay b ((hcBSource b).mp hb)).2
    have hfd : Fd (C b).val.val = radiusFirst (e b.1,b.2.val) := by
      change ambientZeroExtension U fLocal y.val = _
      rw [hFdAgrees y]
      change radiusFirst (tubeForward I2 N nu eps U H base y) = _
      rw [hray]
    exact (hcCoord b).trans hfd.symm
  have hRadialZero (x : S) (hx : x ∈ c.source) : I3 (c x) 0 = 0 ↔ x.val ∈ K := by
    obtain ⟨b,_hb,rfl⟩ := hcSourceRep x hx
    rw [hcCoord]
    change (b.2.val = 0) ↔ (C b).val.val ∈ K
    exact (hCK b).symm
  have hFrontier (x : S) (hx : x ∈ c.source) :
      I3 (c x) ∈ frontier (Set.range I3) ↔ x.val ∈ K := by
    rw [frontier_range_modelWithCornersEuclideanHalfSpace]
    change (0 = I3 (c x) 0) ↔ x.val ∈ K
    constructor
    · intro hz; exact (hRadialZero x hx).mp hz.symm
    · intro hk; exact ((hRadialZero x hx).mpr hk).symm
  refine ⟨{ chart := c
            De := De
            De_open := hDeOpen
            Ve := Ve
            Ve_smooth := hVeSmooth
            target_subset_De := hTargetDe
            inverse_physical := hVeInverse
            Gd := Gd
            Gd_open := hGdOpen
            Fd := Fd
            Fd_smooth := hFdSmooth
            source_subset_Gd := hSourceGd
            forward_physical := hForward
            radial_zero_iff := hRadialZero
            frontier_iff := hFrontier },hcBase⟩

/-- Every actual K point is covered. The range equality is consumed only to
recover its existing base; C, Sigma and all smooth/tube data remain identical.
No Nonempty Sigma hypothesis is introduced, including when Sigma is empty. -/
private theorem actual_boundary_charts_cover_K
    (Sigma : Type u) [TopologicalSpace Sigma] [ChartedSpace E2 Sigma]
    [IsManifold I2 ∞ Sigma]
    (i nu : Sigma → E4) (N : Sigma → Submodule ℝ E4)
    (K : Set E4) (psi : C(↥(Kᶜ),Circle)) (hK : Set.range i = K)
    (hi : ContMDiff I2 I4 ∞ i) (hnu : ContMDiff I2 I4 ∞ nu)
    (hnuN : ∀ p, nu p ∈ N p) (hnuNorm : ∀ p, ‖nu p‖ = 1)
    (eps sigma : ℝ) (hSigma : 0 < sigma) (hSigmaEps : sigma < eps)
    (U : TopologicalSpace.Opens E4) (H : ↥(TubeDisk N eps) ≃ₜ U)
    (hH : ∀ z : ↥(TubeDisk N eps), (H z).val = i z.val.val.1 + z.val.val.2)
    (hPi : ContMDiff I4 I2 ∞ (tubeBase N eps U H))
    (hVector : ContMDiff I4 I4 ∞ (tubeVector N eps U H))
    (hVOpen : IsOpen {x : actualPageCarrier K psi | x.val ∈ actualSmallTube i N sigma})
    (C : (Sigma × Set.Ico (0 : ℝ) sigma) ≃ₜ
      {x : actualPageCarrier K psi // x.val ∈ actualSmallTube i N sigma})
    (hC : ∀ b, (C b).val.val = i b.1 + b.2.val • nu b.1)
    (hCK : ∀ b, (C b).val.val ∈ K ↔ b.2.val = 0) :
    ∀ x : actualPageCarrier K psi, x.val ∈ K →
      ∃ d : ActualBoundaryChart (actualPageCarrier K psi) K, x ∈ d.chart.source := by
  intro x hx
  have hxRange : x.val ∈ Set.range i := by rwa [hK]
  obtain ⟨base,hbase⟩ := hxRange
  obtain ⟨d,hd⟩ := actual_boundary_chart_at_base Sigma i nu N K psi hi hnu
    hnuN hnuNorm eps sigma hSigma hSigmaEps U H hH hPi hVector hVOpen C hC hCK base
  refine ⟨d,?_⟩
  have heq : (C (base,⟨0,⟨le_refl 0,hSigma⟩⟩)).val = x := by
    apply Subtype.ext
    simpa only [hC,zero_smul,add_zero] using hbase
  rwa [heq] at hd

end M500ActualBoundaryChartBuilder

/- M500 source-only private integration from ULiftPageTransportTail.lean. -/
/- M500 ULift tail: append after the existing M480/M500 private assembler prefix. -/
namespace KnotHolonomy.ProofExecution20261021.M480AmbientHalfspaceAtlasGlue

private def actualUliftHalfspaceChart {X : Type} [TopologicalSpace X]
    (e : X → OpenPartialHomeomorph X (EuclideanHalfSpace 3)) (p : ULift.{u} X) :
    OpenPartialHomeomorph (ULift.{u} X) (EuclideanHalfSpace 3) :=
  (Homeomorph.ulift : ULift.{u} X ≃ₜ X).toOpenPartialHomeomorph.trans (e p.down)

/-- The selected chart and all ambient data remain available for later rank work. -/
private theorem actual_ulift_halfspace_family_manifold_inclusion_boundary
    (X : Type) [TopologicalSpace X] (i : X → SphereChart.E4)
    (e : X → OpenPartialHomeomorph X (EuclideanHalfSpace 3))
    (hx : ∀ x : X, x ∈ (e x).source)
    (Ve : X → SphereChart.E3 → SphereChart.E4) (De : X → Set SphereChart.E3)
    (Fd : X → SphereChart.E4 → SphereChart.E3) (Gd : X → Set SphereChart.E4)
    (hVe : ∀ p, ContDiffOn ℝ ∞ (Ve p) (De p))
    (hFd : ∀ p, ContDiffOn ℝ ∞ (Fd p) (Gd p))
    (hTarget : ∀ p, I3 '' (e p).target ⊆ De p)
    (hInverse : ∀ p y, y ∈ (e p).target → i ((e p).symm y) = Ve p (I3 y))
    (hAmbientSource : ∀ p, i '' (e p).source ⊆ Gd p)
    (hForward : ∀ p x, x ∈ (e p).source → I3 ((e p) x) = Fd p (i x))
    (K : Set SphereChart.E4)
    (hBoundary : ∀ p x, x ∈ (e p).source →
      (I3 ((e p) x) ∈ frontier (Set.range I3) ↔ i x ∈ K)) :
    ∃ cs : ChartedSpace (EuclideanHalfSpace 3) (ULift.{u} X),
      cs.atlas = Set.range (actualUliftHalfspaceChart e) ∧
      cs.chartAt = actualUliftHalfspaceChart e ∧
      letI : ChartedSpace (EuclideanHalfSpace 3) (ULift.{u} X) := cs
      IsManifold I3 ∞ (ULift.{u} X) ∧
        ContMDiff I3 I4 ∞ (fun p : ULift.{u} X => i p.down) ∧
        ModelWithCorners.boundary («I» := I3) (ULift.{u} X) =
          {p : ULift.{u} X | i p.down ∈ K} := by
  have hs (p q : ULift.{u} X) :
      q ∈ (actualUliftHalfspaceChart e p).source ↔ q.down ∈ (e p.down).source := by
    change q ∈ ((Homeomorph.ulift : ULift.{u} X ≃ₜ X).toOpenPartialHomeomorph.trans
      (e p.down)).source ↔ _
    rw [OpenPartialHomeomorph.trans_source]
    change (True ∧ q.down ∈ (e p.down).source) ↔ _
    simp only [true_and]
  have ht (p : ULift.{u} X) :
      (actualUliftHalfspaceChart e p).target = (e p.down).target := by
    ext y
    change y ∈ ((Homeomorph.ulift : ULift.{u} X ≃ₜ X).toOpenPartialHomeomorph.trans
      (e p.down)).target ↔ _
    rw [OpenPartialHomeomorph.trans_target]
    change (y ∈ (e p.down).target ∧ True) ↔ _
    simp only [and_true]
  refine actual_ambient_halfspace_family_manifold_inclusion_boundary
    (ULift.{u} X) (fun p => i p.down) (actualUliftHalfspaceChart e)
    (fun p => (hs p p).2 (hx p.down))
    (fun p => Ve p.down) (fun p => De p.down)
    (fun p => Fd p.down) (fun p => Gd p.down)
    (fun p => hVe p.down) (fun p => hFd p.down) ?_ ?_ ?_ ?_ K ?_
  · intro p
    simpa only [ht p] using hTarget p.down
  · intro p y hy
    change i ((e p.down).symm y) = Ve p.down (I3 y)
    exact hInverse p.down y (by simpa only [ht p] using hy)
  · rintro p z ⟨q, hq, rfl⟩
    exact hAmbientSource p.down ⟨q.down, (hs p q).1 hq, rfl⟩
  · intro p q hq
    change I3 ((e p.down) q.down) = Fd p.down (i q.down)
    exact hForward p.down q.down ((hs p q).1 hq)
  · intro p q hq
    change I3 ((e p.down) q.down) ∈ frontier (Set.range I3) ↔ i q.down ∈ K
    exact hBoundary p.down q.down ((hs p q).1 hq)

private theorem actual_ulift_page_compact (S : Set SphereChart.E4) (hS : IsCompact S) :
    CompactSpace (ULift.{u} ↥S) := by
  letI : CompactSpace ↥S := isCompact_iff_compactSpace.mp hS
  infer_instance

private theorem actual_ulift_page_physical_embedding (S : Set SphereChart.E4) :
    Topology.IsEmbedding (fun p : ULift.{u} ↥S => (p.down : SphereChart.E4)) :=
  Topology.IsEmbedding.subtypeVal.comp
    (Homeomorph.ulift : ULift.{u} ↥S ≃ₜ ↥S).isEmbedding

/-- Explicit maps use only hKS and the actual entire boundary equality; empty K is safe. -/
private def actual_ulift_page_boundary_homeomorph (S K : Set SphereChart.E4)
    [ChartedSpace (EuclideanHalfSpace 3) (ULift.{u} ↥S)] (hKS : K ⊆ S)
    (hB : ModelWithCorners.boundary («I» := I3) (ULift.{u} ↥S) =
      {p : ULift.{u} ↥S | (p.down : SphereChart.E4) ∈ K}) :
    ULift.{u} ↥K ≃ₜ ↥(ModelWithCorners.boundary («I» := I3) (ULift.{u} ↥S)) where
  toFun a := ⟨ULift.up ⟨(a.down : SphereChart.E4), hKS a.down.property⟩,
    by rw [hB]; exact a.down.property⟩
  invFun b := ULift.up ⟨(b.val.down : SphereChart.E4),
    by exact (Set.ext_iff.mp hB b.val).mp b.property⟩
  left_inv a := by rcases a with ⟨⟨x, hx⟩⟩; rfl
  right_inv b := by rcases b with ⟨⟨⟨x, hx⟩⟩, hb⟩; rfl
  continuous_toFun := by
    have hphys : Continuous (fun a : ULift.{u} ↥K => (a.down : SphereChart.E4)) :=
      continuous_subtype_val.comp continuous_uliftDown
    have hsub : Continuous (fun a : ULift.{u} ↥K =>
        (⟨(a.down : SphereChart.E4), hKS a.down.property⟩ : ↥S)) :=
      hphys.subtype_mk (fun a => hKS a.down.property)
    exact (continuous_uliftUp.comp hsub).subtype_mk
      (fun a => by rw [hB]; exact a.down.property)
  continuous_invFun := by
    have hphys : Continuous
        (fun b : ↥(ModelWithCorners.boundary («I» := I3) (ULift.{u} ↥S)) =>
          (b.val.down : SphereChart.E4)) :=
      continuous_subtype_val.comp (continuous_uliftDown.comp continuous_subtype_val)
    exact continuous_uliftUp.comp (hphys.subtype_mk
      (fun b => by exact (Set.ext_iff.mp hB b.val).mp b.property))

private theorem actual_ulift_compact_page_boundary_packet
    (S K : Set SphereChart.E4) (hS : IsCompact S) (hKS : K ⊆ S)
    (e : ↥S → OpenPartialHomeomorph ↥S (EuclideanHalfSpace 3))
    (hx : ∀ x : ↥S, x ∈ (e x).source)
    (Ve : ↥S → SphereChart.E3 → SphereChart.E4) (De : ↥S → Set SphereChart.E3)
    (Fd : ↥S → SphereChart.E4 → SphereChart.E3) (Gd : ↥S → Set SphereChart.E4)
    (hVe : ∀ p, ContDiffOn ℝ ∞ (Ve p) (De p))
    (hFd : ∀ p, ContDiffOn ℝ ∞ (Fd p) (Gd p))
    (hTarget : ∀ p, I3 '' (e p).target ⊆ De p)
    (hInverse : ∀ p y, y ∈ (e p).target →
      ((e p).symm y : SphereChart.E4) = Ve p (I3 y))
    (hAmbientSource : ∀ p, (Subtype.val : ↥S → SphereChart.E4) '' (e p).source ⊆ Gd p)
    (hForward : ∀ p x, x ∈ (e p).source →
      I3 ((e p) x) = Fd p (x : SphereChart.E4))
    (hBoundary : ∀ p x, x ∈ (e p).source →
      (I3 ((e p) x) ∈ frontier (Set.range I3) ↔ (x : SphereChart.E4) ∈ K)) :
    let W := ULift.{u} ↥S
    let incl : W → SphereChart.E4 := fun w => (w.down : SphereChart.E4)
    CompactSpace W ∧ Topology.IsEmbedding incl ∧
      ∃ cs : ChartedSpace (EuclideanHalfSpace 3) W,
        letI : ChartedSpace (EuclideanHalfSpace 3) W := cs
        IsManifold I3 ∞ W ∧ ContMDiff I3 I4 ∞ incl ∧
          ModelWithCorners.boundary («I» := I3) W = {w : W | incl w ∈ K} ∧
          ∃ b : ULift.{u} ↥K ≃ₜ ↥(ModelWithCorners.boundary («I» := I3) W),
            ∀ p : ULift.{u} ↥K, incl ((b p).val) = (p.down : SphereChart.E4) := by
  let W := ULift.{u} ↥S
  let incl : W → SphereChart.E4 := fun w => (w.down : SphereChart.E4)
  obtain ⟨cs, _hAtlas, _hChosen, hData⟩ :=
    actual_ulift_halfspace_family_manifold_inclusion_boundary.{u} ↥S
      (Subtype.val : ↥S → SphereChart.E4) e hx Ve De Fd Gd
      hVe hFd hTarget hInverse hAmbientSource hForward K hBoundary
  refine ⟨actual_ulift_page_compact S hS, actual_ulift_page_physical_embedding S, cs, ?_⟩
  letI : ChartedSpace (EuclideanHalfSpace 3) W := cs
  rcases hData with ⟨hM, hIncl, hB⟩
  refine ⟨hM, hIncl, hB, actual_ulift_page_boundary_homeomorph S K hKS hB, ?_⟩
  intro p
  rfl

end KnotHolonomy.ProofExecution20261021.M480AmbientHalfspaceAtlasGlue

/- M500 source-only private integration from PacketBallBoundFragment.lean. -/
open KnotHolonomy.Handoff20261011.ClassicalGenusComparison
open KnotHolonomy.Handoff20261011.TargetConvention
open KnotHolonomy.ProofExecution20261021.Task0304BallSafeDependentPacket
open KnotHolonomy.Unknotting.SphereChart (E4)

namespace KnotHolonomy.ProofExecution20261021.M500PacketBallBound

/-- The final field of the actual packet facts, not a new bound premise.
There are 74 outer clauses and exactly 73 right projections. -/
private theorem actual_packet_K_subset_closedBall
    (m : ℕ) (hm : 0 < m) (h2 : 2 ≤ m)
    (w : ClassicalSliceWitness.{u} (targetKnot m))
    (P : BallSafeChosenPacket m hm h2 w) :
    P.K ⊆ Metric.closedBall (0 : E4) 1 := by
  have hf := P.facts
  unfold ballSafePacketFacts at hf
  have hBound : ∀ p : P.Sigma, ‖P.iSigma p‖ ≤ 1 := by
    exact hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  intro x hx
  have hxNorm : ‖x‖ ≤ (1 : ℝ) :=
    hBound (ULift.up (⟨x,hx⟩ : ↥P.K))
  simpa only [Metric.mem_closedBall,dist_eq_norm,sub_zero] using hxNorm

end KnotHolonomy.ProofExecution20261021.M500PacketBallBound

/- M500 source-only private integration from CENTRAL_CHART_FAMILY.lean. -/
namespace KnotHolonomy.ProofExecution20261021.Task0304ActualCompactPageBoundaryAtlas

open M465ActualPositivePageCollarFragment
open M474SignedCollarForwardCoordinates
open M500ActualBoundaryChartBuilder
open M488PositiveInteriorHalfspaceChartFragment.M500ActualInteriorChartBuilder
open KnotHolonomy.ProofExecution20261021.M480AmbientHalfspaceAtlasGlue
open KnotHolonomy.ProofExecution20261021.M461ActualCompactPageCarrierFragment

/-- This explicit physical extension keeps the full signed-radius formula.
It does not assert that a negative-radius point belongs to the page chart. -/
private theorem actual_boundary_extension_full_signed
    {Sigma : Type u} [TopologicalSpace Sigma]
    (e : OpenPartialHomeomorph Sigma (EuclideanSpace ℝ (Fin 2)))
    (i nu : Sigma → SphereChart.E4) (p : Sigma) (hp : p ∈ e.source) (r : ℝ) :
    physicalInverse e i nu (radiusFirst (e p,r)) = i p + r • nu p := by
  have ht : tail (radiusFirst (e p,r)) = e p := by
    ext j
    rfl
  change i (e.symm (tail (radiusFirst (e p,r)))) +
    radial (radiusFirst (e p,r)) • nu (e.symm (tail (radiusFirst (e p,r)))) = _
  rw [ht,e.left_inv hp]
  rfl

/-- The only two chart cases are supplied by the SAME physical collar and the
ENTIRE off-K scalar presentation. Every chart carries explicit physical ambient
extensions. The hypotheses here are internal assembly data, not new original-P
inputs. -/
private theorem actual_page_chart_family
    (Sigma : Type u) [TopologicalSpace Sigma] [ChartedSpace Plane Sigma]
    [IsManifold (𝓡 2) ∞ Sigma]
    (i nu : Sigma → SphereChart.E4) (N : Sigma → Submodule ℝ SphereChart.E4)
    (K : Set SphereChart.E4) (hK : IsClosed K) (hRange : Set.range i = K)
    (psi : C(↥(Kᶜ),Circle))
    (hi : ContMDiff (𝓡 2) 𝓘(ℝ,SphereChart.E4) ∞ i)
    (hnu : ContMDiff (𝓡 2) 𝓘(ℝ,SphereChart.E4) ∞ nu)
    (hnuN : ∀ p, nu p ∈ N p) (hnuNorm : ∀ p, ‖nu p‖ = 1)
    (eps sigma : ℝ) (hSigma : 0 < sigma) (hSigmaEps : sigma < eps)
    (U : TopologicalSpace.Opens SphereChart.E4) (H : ↥(TubeDisk N eps) ≃ₜ U)
    (hH : ∀ z : ↥(TubeDisk N eps), (H z).val = i z.val.val.1 + z.val.val.2)
    (hPi : ContMDiff 𝓘(ℝ,SphereChart.E4) (𝓡 2) ∞ (tubeBase N eps U H))
    (hVector : ContMDiff 𝓘(ℝ,SphereChart.E4) 𝓘(ℝ,SphereChart.E4) ∞
      (tubeVector N eps U H))
    (hVOpen : IsOpen {x : M465ActualPositivePageCollarFragment.actualPageCarrier K psi |
      x.val ∈ actualSmallTube i N sigma})
    (C : (Sigma × Set.Ico (0 : ℝ) sigma) ≃ₜ
      {x : M465ActualPositivePageCollarFragment.actualPageCarrier K psi //
        x.val ∈ actualSmallTube i N sigma})
    (hC : ∀ b, (C b).val.val = i b.1 + b.2.val • nu b.1)
    (hCK : ∀ b, (C b).val.val ∈ K ↔ b.2.val = 0)
    (V : Set SphereChart.E4) (hV : IsOpen V) (fReg : SphereChart.E4 → ℝ)
    (hf : ContDiffOn ℝ ∞ fReg V)
    (hdf : ∀ x ∈ V, fReg x = 0 → fderiv ℝ fReg x ≠ 0)
    (J : {x : M465ActualPositivePageCollarFragment.actualPageCarrier K psi // x.val ∉ K}
      ≃ₜ {x : SphereChart.E4 // x ∈ V ∧ fReg x = 0})
    (hJ : ∀ x, (J x).val = x.val.val)
    (hJinv : ∀ y, (J.symm y).val.val = y.val) :
    ∀ x : M465ActualPositivePageCollarFragment.actualPageCarrier K psi,
      ∃ d : ActualBoundaryChart (M465ActualPositivePageCollarFragment.actualPageCarrier K psi) K,
        x ∈ d.chart.source := by
  classical
  let S := M465ActualPositivePageCollarFragment.actualPageCarrier K psi
  intro x
  by_cases hx : x.val ∈ K
  · exact actual_boundary_charts_cover_K Sigma i nu N K psi hRange hi hnu
      hnuN hnuNorm eps sigma hSigma hSigmaEps U H hH hPi hVector hVOpen C hC hCK x hx
  · obtain ⟨c,De,Ve,k,hp,_hCenter,hPositive,hNoK,hDeOpen,hVe,_hDInj,
        hTarget,_hVeImage,hInverse,hk,hFd,hForward,_hRight⟩ :=
      actual_offK_interior_chart_builder S K V hK fReg hV hf hdf J hJ hJinv x hx
    let Fd : SphereChart.E4 → SphereChart.E3 := fun y => k y +
      EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
    have hRadial (y : S) (hy : y ∈ c.source) :
        (𝓡∂ 3) (c y) 0 = 0 ↔ y.val ∈ K := by
      constructor
      · intro hz
        have hp' : 0 < (𝓡∂ 3) (c y) 0 := hPositive (c y) (c.map_source hy)
        exact False.elim ((ne_of_gt hp') hz)
      · intro hyK
        exact False.elim (hNoK y hy hyK)
    have hFrontier (y : S) (hy : y ∈ c.source) :
        (𝓡∂ 3) (c y) ∈ frontier (Set.range (𝓡∂ 3)) ↔ y.val ∈ K := by
      rw [frontier_range_modelWithCornersEuclideanHalfSpace]
      change (0 = (𝓡∂ 3) (c y) 0) ↔ y.val ∈ K
      exact eq_comm.trans (hRadial y hy)
    refine ⟨{ chart := c
              De := De
              De_open := hDeOpen
              Ve := Ve
              Ve_smooth := hVe
              target_subset_De := hTarget
              inverse_physical := hInverse
              Gd := Set.univ
              Gd_open := isOpen_univ
              Fd := Fd
              Fd_smooth := hFd.contDiffOn
              source_subset_Gd := Set.subset_univ _
              forward_physical := hForward
              radial_zero_iff := hRadial
              frontier_iff := hFrontier },hp⟩

end KnotHolonomy.ProofExecution20261021.Task0304ActualCompactPageBoundaryAtlas

namespace KnotHolonomy.ProofExecution20261021.Task0304ActualCompactPageBoundaryAtlas

open M465ActualPositivePageCollarFragment
open M474SignedCollarForwardCoordinates
open M500ActualBoundaryChartBuilder
open KnotHolonomy.ProofExecution20261021.M480AmbientHalfspaceAtlasGlue
open KnotHolonomy.ProofExecution20261021.M461ActualCompactPageCarrierFragment

/-- ONE actual original-packet bundle supplies the entire literal compact page,
its actual smooth boundary atlas and SAME Sigma boundary parametrization. -/
theorem ball_safe_packet_actual_compact_page_boundary_atlas :
∀ (e : (Plane × Plane) ≃L[ℝ] SphereChart.E4)
          (c : Plane ≃L[ℝ] ℂ)
          (m : ℕ) (hm : 0 < m) (h2 : 2 ≤ m)
          (w : ClassicalSliceWitness.{u} (targetKnot m))
          (P : BallSafeChosenPacket m hm h2 w),
          ∃ cSigma : ChartedSpace Plane P.Sigma,
            letI : ChartedSpace Plane P.Sigma := cSigma
            ∃ hM : IsManifold (𝓡 2) ∞ P.Sigma,
              letI : IsManifold (𝓡 2) ∞ P.Sigma := hM
              ContMDiff (𝓡 2) 𝓘(ℝ,SphereChart.E4) ∞ P.iSigma ∧
              (∀ p : P.Sigma, Injective
                (mfderiv (𝓡 2) 𝓘(ℝ,SphereChart.E4) P.iSigma p)) ∧
              ∃ C : Set (OpenPartialHomeomorph P.Sigma Plane),
                (∀ p : P.Sigma, ∃ d ∈ C, p ∈ d.source) ∧
                C ⊆ IsManifold.maximalAtlas (𝓡 2) ∞ P.Sigma ∧
                (∀ d1 ∈ C, ∀ d2 ∈ C,
                  ∀ y ∈ (d1.symm.trans d2).source,
                    0 < LinearMap.det (fderiv ℝ (d1.symm.trans d2) y).toLinearMap) ∧
                ∃ A : ∀ p : P.Sigma, LocalNormalChartData e P.iSigma C p,
                  ∃ hZero : ∀ p : P.Sigma, ∀ y ∈ (A p).E.source,
                      y ∈ P.K ↔ ((A p).E y).2 = 0,
                    (∀ p q : P.Sigma,
                      overlapRelativeFunctional.{u} c (A p).E (A q).E (A q).E P.K
                        (hZero q) (fun _ hx => hx.2) =
                      overlapRelativeFunctional.{u} c (A p).E (A q).E (A p).E P.K
                        (hZero p) (fun _ hx => hx.1)) ∧
                    ∃ mu : H1Z (ULift.{u} {x : SphereChart.E4 // x ∉ P.K}) →ₗ[ℤ] ℤ,
                      ∃ F : C(ULift.{u} {x : SphereChart.E4 // x ∉ P.K}, AddCircle (1 : ℝ)),
(
(
(((∀ (x : ULift.{u} {x : SphereChart.E4 // x ∉ P.K})
                                              (gamma : Path x x) (Gamma : C(I, ℝ)),
                                              (∀ s, (Gamma s : AddCircle (1 : ℝ)) = F (gamma s)) →
                                              Gamma 1 - Gamma 0 = (mu (loopClassZ gamma) : ℝ)) ∧
                                            ∀ (p : P.Sigma) (a : Plane) (D : ProductBallData c (A p).E a),
                                              mu (((H1ZFunctor.{u}).map (TopCat.ofHom
                                                  (globalPuncturedPatchInclusion.{u} c (A p).E P.K a D))).hom
                                                (loopClassZ (liftedPatchPositiveLoop.{u} c (A p).E P.K (hZero p) a D))) = 1 ∧
                                              let gamma := (liftedPatchPositiveLoop.{u} c (A p).E P.K (hZero p) a D).map
                                                (globalPuncturedPatchInclusion.{u} c (A p).E P.K a D).continuous
                                              ∀ (r : ℝ) (hr : F (gamma 0) = (r : AddCircle (1 : ℝ))),
                                                let Gamma := (AddCircle.isCoveringMap_coe (1 : ℝ)).liftPath
                                                  (F.comp gamma.toContinuousMap) r hr
                                                Gamma 0 = r ∧
                                                  (∀ s, (Gamma s : AddCircle (1 : ℝ)) = F (gamma s)) ∧
                                                  Gamma 1 - r = 1) ∧
                        ∀ (p : P.Sigma) (a : Plane) (D : ProductBallData c (A p).E a),
                          let theta : C(ULift.{u} (PuncturedPatch c (A p).E P.K a D), AddCircle (1 : ℝ)) :=
                            (AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)).symm.toContinuousMap.comp
                              ((⟨ULift.down, continuous_uliftDown⟩ : C(ULift.{u} Circle, Circle)).comp
                                (liftedPuncturedPatchCircleHomotopyEquiv c (A p).E P.K (hZero p) a D).toFun)
                          ∃ h : C(ULift.{u} (PuncturedPatch c (A p).E P.K a D), ℝ),
                            ∀ y : ULift.{u} (PuncturedPatch c (A p).E P.K a D),
                              (h y : AddCircle (1 : ℝ)) =
                                F ((globalPuncturedPatchInclusion.{u} c (A p).E P.K a D) y) - theta y) ∧
(∀ p : P.Sigma, Module.finrank ℝ (normalPlane P.Sigma P.iSigma p) = 2) ∧
(∀ p : P.Sigma, (normalProjector P.Sigma P.iSigma p).range =
  normalPlane P.Sigma P.iSigma p) ∧
Continuous (fun p : P.Sigma => normalProjector P.Sigma P.iSigma p) ∧
∀ (p : P.Sigma) (a : Plane) (D : ProductBallData c (A p).E a),
  let T : Type := ↥(Metric.ball a D.ρ)
  let R : Type := BoundedRadius D.η
  let r0 : R := ⟨D.η / 2, by constructor <;> linarith [D.normal_positive]⟩
  let theta : C(ULift.{u} (PuncturedPatch c (A p).E P.K a D), AddCircle (1 : ℝ)) :=
    (AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)).symm.toContinuousMap.comp
      ((⟨ULift.down, continuous_uliftDown⟩ : C(ULift.{u} Circle, Circle)).comp
        (liftedPuncturedPatchCircleHomotopyEquiv c (A p).E P.K (hZero p) a D).toFun)
  ∃ J : ((T × R) × AddCircle (1 : ℝ)) ≃ₜ
      ULift.{u} (PuncturedPatch c (A p).E P.K a D),
    (∀ (b : T × R) (z : AddCircle (1 : ℝ)),
      J (b,z) = ULift.up
        ((puncturedPatchHomeomorph c (A p).E P.K (hZero p) a D).symm
          (b.1,(puncturedDiskPolar D.η).symm
            ((AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)) z,b.2)))) ∧
    (∀ (b : T × R) (z : AddCircle (1 : ℝ)), theta (J (b,z)) = z) ∧
    ∃ h : C(ULift.{u} (PuncturedPatch c (A p).E P.K a D), ℝ),
      (∀ y : ULift.{u} (PuncturedPatch c (A p).E P.K a D),
        (h y : AddCircle (1 : ℝ)) =
          F ((globalPuncturedPatchInclusion.{u} c (A p).E P.K a D) y) - theta y) ∧
      ∃ k : C(T, ℝ),
        (∀ v : T, k v = h (J ((v,r0),0))) ∧
      (∀ v : T, (k v : AddCircle (1 : ℝ)) =
        F ((globalPuncturedPatchInclusion.{u} c (A p).E P.K a D) (J ((v,r0),0)))) ∧
      (∀ (v : T) (r : R) (z : AddCircle (1 : ℝ)),
        F ((globalPuncturedPatchInclusion.{u} c (A p).E P.K a D) (J ((v,r),z))) -
          (F ((globalPuncturedPatchInclusion.{u} c (A p).E P.K a D) (J ((v,r0),0))) + z) =
            ((h (J ((v,r),z)) - k v : ℝ) : AddCircle (1 : ℝ))) ∧
      ∃ H : C(I × ((T × R) × AddCircle (1 : ℝ)), AddCircle (1 : ℝ)),
        (∀ (t : I) (v : T) (r : R) (z : AddCircle (1 : ℝ)),
          H (t,((v,r),z)) =
            F ((globalPuncturedPatchInclusion.{u} c (A p).E P.K a D) (J ((v,r),z))) -
              (((t : ℝ) * (h (J ((v,r),z)) - k v) : ℝ) : AddCircle (1 : ℝ))) ∧
        (∀ (b : T × R) (z : AddCircle (1 : ℝ)), H (0,(b,z)) =
          F ((globalPuncturedPatchInclusion.{u} c (A p).E P.K a D) (J (b,z)))) ∧
        (∀ (v : T) (r : R) (z : AddCircle (1 : ℝ)), H (1,((v,r),z)) =
          F ((globalPuncturedPatchInclusion.{u} c (A p).E P.K a D) (J ((v,r0),0))) + z) ∧
        (∀ (v : T) (r : R) (z : AddCircle (1 : ℝ)),
          H (1,((v,r),z)) - z = (k v : AddCircle (1 : ℝ))) ∧
        (∀ (t : I) (v : T), H (t,((v,r0),0)) =
          F ((globalPuncturedPatchInclusion.{u} c (A p).E P.K a D) (J ((v,r0),0)))) ∧
        (∀ (v : T) (r : R) (z w : AddCircle (1 : ℝ)),
          H (1,((v,r),z+w)) = H (1,((v,r),z)) + w) ∧
        (∀ (v : T) (r1 r2 : R) (z : AddCircle (1 : ℝ)),
          H (1,((v,r1),z)) = H (1,((v,r2),z)))
) ∧
let columns : SphereChart.E4 → SphereChart.E4 → Plane →L[ℝ] SphereChart.E4 :=
  fun a b =>
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).smulRight a +
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).smulRight b
let detTN : OpenPartialHomeomorph P.Sigma Plane → P.Sigma →
    SphereChart.E4 → SphereChart.E4 → ℝ := fun d p a b =>
  LinearMap.det
    (e.symm.toContinuousLinearMap.comp
      ((fderiv ℝ (fun z : Plane => P.iSigma (d.symm z)) (d p)).comp
        (ContinuousLinearMap.fst ℝ Plane Plane) +
        (columns a b).comp (ContinuousLinearMap.snd ℝ Plane Plane))).toLinearMap
∃ (oN : (p : P.Sigma) → Orientation ℝ (normalPlane P.Sigma P.iSigma p) (Fin 2))
    (quarterTurn : P.Sigma → (SphereChart.E4 →L[ℝ] SphereChart.E4))
    (R : C(Circle × normalTotalSpace P.Sigma P.iSigma, normalTotalSpace P.Sigma P.iSigma))
    (Ru : C(Circle × unitNormalTotalSpace P.Sigma P.iSigma, unitNormalTotalSpace P.Sigma P.iSigma)),
(Continuous quarterTurn ∧
  (∀ (p : P.Sigma) (d : OpenPartialHomeomorph P.Sigma Plane), d ∈ C → p ∈ d.source →
    ∀ b : Basis (Fin 2) ℝ (normalPlane P.Sigma P.iSigma p),
      b.orientation = oN p ↔ 0 < detTN d p (b 0 : SphereChart.E4) (b 1 : SphereChart.E4)) ∧
  (∀ (p : P.Sigma) (b : OrthonormalBasis (Fin 2) ℝ (normalPlane P.Sigma P.iSigma p)),
    b.toBasis.orientation = oN p →
      quarterTurn p = InnerProductSpace.rankOne ℝ (b 1 : SphereChart.E4) (b 0 : SphereChart.E4) -
        InnerProductSpace.rankOne ℝ (b 0 : SphereChart.E4) (b 1 : SphereChart.E4)) ∧
  (∀ p : P.Sigma, (quarterTurn p).comp (quarterTurn p) = -(normalProjector P.Sigma P.iSigma p) ∧
    (quarterTurn p).range = normalPlane P.Sigma P.iSigma p ∧
    (∀ v ∈ tangentPlane P.Sigma P.iSigma p, quarterTurn p v = 0) ∧
    (∀ v w : SphereChart.E4, ⟪quarterTurn p v,w⟫_ℝ = -⟪v,quarterTurn p w⟫_ℝ) ∧
    (∀ v ∈ normalPlane P.Sigma P.iSigma p, ‖quarterTurn p v‖ = ‖v‖)) ∧
  (∀ (z : Circle) (v : normalTotalSpace P.Sigma P.iSigma),
    normalProjection P.Sigma P.iSigma (R (z,v)) = normalProjection P.Sigma P.iSigma v ∧
    (R (z,v)).val.2 = (z : ℂ).re • v.val.2 + (z : ℂ).im • quarterTurn v.val.1 v.val.2 ∧
    ‖(R (z,v)).val.2‖ = ‖v.val.2‖) ∧
  (∀ v : normalTotalSpace P.Sigma P.iSigma, R (1,v) = v) ∧
  (∀ (z w : Circle) (v : normalTotalSpace P.Sigma P.iSigma), R (z*w,v) = R (z,R (w,v))) ∧
  (∀ z : Circle, Bijective (fun v : normalTotalSpace P.Sigma P.iSigma => R (z,v))) ∧
  (∀ (z : Circle) (v : unitNormalTotalSpace P.Sigma P.iSigma),
    unitNormalProjection P.Sigma P.iSigma (Ru (z,v)) = unitNormalProjection P.Sigma P.iSigma v ∧
    (Ru (z,v)).val.2 = (z : ℂ).re • v.val.2 + (z : ℂ).im • quarterTurn v.val.1 v.val.2 ∧
    R (z,⟨v.val,v.property.1⟩) = ⟨(Ru (z,v)).val,(Ru (z,v)).property.1⟩) ∧
  (∀ v : unitNormalTotalSpace P.Sigma P.iSigma, Ru (1,v) = v) ∧
  (∀ (z w : Circle) (v : unitNormalTotalSpace P.Sigma P.iSigma), Ru (z*w,v) = Ru (z,Ru (w,v))) ∧
  (∀ z : Circle, Bijective (fun v : unitNormalTotalSpace P.Sigma P.iSigma => Ru (z,v))) ∧
  (∀ (v w : unitNormalTotalSpace P.Sigma P.iSigma),
    unitNormalProjection P.Sigma P.iSigma v = unitNormalProjection P.Sigma P.iSigma w →
      ∃! z : Circle, Ru (z,v) = w) ∧
  (∀ (z : Circle) (v : unitNormalTotalSpace P.Sigma P.iSigma), Ru (z,v) = v ↔ z = 1)) ∧
let cMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  LinearMap.toMatrix ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis)
    Complex.basisOneI c.toLinearEquiv.toLinearMap
let δc : ℝ := cMatrix.det
let «σ» : ℤ := if 0 < δc then 1 else -1
δc ≠ 0 ∧ («σ» = 1 ∨ «σ» = -1) ∧
∃ (muG : H1Z (ULift.{u} {x : SphereChart.E4 // x ∉ P.K}) →ₗ[ℤ] ℤ)
  (G : C(ULift.{u} {x : SphereChart.E4 // x ∉ P.K}, AddCircle (1 : ℝ))),
  (∀ y, G y = «σ» • F y) ∧
  (∀ z, muG z = «σ» * mu z) ∧
  LinearMap.ker muG = LinearMap.ker mu ∧
  (∀ (x : ULift.{u} {x : SphereChart.E4 // x ∉ P.K})
      (gamma : Path x x) (Gamma : C(I, ℝ)),
    (∀ s, (Gamma s : AddCircle (1 : ℝ)) = G (gamma s)) →
      Gamma 1 - Gamma 0 = (muG (loopClassZ gamma) : ℝ)) ∧
  (
  ∀ (p : P.Sigma) (D : ProductBallData c (A p).E (0 : Plane)),
    ∃ ε0 : ℝ, 0 < ε0 ∧
      ∀ (b : OrthonormalBasis (Fin 2) ℝ (normalPlane P.Sigma P.iSigma p)),
        b.toBasis.orientation = oN p →
        ∀ ε : ℝ, 0 < ε → ε < ε0 →
          ∃ nu : C(Circle, PuncturedPatch c (A p).E P.K (0 : Plane) D),
            (∀ z : Circle, (nu z).val = P.iSigma p + ε •
              ((z : ℂ).re • (b 0 : SphereChart.E4) +
                (z : ℂ).im • (b 1 : SphereChart.E4))) ∧
            quarterTurn p (b 0 : SphereChart.E4) = (b 1 : SphereChart.E4) ∧
            ∃ v0 : unitNormalTotalSpace P.Sigma P.iSigma,
              v0.val.1 = p ∧ v0.val.2 = (b 0 : SphereChart.E4) ∧
              (∀ z : Circle,
                (nu z).val = P.iSigma p + ε • (Ru (z,v0)).val.2 ∧
                (nu z).val = P.iSigma p + ε •
                  (R (z,⟨v0.val,v0.property.1⟩)).val.2) ∧
            let localGamma := (positiveLoop.map nu.continuous).map
              (continuous_uliftUp (X := PuncturedPatch c (A p).E P.K (0 : Plane) D))
            let gamma := localGamma.map
              (globalPuncturedPatchInclusion.{u} c (A p).E P.K (0 : Plane) D).continuous
            loopClassZ localGamma = «σ» • loopClassZ
              (liftedPatchPositiveLoop.{u} c (A p).E P.K (hZero p) (0 : Plane) D) ∧
            mu (loopClassZ gamma) = «σ» ∧ muG (loopClassZ gamma) = 1 ∧
            (∀ Gamma : C(I, ℝ),
              (∀ s, (Gamma s : AddCircle (1 : ℝ)) = F (gamma s)) →
                Gamma 1 - Gamma 0 = («σ» : ℝ)) ∧
            (∀ Gamma : C(I, ℝ),
              (∀ s, (Gamma s : AddCircle (1 : ℝ)) = G (gamma s)) →
                Gamma 1 - Gamma 0 = 1)
  ) ∧
let N := normalTotalSpace P.Sigma P.iSigma
let T : N → SphereChart.E4 := fun z => P.iSigma z.val.1 + z.val.2
∃ (epsilonTube : ℝ) (hEpsilonTube : 0 < epsilonTube),
  let D : Set N := {z | ‖z.val.2‖ < epsilonTube}
  ∃ hU : IsOpen (T '' D),
    let U : TopologicalSpace.Opens SphereChart.E4 := ⟨T '' D,hU⟩
    ∃ H : D ≃ₜ U,
      (∀ z : D, (H z).val = T z.val) ∧
      let piTube : U → P.Sigma := fun y => (H.symm y).val.val.1
      let nuTube : U → SphereChart.E4 := fun y => (H.symm y).val.val.2
      ContMDiff 𝓘(ℝ,SphereChart.E4) (𝓡 2) ∞ piTube ∧
      ContMDiff 𝓘(ℝ,SphereChart.E4) 𝓘(ℝ,SphereChart.E4) ∞ nuTube ∧
      (∀ y : U, nuTube y ∈ normalPlane P.Sigma P.iSigma (piTube y) ∧
        ‖nuTube y‖ < epsilonTube ∧ P.iSigma (piTube y) + nuTube y = y.val) ∧
      (∀ p : P.Sigma, ∃ hp : ‖(0 : SphereChart.E4)‖ < epsilonTube,
        let zp : D := ⟨⟨(p,0),(normalPlane P.Sigma P.iSigma p).zero_mem⟩,hp⟩
        (H zp).val = P.iSigma p ∧ piTube (H zp) = p ∧ nuTube (H zp) = 0) ∧
      (∀ z : D, z.val.val.2 ≠ 0 → (H z).val ∉ Set.range P.iSigma) ∧
      (∀ z : D, z.val.val.2 ≠ 0 → (H z).val ∉ P.K) ∧
      let Y := unitNormalTotalSpace P.Sigma P.iSigma
      let circleTime : ℝ → Circle := fun t =>
        AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)
          (t : AddCircle (1 : ℝ))
      let rho : ℝ → Y → Y := fun t v => Ru (circleTime t,v)
      Continuous (fun tv : ℝ × Y => rho tv.1 tv.2) ∧
      (∀ v : Y, rho 0 v = v) ∧
      (∀ s t : ℝ, ∀ v : Y, rho (s+t) v = rho s (rho t v)) ∧
      (∀ v : Y, rho 1 v = v) ∧
      (
      ∀ (r : ℝ), 0 < r → r < epsilonTube →
        ∃ E : C(Y, ULift.{u} {x : SphereChart.E4 // x ∉ P.K}),
          (∀ v : Y, (E v).down.val = P.iSigma v.val.1 + r • v.val.2) ∧
          (∀ v : Y, ∀ ell : C(I, ℝ),
            (∀ s : I, (ell s : AddCircle (1 : ℝ)) =
              G (E (rho (s : ℝ) v))) →
            ell 1 - ell 0 = 1) ∧
          let f : C(Y, AddCircle (1 : ℝ)) := G.comp E
          ∃ Q : C(Y, ℝ), ∃ g : C(Y, AddCircle (1 : ℝ)),
            (∀ v : Y, g v = f v + (Q v : AddCircle (1 : ℝ))) ∧
            (∀ t : ℝ, ∀ v : Y, g (rho t v) = (t : AddCircle (1 : ℝ)) + g v) ∧
             ∃ s0 : C(P.Sigma,SphereChart.E4),
               (∀ p : P.Sigma, s0 p ∈ normalPlane P.Sigma P.iSigma p ∧ ‖s0 p‖ = 1) ∧
               (∀ v : Y, g v = 0 ↔ v.val.2 = s0 v.val.1) ∧
               ∃ sInfinity : P.Sigma → SphereChart.E4,
                 ContMDiff (𝓡 2) 𝓘(ℝ,SphereChart.E4) ∞ sInfinity ∧
                 (∀ p : P.Sigma, sInfinity p ∈ normalPlane P.Sigma P.iSigma p ∧
                   ‖sInfinity p‖ = 1) ∧
                 (∀ p : P.Sigma, ‖sInfinity p - s0 p‖ < (1 / 2 : ℝ)) ∧
                  let tInfinity : P.Sigma → SphereChart.E4 :=
                    fun p => quarterTurn p (sInfinity p)
                  ContMDiff (𝓡 2) 𝓘(ℝ,SphereChart.E4) ∞ tInfinity ∧
                  (∀ p : P.Sigma, tInfinity p ∈ normalPlane P.Sigma P.iSigma p ∧
                    ‖tInfinity p‖ = 1 ∧ ⟪sInfinity p,tInfinity p⟫_ℝ = 0) ∧
                  ∀ p : P.Sigma,
                    ∃ B : OrthonormalBasis (Fin 2) ℝ (normalPlane P.Sigma P.iSigma p),
                      (B 0 : SphereChart.E4) = sInfinity p ∧
                      (B 1 : SphereChart.E4) = tInfinity p ∧
                        B.toBasis.orientation = oN p
      ) ∧
      let rAnchor : Set.Ioo (0 : ℝ) epsilonTube :=
        ⟨epsilonTube / 2, by constructor <;> linarith⟩
        ∃ E : C(Y, ULift.{u} {x : SphereChart.E4 // x ∉ P.K}),
          (∀ v : Y, (E v).down.val = P.iSigma v.val.1 + (rAnchor : ℝ) • v.val.2) ∧
          (∀ v : Y, ∀ ell : C(I, ℝ),
            (∀ s : I, (ell s : AddCircle (1 : ℝ)) =
              G (E (rho (s : ℝ) v))) →
            ell 1 - ell 0 = 1) ∧
          let f : C(Y, AddCircle (1 : ℝ)) := G.comp E
          ∃ Q : C(Y, ℝ), ∃ g : C(Y, AddCircle (1 : ℝ)),
            (∀ v : Y, g v = f v + (Q v : AddCircle (1 : ℝ))) ∧
            (∀ t : ℝ, ∀ v : Y, g (rho t v) = (t : AddCircle (1 : ℝ)) + g v) ∧
             ∃ s0 : C(P.Sigma,SphereChart.E4),
               (∀ p : P.Sigma, s0 p ∈ normalPlane P.Sigma P.iSigma p ∧ ‖s0 p‖ = 1) ∧
               (∀ v : Y, g v = 0 ↔ v.val.2 = s0 v.val.1) ∧
               ∃ sInfinity : P.Sigma → SphereChart.E4,
                 ContMDiff (𝓡 2) 𝓘(ℝ,SphereChart.E4) ∞ sInfinity ∧
                 (∀ p : P.Sigma, sInfinity p ∈ normalPlane P.Sigma P.iSigma p ∧
                   ‖sInfinity p‖ = 1) ∧
                 (∀ p : P.Sigma, ‖sInfinity p - s0 p‖ < (1 / 2 : ℝ)) ∧
                  let tInfinity : P.Sigma → SphereChart.E4 :=
                    fun p => quarterTurn p (sInfinity p)
                  ContMDiff (𝓡 2) 𝓘(ℝ,SphereChart.E4) ∞ tInfinity ∧
                  (∀ p : P.Sigma, tInfinity p ∈ normalPlane P.Sigma P.iSigma p ∧
                    ‖tInfinity p‖ = 1 ∧ ⟪sInfinity p,tInfinity p⟫_ℝ = 0) ∧
                  (
                  ∀ p : P.Sigma,
                    ∃ B : OrthonormalBasis (Fin 2) ℝ (normalPlane P.Sigma P.iSigma p),
                      (B 0 : SphereChart.E4) = sInfinity p ∧
                      (B 1 : SphereChart.E4) = tInfinity p ∧
                        B.toBasis.orientation = oN p
                  ) ∧
          ∃ unitNu : C(P.Sigma,Y),
            (∀ p : P.Sigma, (unitNu p).val = (p,sInfinity p)) ∧
          ∃ b : C(P.Sigma,ℝ),
            (∀ p : P.Sigma, (b p : AddCircle (1 : ℝ)) = g (unitNu p)) ∧
          ∃ psi : C(Y,Circle),
            (∀ v : Y, (psi v : ℂ) =
              Complex.mk ⟪sInfinity v.val.1,v.val.2⟫_ℝ
                ⟪tInfinity v.val.1,v.val.2⟫_ℝ) ∧
          ∃ phi : C(Y,AddCircle (1 : ℝ)),
            (∀ v : Y, phi v =
              (AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)).symm (psi v)) ∧
            (∀ p : P.Sigma, phi (unitNu p) = 0) ∧
            (∀ (t : ℝ) (v : Y), phi (rho t v) = (t : AddCircle (1 : ℝ)) + phi v) ∧
            (∀ v : Y, phi v = g v - (b v.val.1 : AddCircle (1 : ℝ))) ∧
          ∃ Ejoint : C((Set.Ioo (0 : ℝ) epsilonTube) × Y,
              ULift.{u} {x : SphereChart.E4 // x ∉ P.K}),
            (∀ rv : (Set.Ioo (0 : ℝ) epsilonTube) × Y,
              (Ejoint rv).down.val = P.iSigma rv.2.val.1 + rv.1.val • rv.2.val.2) ∧
            (∀ v : Y, Ejoint (rAnchor,v) = E v) ∧
          ∃ Djoint : C((Set.Ioo (0 : ℝ) epsilonTube) × Y,ℝ),
            (
            ∀ rv : (Set.Ioo (0 : ℝ) epsilonTube) × Y,
              phi rv.2 = G (Ejoint rv) + (Djoint rv : AddCircle (1 : ℝ))
            ) ∧
          let Z := ULift.{u} {x : SphereChart.E4 // x ∉ P.K}
          let Cinner : Set SphereChart.E4 :=
            (fun z : P.Sigma × SphereChart.E4 => P.iSigma z.1 + z.2) ''
              {z : P.Sigma × SphereChart.E4 |
                z.2 ∈ normalPlane P.Sigma P.iSigma z.1 ∧ ‖z.2‖ ≤ epsilonTube / 2}
          IsCompact Cinner ∧ IsClosed Cinner ∧ Cinner ⊆ (T '' D) ∧
          ∃ B : C(Z,ℝ),
            (∀ x : Z, x.down.val ∉ Cinner → B x = 0) ∧
            (∀ rv : (Set.Ioo (0 : ℝ) epsilonTube) × Y,
              B (Ejoint rv) =
                max 0 (min 1 ((epsilonTube / 2 - (rv.1 : ℝ)) / (epsilonTube / 4))) *
                  Djoint rv) ∧
          ∃ Gpolar : C(Z,AddCircle (1 : ℝ)),
            (∀ x : Z, Gpolar x = G x + (B x : AddCircle (1 : ℝ))) ∧
            (∀ x : Z, x.down.val ∉ Cinner → Gpolar x = G x) ∧
          ∃ hom : ContinuousMap.Homotopy G Gpolar,
            (∀ sx : I × Z, hom sx = G sx.2 +
              (((sx.1 : ℝ) * B sx.2 : ℝ) : AddCircle (1 : ℝ))) ∧
            (∀ rv : (Set.Ioo (0 : ℝ) epsilonTube) × Y,
              (rv.1 : ℝ) < epsilonTube / 4 → Gpolar (Ejoint rv) = phi rv.2) ∧
          ∃ PsiPolar : C(Z,Circle),
            (∀ x : Z, PsiPolar x =
              AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero) (Gpolar x)) ∧
            (
            ∀ rv : (Set.Ioo (0 : ℝ) epsilonTube) × Y,
              (rv.1 : ℝ) < epsilonTube / 4 → PsiPolar (Ejoint rv) = psi rv.2
            ) ∧
          ∃ hClosedK : IsClosed P.K,
          let O : TopologicalSpace.Opens SphereChart.E4 := ⟨P.Kᶜ,hClosedK.isOpen_compl⟩
          let Csmall : Set SphereChart.E4 :=
            (fun z : P.Sigma × SphereChart.E4 => P.iSigma z.1 + z.2) ''
              {z : P.Sigma × SphereChart.E4 |
                z.2 ∈ normalPlane P.Sigma P.iSigma z.1 ∧ ‖z.2‖ ≤ epsilonTube / 8}
          let S : Set O := {x | x.val ∈ Csmall}
          let N : Set O := {x | ∃ hx : x.val ∈ (T '' D),
            ‖nuTube ⟨x.val,hx⟩‖ < epsilonTube / 4}
          IsCompact Csmall ∧ IsClosed Csmall ∧ Csmall ⊆ (T '' D) ∧
          IsClosed S ∧ IsOpen N ∧ S ⊆ N ∧ N ∈ 𝓝ˢ S ∧
          ContMDiffOn 𝓘(ℝ,SphereChart.E4) 𝓘(ℝ,ℂ) ∞
            (fun x : O => (PsiPolar (ULift.up x) : ℂ)) N ∧
          ∃ a : C(O,ℂ),
            ContMDiff 𝓘(ℝ,SphereChart.E4) 𝓘(ℝ,ℂ) ∞ a ∧
            (∀ x : O, dist (a x) (PsiPolar (ULift.up x) : ℂ) < (1/4 : ℝ)) ∧
            EqOn a (fun x : O => (PsiPolar (ULift.up x) : ℂ)) S ∧
            (∀ x : O, a x ≠ 0) ∧
          ∃ PsiSmooth : C(Z,Circle),
            ContMDiff 𝓘(ℝ,SphereChart.E4) (𝓡 1) ∞
              (fun x : O => PsiSmooth (ULift.up x)) ∧
            (∀ x : O, (PsiSmooth (ULift.up x) : ℂ) = (‖a x‖⁻¹ : ℝ) • a x) ∧
            (∀ x : O, x ∈ S → PsiSmooth (ULift.up x) = PsiPolar (ULift.up x)) ∧
            (∀ rv : (Set.Ioo (0 : ℝ) epsilonTube) × Y,
              (rv.1 : ℝ) < epsilonTube / 8 → PsiSmooth (Ejoint rv) = psi rv.2) ∧
          ∃ homSmooth : ContinuousMap.Homotopy PsiPolar PsiSmooth,
            (∀ sx : I × Z, (homSmooth sx : ℂ) =
              (‖(PsiPolar sx.2 : ℂ) + (sx.1 : ℝ) •
                  (a sx.2.down - (PsiPolar sx.2 : ℂ))‖⁻¹ : ℝ) •
                ((PsiPolar sx.2 : ℂ) + (sx.1 : ℝ) •
                  (a sx.2.down - (PsiPolar sx.2 : ℂ)))) ∧
            (∀ (t : I) (x : Z), x.down ∈ S → homSmooth (t,x) = PsiPolar x) ∧
           let Contact : Set P.Sigma := {p | ‖P.iSigma p‖ = 1}
           let Outside : Type u := ULift.{u} {x : SphereChart.E4 // 1 < ‖x‖}
           ∃ outIncl : C(Outside,Z),
             (∀ x : Outside, (outIncl x).down.val = x.down.val) ∧
           ∃ L : C(Outside,ℝ),
             (∀ x : Outside, (L x : AddCircle (1 : ℝ)) = Gpolar (outIncl x)) ∧
           ∃ push : C(Contact,Outside),
             (∀ p : Contact,
               (push p).down.val = (1 + epsilonTube / 8) • P.iSigma p.val) ∧
           ∃ angleInfinity : P.Sigma → ℝ,
             ContMDiff (𝓡 2) 𝓘(ℝ) ∞ angleInfinity ∧
             (∀ p : Contact,
               |angleInfinity p.val - (L (push p) + (1 / 2 : ℝ))| < (1 / 8 : ℝ)) ∧
             let nuInward : P.Sigma → SphereChart.E4 := fun p =>
               Real.cos (2 * Real.pi * angleInfinity p) • sInfinity p +
                 Real.sin (2 * Real.pi * angleInfinity p) • tInfinity p
             ContMDiff (𝓡 2) 𝓘(ℝ,SphereChart.E4) ∞ nuInward ∧
             (∀ p : P.Sigma,
               nuInward p ∈ normalPlane P.Sigma P.iSigma p ∧ ‖nuInward p‖ = 1) ∧
             (∀ p : P.Sigma, ‖P.iSigma p‖ = 1 → ⟪P.iSigma p,nuInward p⟫_ℝ < 0) ∧
             ∃ delta : ℝ, 0 < delta ∧ delta < epsilonTube / 4 ∧
               (∀ p : P.Sigma, ∀ t : ℝ, 0 < t → t < delta →
                 ‖P.iSigma p + t • nuInward p‖ < 1) ∧
             let ExteriorClosed : Type := {x : O // 1 ≤ ‖x.val‖}
             ∃ Lbar : C(ExteriorClosed,ℝ),
               (∀ x : ExteriorClosed, (Lbar x : AddCircle (1 : ℝ)) =
                 Gpolar (ULift.up x.val)) ∧
               (∀ x : ExteriorClosed, ∀ y : Outside,
                 (outIncl y).down = x.val → Lbar x = L y) ∧
             ∃ Mbar : C(ExteriorClosed,ℝ),
               (∀ x : ExteriorClosed,
                 AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)
                   (Mbar x : AddCircle (1 : ℝ)) = PsiSmooth (ULift.up x.val)) ∧
               (∀ x : ExteriorClosed, x.val ∈ S → Mbar x = Lbar x) ∧
             ∃ rho : ℝ, 0 < rho ∧ rho < delta / 2 ∧ rho < epsilonTube / 32 ∧
             let Cprotect : Set SphereChart.E4 :=
               (fun z : P.Sigma × SphereChart.E4 => P.iSigma z.1 + z.2) ''
                 {z : P.Sigma × SphereChart.E4 |
                   z.2 ∈ normalPlane P.Sigma P.iSigma z.1 ∧ ‖z.2‖ ≤ rho}
             ∃ gauge : SphereChart.E4 → ℝ,
               ContDiff ℝ ∞ gauge ∧
               (∀ p : P.Sigma, ∀ v : SphereChart.E4,
                 v ∈ normalPlane P.Sigma P.iSigma p → ‖v‖ ≤ epsilonTube / 16 →
                   gauge (P.iSigma p + v) = angleInfinity p) ∧
               (∀ x : SphereChart.E4, x ∉ Csmall → gauge x = 0) ∧
             ∃ dSmooth : O → ℝ,
               ContMDiff 𝓘(ℝ,SphereChart.E4) 𝓘(ℝ) ∞ dSmooth ∧
               (∀ x : O, x.val ∈ Cprotect → dSmooth x = 0) ∧
             ∃ PsiRot : C(Z,Circle),
               (∀ x : Z, PsiRot x =
                 AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)
                   ((-gauge x.down.val : ℝ) : AddCircle (1 : ℝ)) * PsiSmooth x) ∧
             ∃ PsiSafe : C(Z,Circle),
               ContMDiff 𝓘(ℝ,SphereChart.E4) (𝓡 1) ∞
                 (fun x : O => PsiSafe (ULift.up x)) ∧
               (∀ x : Z, PsiSafe x =
                 AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)
                   ((dSmooth x.down - gauge x.down.val : ℝ) : AddCircle (1 : ℝ)) *
                     PsiSmooth x) ∧
               (∀ rv : (Set.Ioo (0 : ℝ) epsilonTube) × Y,
                 (rv.1 : ℝ) < rho → PsiSafe (Ejoint rv) =
                   AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)
                     ((-angleInfinity rv.2.val.1 : ℝ) : AddCircle (1 : ℝ)) * psi rv.2) ∧
               (∀ rv : (Set.Ioo (0 : ℝ) epsilonTube) × Y,
                 (rv.1 : ℝ) < rho →
                   (PsiSafe (Ejoint rv) = 1 ↔ rv.2.val.2 = nuInward rv.2.val.1)) ∧
               (∀ x : O, 1 ≤ ‖x.val‖ → PsiSafe (ULift.up x) ≠ 1) ∧
             ∃ Lsafe : C(ExteriorClosed,ℝ),
               (∀ x : ExteriorClosed,
                 AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)
                   (Lsafe x : AddCircle (1 : ℝ)) = PsiSafe (ULift.up x.val)) ∧
               (∀ x : ExteriorClosed,
                 -(63 / 64 : ℝ) < Lsafe x ∧ Lsafe x < -(1 / 64 : ℝ)) ∧
             ∃ homRotate : ContinuousMap.Homotopy PsiSmooth PsiRot,
               (∀ tx : I × Z, homRotate tx =
                 AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)
                   ((-(tx.1 : ℝ) * gauge tx.2.down.val : ℝ) : AddCircle (1 : ℝ)) *
                     PsiSmooth tx.2) ∧
             ∃ homSafe : ContinuousMap.Homotopy PsiRot PsiSafe,
               (∀ tx : I × Z, homSafe tx =
                 AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)
                   (((tx.1 : ℝ) * dSmooth tx.2.down : ℝ) : AddCircle (1 : ℝ)) *
                     PsiRot tx.2) ∧
               (∀ (t : I) (x : Z), x.down.val ∈ Cprotect → homSafe (t,x) = PsiRot x) ∧
               ∃ sigmaProtect : ℝ, 0 < sigmaProtect ∧ 2 * sigmaProtect < rho ∧
               let Csigma : Set SphereChart.E4 :=
                 (fun z : P.Sigma × SphereChart.E4 => P.iSigma z.1 + z.2) ''
                   {z : P.Sigma × SphereChart.E4 |
                     z.2 ∈ normalPlane P.Sigma P.iSigma z.1 ∧ ‖z.2‖ ≤ sigmaProtect}
               let Usigma : Set SphereChart.E4 :=
                 (fun z : P.Sigma × SphereChart.E4 => P.iSigma z.1 + z.2) ''
                   {z : P.Sigma × SphereChart.E4 |
                     z.2 ∈ normalPlane P.Sigma P.iSigma z.1 ∧ ‖z.2‖ < sigmaProtect}
               IsCompact Csigma ∧ IsClosed Csigma ∧ IsOpen Usigma ∧
               ∃ kappa : SphereChart.E4 → ℝ,
                 ContDiff ℝ ∞ kappa ∧ HasCompactSupport kappa ∧
                 tsupport kappa ⊆ {x : SphereChart.E4 | ‖x‖ < 1 ∧ x ∉ Csigma} ∧
                 (∀ x : SphereChart.E4, 1 ≤ ‖x‖ → kappa x = 0) ∧
                 (∀ x : SphereChart.E4, x ∈ Usigma → kappa x = 0) ∧
               ∃ PsiReg : C(Z,Circle),
                 ContMDiff 𝓘(ℝ,SphereChart.E4) (𝓡 1) ∞
                   (fun x : O => PsiReg (ULift.up x)) ∧
                 (∀ x : Z, PsiReg x =
                   AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)
                     ((-kappa x.down.val : ℝ) : AddCircle (1 : ℝ)) * PsiSafe x) ∧
                 (∀ x : Z, (1 ≤ ‖x.down.val‖ ∨ x.down.val ∈ Usigma) →
                   PsiReg x = PsiSafe x) ∧
                 (∀ rv : (Set.Ioo (0 : ℝ) epsilonTube) × Y,
                   (rv.1 : ℝ) < sigmaProtect → PsiReg (Ejoint rv) =
                     AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)
                       ((-angleInfinity rv.2.val.1 : ℝ) : AddCircle (1 : ℝ)) * psi rv.2) ∧
                 (∀ rv : (Set.Ioo (0 : ℝ) epsilonTube) × Y,
                   (rv.1 : ℝ) < sigmaProtect →
                     (PsiReg (Ejoint rv) = 1 ↔ rv.2.val.2 = nuInward rv.2.val.1)) ∧
                 (∀ x : O, 1 ≤ ‖x.val‖ → PsiReg (ULift.up x) ≠ 1) ∧
               ∃ homReg : ContinuousMap.Homotopy PsiSafe PsiReg,
                 (∀ tx : I × Z, homReg tx =
                   AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)
                     ((-(tx.1 : ℝ) * kappa tx.2.down.val : ℝ) : AddCircle (1 : ℝ)) *
                       PsiSafe tx.2) ∧
                 (∀ (t : I) (x : Z), (1 ≤ ‖x.down.val‖ ∨ x.down.val ∈ Usigma) →
                   homReg (t,x) = PsiSafe x) ∧
               ∃ (V : Set SphereChart.E4) (hV : IsOpen V) (hVO : V ⊆ P.Kᶜ),
                 (∀ x : O, PsiReg (ULift.up x) = 1 → x.val ∈ V) ∧
               ∃ fReg : SphereChart.E4 → ℝ,
                 ContDiffOn ℝ ∞ fReg V ∧
                 (∀ (x : SphereChart.E4) (hx : x ∈ V),
                   AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)
                     (fReg x : AddCircle (1 : ℝ)) =
                       PsiReg (ULift.up (⟨x,hVO hx⟩ : O))) ∧
                 (∀ x : SphereChart.E4, x ∈ V → |fReg x| < (1/4 : ℝ)) ∧
                 (∀ (x : SphereChart.E4) (hx : x ∈ V),
                   fReg x = 0 ↔ PsiReg (ULift.up (⟨x,hVO hx⟩ : O)) = 1) ∧
                 (∀ x : SphereChart.E4, x ∈ V → fReg x = 0 →
                   fderiv ℝ fReg x ≠ 0) ∧
                 let S : Set SphereChart.E4 :=
                   P.K ∪ {x : SphereChart.E4 | ∃ hx : x ∉ P.K,
                     PsiReg (ULift.up (⟨x,hx⟩ : {x : SphereChart.E4 // x ∉ P.K})) = 1}
                 let W : Type u := ULift.{u} ↥S
                 let incl : W → SphereChart.E4 := fun w => w.down.val
                 IsClosed S ∧ IsCompact S ∧
                 S ⊆ Metric.closedBall (0 : SphereChart.E4) 1 ∧
                 CompactSpace W ∧ _root_.Topology.IsEmbedding incl ∧
                 ∃ csW : ChartedSpace (EuclideanHalfSpace 3) W,
                   letI : ChartedSpace (EuclideanHalfSpace 3) W := csW
                   IsManifold (𝓡∂ 3) ∞ W ∧
                   ContMDiff (𝓡∂ 3) 𝓘(ℝ,SphereChart.E4) ∞ incl ∧
                   ModelWithCorners.boundary («I» := (𝓡∂ 3)) W =
                     {w : W | incl w ∈ P.K} ∧
                   ∃ b : P.Sigma ≃ₜ ↥(ModelWithCorners.boundary («I» := (𝓡∂ 3)) W),
                     ∀ p : P.Sigma, incl (b p).val = P.iSigma p
) := by
  classical
  intro e c m hm h2 w P
  have hParent :=
    Task0304ActualPacketRegularBoundarySafeCircle.ball_safe_packet_actual_regular_boundary_safe_circle
      e c m hm h2 w P
  rcases hParent with ⟨cSigma,hParent⟩
  letI : ChartedSpace Plane P.Sigma := cSigma
  refine ⟨cSigma,?_⟩
  rcases hParent with ⟨hM,hParent⟩
  letI : IsManifold (𝓡 2) ∞ P.Sigma := hM
  refine ⟨hM,?_⟩
  rcases hParent with ⟨hiSmooth,hiImm,C,hCover,hMax,hPositive,A,hZero,hAgree,mu,F,hParent⟩
  refine ⟨hiSmooth,hiImm,C,hCover,hMax,hPositive,A,hZero,?_⟩
  refine ⟨hAgree,mu,F,?_⟩
  rcases hParent with ⟨hEarlier,oN,quarterTurn,R,Ru,hActions,hDeltaC,hSign,muG,G,hG,hMuG,hKer,hGAll,hLocal,epsilonTube,hParent⟩
  refine ⟨hEarlier,oN,quarterTurn,R,Ru,hActions,hDeltaC,hSign,?_⟩
  refine ⟨muG,G,hG,hMuG,hKer,hGAll,hLocal,epsilonTube,?_⟩
  rcases hParent with ⟨hEpsilonTube,hU,H,hForward,hPi,hNu,hCoordinates,hZeroSection,hOffRange,hOffK,hTimeContinuous,hTimeZero,hTimeAdd,hTimeOne,hRadius,E,hParent⟩
  refine ⟨hEpsilonTube,hU,H,hForward,hPi,hNu,hCoordinates,hZeroSection,?_⟩
  refine ⟨hOffRange,hOffK,hTimeContinuous,hTimeZero,hTimeAdd,hTimeOne,hRadius,E,?_⟩
  rcases hParent with ⟨hE,hDegree,Q,g,hCorrection,hEquiv,s0,hs0,hGZero,sInfinity,hsInfinity,hNormalInfinity,hApproxInfinity,hTauSmooth,hTauNormal,hPointBasis,hParent⟩
  refine ⟨hE,hDegree,Q,g,hCorrection,hEquiv,s0,hs0,?_⟩
  refine ⟨hGZero,sInfinity,hsInfinity,hNormalInfinity,hApproxInfinity,hTauSmooth,hTauNormal,hPointBasis,?_⟩
  rcases hParent with ⟨unitNu,hUnitNu,b,hbUnit,psi,hPsi,phi,hPhi,hPhiZero,hPhiEquiv,hPhaseCompare,Ejoint,hJointFormula,hAnchor,Djoint,hJointCompare,hParent⟩
  refine ⟨unitNu,hUnitNu,b,hbUnit,psi,hPsi,phi,hPhi,?_⟩
  refine ⟨hPhiZero,hPhiEquiv,hPhaseCompare,Ejoint,hJointFormula,hAnchor,Djoint,hJointCompare,?_⟩
  rcases hParent with ⟨hCarrierCompact,hCarrierClosed,hCarrierSubset,B,hBzero,hBradial,Gpolar,hGpolar,hGpolarOutside,hom,hHom,hNear,PsiPolar,hPsiPolar,hNearPsi,hClosedK,hParent⟩
  refine ⟨hCarrierCompact,hCarrierClosed,hCarrierSubset,B,hBzero,hBradial,Gpolar,hGpolar,?_⟩
  refine ⟨hGpolarOutside,hom,hHom,hNear,PsiPolar,hPsiPolar,hNearPsi,hClosedK,?_⟩
  rcases hParent with ⟨hCcompact,hCclosed,hCsubset,hSclosed,hNopen,hSN,hNS,hNearSmooth,aComplex,haSmooth,haClose,haEq,haNZ,PsiSmooth,hPsiSmooth,hPsiNorm,hParent⟩
  refine ⟨hCcompact,hCclosed,hCsubset,hSclosed,hNopen,hSN,hNS,hNearSmooth,?_⟩
  refine ⟨aComplex,haSmooth,haClose,haEq,haNZ,PsiSmooth,hPsiSmooth,hPsiNorm,?_⟩
  rcases hParent with ⟨hPsiEq,hNearSmoothPsi,homSmooth,hHomLiteral,hHomFixed,outIncl,hOutIncl,L,hL,push,hPush,angleInfinity,hAngleSmooth,hAngleContact,hNuSmooth,hNuNormal,hParent⟩
  refine ⟨hPsiEq,hNearSmoothPsi,homSmooth,hHomLiteral,hHomFixed,outIncl,hOutIncl,L,?_⟩
  refine ⟨hL,push,hPush,angleInfinity,hAngleSmooth,hAngleContact,hNuSmooth,hNuNormal,?_⟩
  rcases hParent with ⟨hNuInward,delta,hDeltaPos,hDeltaQuarter,hPage,Lbar,hLbar,hLbarAgree,Mbar,hMbar,hMbarFixed,rho,hRho,hRhoDelta,hRhoEps,gauge,hParent⟩
  refine ⟨hNuInward,delta,hDeltaPos,hDeltaQuarter,hPage,Lbar,hLbar,hLbarAgree,?_⟩
  refine ⟨Mbar,hMbar,hMbarFixed,rho,hRho,hRhoDelta,hRhoEps,gauge,?_⟩
  rcases hParent with ⟨hGaugeSmooth,hGaugePoint,hGaugeOutside,dSmooth,hDSmooth,hDprotect,PsiRot,hPsiRotLiteral,PsiSafe,hSafeSmooth,hSafeLiteral,hSafeGerm,hSafeRay,hAvoid,Lsafe,hLsafePhase,hParent⟩
  refine ⟨hGaugeSmooth,hGaugePoint,hGaugeOutside,dSmooth,hDSmooth,hDprotect,PsiRot,hPsiRotLiteral,?_⟩
  refine ⟨PsiSafe,hSafeSmooth,hSafeLiteral,hSafeGerm,hSafeRay,hAvoid,Lsafe,hLsafePhase,?_⟩
  rcases hParent with ⟨hSafeSheet,homRotate,hHomRotateLiteral,homSafe,hHomSafeLiteral,hHomSafeFixed,
    sigmaProtect,hSigma,hTwoSigma,hCsigma,hCsigmaClosed,hUsigma,kappa,hKappa,hKappaCompact,
    hKappaSupport,hParent⟩
  refine ⟨hSafeSheet,homRotate,hHomRotateLiteral,homSafe,hHomSafeLiteral,hHomSafeFixed,sigmaProtect,hSigma,?_⟩
  refine ⟨hTwoSigma,hCsigma,hCsigmaClosed,hUsigma,kappa,hKappa,hKappaCompact,hKappaSupport,?_⟩
  rcases hParent with ⟨hKappaExterior,hKappaProtected,PsiReg,hRegSmooth,hRegLiteral,hRegFixed,
    hRegGerm,hRegRay,hRegAvoid,homReg,hHomRegLiteral,hHomRegFixed,V,hV,hVO,hFibre,hParent⟩
  refine ⟨hKappaExterior,hKappaProtected,PsiReg,hRegSmooth,hRegLiteral,hRegFixed,hRegGerm,hRegRay,?_⟩
  refine ⟨hRegAvoid,homReg,hHomRegLiteral,hHomRegFixed,V,hV,hVO,hFibre,?_⟩
  rcases hParent with ⟨fReg,hfReg,hfPhase,hfBound,hZeroiff,hRegDf⟩
  refine ⟨fReg,hfReg,hfPhase,hfBound,hZeroiff,hRegDf,?_⟩
  as_aux_lemma =>
    let Y := unitNormalTotalSpace P.Sigma P.iSigma
    let Z := ULift.{u} {x : SphereChart.E4 // x ∉ P.K}
    let Np : P.Sigma → Submodule ℝ SphereChart.E4 := normalPlane P.Sigma P.iSigma
    let Nt := normalTotalSpace P.Sigma P.iSigma
    let T : Nt → SphereChart.E4 := fun z => P.iSigma z.val.1 + z.val.2
    let D : Set Nt := {z | ‖z.val.2‖ < epsilonTube}
    let U : TopologicalSpace.Opens SphereChart.E4 := ⟨T '' D,hU⟩
    let O : TopologicalSpace.Opens SphereChart.E4 := ⟨P.Kᶜ,hClosedK.isOpen_compl⟩
    let nuInward : P.Sigma → SphereChart.E4 := fun p =>
      Real.cos (2 * Real.pi * angleInfinity p) • sInfinity p +
        Real.sin (2 * Real.pi * angleInfinity p) • quarterTurn p (sInfinity p)
    let psiReg : C(↥(P.Kᶜ),Circle) := actualCircleMapDown P.K PsiReg
    let S : Set SphereChart.E4 :=
      M465ActualPositivePageCollarFragment.actualPageCarrier P.K psiReg
    have hRange : Set.range P.iSigma = P.K := by
      ext x
      constructor
      · rintro ⟨p,rfl⟩
        exact p.down.property
      · intro hx
        exact ⟨ULift.up (⟨x,hx⟩ : ↥P.K),rfl⟩
    have hKBall : P.K ⊆ Metric.closedBall (0 : SphereChart.E4) 1 :=
      M500PacketBallBound.actual_packet_K_subset_closedBall m hm h2 w P
    have hAvoidReg : ∀ x : ↥(P.Kᶜ), 1 ≤ ‖x.val‖ → PsiReg (ULift.up x) ≠ 1 := by
      intro x hx
      exact hRegAvoid (⟨x.val,x.property⟩ : O) hx
    have hFibreReg : ∀ x : ↥(P.Kᶜ), PsiReg (ULift.up x) = 1 → x.val ∈ V := by
      intro x hx
      exact hFibre (⟨x.val,x.property⟩ : O) hx
    have hZeroReg : ∀ (x : SphereChart.E4) (hx : x ∈ V),
        fReg x = 0 ↔ PsiReg (ULift.up (⟨x,hVO hx⟩ : ↥(P.Kᶜ))) = 1 := by
      intro x hx
      exact hZeroiff x hx
    obtain ⟨hClosedPage,hCompactPage,hBallPage,_hOffBall,_hScalarSet,J,hJ,hJinv⟩ :=
      actual_lifted_compact_page_carrier P.K hClosedK hKBall PsiReg hAvoidReg
        V hVO hFibreReg fReg hZeroReg
    have hSigmaEps : sigmaProtect < epsilonTube := by
      have hrho : rho < epsilonTube := by linarith
      linarith
    have hRay : ∀ (p : P.Sigma) (r : ℝ), 0 < r → r < sigmaProtect →
        ∀ v : SphereChart.E4, v ∈ Np p → ‖v‖ = 1 →
        ∀ hx : P.iSigma p + r • v ∈ P.Kᶜ,
          psiReg ⟨P.iSigma p + r • v,hx⟩ = 1 ↔ v = nuInward p := by
      intro p r hr hrs v hv hvNorm hx
      let vY : Y := ⟨(p,v),hv,hvNorm⟩
      let rv : Set.Ioo (0 : ℝ) epsilonTube × Y :=
        (⟨r,hr,hrs.trans hSigmaEps⟩,vY)
      have heq : Ejoint rv = ULift.up (⟨P.iSigma p + r • v,hx⟩ : ↥(P.Kᶜ)) := by
        apply ULift.ext
        apply Subtype.ext
        exact hJointFormula rv
      change PsiReg (ULift.up (⟨P.iSigma p + r • v,hx⟩ : ↥(P.Kᶜ))) = 1 ↔ _
      rw [← heq]
      exact hRegRay rv hrs
    obtain ⟨hCollarOpen,_hKSmall,Cpage,hCpage,_hCzero,hCKpage,_hInverseCoords⟩ :=
      actual_positive_page_collar P.iSigma Np P.K psiReg nuInward
        hiSmooth.continuous hNuSmooth.continuous
        (fun p => (hNuNormal p).1) (fun p => (hNuNormal p).2)
        hRange epsilonTube sigmaProtect hSigma hSigmaEps U H hForward hOffK hUsigma hRay
    have hCharts := actual_page_chart_family P.Sigma P.iSigma nuInward Np
      P.K hClosedK hRange psiReg hiSmooth hNuSmooth
      (fun p => (hNuNormal p).1) (fun p => (hNuNormal p).2)
      epsilonTube sigmaProtect hSigma hSigmaEps U H hForward hPi hNu
      hCollarOpen Cpage hCpage hCKpage V hV fReg hfReg hRegDf J hJ hJinv
    choose pageChart hPageChart using hCharts
    let ePage : S → OpenPartialHomeomorph S (EuclideanHalfSpace 3) :=
      fun p => (pageChart p).chart
    let Ve : S → SphereChart.E3 → SphereChart.E4 := fun p => (pageChart p).Ve
    let De : S → Set SphereChart.E3 := fun p => (pageChart p).De
    let Fd : S → SphereChart.E4 → SphereChart.E3 := fun p => (pageChart p).Fd
    let Gd : S → Set SphereChart.E4 := fun p => (pageChart p).Gd
    have hTarget : ∀ p : S, (𝓡∂ 3) '' (ePage p).target ⊆ De p :=
      fun p => (pageChart p).target_subset_De
    have hInverse : ∀ p : S, ∀ y ∈ (ePage p).target,
        ((ePage p).symm y).val = Ve p ((𝓡∂ 3) y) :=
      fun p => (pageChart p).inverse_physical
    have hAmbient : ∀ p : S, (Subtype.val : S → SphereChart.E4) '' (ePage p).source ⊆ Gd p :=
      fun p => (pageChart p).source_subset_Gd
    have hForwardPage : ∀ p : S, ∀ x ∈ (ePage p).source,
        (𝓡∂ 3) ((ePage p) x) = Fd p x.val :=
      fun p => (pageChart p).forward_physical
    have hBoundaryPage : ∀ p x : S, x ∈ (ePage p).source →
        ((𝓡∂ 3) ((ePage p) x) ∈ frontier (Set.range (𝓡∂ 3)) ↔ x.val ∈ P.K) :=
      fun p => (pageChart p).frontier_iff
    have hKPage : P.K ⊆ S := fun _ hx => Or.inl hx
    obtain ⟨hCompactW,hEmbeddingW,csW,hManifoldW,hSmoothIncl,hBoundaryW,
        boundaryMap,hBoundaryMap⟩ :=
      actual_ulift_compact_page_boundary_packet.{u} S P.K hCompactPage hKPage
        ePage hPageChart Ve De Fd Gd (fun p => (pageChart p).Ve_smooth)
        (fun p => (pageChart p).Fd_smooth) hTarget hInverse hAmbient hForwardPage hBoundaryPage
    letI : ChartedSpace (EuclideanHalfSpace 3) (ULift.{u} S) := csW
    refine ⟨hClosedPage,hCompactPage,hBallPage,hCompactW,hEmbeddingW,csW,hManifoldW,hSmoothIncl,?_⟩
    exact ⟨hBoundaryW,boundaryMap,hBoundaryMap⟩

end KnotHolonomy.ProofExecution20261021.Task0304ActualCompactPageBoundaryAtlas
