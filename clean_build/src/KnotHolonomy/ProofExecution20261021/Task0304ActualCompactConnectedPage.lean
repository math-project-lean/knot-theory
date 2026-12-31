import KnotHolonomy.ProofExecution20261021.Task0304ActualCompactPagePositiveAtlas
import KnotHolonomy.ProofExecution20261021.Task0304ActualPacketSigmaConnected
import Batteries.Tactic.OpenPrivate
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.ContMDiff.Basic
import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.Geometry.Manifold.Immersion
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Constructions
import Mathlib.Topology.Homeomorph.Defs

/- M555 SOURCE ONLY. ONE M549 full producer, SAME original P and all parent
witnesses. Actual boundary-bearing component and literal Opens restricted CS.
Parents require Root actual strict binding before any native run. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
universe u v w
open Set Function Module IsManifold
open scoped Topology Manifold ContDiff

namespace M544BoundaryBearingConnectedComponent
open Set Function

variable {X : Type u} [TopologicalSpace X]
variable {Sigma : Type v} [TopologicalSpace Sigma]

private def boundaryComponent [Nonempty Sigma] (b : Sigma → X) : Set X :=
  connectedComponent (b (Classical.choice (inferInstance : Nonempty Sigma)))

variable [CompactSpace X] [T2Space X] [LocallyPathConnectedSpace X]
variable [ConnectedSpace Sigma]

/-- One actual component contains the entire boundary image; it is clopen,
compact and path connected, with the corresponding subtype instances supplied. -/
private theorem boundary_component_properties (b : Sigma → X) (hb : Continuous b) :
    Set.range b ⊆ boundaryComponent b ∧
    IsClopen (boundaryComponent b) ∧ IsCompact (boundaryComponent b) ∧
    IsPathConnected (boundaryComponent b) ∧
    CompactSpace ↥(boundaryComponent b) ∧
    PathConnectedSpace ↥(boundaryComponent b) ∧ T2Space ↥(boundaryComponent b) := by
  let p0 : Sigma := Classical.choice (inferInstance : Nonempty Sigma)
  have hC : boundaryComponent b = connectedComponent (b p0) := rfl
  have hImage : Set.range b ⊆ boundaryComponent b := by
    rw [hC]
    exact (isConnected_range hb).subset_connectedComponent ⟨p0,rfl⟩
  have hClopen : IsClopen (boundaryComponent b) := by
    rw [hC,← pathComponent_eq_connectedComponent (b p0)]
    exact IsClopen.pathComponent (b p0)
  have hCompact : IsCompact (boundaryComponent b) := hClopen.isClosed.isCompact
  have hPath : IsPathConnected (boundaryComponent b) := by
    rw [hC,← pathComponent_eq_connectedComponent (b p0)]
    exact isPathConnected_pathComponent
  exact ⟨hImage,hClopen,hCompact,hPath,isCompact_iff_compactSpace.mp hCompact,
    isPathConnected_iff_pathConnectedSpace.mp hPath,inferInstance⟩

/-- Choice of the boundary basepoint cannot select a different component. -/
private theorem boundary_component_at_every_boundary_point
    (b : Sigma → X) (hb : Continuous b) (p : Sigma) :
    boundaryComponent b = connectedComponent (b p) := by
  unfold boundaryComponent
  apply connectedComponent_eq
  exact (boundary_component_properties b hb).1 ⟨p,rfl⟩

private def boundaryLift (b : Sigma → X) (hb : Continuous b) :
    Sigma → ↥(boundaryComponent b) :=
  fun p => ⟨b p,(boundary_component_properties b hb).1 ⟨p,rfl⟩⟩

/-- Set-level preservation of the ENTIRE already-known boundary D. This says
nothing yet about the intrinsic manifold boundary of the open component. -/
private theorem boundary_restriction_preserves_entire_known_boundary
    (b : Sigma → X) (hb : Continuous b) (D : Set X) (hD : D = Set.range b) :
    Continuous (boundaryLift b hb) ∧
    (Subtype.val ∘ boundaryLift b hb = b) ∧
    Set.range (boundaryLift b hb) =
      (Subtype.val : ↥(boundaryComponent b) → X) ⁻¹' D ∧
    (Subtype.val : ↥(boundaryComponent b) → X) '' Set.range (boundaryLift b hb) = D ∧
    (Subtype.val : ↥(boundaryComponent b) → X) ''
      ((Subtype.val : ↥(boundaryComponent b) → X) ⁻¹' D) = D := by
  have hCont : Continuous (boundaryLift b hb) :=
    hb.subtype_mk (fun p => (boundary_component_properties b hb).1 ⟨p,rfl⟩)
  have hRange : Set.range (boundaryLift b hb) =
      (Subtype.val : ↥(boundaryComponent b) → X) ⁻¹' D := by
    ext z
    constructor
    · rintro ⟨p,rfl⟩
      change b p ∈ D
      rw [hD]
      exact ⟨p,rfl⟩
    · intro hz
      change z.val ∈ D at hz
      rw [hD] at hz
      obtain ⟨p,hp⟩ := hz
      exact ⟨p,Subtype.ext hp⟩
  have hImage : (Subtype.val : ↥(boundaryComponent b) → X) ''
      Set.range (boundaryLift b hb) = D := by
    ext x
    constructor
    · rintro ⟨z,⟨p,hpz⟩,hzx⟩
      rw [hD]
      exact ⟨p,(congrArg Subtype.val hpz).trans hzx⟩
    · intro hx
      rw [hD] at hx
      obtain ⟨p,rfl⟩ := hx
      exact ⟨boundaryLift b hb p,⟨p,rfl⟩,rfl⟩
  refine ⟨hCont,rfl,hRange,hImage,?_⟩
  rw [← hRange]
  exact hImage

private theorem actual_boundary_component_adapter
    (D : Set X) (bPhysical : Sigma ≃ₜ ↥D) :
    ∃ (C : Set X) (bC : Sigma → ↥C),
      IsConnected D ∧ D.Nonempty ∧ D ⊆ C ∧
      IsClopen C ∧ IsCompact C ∧ IsPathConnected C ∧
      CompactSpace ↥C ∧ PathConnectedSpace ↥C ∧ T2Space ↥C ∧
      (∀ p : Sigma, C = connectedComponent ((bPhysical p).val)) ∧
      Continuous bC ∧
      (Subtype.val : ↥C → X) ∘ bC = (fun p => (bPhysical p).val) ∧
      Set.range bC = (Subtype.val : ↥C → X) ⁻¹' D ∧
      (Subtype.val : ↥C → X) '' Set.range bC = D ∧
      (Subtype.val : ↥C → X) '' ((Subtype.val : ↥C → X) ⁻¹' D) = D := by
  classical
  let b : Sigma → X := fun p => (bPhysical p).val
  have hb : Continuous b := continuous_subtype_val.comp bPhysical.continuous
  have hD : D = Set.range b := by
    ext x
    constructor
    · intro hx
      obtain ⟨p,hp⟩ := bPhysical.surjective ⟨x,hx⟩
      exact ⟨p,congrArg Subtype.val hp⟩
    · rintro ⟨p,rfl⟩
      exact (bPhysical p).property
  have hConnected : IsConnected D := by
    rw [hD]
    exact isConnected_range hb
  obtain ⟨hImage,hClopen,hCompact,hPath,hCompactSpace,hPathSpace,hT2⟩ :=
    boundary_component_properties b hb
  have hDC : D ⊆ boundaryComponent b := by
    rw [hD]
    exact hImage
  have hAt : ∀ p : Sigma, boundaryComponent b = connectedComponent (b p) :=
    boundary_component_at_every_boundary_point b hb
  obtain ⟨hCont,hProjection,hRange,hImageBoundary,hWholeBoundary⟩ :=
    boundary_restriction_preserves_entire_known_boundary b hb D hD
  exact ⟨boundaryComponent b,boundaryLift b hb,
    hConnected,hConnected.nonempty,hDC,hClopen,hCompact,hPath,
    hCompactSpace,hPathSpace,hT2,hAt,hCont,hProjection,hRange,
    hImageBoundary,hWholeBoundary⟩

end M544BoundaryBearingConnectedComponent

namespace M547OpenComponentManifoldRestriction
open Set Function TopologicalSpace
open scoped Manifold ContDiff Topology

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev H3 := EuclideanHalfSpace 3
private abbrev I3 : ModelWithCorners ℝ E3 H3 := 𝓡∂ 3

variable {X : Type u} [TopologicalSpace X] [ChartedSpace H3 X]

/-- Core 1: inherited charts give the missing local path connectedness internally. -/
private theorem actual_locallyPathConnectedSpace : LocallyPathConnectedSpace X :=
  ChartedSpace.locallyPathConnectedSpace (H := H3) (M := X)

private abbrev restrictedChartedSpace (C : Set X) (hC : IsOpen C) :
    ChartedSpace H3 ↥C :=
  TopologicalSpace.Opens.instChartedSpace (H := H3) (s := (⟨C,hC⟩ : Opens X))

private theorem restricted_chartAt (C : Set X) (hC : IsOpen C) (x : ↥C) :
    letI : ChartedSpace H3 ↥C := restrictedChartedSpace C hC
    chartAt H3 x = (chartAt H3 x.val).subtypeRestr
      (s := (⟨C,hC⟩ : Opens X)) ⟨x⟩ := by
  rfl

private theorem entire_boundary_restriction (C : Set X) (hC : IsOpen C) :
    letI : ChartedSpace H3 ↥C := restrictedChartedSpace C hC
    ModelWithCorners.boundary («I» := I3) ↥C =
      (Subtype.val : ↥C → X) ⁻¹' ModelWithCorners.boundary («I» := I3) X := by
  letI : ChartedSpace H3 ↥C := restrictedChartedSpace C hC
  exact ModelWithCorners.boundary_open («I» := I3) (M := X) (u := (⟨C,hC⟩ : Opens X))

/-- The entire old boundary is retained; this map never chooses a new boundary. -/
private def entireBoundaryHomeomorph (C : Set X) (hC : IsOpen C)
    (hAll : ModelWithCorners.boundary («I» := I3) X ⊆ C) :
    letI : ChartedSpace H3 ↥C := restrictedChartedSpace C hC
    ↥(ModelWithCorners.boundary («I» := I3) ↥C) ≃ₜ
      ↥(ModelWithCorners.boundary («I» := I3) X) := by
  letI : ChartedSpace H3 ↥C := restrictedChartedSpace C hC
  have hB := entire_boundary_restriction C hC
  have hb (z : ↥C) : z ∈ ModelWithCorners.boundary («I» := I3) ↥C ↔
      z.val ∈ ModelWithCorners.boundary («I» := I3) X := by
    rw [hB]
    rfl
  exact
    { toFun := fun z => ⟨z.val.val,(hb z.val).1 z.property⟩
      invFun := fun z => ⟨⟨z.val,hAll z.property⟩,(hb _).2 z.property⟩
      left_inv := by
        intro z
        apply Subtype.ext
        apply Subtype.ext
        rfl
      right_inv := by
        intro z
        apply Subtype.ext
        rfl
      continuous_toFun :=
        (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun :=
        (continuous_subtype_val.subtype_mk (fun z => hAll z.property)).subtype_mk _ }

variable [IsManifold I3 ∞ X]

/-- Core 2: the actual open restriction, including its ENTIRE intrinsic boundary. -/
private theorem actual_open_submanifold (C : Set X) (hC : IsOpen C) :
    letI : ChartedSpace H3 ↥C := restrictedChartedSpace C hC
    IsManifold I3 ∞ ↥C ∧
      ContMDiff I3 I3 ∞ (Subtype.val : ↥C → X) ∧
      (∀ x : ↥C, Injective (mfderiv I3 I3 (Subtype.val : ↥C → X) x)) ∧
      ModelWithCorners.boundary («I» := I3) ↥C =
        (Subtype.val : ↥C → X) ⁻¹' ModelWithCorners.boundary («I» := I3) X := by
  let U : Opens X := ⟨C,hC⟩
  letI : ChartedSpace H3 ↥C := restrictedChartedSpace C hC
  have hM : IsManifold I3 ∞ ↥C := inferInstanceAs (IsManifold I3 ∞ U)
  letI : IsManifold I3 ∞ ↥C := hM
  have hs : ContMDiff I3 I3 ∞ (Subtype.val : ↥C → X) :=
    contMDiff_subtype_val («I» := I3) (U := U)
  have hImm : Manifold.IsImmersion I3 I3 ∞ (Subtype.val : ↥C → X) :=
    Manifold.IsImmersion.of_opens («I» := I3) (n := ∞) U
  exact ⟨hM,hs,(fun x => hImm.mfderiv_injective (by simp) x),
    entire_boundary_restriction C hC⟩

/-- Core 3: restrict the SAME physical map and the SAME entire-boundary homeomorphism.
The image-containment input is precisely the already-proved M544 range-b subset C,
not a desired intrinsic-boundary equality or a newly chosen component provider. -/
private theorem actual_physical_and_boundary_transport
    {Y : Type v} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {Sigma : Type w} [TopologicalSpace Sigma]
    (C : Set X) (hC : IsOpen C)
    (f : X → Y) (hf : ContMDiff I3 𝓘(ℝ,Y) ∞ f)
    (hdf : ∀ x : X, Injective (mfderiv I3 𝓘(ℝ,Y) f x))
    (b : Sigma ≃ₜ ↥(ModelWithCorners.boundary («I» := I3) X))
    (hImage : Set.range (fun p : Sigma => (b p).val) ⊆ C) :
    letI : ChartedSpace H3 ↥C := restrictedChartedSpace C hC
    ContMDiff I3 𝓘(ℝ,Y) ∞ (fun x : ↥C => f x.val) ∧
      (∀ x : ↥C, Injective (mfderiv I3 𝓘(ℝ,Y) (fun z : ↥C => f z.val) x)) ∧
      ∃ bC : Sigma ≃ₜ ↥(ModelWithCorners.boundary («I» := I3) ↥C),
        ∀ p : Sigma, ((bC p).val).val = (b p).val := by
  letI : ChartedSpace H3 ↥C := restrictedChartedSpace C hC
  have hOpen := actual_open_submanifold C hC
  letI : IsManifold I3 ∞ ↥C := hOpen.1
  have hs : ContMDiff I3 I3 ∞ (Subtype.val : ↥C → X) := hOpen.2.1
  have hsub : ∀ x : ↥C, Injective (mfderiv I3 I3 (Subtype.val : ↥C → X) x) :=
    hOpen.2.2.1
  have hSmooth : ContMDiff I3 𝓘(ℝ,Y) ∞ (fun x : ↥C => f x.val) := hf.comp hs
  have hInjective (x : ↥C) :
      Injective (mfderiv I3 𝓘(ℝ,Y) (fun z : ↥C => f z.val) x) := by
    have hchain : mfderiv I3 𝓘(ℝ,Y) (fun z : ↥C => f z.val) x =
        (mfderiv I3 𝓘(ℝ,Y) f x.val).comp
          (mfderiv I3 I3 (Subtype.val : ↥C → X) x) :=
      mfderiv_comp x (hf.mdifferentiableAt (by simp)) (hs.mdifferentiableAt (by simp))
    rw [hchain]
    exact (hdf x.val).comp (hsub x)
  have hAll : ModelWithCorners.boundary («I» := I3) X ⊆ C := by
    intro x hx
    obtain ⟨p,hp⟩ := b.surjective ⟨x,hx⟩
    apply hImage
    exact ⟨p,congrArg Subtype.val hp⟩
  let bC := b.trans (entireBoundaryHomeomorph C hC hAll).symm
  refine ⟨hSmooth,hInjective,bC,?_⟩
  intro p
  rfl

end M547OpenComponentManifoldRestriction

namespace M547OpenComponentManifoldRestriction
open Set Function TopologicalSpace
open scoped Manifold ContDiff Topology

variable {X : Type*} [TopologicalSpace X] [ChartedSpace H3 X]
variable [IsManifold I3 ∞ X]

/-- Restrict the actual physical immersion, conormal, entire intrinsic boundary,
and original boundary positivity to the literal clopen subtype.
The charted space is exactly the Opens constructor for the SAME original X. -/
private theorem actual_clopen_cooriented_physical_boundary_restriction
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace Real Y]
    {Sigma : Type*} [TopologicalSpace Sigma]
    (C : Set X) (hC : IsClopen C)
    (f : X -> Y) (hf : ContMDiff I3 𝓘(Real,Y) ∞ f)
    (hdf : ∀ x : X, Injective (mfderiv I3 𝓘(Real,Y) f x))
    (A : X -> (Y →L[Real] Real))
    (hA : Continuous A) (hANe : ∀ x : X, A x ≠ 0)
    (hAnn : ∀ x : X, (A x).comp (mfderiv I3 𝓘(Real,Y) f x) = 0)
    (b : Sigma ≃ₜ ↥(ModelWithCorners.boundary («I» := I3) X))
    (hImage : Set.range (fun p : Sigma => (b p).val) ⊆ C)
    (nu : Sigma -> Y)
    (hPositive : ∀ p : Sigma, 0 < A (b p).val (nu p)) :
    letI : ChartedSpace H3 ↥C :=
      TopologicalSpace.Opens.instChartedSpace (H := H3)
        (s := (⟨C,hC.isOpen⟩ : Opens X))
    IsManifold I3 ∞ ↥C ∧
      ModelWithCorners.boundary («I» := I3) ↥C =
        (Subtype.val : ↥C -> X) ⁻¹'
          ModelWithCorners.boundary («I» := I3) X ∧
      ∃ bC : Sigma ≃ₜ
        ↥(ModelWithCorners.boundary («I» := I3) ↥C),
        ContMDiff I3 𝓘(Real,Y) ∞ (fun x : ↥C => f x.val) ∧
        (∀ x : ↥C, Injective
          (mfderiv I3 𝓘(Real,Y) (fun z : ↥C => f z.val) x)) ∧
        Continuous (fun x : ↥C => A x.val) ∧
        (∀ x : ↥C, A x.val ≠ 0) ∧
        (∀ x : ↥C, (A x.val).comp
          (mfderiv I3 𝓘(Real,Y) (fun z : ↥C => f z.val) x) = 0) ∧
        (∀ p : Sigma, ((bC p).val).val = (b p).val) ∧
        (∀ p : Sigma, 0 < A ((bC p).val).val (nu p)) := by
  letI : ChartedSpace H3 ↥C :=
    TopologicalSpace.Opens.instChartedSpace (H := H3)
      (s := (⟨C,hC.isOpen⟩ : Opens X))
  have hOpen := actual_open_submanifold C hC.isOpen
  letI : IsManifold I3 ∞ ↥C := hOpen.1
  obtain ⟨hfC,hdfC,bC,hbC⟩ :=
    actual_physical_and_boundary_transport C hC.isOpen f hf hdf b hImage
  refine ⟨hOpen.1,hOpen.2.2.2,bC,hfC,hdfC,
    hA.comp continuous_subtype_val,?_,?_,hbC,?_⟩
  · intro x
    exact hANe x.val
  · intro x
    have hfMD := hf.mdifferentiable (by simp)
    have hvMD := hOpen.2.1.mdifferentiable (by simp)
    change (A x.val).comp
      (mfderiv I3 𝓘(Real,Y) (f ∘ (Subtype.val : ↥C -> X)) x) = 0
    rw [mfderiv_comp x (hfMD x.val) (hvMD x)]
    ext v
    exact congrArg (fun L : E3 →L[Real] Real =>
      L ((mfderiv I3 I3 (Subtype.val : ↥C -> X) x) v)) (hAnn x.val)
  · intro p
    simpa only [hbC p] using hPositive p

end M547OpenComponentManifoldRestriction


/- Exact private generic theorem from the frozen M549 source. Its future actual
artifact must be pinned by Root before compiling this consumer. No source body
is replaced and no hidden desired-atlas premise is introduced. -/
open private M549OriginalAmbientBasis.PositiveAtlasConclusion
  M549OriginalAmbientBasis.actual_positive_atlas_from_coorientation
  from KnotHolonomy.ProofExecution20261021.Task0304ActualCompactPagePositiveAtlas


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

namespace KnotHolonomy.ProofExecution20261021.Task0304ActualCompactConnectedPage

open scoped unitInterval InnerProductSpace

/-- ONE original-P producer preserves the full35845 payload and supplies the
actual boundary-bearing compact path-connected component with inherited CS. -/
theorem ball_safe_packet_actual_compact_connected_page :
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
                   (∀ p : W, Function.Injective
                     (mfderiv (𝓡∂ 3) 𝓘(ℝ,SphereChart.E4) incl p)) ∧
                   ModelWithCorners.boundary («I» := (𝓡∂ 3)) W =
                     {w : W | incl w ∈ P.K} ∧
                   ∃ b : P.Sigma ≃ₜ ↥(ModelWithCorners.boundary («I» := (𝓡∂ 3)) W),
                     (∀ p : P.Sigma, incl (b p).val = P.iSigma p) ∧
                     ∃ A : W → (SphereChart.E4 →L[ℝ] ℝ),
                       Continuous A ∧ (∀ w : W, A w ≠ 0) ∧
                       (∀ w : W, (A w).comp
                         (mfderiv (𝓡∂ 3) 𝓘(ℝ,SphereChart.E4) incl w) = 0) ∧
                       (∀ p : P.Sigma,
                         0 < A ((b p).val) (quarterTurn p (nuInward p))) ∧
                       let ambient : Basis (Fin 4) ℝ SphereChart.E4 :=
                         (((PiLp.basisFun 2 ℝ (Fin 2)).prod
                           (PiLp.basisFun 2 ℝ (Fin 2))).reindex
                             (finSumFinEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4)).map e.toLinearEquiv
                       let std3 : Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) :=
                         PiLp.basisFun 2 ℝ (Fin 3)
                       ∃ Cw : Set (OpenPartialHomeomorph W (EuclideanHalfSpace 3)),
                         Cw ⊆ IsManifold.maximalAtlas (𝓡∂ 3) ∞ W ∧
                         (∀ p : W, ∃ d ∈ Cw, p ∈ d.source) ∧
                         (∀ d1 ∈ Cw, ∀ d2 ∈ Cw,
                           ∀ y ∈ (d1.symm.trans d2).source,
                             0 < LinearMap.det
                               (mfderiv (𝓡∂ 3) (𝓡∂ 3) (d1.symm.trans d2) y).toLinearMap) ∧
                         (∀ d ∈ Cw, ∀ p ∈ d.source, ∀ n : SphereChart.E4,
                           0 < A p n →
                             0 < ambient.det (Fin.cons n
                               (fun j : Fin 3 =>
                                 (mfderiv (𝓡∂ 3) 𝓘(ℝ,SphereChart.E4)
                                   (incl ∘ d.symm) (d p)) (std3 j)))) ∧
                         ∃ (C0 : Set W) (hC0 : IsClopen C0),
                           (∃ w0 : W, C0 = connectedComponent w0) ∧
                           (∀ p : P.Sigma, C0 = connectedComponent ((b p).val)) ∧
                           Set.range (fun p : P.Sigma => (b p).val) ⊆ C0 ∧
                           ModelWithCorners.boundary («I» := (𝓡∂ 3)) W ⊆ C0 ∧
                           IsCompact C0 ∧ IsPathConnected C0 ∧
                           let W0 : Type u := ↥C0
                           let incl0 : W0 → SphereChart.E4 := fun z => incl z.val
                           CompactSpace W0 ∧ PathConnectedSpace W0 ∧
                           _root_.Topology.IsEmbedding incl0 ∧
                           (∀ z : W0, ‖incl0 z‖ ≤ 1) ∧
                           let csW0 : ChartedSpace (EuclideanHalfSpace 3) W0 :=
                             TopologicalSpace.Opens.instChartedSpace
                               (H := EuclideanHalfSpace 3)
                               (s := (⟨C0,hC0.isOpen⟩ : TopologicalSpace.Opens W))
                           letI : ChartedSpace (EuclideanHalfSpace 3) W0 := csW0
                           IsManifold (𝓡∂ 3) ∞ W0 ∧
                           ContMDiff (𝓡∂ 3) 𝓘(ℝ,SphereChart.E4) ∞ incl0 ∧
                           (∀ z : W0, Function.Injective
                             (mfderiv (𝓡∂ 3) 𝓘(ℝ,SphereChart.E4) incl0 z)) ∧
                           ModelWithCorners.boundary («I» := (𝓡∂ 3)) W0 =
                             (Subtype.val : W0 → W) ⁻¹'
                               ModelWithCorners.boundary («I» := (𝓡∂ 3)) W ∧
                           ModelWithCorners.boundary («I» := (𝓡∂ 3)) W0 =
                             {z : W0 | incl0 z ∈ P.K} ∧
                           ∃ bC : P.Sigma ≃ₜ
                               ↥(ModelWithCorners.boundary («I» := (𝓡∂ 3)) W0),
                             (∀ p : P.Sigma, ((bC p).val).val = (b p).val) ∧
                             (∀ p : P.Sigma, incl0 (bC p).val = P.iSigma p) ∧
                             let A0 : W0 → (SphereChart.E4 →L[ℝ] ℝ) := fun z => A z.val
                             Continuous A0 ∧ (∀ z : W0, A0 z ≠ 0) ∧
                             (∀ z : W0, (A0 z).comp
                               (mfderiv (𝓡∂ 3) 𝓘(ℝ,SphereChart.E4) incl0 z) = 0) ∧
                             (∀ p : P.Sigma,
                               0 < A0 (bC p).val (quarterTurn p (nuInward p))) ∧
                             ∃ Cw0 : Set (OpenPartialHomeomorph W0 (EuclideanHalfSpace 3)),
                               Cw0 ⊆ IsManifold.maximalAtlas (𝓡∂ 3) ∞ W0 ∧
                               (∀ z : W0, ∃ d ∈ Cw0, z ∈ d.source) ∧
                               (∀ d1 ∈ Cw0, ∀ d2 ∈ Cw0,
                                 ∀ y ∈ (d1.symm.trans d2).source,
                                   0 < LinearMap.det
                                     (mfderiv (𝓡∂ 3) (𝓡∂ 3) (d1.symm.trans d2) y).toLinearMap) ∧
                               (∀ d ∈ Cw0, ∀ z ∈ d.source, ∀ n : SphereChart.E4,
                                 0 < A0 z n →
                                   0 < ambient.det (Fin.cons n
                                     (fun j : Fin 3 =>
                                       (mfderiv (𝓡∂ 3) 𝓘(ℝ,SphereChart.E4)
                                         (incl0 ∘ d.symm) (d z)) (std3 j))))
) := by
  classical
  intro e c m hm h2 w P
  have hParent :=
    Task0304ActualCompactPagePositiveAtlas.ball_safe_packet_actual_compact_page_positive_atlas
      e c m hm h2 w P
  as_aux_lemma =>
    rcases hParent with ⟨cSigma,hParent⟩
    letI : ChartedSpace Plane P.Sigma := cSigma
    refine ⟨cSigma,?_⟩
    as_aux_lemma =>
      rcases hParent with ⟨hM,hParent⟩
      letI : IsManifold (𝓡 2) ∞ P.Sigma := hM
      refine ⟨hM,?_⟩
      as_aux_lemma =>
        rcases hParent with ⟨hiSmooth,hiImm,C,hCover,hMax,hPositive,A,hZero,hAgree,mu,F,hParent⟩
        refine ⟨hiSmooth,hiImm,C,hCover,hMax,hPositive,A,hZero,?_⟩
        refine ⟨hAgree,mu,F,?_⟩
        as_aux_lemma =>
          rcases hParent with ⟨hEarlier,oN,quarterTurn,R,Ru,hActions,hDeltaC,hSign,muG,G,hG,hMuG,hKer,hGAll,hLocal,epsilonTube,hParent⟩
          refine ⟨hEarlier,oN,quarterTurn,R,Ru,hActions,hDeltaC,hSign,?_⟩
          refine ⟨muG,G,hG,hMuG,hKer,hGAll,hLocal,epsilonTube,?_⟩
          as_aux_lemma =>
            rcases hParent with ⟨hEpsilonTube,hU,H,hForward,hPi,hNu,hCoordinates,hZeroSection,hOffRange,hOffK,hTimeContinuous,hTimeZero,hTimeAdd,hTimeOne,hRadius,E,hParent⟩
            refine ⟨hEpsilonTube,hU,H,hForward,hPi,hNu,hCoordinates,hZeroSection,?_⟩
            refine ⟨hOffRange,hOffK,hTimeContinuous,hTimeZero,hTimeAdd,hTimeOne,hRadius,E,?_⟩
            as_aux_lemma =>
              rcases hParent with ⟨hE,hDegree,Q,g,hCorrection,hEquiv,s0,hs0,hGZero,sInfinity,hsInfinity,hNormalInfinity,hApproxInfinity,hTauSmooth,hTauNormal,hPointBasis,hParent⟩
              refine ⟨hE,hDegree,Q,g,hCorrection,hEquiv,s0,hs0,?_⟩
              refine ⟨hGZero,sInfinity,hsInfinity,hNormalInfinity,hApproxInfinity,hTauSmooth,hTauNormal,hPointBasis,?_⟩
              as_aux_lemma =>
                rcases hParent with ⟨unitNu,hUnitNu,b,hbUnit,psi,hPsi,phi,hPhi,hPhiZero,hPhiEquiv,hPhaseCompare,Ejoint,hJointFormula,hAnchor,Djoint,hJointCompare,hParent⟩
                refine ⟨unitNu,hUnitNu,b,hbUnit,psi,hPsi,phi,hPhi,?_⟩
                refine ⟨hPhiZero,hPhiEquiv,hPhaseCompare,Ejoint,hJointFormula,hAnchor,Djoint,hJointCompare,?_⟩
                as_aux_lemma =>
                  rcases hParent with ⟨hCarrierCompact,hCarrierClosed,hCarrierSubset,B,hBzero,hBradial,Gpolar,hGpolar,hGpolarOutside,hom,hHom,hNear,PsiPolar,hPsiPolar,hNearPsi,hClosedK,hParent⟩
                  refine ⟨hCarrierCompact,hCarrierClosed,hCarrierSubset,B,hBzero,hBradial,Gpolar,hGpolar,?_⟩
                  refine ⟨hGpolarOutside,hom,hHom,hNear,PsiPolar,hPsiPolar,hNearPsi,hClosedK,?_⟩
                  as_aux_lemma =>
                    rcases hParent with ⟨hCcompact,hCclosed,hCsubset,hSclosed,hNopen,hSN,hNS,hNearSmooth,aComplex,haSmooth,haClose,haEq,haNZ,PsiSmooth,hPsiSmooth,hPsiNorm,hParent⟩
                    refine ⟨hCcompact,hCclosed,hCsubset,hSclosed,hNopen,hSN,hNS,hNearSmooth,?_⟩
                    refine ⟨aComplex,haSmooth,haClose,haEq,haNZ,PsiSmooth,hPsiSmooth,hPsiNorm,?_⟩
                    as_aux_lemma =>
                      rcases hParent with ⟨hPsiEq,hNearSmoothPsi,homSmooth,hHomLiteral,hHomFixed,outIncl,hOutIncl,L,hL,push,hPush,angleInfinity,hAngleSmooth,hAngleContact,hNuSmooth,hNuNormal,hParent⟩
                      refine ⟨hPsiEq,hNearSmoothPsi,homSmooth,hHomLiteral,hHomFixed,outIncl,hOutIncl,L,?_⟩
                      refine ⟨hL,push,hPush,angleInfinity,hAngleSmooth,hAngleContact,hNuSmooth,hNuNormal,?_⟩
                      as_aux_lemma =>
                        rcases hParent with ⟨hNuInward,delta,hDeltaPos,hDeltaQuarter,hPage,Lbar,hLbar,hLbarAgree,Mbar,hMbar,hMbarFixed,rho,hRho,hRhoDelta,hRhoEps,gauge,hParent⟩
                        refine ⟨hNuInward,delta,hDeltaPos,hDeltaQuarter,hPage,Lbar,hLbar,hLbarAgree,?_⟩
                        refine ⟨Mbar,hMbar,hMbarFixed,rho,hRho,hRhoDelta,hRhoEps,gauge,?_⟩
                        as_aux_lemma =>
                          rcases hParent with ⟨hGaugeSmooth,hGaugePoint,hGaugeOutside,dSmooth,hDSmooth,hDprotect,PsiRot,hPsiRotLiteral,PsiSafe,hSafeSmooth,hSafeLiteral,hSafeGerm,hSafeRay,hAvoid,Lsafe,hLsafePhase,hParent⟩
                          refine ⟨hGaugeSmooth,hGaugePoint,hGaugeOutside,dSmooth,hDSmooth,hDprotect,PsiRot,hPsiRotLiteral,?_⟩
                          refine ⟨PsiSafe,hSafeSmooth,hSafeLiteral,hSafeGerm,hSafeRay,hAvoid,Lsafe,hLsafePhase,?_⟩
                          as_aux_lemma =>
                            rcases hParent with ⟨hSafeSheet,homRotate,hHomRotateLiteral,homSafe,hHomSafeLiteral,hHomSafeFixed,
                              sigmaProtect,hSigma,hTwoSigma,hCsigma,hCsigmaClosed,hUsigma,kappa,hKappa,hKappaCompact,
                              hKappaSupport,hParent⟩
                            refine ⟨hSafeSheet,homRotate,hHomRotateLiteral,homSafe,hHomSafeLiteral,hHomSafeFixed,sigmaProtect,hSigma,?_⟩
                            refine ⟨hTwoSigma,hCsigma,hCsigmaClosed,hUsigma,kappa,hKappa,hKappaCompact,hKappaSupport,?_⟩
                            as_aux_lemma =>
                              rcases hParent with ⟨hKappaExterior,hKappaProtected,PsiReg,hRegSmooth,hRegLiteral,hRegFixed,
                                hRegGerm,hRegRay,hRegAvoid,homReg,hHomRegLiteral,hHomRegFixed,V,hV,hVO,hFibre,hParent⟩
                              refine ⟨hKappaExterior,hKappaProtected,PsiReg,hRegSmooth,hRegLiteral,hRegFixed,hRegGerm,hRegRay,?_⟩
                              refine ⟨hRegAvoid,homReg,hHomRegLiteral,hHomRegFixed,V,hV,hVO,hFibre,?_⟩
                              as_aux_lemma =>
                                rcases hParent with ⟨fReg,hfReg,hfPhase,hfBound,hZeroiff,hRegDf,hParent⟩
                                refine ⟨fReg,hfReg,hfPhase,hfBound,hZeroiff,hRegDf,?_⟩
                                as_aux_lemma =>
                                  let S : Set SphereChart.E4 := P.K ∪ {x : SphereChart.E4 | ∃ hx : x ∉ P.K,
                                    PsiReg (ULift.up (⟨x,hx⟩ : {x : SphereChart.E4 // x ∉ P.K})) = 1}
                                  let W : Type u := ULift.{u} ↥S
                                  let incl : W → SphereChart.E4 := fun w => w.down.val
                                  as_aux_lemma =>
                                    rcases hParent with ⟨hClosedPage,hCompactPage,hBallPage,hCompactW,hEmbeddingW,csW,hParent⟩
                                    letI : ChartedSpace (EuclideanHalfSpace 3) W := csW
                                    refine ⟨hClosedPage,hCompactPage,hBallPage,hCompactW,hEmbeddingW,csW,?_⟩
                                    as_aux_lemma =>
                                      rcases hParent with ⟨hManifoldW,hSmoothIncl,hImmersionW,hBoundaryW,boundaryMap,hParent⟩
                                      letI : IsManifold (𝓡∂ 3) ∞ W := hManifoldW
                                      letI : CompactSpace W := hCompactW
                                      refine ⟨hManifoldW,hSmoothIncl,hImmersionW,hBoundaryW,boundaryMap,?_⟩
                                      as_aux_lemma =>
                                        rcases hParent with ⟨hBoundaryMap,alpha,hAlphaCont,hAlphaNZ,hAlphaAnn,hAlphaPositive,hParent⟩
                                        refine ⟨hBoundaryMap,alpha,hAlphaCont,hAlphaNZ,hAlphaAnn,hAlphaPositive,?_⟩
                                        as_aux_lemma =>
                                          rcases hParent with ⟨Cw,hCwMax,hCwCover,hCwPositive,hCwFrame⟩
                                          refine ⟨Cw,hCwMax,hCwCover,hCwPositive,hCwFrame,?_⟩
                                          as_aux_lemma =>
                                            letI : ConnectedSpace P.Sigma :=
                                              Task0304ActualPacketSigmaConnected.ball_safe_packet_actual_sigma_connected m hm h2 w P
                                            letI : T2Space W := inferInstance
                                            letI : LocallyPathConnectedSpace W :=
                                              M547OpenComponentManifoldRestriction.actual_locallyPathConnectedSpace
                                            obtain ⟨C0,bLift,hConnectedBoundary,hNonemptyBoundary,hAllBoundary,hC0,
                                              hCompactC0,hPathC0,hCompactW0,hPathW0,hT2W0,hComponentAt,
                                              hLiftContinuous,hLiftProjection,hLiftRange,hLiftImage,hLiftWhole⟩ :=
                                              M544BoundaryBearingConnectedComponent.actual_boundary_component_adapter
                                                (ModelWithCorners.boundary («I» := (𝓡∂ 3)) W) boundaryMap
                                            have hImage : Set.range (fun p : P.Sigma => (boundaryMap p).val) ⊆ C0 := by
                                              rintro x ⟨p,rfl⟩
                                              exact hAllBoundary (boundaryMap p).property
                                            have hComponent : ∃ w0 : W, C0 = connectedComponent w0 := by
                                              let p0 : P.Sigma := Classical.choice (inferInstance : Nonempty P.Sigma)
                                              exact ⟨(boundaryMap p0).val,hComponentAt p0⟩
                                            refine ⟨C0,hC0,hComponent,hComponentAt,hImage,hAllBoundary,hCompactC0,hPathC0,?_⟩
                                            let W0 : Type u := ↥C0
                                            let incl0 : W0 → SphereChart.E4 := fun z => incl z.val
                                            let csW0 : ChartedSpace (EuclideanHalfSpace 3) W0 :=
                                              TopologicalSpace.Opens.instChartedSpace (H := EuclideanHalfSpace 3)
                                                (s := (⟨C0,hC0.isOpen⟩ : TopologicalSpace.Opens W))
                                            letI : ChartedSpace (EuclideanHalfSpace 3) W0 := csW0
                                            letI : CompactSpace W0 := hCompactW0
                                            letI : PathConnectedSpace W0 := hPathW0
                                            have hEmb0 : _root_.Topology.IsEmbedding incl0 :=
                                              hEmbeddingW.comp _root_.Topology.IsEmbedding.subtypeVal
                                            have hBall0 : ∀ z : W0, ‖incl0 z‖ ≤ 1 := by
                                              intro z
                                              have hz := hBallPage z.val.down.property
                                              simpa only [Metric.mem_closedBall,dist_eq_norm,sub_zero] using hz
                                            refine ⟨hCompactW0,hPathW0,hEmb0,hBall0,?_⟩
                                            let tInfinity : P.Sigma → SphereChart.E4 := fun p => quarterTurn p (sInfinity p)
                                            let nuInward : P.Sigma → SphereChart.E4 := fun p =>
                                              Real.cos (2 * Real.pi * angleInfinity p) • sInfinity p +
                                                Real.sin (2 * Real.pi * angleInfinity p) • tInfinity p
                                            obtain ⟨hM0,hBoundary0,bC,hSmooth0,hImm0,hA0Cont,hA0NZ,hA0Ann,hbC,hA0Positive⟩ :=
                                              M547OpenComponentManifoldRestriction.actual_clopen_cooriented_physical_boundary_restriction
                                                C0 hC0 incl hSmoothIncl hImmersionW alpha hAlphaCont hAlphaNZ hAlphaAnn
                                                boundaryMap hImage (fun p => quarterTurn p (nuInward p)) hAlphaPositive
                                            as_aux_lemma =>
                                              letI : IsManifold (𝓡∂ 3) ∞ W0 := hM0
                                              have hBoundaryPhysical0 : ModelWithCorners.boundary («I» := (𝓡∂ 3)) W0 =
                                                  {z : W0 | incl0 z ∈ P.K} := by
                                                rw [hBoundary0,hBoundaryW]
                                                rfl
                                              have hbCPhysical : ∀ p : P.Sigma, incl0 (bC p).val = P.iSigma p := by
                                                intro p
                                                change incl ((bC p).val.val) = P.iSigma p
                                                rw [hbC p]
                                                exact hBoundaryMap p
                                              refine ⟨hM0,hSmooth0,hImm0,hBoundary0,hBoundaryPhysical0,bC,hbC,hbCPhysical,?_⟩
                                              let A0 : W0 → (SphereChart.E4 →L[ℝ] ℝ) := fun z => alpha z.val
                                              refine ⟨hA0Cont,hA0NZ,hA0Ann,hA0Positive,?_⟩
                                              change M549OriginalAmbientBasis.PositiveAtlasConclusion e incl0 A0
                                              exact M549OriginalAmbientBasis.actual_positive_atlas_from_coorientation
                                                e incl0 hSmooth0 hImm0 A0 hA0Cont hA0NZ hA0Ann


end KnotHolonomy.ProofExecution20261021.Task0304ActualCompactConnectedPage
