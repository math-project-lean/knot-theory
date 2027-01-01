import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC11DifferentCentersCommonStar
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03ActualClosedSmoothSurface
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC07
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC11SurfaceEmptyCollar
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold
open scoped ContDiff Manifold InnerProductSpace
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualIncomingAttachment001
open SourceActualIncomingUnknotCollar001 SourceActualCapInteriorCollar
open SourceActualCapSphereCoordinates SourceActualCollarIdentification
open KnotHolonomy.ContractRevision20261029.ActualNegativeCollarDerivative
open KnotHolonomy.ContractRevision20261110.SourceOriginalAxisAmbientOrientation
local notation "V4" => KnotHolonomy.Dots.SharedGeometry.E4
local notation "V3" => EuclideanSpace ℝ (Fin 3)
open Geometry.GP01 Geometry.GP02
open SourceActualSeifertCap SourceActualTwoCapGluing001 SourceOpenCollarGluing
open _root_.Topology
attribute [local instance] quotientTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Completion.Geometry d.disk)

open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open KnotHolonomy.Geometry.SurfaceLocalGeometry
local notation "V2" => EuclideanSpace ℝ (Fin 2)
universe u
open GC02 GC03
local notation "I2" => 𝓡 2

/-- The finite closed-star refinement in the original closed physical divisor,
with independently prescribed open neighborhoods (hence simultaneous refinements). -/
theorem actualSigmaClosedNormalRefinement (n : ℕ) (S : ASDSetup.Raw.{u} d.disk n x.omega)
    (K : Set (OriginalSigma x d S.completion)) (kc : IsCompact K)
    (U : K → Set (OriginalSigma x d S.completion)) (uo : ∀ p,IsOpen (U p))
    (ku : ∀ p : K,p.val ∈ U p) :
    let g := S.completion
    let Y := OriginalSigma x d g
    letI := originalSigmaChartedSpace x d g
    letI := originalSigmaIsManifold x d g (actualGP01 x d n S)
    letI := originalSigma_compact x d g
    letI := originalSigmaHausdorff x d g
    let D := buildGC02 (M:=Y) (B:=Y) I2 I2 (Or.inl (by simp : Module.finrank ℝ V2 = 2)) none S
    let e : V2 ≃L[ℝ] GC03.Coord 2 := ContinuousLinearEquiv.ofFinrankEq (by simp [GC03.Coord])
    D.metric = D.background ∧ D.retainedPhysical = S ∧
    ∃ (P : (p : K) → GC11.ClosedNativePatch I2 D.metric (GC07.ordinaryManifoldChart e p.val) p.val) (a : Finset K),
      (∀ p : K,p.val ∈ (P p).inside ∧ (P p).carrier ⊆ U p) ∧
      K ⊆ interior (⋃ p ∈ a,(P p).carrier) ∧ IsCompact (⋃ p ∈ a,(P p).carrier) ∧
      ∀ J : Set K, ∀ j ∈ J, ∀ q ∈ (⋂ i ∈ J,(P i).carrier),
        StarConvex ℝ 0 ((P j).coord q '' (⋂ i ∈ J,(P i).carrier)) := by
  let g := S.completion
  let Y := OriginalSigma x d g
  letI := originalSigmaChartedSpace x d g
  letI := originalSigmaIsManifold x d g (actualGP01 x d n S)
  letI := originalSigma_compact x d g
  letI := originalSigmaHausdorff x d g
  let D := buildGC02 (M:=Y) (B:=Y) I2 I2 (Or.inl (by simp : Module.finrank ℝ V2 = 2)) none S
  let e : V2 ≃L[ℝ] GC03.Coord 2 := ContinuousLinearEquiv.ofFinrankEq (by simp [GC03.Coord])
  exact ⟨D.no_collar rfl,D.physical_unchanged,
    GC11.different_centers_closed_star I2 D.metric D.metric_smooth D.metric_symm D.metric_pos K kc
      (fun p => GC07.ordinaryManifoldChart e p.val) (fun p => GC07.ordinaryManifoldChart_center e p.val) U uo ku⟩
#print axioms actualSigmaClosedNormalRefinement
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03
