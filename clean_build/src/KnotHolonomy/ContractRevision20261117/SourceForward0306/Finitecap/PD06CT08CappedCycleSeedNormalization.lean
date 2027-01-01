import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06CT08CappedSeedPacketBridge
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06CT08ComponentDetection
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06CT08OriginalSigmaEveryComponentSeed
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory Manifold DifferentialGeometry.Topology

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

open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open GC11 GC05 GC07
open DifferentialGeometry.Topology
/-- The actual physical finite cover detects equality of any two absolute
classes from their actual point restrictions at component seeds,
independently of which legitimate orientation object is used to prove it. -/
theorem ct08_actualSigma_equal_of_native_point_seeds (n : ℕ)
    (S : ASDSetup.Raw.{u} d.disk n x.omega) :
    let Y := OriginalSigma x d S.completion
    ∀ u v : PD06.AbsoluteH Y 2,
      (∀ p : Y, ∃ q ∈ connectedComponent p,
        (PD06.absoluteRestriction Y 2 {q}).hom u = (PD06.absoluteRestriction Y 2 {q}).hom v) →
      u = v := by
  let g := S.completion
  let Y := OriginalSigma x d g
  letI := originalSigmaChartedSpace x d g
  letI := originalSigmaIsManifold x d g (actualGP01 x d n S)
  letI := originalSigma_compact x d g
  letI := originalSigmaHausdorff x d g
  dsimp only
  obtain ⟨O,_ray,work⟩ := actualSigma_original_positive_finite_cover x d n S
  classical
  obtain ⟨P,_,fit,_,_,geo,_,_⟩ := work univ isCompact_univ (fun _ => univ) (fun _ => univ)
    (fun _ => isOpen_univ) (fun _ => isOpen_univ) (fun _ => ⟨trivial,trivial⟩)
  let A := fun j : (univ : Set Y) => (P j).inside
  let K := fun j : (univ : Set Y) => (P j).carrier
  have op (j) : IsOpen (A j) := (P j).inside_open
  have sub (j) : A j ⊆ K j := (P j).inside_sub
  have kc (j) : IsCompact (K j) := (P j).carrier_compact
  obtain ⟨s,hco⟩ := (isCompact_univ : IsCompact (univ : Set Y)).elim_finite_subcover
    A op (fun p hp => mem_iUnion.mpr ⟨⟨p,hp⟩,(fit ⟨p,hp⟩).1⟩)
  have cov : (⋃ j ∈ s,A j) = (univ : Set Y) := subset_antisymm (subset_univ _) hco
  have eq : (⋃ j ∈ s,K j) = (univ : Set Y) := by
    apply subset_antisymm (subset_univ _)
    intro p hp
    obtain ⟨j,hj,hp⟩ := mem_iUnion₂.mp (hco hp)
    exact mem_iUnion₂.mpr ⟨j,hj,sub j hp⟩
  have read := (PD05.actual).positive2 (PD06.surfacePointChart O) (PD06.surfacePointChart_source O) K kc geo s
  rw [eq] at read
  intro u v h
  exact PD06.positive_class_detected_on_component_seeds 2 A K op sub s cov kc
    (PD06.surfacePointChart O) geo read.2.1 u v h

#print axioms ct08_actualSigma_equal_of_native_point_seeds
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects Completion ExceptionalPairing
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualTwoCapGluing001
open KnotHolonomy.ContractRevision20261026.NativeActualRelativeTwoChainRepresentatives
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open Geometry.GP01 Geometry.GP02 PD06 PD05 PD04 GC11
attribute [local instance] quotientTopology
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)


local notation "Ih" => modelWithCornersEuclideanHalfSpace 2

/-- On the same closed native capped chain, the chosen original seed
restriction is the exact physical normalized positive rational point class. -/
theorem ct08_capped_chain_has_actual_positive_seed (n : ℕ) (S : ASDSetup.Raw.{u} d.disk n x.omega)
    (z : Chain 2 (PuncturedSource d.disk)) (orig : SourceFundamentalCycle d.disk z)
    (c : Chain 2 (originalSurfacePortion x d S.completion))
    (i : Chain 2 physicalIncomingDisk) (o : Chain 2 (outgoingParameterOpen x d))
    (closed : (integralSingularChains (OriginalSigma x d S.completion)).d 2 1
      (sigmaCT08ClosedChain x d S.completion c i o) = 0)
    (eq : let q := actual_CT08_whole_original_source_to_Sigma x d S.completion (ct08ParamCorePoint x d)
      let proj := (sigmaCT08IntegralProjection x d S.completion ({q}ᶜ)).f 2
      proj.hom (sigmaCT08ClosedChain x d S.completion c i o) =
      proj.hom ((integralSingularChainMap (actual_CT08_whole_original_source_to_Sigma x d S.completion)).f 2 z)) :
    let Y := OriginalSigma x d S.completion
    letI := originalSigmaChartedSpace x d S.completion
    letI := originalSigmaIsManifold x d S.completion (actualGP01 x d n S)
    letI := originalSigmaHausdorff x d S.completion
    ∀ (O : SmoothOrientation (n:=2) Y),
      (∀ q w,0 < O.topForm q w ↔ actualSigmaRay x d S.completion (actualGP01 x d n S) q w) →
      let q := actual_CT08_whole_original_source_to_Sigma x d S.completion (ct08ParamCorePoint x d)
      CappedPositiveSeedReadback 2 q (surfacePointChart O q) (surfacePointChart_source O q)
        literalPlaneTwo (sigmaCT08AbsoluteClass x d S.completion c i o closed) := by
  let G := S.completion
  let Y := OriginalSigma x d G
  letI := originalSigmaChartedSpace x d G
  letI := originalSigmaIsManifold x d G (actualGP01 x d n S)
  letI := originalSigmaHausdorff x d G
  dsimp only
  intro O ray
  let p := ct08ParamCorePoint x d
  let q := actual_CT08_whole_original_source_to_Sigma x d G p
  have hp : (Ih).IsInteriorPoint p :=
    ct08_incoming_polar_is_original_interior x d (ct08ActualIncomingPolarSeed x d)
  let f := actual_CT08_whole_original_source_to_Sigma x d G
  let m := ct08_original_source_to_sigma_complement x d G p
  let v := originalRelativeTwoClass ({p}ᶜ) z (original_source_boundary_avoids_interior d.disk z orig p hp)
  let a := sigmaCT08AbsoluteClass x d G c i o closed
  exact capped_positive_seed_from_packets 2 p f m (surfacePointChart O q) (surfacePointChart_source O q)
    v literalPlaneTwo a
    (ct08_native_capped_raw_seed_packet x d G z orig p hp c i o closed eq)
    (ct08_actual_original_source_point_is_physical_positive x d G
      (actualGP01 x d n S) z orig O ray hp)

theorem ct08_absolute_eq_if_same_original_seed (n : ℕ) (S : ASDSetup.Raw.{u} d.disk n x.omega)
    (a b : AbsoluteH (OriginalSigma x d S.completion) 2)
    (h : let q := actual_CT08_whole_original_source_to_Sigma x d S.completion (ct08ParamCorePoint x d)
      (absoluteRestriction (OriginalSigma x d S.completion) 2 {q}).hom a =
      (absoluteRestriction (OriginalSigma x d S.completion) 2 {q}).hom b) :
    a = b := by
  apply ct08_actualSigma_equal_of_native_point_seeds x d n S
  intro y
  exact ⟨_,ct08_original_seed_in_every_Sigma_component x d S.completion (ct08ParamCorePoint x d) y,h⟩

#print axioms ct08_capped_chain_has_actual_positive_seed
#print axioms ct08_absolute_eq_if_same_original_seed
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03
