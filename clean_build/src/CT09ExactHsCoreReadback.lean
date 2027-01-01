import CT09RetainedCappingBoundary
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory AlgebraicTopology Manifold DifferentialGeometry.Topology
open scoped unitInterval ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT09ExactHsCoreReadback
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects Completion ExceptionalPairing
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualTwoCapGluing001
open SourceTruncatedCollarGluing
open GP031045V2 GP031047 GP031053
open CT01OriginalRetainedSignedSuppliers CT01OriginalRetainedCylinderRestriction
open CT01LiteralRetainedW CT01CurrentAmbientRetainedOpenSDR
attribute [local instance] quotientTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Geometry d.disk)
local notation "R" => originalSurfacePortion x d G
local notation "W" => GlobalBlowup d.disk
local notation "T" => capAttachmentTimeOpen x d
local notation "B" => unitInterval × Circle
local notation "J" => AmbientBoundary d.disk


open CT09RetainedCappingBoundary CT01OutgoingSameSeamSupportedChain CT01OutgoingCutSignedClosure
open EndpointIndexContracts

/-- The exact CT08 retained core lift uses the same frozen proper transform
on the unchanged original source chain. This compares maps, not just classes. -/
theorem actual_CT09_retained_core_collapse_exact :
    (actualCT09RetainedToW x d G).comp (exactCT08CoreLift x d G) =
      globalProperTransform d.disk := by
  let := actualAmbientTopology x d G
  apply ContinuousMap.ext
  intro p
  change actual_CT01_retained_W_collapse x d G (ct01CurrentRetainedOpenChart x d G
        (originalSurfacePointInPiece x d G (exactCT08CoreLift x d G p))) = _
  let i := actual_CT01_retained_W_inclusion x d G
  have read : ct01CurrentRetainedOpenChart x d G
        (originalSurfacePointInPiece x d G (exactCT08CoreLift x d G p)) =
      i (globalProperTransform d.disk p) := by
    rfl
  rw [read]
  change CT01LiteralRetainedW.actual_CT01_retained_W_collapse x d G
      (ct01CurrentRetainedOpenChart x d G
        ⟨ambientCore d.disk (globalProperTransform d.disk p),_⟩) = _
  simp only [actual_CT01_retained_W_collapse,ContinuousMap.comp_apply,
    ContinuousMap.coe_mk,Homeomorph.symm_apply_apply]
  rfl

theorem actual_CT09_fixed_hs_core_readback (D : EndpointIndexContracts.TopologyData d.disk)
    (hs : RepresentsSurfaceClass d.disk D.sourceCycle D.surface) :
    let cW := Classical.choose hs
    RepresentsH2 cW D.surface ∧
    HomologousModulo 2 (J : Set W)
      ((push (actualCT09RetainedToW x d G)).f 2 ((push (exactCT08CoreLift x d G)).f 2 D.sourceCycle))
      cW := by
  intro cW
  have hmap := integralSingularChainMap_comp (exactCT08CoreLift x d G) (actualCT09RetainedToW x d G)
  rw [actual_CT09_retained_core_collapse_exact] at hmap
  have hchain := ConcreteCategory.congr_hom (congrArg (fun f => f.f 2) hmap) D.sourceCycle
  change (push (globalProperTransform d.disk)).f 2 D.sourceCycle =
    (push (actualCT09RetainedToW x d G)).f 2 ((push (exactCT08CoreLift x d G)).f 2 D.sourceCycle) at hchain
  have hspec := Classical.choose_spec hs
  exact ⟨hspec.1,by rw [← hchain]; exact hspec.2⟩

/-- The witness cW and the 3-chain bW are exactly the choices in the frozen
h_s for the unchanged TopologyData. No replacement cycle or bounding chain
is selected. Only the boundary-supported remainder absorbs the actual
CT08 retained prism corrections. -/
theorem actual_CT09_fixed_hs_capping_chain_comparison
    (D : EndpointIndexContracts.TopologyData d.disk)
    (hs : RepresentsSurfaceClass d.disk D.sourceCycle D.surface)
    (t : T) (pi po : (chains R).X 2)
    (hi : SupportedIn 2 (range (exactCT08IncomingClock x d G t)) pi)
    (ho : SupportedIn 2 (range (outgoingOriginalCylinder x d G t)) po) :
    let cW := Classical.choose hs
    let bW := Classical.choose (Classical.choose_spec hs).2
    ∃ boundaryCorrection : (chains J).X 2,
      RepresentsH2 cW D.surface ∧
      (push (actualCT09RetainedToW x d G)).f 2
        ((push (exactCT08CoreLift x d G)).f 2 D.sourceCycle + pi + po) =
      cW + (chains W).d 3 2 bW +
        (push (singularSubspaceInclusion (J : Set W))).f 2 boundaryCorrection := by
  intro cW bW
  let c0 := (push (actualCT09RetainedToW x d G)).f 2
    ((push (exactCT08CoreLift x d G)).f 2 D.sourceCycle)
  have hmap := integralSingularChainMap_comp (exactCT08CoreLift x d G) (actualCT09RetainedToW x d G)
  rw [actual_CT09_retained_core_collapse_exact] at hmap
  have hc0 : (push (globalProperTransform d.disk)).f 2 D.sourceCycle = c0 :=
    ConcreteCategory.congr_hom (congrArg (fun f => f.f 2) hmap) D.sourceCycle
  have orig : SupportedIn 2 (J : Set W) (c0 - cW - (chains W).d 3 2 bW) := by
    rw [← hc0]
    exact Classical.choose_spec (Classical.choose_spec hs).2
  obtain ⟨e0,he0⟩ := orig
  obtain ⟨e1,he1⟩ := actual_CT09_retained_prisms_collapse_supported x d G t pi po hi ho
  change (push (singularSubspaceInclusion (J : Set W))).f 2 e0 =
    c0 - cW - (chains W).d 3 2 bW at he0
  change (push (singularSubspaceInclusion (J : Set W))).f 2 e1 =
    (push (actualCT09RetainedToW x d G)).f 2 (pi+po) at he1
  refine ⟨e0+e1,(Classical.choose_spec hs).1,?_⟩
  dsimp only [c0] at he0
  simp only [map_add] at he1 ⊢
  rw [he0,he1]
  abel

#print axioms actual_CT09_fixed_hs_capping_chain_comparison
#print axioms actual_CT09_retained_core_collapse_exact
#print axioms actual_CT09_fixed_hs_core_readback
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT09ExactHsCoreReadback
