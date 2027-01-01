import CT09ActualThetaClip
import Mathlib.Topology.Category.TopCat.EpiMono
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory AlgebraicTopology Manifold DifferentialGeometry.Topology
open scoped unitInterval ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT09ActualBoundaryCancel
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
local notation "J" => AmbientBoundary d.disk


open CT09RetainedCappingBoundary CT01OutgoingSameSeamSupportedChain CT01OutgoingCutSignedClosure
open EndpointIndexContracts


open CategoryTheory.Limits

private theorem push_injective_of_injective {A B : Type} [TopologicalSpace A]
    [TopologicalSpace B] (f : C(A,B)) (hf : Function.Injective f) (n : ℕ) :
    Function.Injective ((push f).f n) := by
  let : Mono (TopCat.ofHom f) := (TopCat.mono_iff_injective _).2 hf
  let F := TopCat.toSSet.map (TopCat.ofHom f)
  let : Mono F := Functor.map_mono _ _
  apply (ModuleCat.mono_iff_injective _).1
  change Mono ((SSet.chainComplexMap F (ModuleCat.of ℤ (ULift.{0} ℤ))).f n)
  change Mono ((sigmaConst.obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map (F.app _))
  infer_instance

/-- The boundary of the correction for the original chosen c_W and b_W is
exactly the signed seam once that seam is read in the original W. -/
theorem actual_CT09_fixed_hs_boundary_correction_d (D : EndpointIndexContracts.TopologyData d.disk)
    (hs : RepresentsSurfaceClass d.disk D.sourceCycle D.surface)
    (r : (chains R).X 2) (eW : (chains J).X 2) (aW : (chains J).X 1)
    (hc : (chains W).d 2 1 (Classical.choose hs) = 0)
    (he : (push (actualCT09RetainedToW x d G)).f 2 r =
      Classical.choose hs + (chains W).d 3 2 (Classical.choose (Classical.choose_spec hs).2) +
        (push (singularSubspaceInclusion (J : Set W))).f 2 eW)
    (ha : (push (actualCT09RetainedToW x d G)).f 1 ((chains R).d 2 1 r) =
        (push (singularSubspaceInclusion (J : Set W))).f 1 aW) :
    (chains J).d 2 1 eW = aW := by
  let j := singularSubspaceInclusion (J : Set W)
  have hj : Function.Injective j := Subtype.val_injective
  apply push_injective_of_injective j hj 1
  have hb : (chains W).d 2 1 ((chains W).d 3 2
      (Classical.choose (Classical.choose_spec hs).2)) = 0 :=
    ConcreteCategory.congr_hom ((chains W).d_comp_d 3 2 1)
      (Classical.choose (Classical.choose_spec hs).2)
  have h₁ := ConcreteCategory.congr_hom
    ((push (actualCT09RetainedToW x d G)).comm 2 1) r
  have h₂ := ConcreteCategory.congr_hom ((push j).comm 2 1) eW
  change (chains W).d 2 1 ((push (actualCT09RetainedToW x d G)).f 2 r) =
    (push (actualCT09RetainedToW x d G)).f 1 ((chains R).d 2 1 r) at h₁
  change (chains W).d 2 1 ((push j).f 2 eW) = (push j).f 1 ((chains J).d 2 1 eW) at h₂
  change _ = _ + _ + (push j).f 2 eW at he
  rw [he, map_add, map_add, hc, hb, zero_add, h₂, ha] at h₁
  simpa only [zero_add] using h₁

#print axioms actual_CT09_fixed_hs_boundary_correction_d
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT09ActualBoundaryCancel
