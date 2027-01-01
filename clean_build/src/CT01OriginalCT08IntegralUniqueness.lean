import CT01OriginalCT08FourField
import CT01ActualOriginalSigmaIntegralPrimitive
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory DifferentialGeometry.Topology Manifold
open scoped ContDiff Manifold unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01OriginalCT08IntegralUniqueness
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects Completion ExceptionalPairing
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open KnotHolonomy.ContractRevision20261026 NativeActualSourceAnnulusPrism NativeActualOriginalSourceFundamentalCycle
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open SourceEndpointContracts SourceActualCapAttachment SourceActualTwoCapGluing001 SourceOpenCollarGluing
open SourceActualCapIntrinsicCollar
open GP031044Record GP031045V2 GP031050
open CT01OriginalSourceAnnulusEuler CT01OriginalOutgoingPositiveIntegralFill
open CT01ActualOutgoingAbsCoordinate CT01ActualOutgoingPointExcision CT01ActualOutgoingIntegerCoordinate
open CT01ActualOriginalSigmaIntegralPrimitive CT01OriginalCT08FourField
open CT01ActualOriginalSurfaceRay CT01ActualSmoothOrientationSection
attribute [local instance] quotientTopology

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Geometry d.disk)
local notation "T" => capAttachmentTimeOpen x d
local notation "Y" => OriginalSigma x d G

/-- Equality of restrictions at one legal genuine native cut detects an
actual integral absolute class, using the already verified genuine integral
Mayer–Vietoris coordinate and an actual original nonzero witness. -/
theorem original_CT08_absolute_restriction_at_legal_q_injective
    (t : T) (ht : t.val < capCollarWidth x d) (η : ℝ) (hη : 0 < η) (hlt : η < t.val) :
    Function.Injective (integralAbsoluteToRelative 2
      ({sameOutgoingPoint x d G t η hη hlt}:Set Y)ᶜ) := by
  obtain ⟨p,hp⟩ := original_source_actual_interior_exists d.disk
  obtain ⟨a,b,ha,hb,hs,Pi,Po,i,o,hPi,hPo,hi,ho,hZ,prim⟩ :=
    original_CT08_same_cut_integral_primitive x d G t t ht η hη hlt
      (originalSourceAnnulusTwoChain d.disk) (actualOriginalSourceAnnulusFundamentalCycle d.disk) p hp
  obtain ⟨E,hE,_⟩ := prim
  intro u v uv
  apply E.injective
  have q := congrArg (originalOutgoingIntegralPointCoordinate x d G t η hη hlt) uv
  exact (DFunLike.congr_fun hE u).trans (q.trans (DFunLike.congr_fun hE v).symm)

/-- The physical smooth mark is represented by a unique actual integral
absolute H₂ class. Existence uses the literal original normalized annulus
chain and current physical caps, not a normalized class from an old model. -/
theorem original_CT08_unique_actual_positive_integral_absolute_class (P : GP01Data x d G) :
    letI := originalSigmaChartedSpace x d G
    letI := GP031052.originalSigmaIsManifold x d G P
    letI := GP031054.originalSigmaHausdorff x d G
    ∃ orient : SmoothOrientation (n:=2) Y,
      (∀ y w, 0 < orient.topForm y w ↔ actualSigmaRay x d G P y w) ∧
      ∃! c : integralSingularHomology 2 Y, ∀ p : Y,
        integralAbsoluteToRelative 2 ({p}:Set Y)ᶜ c = literalSmoothPointMark orient p := by
  let := originalSigmaChartedSpace x d G
  let := GP031052.originalSigmaIsManifold x d G P
  let := GP031054.originalSigmaHausdorff x d G
  obtain ⟨_,⟨orient,ray,fill⟩,_⟩ := original_CT08_integral_four_field_export x d G P
  obtain ⟨t,ht,_⟩ := existsOriginalOutgoingTrimPositiveIntegralFill x d G
  let η := t.val / 2
  have hp : 0 < t.val := t.property.1
  have hη : 0 < η := by dsimp [η]; linarith
  have hlt : η < t.val := by dsimp [η]; linarith
  obtain ⟨a,b,ha,hb,hs,Pi,Po,i,o,hPi,hPo,hi,ho,comp,hZ,marks⟩ :=
    fill t t ht η hη hlt (originalSourceAnnulusTwoChain d.disk)
      (actualOriginalSourceAnnulusFundamentalCycle d.disk)
  refine ⟨orient,ray,?_⟩
  refine ⟨classOfActualClosedTwoChain x d G _ hZ,marks,?_⟩
  intro v hv
  let q := sameOutgoingPoint x d G t η hη hlt
  exact original_CT08_absolute_restriction_at_legal_q_injective x d G t ht η hη hlt
    ((hv q).trans (marks q).symm)

#print axioms original_CT08_absolute_restriction_at_legal_q_injective
#print axioms original_CT08_unique_actual_positive_integral_absolute_class
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01OriginalCT08IntegralUniqueness
