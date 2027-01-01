import KnotHolonomy.ContractRevision20261109.SourceCapSignedRawGauss001

/-! The unchanged ORIGINAL raw all-loop Input supplies the actual signed
clamped Gauss coordinates. The positive SOURCE matrix V is already the
transpose of the raw matrix: positive raw push uses V, negative uses V^T.
The actual clamped loops are removed only by their proved integral H1 equality. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Set
namespace KnotHolonomy.ContractRevision20261109.SourceCapSignedGaussPairing001
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.Handoff20261011 IntegralSingularLoopClass IntegralHurewiczPhysicalBasis
open TargetLinkingGaussMap
open KnotHolonomy.ContractRevision20261024 SourcePairingContract SourcePairingTranspose
open KnotHolonomy.ProofContracts20261013.Classical
open KnotHolonomy.Geometry.SurfaceHomology KnotHolonomy.Topology.SingularLoopClass
open SourceEndpointContracts SourceActualCapNormalCharts SourceCapInteriorMembrane
open SourceCapRawOffsetRibbon SourceCapRawComparisonParameters SourceCapIntegralClamp001
open SourceCapSignedRawGauss001 SourceOriginalRationalTorus001 SourceSphereMembraneCycle001

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

theorem capPositiveGauss_coordinate (hraw : ActualPairingRealizationGoal)
    {p q : CapSurface x} (γ : Path p p) (η : Path q q) :
    gaussCoordinate (capSignedRawGaussMap x d γ η true)=
      sourceCandidatePairing x.m (capRawPositive x) (loopClassZ γ) (loopClassZ η) := by
  rw [capSignedRawGaussMap_positive,←sourcePairingAt_of_raw hraw x.m (capRawPositive x) x.hm,
    capInteriorLoop_H1Z,capInteriorLoop_H1Z]

theorem capNegativeGauss_coordinate (hraw : ActualPairingRealizationGoal)
    {p q : CapSurface x} (γ : Path p p) (η : Path q q) :
    gaussCoordinate (capSignedRawGaussMap x d γ η false)=
      gaussBilinearForm x.m (capRawPositive x) (loopClassZ γ) (loopClassZ η) := by
  obtain ⟨G,hG,hvalue⟩:=hraw x.m (capRawPositive x) x.hm
    (capInteriorClamp x d p) (capInteriorClamp x d q)
    (capInteriorLoop x d γ) (capInteriorLoop x d η)
    (capRawComparisonStep x d) (capRawComparisonStep_mem_separation x d)
  have hsame : G=capSignedRawGaussMap x d γ η false := by
    apply ContinuousMap.ext
    intro z
    apply Subtype.ext
    exact (hG z).trans ((capSignedRawGaussMap_negative_spec x d γ η) z).symm
  rw [←hsame,←hvalue,capInteriorLoop_H1Z,capInteriorLoop_H1Z]

def capSignedSourceForm (positive : Bool) :
    H1Z (CapSurface x) →ₗ[ℤ] H1Z (CapSurface x) →ₗ[ℤ] ℤ :=
  Matrix.toBilin (targetCarrierIntegralBasis x.m (capRawPositive x))
    (if positive then actualSourceGaussMatrixZ x.m (capRawPositive x)
      else (actualSourceGaussMatrixZ x.m (capRawPositive x)).transpose)

theorem capSignedSourceForm_positive (hraw : ActualPairingRealizationGoal) :
    capSignedSourceForm x true=sourceCandidatePairing x.m (capRawPositive x) := by
  simp only [capSignedSourceForm,reduceIte,
    actualSourceGaussMatrixZ_eq_transpose hraw x.m (capRawPositive x) x.hm]
  rfl

theorem capSignedSourceForm_negative (hraw : ActualPairingRealizationGoal) :
    capSignedSourceForm x false=gaussBilinearForm x.m (capRawPositive x) := by
  simp only [capSignedSourceForm,Bool.false_eq_true,reduceIte,
    actualSourceGaussMatrixZ_eq_transpose hraw x.m (capRawPositive x) x.hm,Matrix.transpose_transpose]
  rfl

theorem capSignedRawGauss_coordinate (hraw : ActualPairingRealizationGoal)
    {p q : CapSurface x} (γ : Path p p) (η : Path q q) (positive : Bool) :
    gaussCoordinate (capSignedRawGaussMap x d γ η positive)=
      capSignedSourceForm x positive (loopClassZ γ) (loopClassZ η) := by
  cases positive with
  | false => rw [capSignedSourceForm_negative x hraw];exact capNegativeGauss_coordinate x d hraw γ η
  | true => rw [capSignedSourceForm_positive x hraw];exact capPositiveGauss_coordinate x d hraw γ η

theorem capSignedRawGauss_rational_pushforward (hraw : ActualPairingRealizationGoal)
    {p q : CapSurface x} (γ : Path p p) (η : Path q q) (positive : Bool) :
    SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom (capSignedRawGaussMap x d γ η positive)))
      rationalCoefficient 2 originalTorus2ClassQ=
      (capSignedSourceForm x positive (loopClassZ γ) (loopClassZ η):ℚ) •
        sphereMembraneClass (ULift.up (1:ℚ)) := by
  rw [originalGauss_literal_rational_pushforward,capSignedRawGauss_coordinate x d hraw]

#print axioms capSignedRawGauss_rational_pushforward
end KnotHolonomy.ContractRevision20261109.SourceCapSignedGaussPairing001
