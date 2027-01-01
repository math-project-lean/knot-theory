import CT03RationalH2MV
import P031CT03PieceZeros
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.CT02

noncomputable section
set_option autoImplicit false
set_option warningAsError false
set_option maxHeartbeats 0
set_option maxRecDepth 4096
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Topology Function CategoryTheory CategoryTheory.Limits AlgebraicTopology
open DifferentialGeometry.Topology

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P031CT03H2
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects Completion ExceptionalPairing
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapGluing001
open SourceOpenCollarGluing GP031044Record GP031045V2 GP031050
open CT01CurrentActualAmbientOpenCover
open Geometry.GP03.OriginalEulerRanks
open CT03RationalH2MV P031CT03Pieces
attribute [local instance] quotientTopology

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Completion.Geometry d.disk)

/-- The retained open set has precisely the full rational H2 of the actual X,
by its actual open cover, the two actual cap vanishings, and both actual
S3 overlap vanishings. -/
def actualRetainedH2Iso :
    letI := actualAmbientTopology x d G
    HC (ambientRetainedOpen x d G) 2 ≅ HC (ActualTwoCapAttachment x d G) 2 := by
  letI := actualAmbientTopology x d G
  let K := actual_CT01Data x d G
  exact retainedH2Iso
    (X := TopCat.of (ActualTwoCapAttachment x d G))
    (U := ambientRetainedOpen x d G) (V := ambientCapsOpen x d G)
    K.ambient.1.1 K.ambient.1.2.1 K.ambient.1.2.2
    (capsHCzero x d G 2 (by omega))
    (overlapHCzero x d G 2 (by omega) (by omega))
    (overlapHCzero x d G 1 (by omega) (by omega))

/-- Full rational H2 comparison between the original W and the actual X,
using the retained deformation equivalence and literal MV inclusion. -/
def actualWtoXH2Iso :
    letI := actualAmbientTopology x d G
    HC (GlobalBlowup d.disk) 2 ≅ HC (ActualTwoCapAttachment x d G) 2 := by
  letI := actualAmbientTopology x d G
  exact retainedHCiso x d G 2 ≪≫ actualRetainedH2Iso x d G

/-- The rational MV comparison uses the literal open-subspace inclusion. -/
theorem actualRetainedH2Iso_hom :
    letI := actualAmbientTopology x d G
    (actualRetainedH2Iso x d G).hom =
      hmap 2 (ContinuousMap.subtypeVal (ambientRetainedOpen x d G)) := by
  letI := actualAmbientTopology x d G
  let K := actual_CT01Data x d G
  exact retainedH2Iso_literal_hom
    (X := TopCat.of (ActualTwoCapAttachment x d G))
    (U := ambientRetainedOpen x d G) (V := ambientCapsOpen x d G)
    K.ambient.1.1 K.ambient.1.2.1 K.ambient.1.2.2
    (capsHCzero x d G 2 (by omega))
    (overlapHCzero x d G 2 (by omega) (by omega))
    (overlapHCzero x d G 1 (by omega) (by omega))

/-- Both stages of the full W→X comparison are the original inclusions. -/
theorem actualWtoXH2Iso_literal_hom :
    letI := actualAmbientTopology x d G
    (actualWtoXH2Iso x d G).hom =
      hmap 2 (CT01LiteralRetainedW.actual_CT01_retained_W_inclusion x d G) ≫
        hmap 2 (ContinuousMap.subtypeVal (ambientRetainedOpen x d G)) := by
  letI := actualAmbientTopology x d G
  change (retainedHCiso x d G 2).hom ≫ (actualRetainedH2Iso x d G).hom = _
  rw [retainedHCiso_hom, actualRetainedH2Iso_hom]

/-- Finiteness and the exact full middle rank transfer along the actual
original W→X rational isomorphism. -/
theorem actualH2_finite_rank_transfer
    [Module.Finite ℚ (HC (GlobalBlowup d.disk) 2)] :
    letI := actualAmbientTopology x d G
    Module.Finite ℚ (HC (ActualTwoCapAttachment x d G) 2) ∧
      Module.finrank ℚ (HC (ActualTwoCapAttachment x d G) 2) =
        Module.finrank ℚ (HC (GlobalBlowup d.disk) 2) := by
  letI := actualAmbientTopology x d G
  let e := (actualWtoXH2Iso x d G).toLinearEquiv
  exact ⟨Module.Finite.equiv e, e.finrank_eq.symm⟩

universe u
variable (n : ℕ) (S : ASDSetup.Raw.{u} d.disk n x.omega)

/-- The actual integral exceptional basis is rationalized by the literal
coefficient map, then carried to the actual closed X by the rational MV iso. -/
def actualClosedExceptionalBasis :
    letI := actualAmbientTopology x d S.completion
    Module.Basis (ActualDoublePoint d.disk) ℚ
      (HC (ActualTwoCapAttachment x d S.completion) 2) := by
  letI := actualAmbientTopology x d S.completion
  let D2 := actual_CT02Data_fromRaw x d n S
  let b := CT03RationalCoefficient.actualRationalBasis (GlobalBlowup d.disk) 2
    D2.exceptionalBasis
  exact b.map (actualWtoXH2Iso x d S.completion).toLinearEquiv

/-- The rational basis consists of the actual integral exceptional classes,
with precisely the original coefficient and inclusion maps. -/
theorem actualClosedExceptionalBasis_apply (y : ActualDoublePoint d.disk) :
    letI := actualAmbientTopology x d S.completion
    actualClosedExceptionalBasis x d n S y =
      (actualWtoXH2Iso x d S.completion).hom.hom
        ((CT01LiteralIntegralRationalAbsolute.integerToRationalAbsoluteH
          (GlobalBlowup d.disk) 2).hom (exceptionalClass d.disk y)) := by
  letI := actualAmbientTopology x d S.completion
  change (actualWtoXH2Iso x d S.completion).hom.hom
    (CT03RationalCoefficient.actualRationalBasis (GlobalBlowup d.disk) 2
      (actual_CT02Data_fromRaw x d n S).exceptionalBasis y) = _
  rw [CT03RationalCoefficient.actualRationalBasis_apply,
    (actual_CT02Data_fromRaw x d n S).exceptionalBasis_apply]

/-- Actual full rational H2 finiteness and original exceptional rank. -/
theorem actual_closedH2_finite_rank :
    letI := actualAmbientTopology x d S.completion
    Module.Finite ℚ (HC (ActualTwoCapAttachment x d S.completion) 2) ∧
      Module.finrank ℚ (HC (ActualTwoCapAttachment x d S.completion) 2) =
        totalDoublePointCount d.disk := by
  letI := actualAmbientTopology x d S.completion
  let b := actualClosedExceptionalBasis x d n S
  refine ⟨Module.Finite.of_basis b, ?_⟩
  rw [Module.finrank_eq_card_basis b, actualDoublePoint_card]

#print axioms actualWtoXH2Iso
#print axioms actualWtoXH2Iso_literal_hom
#print axioms actualClosedExceptionalBasis
#print axioms actualClosedExceptionalBasis_apply
#print axioms actual_closedH2_finite_rank

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P031CT03H2
