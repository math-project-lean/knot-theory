import P031CT03PieceGeometry
import CT03ActualRationalHomology

noncomputable section
set_option autoImplicit false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory CategoryTheory.Limits AlgebraicTopology
open DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013 FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open GP031045V2 CT01CurrentActualAmbientOpenCover
open Geometry.GP03.OriginalEulerRanks
namespace P031CT03Pieces
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Geometry d.disk)

/-- Positive cap homology vanishes after the same original coefficient map.
The integral supplier is the already verified two actual cap-open components. -/
theorem capsHCzero (m : ℕ) (hm : 0 < m) :
    letI := actualAmbientTopology x d G
    IsZero (HC (ambientCapsOpen x d G) m) := by
  letI := actualAmbientTopology x d G
  letI : Subsingleton (integralSingularHomology m (ambientCapsOpen x d G)) :=
    ModuleCat.subsingleton_of_isZero
      (CT01ActualIntegralWToClosedH2.actual_CT01_ambient_caps_positive_integral_zero x d G m hm)
  letI : Subsingleton (HC (ambientCapsOpen x d G) m) :=
    CT03RationalCoefficient.actualRational_subsingleton (ambientCapsOpen x d G) m
  exact ModuleCat.isZero_of_subsingleton _

/-- The overlap's H1 and H2 vanish for the actual fixed CT01 clock and
under the exact original coefficient map. -/
theorem overlapHCzero (m : ℕ) (hm : 0 < m) (hlt : m < 3) :
    letI := actualAmbientTopology x d G
    IsZero (HC ↥(ambientRetainedOpen x d G ∩ ambientCapsOpen x d G) m) := by
  letI := actualAmbientTopology x d G
  letI : Subsingleton (integralSingularHomology m
      ↥(ambientRetainedOpen x d G ∩ ambientCapsOpen x d G)) :=
    ModuleCat.subsingleton_of_isZero
      (CT01ActualIntegralWToClosedH2.actual_CT01_ambient_overlap_low_integral_zero
        x d G (actual_CT01Data x d G) m hm hlt)
  letI : Subsingleton (HC ↥(ambientRetainedOpen x d G ∩ ambientCapsOpen x d G) m) :=
    CT03RationalCoefficient.actualRational_subsingleton
      ↥(ambientRetainedOpen x d G ∩ ambientCapsOpen x d G) m
  exact ModuleCat.isZero_of_subsingleton _

#print axioms capsHCzero
#print axioms overlapHCzero
end P031CT03Pieces
end KnotHolonomy.ContractRevision20261117.SourceForward0306
