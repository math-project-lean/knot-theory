import P031CT03PieceIntegralRanks
import P031CT03PieceZeros

noncomputable section
set_option autoImplicit false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory CategoryTheory.Limits AlgebraicTopology
open DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open GP031045V2 CT01CurrentActualAmbientOpenCover
open Geometry.GP03.OriginalEulerRanks
namespace P031CT03Pieces
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Geometry d.disk)

/-- The rational cap basis is the coefficient image of the original integral basis. -/
def capsHC0basis :
    letI := actualAmbientTopology x d G
    Module.Basis Bool ℚ (HC (ambientCapsOpen x d G) 0) := by
  letI := actualAmbientTopology x d G
  exact CT03RationalCoefficient.actualRationalBasis _ 0 (capsZH0basis x d G)

def overlapHC0basis :
    letI := actualAmbientTopology x d G
    Module.Basis Bool ℚ (HC ↥(ambientRetainedOpen x d G ∩ ambientCapsOpen x d G) 0) := by
  letI := actualAmbientTopology x d G
  exact CT03RationalCoefficient.actualRationalBasis _ 0 (overlapZH0basis x d G)

def overlapHC3basis :
    letI := actualAmbientTopology x d G
    Module.Basis Bool ℚ (HC ↥(ambientRetainedOpen x d G ∩ ambientCapsOpen x d G) 3) := by
  letI := actualAmbientTopology x d G
  exact CT03RationalCoefficient.actualRationalBasis _ 3 (overlapZH3basis x d G)

theorem capsH0rank :
    letI := actualAmbientTopology x d G
    Module.finrank ℚ (HC (ambientCapsOpen x d G) 0) = 2 := by
  letI := actualAmbientTopology x d G
  simpa using Module.finrank_eq_card_basis (capsHC0basis x d G)

theorem overlapH0rank :
    letI := actualAmbientTopology x d G
    Module.finrank ℚ (HC ↥(ambientRetainedOpen x d G ∩ ambientCapsOpen x d G) 0) = 2 := by
  letI := actualAmbientTopology x d G
  simpa using Module.finrank_eq_card_basis (overlapHC0basis x d G)

theorem overlapH3rank :
    letI := actualAmbientTopology x d G
    Module.finrank ℚ (HC ↥(ambientRetainedOpen x d G ∩ ambientCapsOpen x d G) 3) = 2 := by
  letI := actualAmbientTopology x d G
  simpa using Module.finrank_eq_card_basis (overlapHC3basis x d G)

theorem capsHCfinite (m : ℕ) :
    letI := actualAmbientTopology x d G
    Module.Finite ℚ (HC (ambientCapsOpen x d G) m) := by
  letI := actualAmbientTopology x d G
  by_cases h : m = 0
  · subst m
    exact Module.Finite.of_basis (capsHC0basis x d G)
  letI := ModuleCat.subsingleton_of_isZero (capsHCzero x d G m (Nat.pos_of_ne_zero h))
  infer_instance

theorem overlapHC0finite :
    letI := actualAmbientTopology x d G
    Module.Finite ℚ (HC ↥(ambientRetainedOpen x d G ∩ ambientCapsOpen x d G) 0) := by
  letI := actualAmbientTopology x d G
  exact Module.Finite.of_basis (overlapHC0basis x d G)

theorem overlapHC3finite :
    letI := actualAmbientTopology x d G
    Module.Finite ℚ (HC ↥(ambientRetainedOpen x d G ∩ ambientCapsOpen x d G) 3) := by
  letI := actualAmbientTopology x d G
  exact Module.Finite.of_basis (overlapHC3basis x d G)

/-- All degrees of the actual overlap are finite: two generators at 0 and 3,
and zero otherwise, using the original integral sphere theorem and coefficient map. -/
theorem overlapHCfinite (m : ℕ) :
    letI := actualAmbientTopology x d G
    Module.Finite ℚ (HC ↥(ambientRetainedOpen x d G ∩ ambientCapsOpen x d G) m) := by
  letI := actualAmbientTopology x d G
  by_cases h0 : m = 0
  · subst m
    exact overlapHC0finite x d G
  by_cases h3 : m = 3
  · subst m
    exact overlapHC3finite x d G
  letI : Subsingleton (integralSingularHomology m UnitS3) :=
    integralSphereHomology_subsingleton 3 m E4 (by simp [E4]) h0 h3
  letI : Subsingleton (integralSingularHomology m (UnitS3 ⊕ UnitS3)) :=
    (doubleZHiso UnitS3 m).injective.subsingleton
  letI : Subsingleton (integralSingularHomology m
      ↥(ambientRetainedOpen x d G ∩ ambientCapsOpen x d G)) :=
    (overlapZHiso x d G m).symm.toLinearEquiv.injective.subsingleton
  letI : Subsingleton (HC ↥(ambientRetainedOpen x d G ∩ ambientCapsOpen x d G) m) :=
    CT03RationalCoefficient.actualRational_subsingleton
      ↥(ambientRetainedOpen x d G ∩ ambientCapsOpen x d G) m
  infer_instance

theorem retainedHCfinite (m : ℕ) [Module.Finite ℚ (HC (GlobalBlowup d.disk) m)] :
    letI := actualAmbientTopology x d G
    Module.Finite ℚ (HC (ambientRetainedOpen x d G) m) := by
  letI := actualAmbientTopology x d G
  let e := (retainedHCiso x d G m).toLinearEquiv
  exact Module.Finite.of_surjective e.toLinearMap e.surjective

theorem retainedHCrank (m : ℕ) :
    letI := actualAmbientTopology x d G
    Module.finrank ℚ (HC (ambientRetainedOpen x d G) m) =
      Module.finrank ℚ (HC (GlobalBlowup d.disk) m) := by
  letI := actualAmbientTopology x d G
  exact (retainedHCiso x d G m).toLinearEquiv.finrank_eq.symm

theorem retainedHCzero (m : ℕ) (hz : IsZero (HC (GlobalBlowup d.disk) m)) :
    letI := actualAmbientTopology x d G
    IsZero (HC (ambientRetainedOpen x d G) m) := by
  letI := actualAmbientTopology x d G
  exact IsZero.of_iso hz (retainedHCiso x d G m).symm

#print axioms capsH0rank
#print axioms overlapH3rank
end P031CT03Pieces
end KnotHolonomy.ContractRevision20261117.SourceForward0306
