import P032TE05OriginalProjection
import P032TE02OriginalRanks

/-! Bridges between the same original singular chain and cochain groups
used by TE02 and TE05. All finite-dimensionality is supplied by the proved
original surface ranks on the retained Raw data. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE05
open KnotHolonomy.Topology.SingularLoopClass
open KnotHolonomy.Geometry.SurfaceHomology
open TE04.CohomologyReceiver

/-- The cap and the product chain complexes are definitionally the same. -/
def singularChainHomologyEquiv (Y : TopCat.{0}) (q : ℕ) :
    (DG01.RationalCap.awQChains Y).homology q ≃ₗ[ℚ] (chainComplexQ Y).homology q :=
  LinearEquiv.refl ℚ _

def singularAbsoluteHomologyEquiv (Y : TopCat.{0}) (q : ℕ) :
    PD06.AbsoluteH Y q ≃ₗ[ℚ] (chainComplexQ Y).homology q :=
  LinearEquiv.refl ℚ _

/-- The actual linear-Yoneda singular cohomology used by TE02 is identified
with the actual cocycle/coboundary quotient through their proved canonical
evaluation on the same singular homology. -/
def singularCohomologyQuotientEquiv (Y : TopCat.{0}) (q : ℕ) :
    TopCat.singularCohomology DG01.coeff ℚ DG01.coeff Y q ≃ₗ[ℚ]
      originalCohomology (chainComplexQ Y) q :=
  (PD09.rationalUCT (chainComplexQ Y) q).trans
    (((originalUCT (chainComplexQ Y) q).trans
      (originalDualCoefficientEquiv ((chainComplexQ Y).homology q))).symm)

def singularCohomologyTwoEquiv (Y : TopCat.{0}) :
    TopCat.singularCohomology DG01.coeff ℚ DG01.coeff Y 2 ≃ₗ[ℚ]
      OriginalCohomologyTwo (chainComplexQ Y) :=
  (singularCohomologyQuotientEquiv Y 2).trans (originalTwoQuotientEquiv _).symm

open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects Completion ExceptionalPairing
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualTwoCapGluing001
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open Geometry.GP01 Geometry.GP02 Geometry.GP03
attribute [local instance] quotientTopology
universe u

theorem surface_chainHomology_finite (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
    (n : ℕ) (S : ASDSetup.Raw.{u} d.disk n x.omega) (q : ℕ) :
    FiniteDimensional ℚ ((chainComplexQ (TopCat.of (OriginalSigma x d S.completion))).homology q) :=
  TE02.actualSurfaceH_finite x d n S q

/-- This finite-dimensionality uses the actual TE02 rank theorem on the
same Raw completion. It introduces no additional surface hypothesis. -/
theorem surface_projection_finite (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
    (n : ℕ) (S : ASDSetup.Raw.{u} d.disk n x.omega) (q : ℕ) :
    FiniteDimensional ℚ (LinearMap.range
      (chainHomologyPart (chainComplexQ (TopCat.of (OriginalSigma x d S.completion))) q)) := by
  letI := surface_chainHomology_finite x d n S q
  exact chainProjection_finiteDimensional _ q

#print axioms singularAbsoluteHomologyEquiv
#print axioms singularCohomologyQuotientEquiv
#print axioms singularCohomologyTwoEquiv
#print axioms surface_chainHomology_finite
#print axioms surface_projection_finite

end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE05
