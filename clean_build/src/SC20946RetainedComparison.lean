import Original946PublicQChain
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD12ConsumesActualAdmissibleIntegerChains
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC20946
open KnotHolonomy.ContractRevision20261109.SourceIntegerRationalChain001
open KnotHolonomy.ContractRevision20261110.SourceOriginalRationalAWCap001
open KnotHolonomy.Handoff20261011.IntegralSingularLoopClass KnotHolonomy.Geometry.SurfaceHomology
open KnotHolonomy.FullContracts20261013.ExceptionalPairing
open KnotHolonomy.Topology.SingularLoopClass
open DG01.RationalCap SC20Actual
/-- All chains and degrees, not just coefficients on a selected generator. -/
theorem originalQChain_eq_current {Y : Type} [TopologicalSpace Y] (k : ℕ) :
    originalQChain (X:=Y) k = (originalIntegerQDegree (X:=Y) k).hom.toAddMonoidHom := by
  apply integerBasis_ext
  intro σ
  exact (integerRationalChainMap_simplex_one (TopCat.toSSet.obj (TopCat.of Y)) σ).trans
    (originalIntegerQDegree_on_simplex k σ).symm

theorem originalQChain_eq_actual_basis_map {Y : Type} [TopologicalSpace Y] (k : ℕ) :
    originalQChain (X:=Y) k = ((basisCoefficientChain Y).f k).hom.toAddMonoidHom := by
  rw [originalQChain_eq_current,originalIntegerQDegree_eq_current]

open KnotHolonomy.FullContracts20261013.FloerObjects KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts
/-- The physical packet's actual degree map is literally the retained public map. -/
theorem originalQChain_same_filled_packet (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
    (n : ℕ) (hn : 0<n) (k : ℕ) :
    originalQChain (X:=Filled x d n) k =
      ((actualSC20Current x d n hn).coefficientDegree k).hom.toAddMonoidHom :=
  originalQChain_eq_current k
#print axioms originalQChain_eq_current
#print axioms originalQChain_same_filled_packet
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC20946
