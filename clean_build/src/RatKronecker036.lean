import ClosedCapSquare
import OrdinarySlots
import IncomingReadPair
import BallSign036
import PointSplit036
import TwoLinear036
import Period036
import TwoOrientation036
noncomputable section
set_option quotPrecheck false
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology CategoryTheory CategoryTheory.Limits
open scoped Topology Simplicial ContDiff
namespace Knot036.Pairing
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open SC20Actual AD01Reentry1013 AD01Reentry1014 AD02Reentry1015 AD03Reentry1023 P009Relative
open Knot036.Chains OX07 SC24 SC22R1 SC25
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ContractRevision20261110.SourceOriginalRationalAWCap001
open DifferentialGeometry.Topology
open scoped Manifold
open P040DG11 P040OriginalX DG01.RationalCap
local instance (X : SSet.{0}) (i : ℕ) : AddCommGroup (SC20Actual.Cochain X i) :=
  inferInstanceAs (AddCommGroup (((X.chainComplex rationalCoeff).X i) ⟶ complexCoeff))

theorem scalar_kronecker (Y : TopCat.{0}) (a : ((qDual Y).sc 2).g.hom.ker)
    (x : (awQChains Y).homology 2) :
    period (S:=TopCat.toSSet.obj Y) (n:=2)
      (fromRat (S:=TopCat.toSSet.obj Y) (n:=2) a.val)
      (fromRat_closed (S:=TopCat.toSSet.obj Y) (n:=2) a.val
         (rationalCocycleRepresentative_closed Y a)) x =
      (rationalCocycleRepresentativeEvaluation Y a x : ℂ) := by
  obtain ⟨z,rfl⟩ := (ModuleCat.epi_iff_surjective ((Cx (TopCat.toSSet.obj Y)).homologyπ 2)).mp
    inferInstance x
  rw [period_read]
  change _ = (((cocycleEvaluation (C:=awQChains Y) (V:=DG01.coeff) 2 a.val
    (rationalCocycleRepresentative_closed Y a)).hom (((awQChains Y).homologyπ 2).hom z)).down:ℂ)
  rw [cocycleEvaluation_π]
  rfl


#print axioms scalar_kronecker
end Knot036.Pairing
end
