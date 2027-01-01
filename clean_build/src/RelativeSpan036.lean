import ProjectedHomotopy036
import SC25CenteredCubeGeometry
import K036CapDiagonalIncoming
import K036CapDiagonalOutgoing
import K036SourceExtensionality
import K036CompactDiagonal
import OutgoingMass
import LeftBackEnergy
import CoordinateSymbol
import AddedMove
import ClosedCoreDiagonal
import PositiveChart036
import RationalAbs036
import TwoLog036
import MiddleSign036
import RationalReps036
import CastRead036
import RawTests036
import ThomSign036
import ChainSupport036
import SurfaceMarks036
import LiftIndependence036
import SmallPrism036
import PrismAffine036

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology CategoryTheory CategoryTheory.Limits
open scoped Topology Simplicial ContDiff
namespace Knot036.Box
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open SC20Actual AD01Reentry1013 AD01Reentry1014 AD02Reentry1015 AD03Reentry1023 P009Relative
open Knot036.Chains OX07 SC24 SC22R1 SC25
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ContractRevision20261110.SourceOriginalRationalAWCap001
open DifferentialGeometry.Topology
open scoped Manifold

open DG01.RationalCap

variable {M : Type} [TopologicalSpace M]

private theorem relative_short (U : Set M) (n : ℕ) :
    (((qSubsetPair U).chainComplexShortComplex DG01.coeff).map
      (HomologicalComplex.eval (ModuleCat ℚ) (ComplexShape.down ℕ) n)).ShortExact :=
  ((qSubsetPair U).shortExact_chainComplexShortComplex DG01.coeff).map_of_exact
    (HomologicalComplex.eval (ModuleCat ℚ) (ComplexShape.down ℕ) n)

theorem relative_kernel (U : Set M) (n : ℕ) (c : Ch M n)
    (h : ((qSubsetπ U).f n).hom c = 0) : c ∈ onSet U n := by
  obtain ⟨v, hv⟩ := (ShortComplex.moduleCat_exact_iff _).mp (relative_short U n).exact c h
  let j : TopCat.of ↥U ⟶ TopCat.of M := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  let F : (Singular (Y := ↥U)) ⟶ (Singular (Y := M)) := TopCat.toSSet.map j
  change ((SSet.chainComplexMap F rationalCoeff).f n).hom v = c at hv
  have hWeights : weights M n c =
      Finsupp.mapDomain (fun s : Simp ↥U n => (ConcreteCategory.hom (F.app (Opposite.op ⦋n⦌))) s)
        (SSet.chainsLinearEquivFinsupp (k := ℚ) (Singular (Y := ↥U)) (ULift.{0} ℚ) n v) :=
    (congrArg (weights M n) hv).symm.trans
      (SSet.chainsLinearEquivFinsupp_chainComplexMap_f (k := ℚ) (V := ULift.{0} ℚ)
        (Singular (Y := ↥U)) F v)
  apply (onSet_iff U c).mpr
  intro s hs z
  rw [hWeights] at hs
  obtain ⟨t, rfl⟩ := Finsupp.mem_range_of_mapDomain_ne_zero hs
  change (TopCat.toSSetObjEquiv (TopCat.of M) (Opposite.op ⦋n⦌)
    ((ConcreteCategory.hom ((TopCat.toSSet.map j).app (Opposite.op ⦋n⦌))) t)) z ∈ U
  k036_done (spl t z).property

theorem relative_surj (U : Set M) (n : ℕ) :
    Function.Surjective (fun c : Ch M n => ((qSubsetπ U).f n).hom c) :=
  (relative_short U n).moduleCat_surjective_g

#print axioms relative_kernel
#print axioms relative_surj

end Knot036.Box
end
