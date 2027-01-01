import FourierForm036
import K036CapDiagonalIncoming
import K036CapDiagonalOutgoing
import K036SourceExtensionality
import K036CompactDiagonal
import OutgoingMass
import LeftBackEnergy
import SliceGreen036
import CoordinateSymbol
import AddedMove
import AlignNorm036
import CorrectedDet036
import CapGram036
import SignedGerm036
import CapExtension036
import InteriorPoint036
import SheetNeighbors036
import NegativeEither036
import AdjacentSign036
import NorthFrame036
import ClosedCoreDiagonal
import PeriodExact036
import PeriodSum036
import OrderedSlope036
import PositiveChart036
import RationalAbs036
import TwoLog036
import MiddleSign036
import RationalReps036
import CastRead036
import RawTests036
import ThomSign036
import ChainSupport036
import ConeRegularSite036
import SurfaceMarks036
import TopAdditive036
import FinitePositive036
import CoherentSign036
import LiftIndependence036
import SmallPrism036
import PrismAffine036
import VolumeWitness036
import TestDensity036
import PairRepresentative036
import SquareRead036
import SheetOrigin036
import ReadSupport036
import SegmentEdge036
import LegGeometry036
import PolarSlide036
import TestStokes036
import NativeDifferential036
import PolePairs036
import NativeStokes036
import GaussDegree036
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2900000
set_option synthInstance.maxHeartbeats 340000
set_option maxRecDepth 20000
set_option linter.unusedSectionVars false
namespace Knot036.Membrane
open CategoryTheory CategoryTheory.Limits Topology Set Function
open scoped BigOperators
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.Geometry.SurfaceHomology
open KnotHolonomy.Topology.SingularLoopClass KnotHolonomy.Topology.SingularLoopNaturality
open KnotHolonomy.ProofContracts20261013.Classical
open DifferentialGeometry.Topology
open SourceCapBranchedCarrier SourceActualCapNormalCharts
open SourceCapFiniteLocalNormal SourceCapFiniteRepresentativeLocation SourceCapAngularSphereClass
open SourceCapSmallConePair SourceCapSignedGaussPairing001 SourcePinchedMayerNaturality001
open SourceOriginalCircleTorus001 SourceOriginalRationalTorus001
open SourceIntegralChainQInterface001 SourceOriginalClockProduct001
open SourceOriginalCubeFourClass001 SourceOriginalCubeMayerEvaluation001
open SourceOriginalCubeComplexEvaluation001 SourceAmbientLocalToSphereIso001
open SourceOriginalCubeSphereNormalization001 SourceSquarePositiveClockBoundary001
open SourceCapRawChartPair SourceSphereMembraneCycle001

open DG01 DG01.RationalCap CurrentCoefficients
open scoped TensorProduct

open PD05 PD06 P040DG11 P040DG11.Coefficient P040SigmaModel P040Sigma P040SigmaCup TE03.PureAW TE03.OriginalSurface TE05 TE06 TE08

theorem tensor_coordinate_zero {E : Type} [AddCommGroup E] [Module ℚ E]
    {ι : Type} (B : Module.Basis ι ℚ ℂ) (u : ι → E) (I : Finset ι)
    (h : (∑ j ∈ I, (B j) ⊗ₜ[ℚ] u j) = 0) (i : ι) (hi : i ∈ I) : u i = 0 := by
  classical
  let L : ℂ ⊗[ℚ] E →ₗ[ℚ] E :=
    (TensorProduct.lid ℚ E).toLinearMap.comp ((B.coord i).rTensor E)
  have hh := congrArg L h
  rw [map_sum, map_zero] at hh
  rw [Finset.sum_eq_single_of_mem i hi] at hh
  · simpa [L] using hh
  · intro j _ hji
    simp [L,Ne.symm hji]

theorem rational_representative (P : TopPair.{0}) (a : (dualQ P).homology 2) :
    ∃ (b : (dualQ P).X 2) (hb : ((dualQ P).d 2 3).hom b = 0),
      cohomologyClass2 P b hb = a := by
  let D := dualQ P
  obtain ⟨z,hz⟩ := (ModuleCat.epi_iff_surjective (D.homologyπ 2)).mp inferInstance a
  let b := (D.iCycles 2).hom z
  have hb : (D.d 2 3).hom b = 0 := ConcreteCategory.congr_hom (D.iCycles_d 2 3) z
  have hu : D.moduleCatCyclesMk b 3 (by simp) hb = z := by
    apply D.moduleCat_iCycles_injective 2
    rw [HomologicalComplex.iCycles_moduleCatCyclesMk]
  refine ⟨b,hb,?_⟩
  change (D.homologyπ 2).hom (D.moduleCatCyclesMk b 3 (by simp) hb) = a
  rw [hu]
  exact hz

theorem rational_vanish (P : TopPair.{0}) (a : (dualQ P).X 2)
    (ha : ((dualQ P).d 2 3).hom a = 0) (hz : cohomologyClass2 P a ha = 0)
    (v : (relQ P).X 2) (hv : ((relQ P).d 2 1).hom v = 0) : (a.hom v).down = 0 := by
  let z := (relQ P).moduleCatCyclesMk v 1 (by simp) hv
  have he := Knot036.Two.pair_at_pi P a ha z
  dsimp only [z] at he
  rw [HomologicalComplex.iCycles_moduleCatCyclesMk,hz,map_zero] at he
  exact he.symm

theorem factor_boundary {C : ChainComplex (ModuleCat.{0} ℚ) ℕ}
    {k : ℕ} (a : C.X (k+1) ⟶ ModuleCat.of ℚ ℂ)
    (he : ∀ v, (C.d (k+1) k).hom v = 0 → a.hom v = 0) :
    ∃ b : C.X k ⟶ ModuleCat.of ℚ ℂ, C.d (k+1) k ≫ b = a := by
  let d := (C.d (k+1) k).hom
  have hKer : LinearMap.ker d ≤ LinearMap.ker a.hom := fun v hv => he v hv
  let bR : LinearMap.range d →ₗ[ℚ] ℂ :=
    ((LinearMap.ker d).liftQ a.hom hKer).comp d.quotKerEquivRange.symm.toLinearMap
  obtain ⟨b,hb⟩ := LinearMap.exists_extend bR
  refine ⟨ModuleCat.ofHom b,ModuleCat.hom_ext ?_⟩
  apply LinearMap.ext
  intro x
  let q : LinearMap.range d := ⟨d x, ⟨x,rfl⟩⟩
  have h := LinearMap.congr_fun hb q
  change b (d x) = bR q at h
  have hVal : bR q = a.hom x := by
    change ((LinearMap.ker d).liftQ a.hom hKer)
        (d.quotKerEquivRange.symm ⟨d x, ⟨x,rfl⟩⟩) = a.hom x
    rw [LinearMap.quotKerEquivRange_symm_apply_image] <;> rfl
  exact h.trans hVal

theorem cohomology_boundary (D : CochainComplex (ModuleCat.{0} ℂ) ℕ) (k : ℕ)
    (a : D.cycles (k+1)) (b : D.X k)
    (h : (D.d k (k+1)).hom b = (D.iCycles (k+1)).hom a) :
    (D.homologyπ (k+1)).hom a = 0 := by
  have ht : (D.toCycles k (k+1)).hom b = a := by
    apply D.moduleCat_iCycles_injective
    exact (ConcreteCategory.congr_hom (D.toCycles_i k (k+1)) b).trans h
  rw [← ht]
  exact ConcreteCategory.congr_hom (D.toCycles_comp_homologyπ k (k+1)) b

#print axioms tensor_coordinate_zero
#print axioms rational_representative
#print axioms rational_vanish
#print axioms factor_boundary
#print axioms cohomology_boundary
end Knot036.Membrane
end
