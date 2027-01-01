import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC28
import K036IncomingDeep
import K036OutgoingDeep
import K036OriginalDiagonal
import K036OutgoingMixed
import K036CapDiagonalIncoming
import K036CapDiagonalOutgoing
import K036SourceExtensionality
import K036CompactDiagonal
import EvalT036
import TwoGauge036
import AbsRead036
import MiddleTrace036
import TopLine036
import SquareLaws036
import TraceInduction036
import PrismLifts036
import OffEvaluation036
import SplitTop036
import RelativeSpan036
import LiftCycle036
import ExtendScalar036
import CompactSimplex036
import ExceptionalSquare036
import PathCochain036
import FlatOneForm036
import SignAt036
import FlatTwoForm036
import BilateralDisk036
import SphereSlope036
import WeakClosure036
import SheetCalibrate036
import PoleSummation036
import GlobalGerm036
import LegSlide036
import CoefficientSeparation036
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

open DG01 DG01.RationalCap CurrentCoefficients SC28ComplexPairing
open scoped TensorProduct


attribute [local instance] complexRatModule complexRatTower
open PD05 PD06 P040SigmaModel
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
local notation "P₀" => (actualCapPair x d n hn)
local notation "Vcc" => (↥(currentH2CObject (CapFilledCarrier x d n)))
local notation "Vrr" => (↥((dualQ P₀).homology 2))
local notation "Vtc" => (ℂ ⊗[ℚ] Vrr)
local notation "F₀" => (P022Homological.coefficientDualComplex ℂ SC20Actual.complexCoeff (AD06.relativeOrdinary x d n hn))
local notation "G₀" => (show Vtc ≃ₗ[ℂ] Vcc from P029SC28.D_Z x d n hn)
local notation "D₀" => (show (↥((F₀).homology 2)) →ₗ[ℂ] Vcc from SC28.D_Z x d n hn)
theorem preimage_rational (v : Vrr) :
    G₀ ((1:ℂ) ⊗ₜ[ℚ] v) ∈ LinearMap.range D₀ := by
  obtain ⟨a,ha,rfl⟩ := rational_representative P₀ v
  have ha' : (rationalRel P₀).d 3 2 ≫ a = 0 := ha
  refine ⟨ordinaryClass x d n hn (castRational _ 2 a) (castRational_closed _ a ha'),?_⟩
  k036_done (capValue_SC28 x d n hn _ (castRational_closed P₀ a ha')).symm.trans (capValue_castRational x d n hn a ha')

theorem capping_surjective : Function.Surjective D₀ := by
  intro z
  obtain ⟨v,rfl⟩ := (G₀).surjective z
  change G₀ v ∈ LinearMap.range D₀
  induction v using TensorProduct.induction_on with
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | tmul c a =>
    have he : c ⊗ₜ[ℚ] a = c • ((1:ℂ) ⊗ₜ[ℚ] a) := by
      rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one]
    rw [he,map_smul]
    exact Submodule.smul_mem _ _ (preimage_rational x d n hn a)
  | add y z hy hz =>
    rw [map_add]
    exact Submodule.add_mem _ hy hz

theorem all_coordinates_trivial (a : QValueCochain P₀ 2)
    (ha : (rationalRel P₀).d 3 2 ≫ a = 0)
    (hz : (show Vcc from capValue x d n hn a ha) = 0) (i : ScalarIndex) :
    coordinateClass P₀ a ha i = 0 := by
  classical
  obtain ⟨S,hS⟩ := finite_reconstruction P₀ (PD12.originalPhysicalCycle x d n hn) a a
  let U := insert i S
  have h := capValue_of_capAt_eq x d n hn a (partialCochain _ 2 a U) ha
    (partialCochain_closed _ a ha U) (hS U (Finset.subset_insert i S)).1
  change (show Vcc from capValue x d n hn a ha) = _ at h
  rw [hz,capValue_partial x d n hn a ha U] at h
  refine tensor_coordinate_zero scalarBasis (coordinateClass P₀ a ha) U ?_ i (Finset.mem_insert_self _ _)
  refine (G₀).injective ?_
  rw [map_sum,map_zero]
  refine (Finset.sum_congr rfl ?_).trans h.symm
  intro j _
  have he : (scalarBasis j) ⊗ₜ[ℚ] (coordinateClass P₀ a ha j) =
      scalarBasis j • ((1:ℂ) ⊗ₜ[ℚ] coordinateClass P₀ a ha j) := by
    rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one]
  rw [he,map_smul]
  rfl

theorem vanishes_on_cycles (a : QValueCochain P₀ 2)
    (ha : (rationalRel P₀).d 3 2 ≫ a = 0) (hz : (show Vcc from capValue x d n hn a ha) = 0)
    (v : (relQ P₀).X 2) (hv : ((relQ P₀).d 2 1).hom v = 0) : a.hom v = 0 := by
  apply scalarBasis.repr.injective
  rw [map_zero]
  apply Finsupp.ext
  intro i
  have hv' := all_coordinates_trivial x d n hn a ha hz i
  exact rational_vanish P₀ (rationalCoordinate P₀ 2 a i)
    (rationalCoordinate_closed P₀ a ha i) hv' v hv

theorem capping_injective : Function.Injective D₀ := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro z hz
  obtain ⟨w,hw⟩ := (ModuleCat.epi_iff_surjective ((F₀).homologyπ 2)).mp inferInstance z
  let a : QValueCochain P₀ 2 := ((F₀).iCycles 2).hom w
  have ha : (rationalRel P₀).d 3 2 ≫ a = 0 := ConcreteCategory.congr_hom ((F₀).iCycles_d 2 3) w
  let y : P022Homological.cochainCycleSpace F₀ 2 := ⟨a,ha⟩
  have hy : (P022Homological.cochainCyclesToCategorical F₀ 2).hom y = w := by
    apply (F₀).moduleCat_iCycles_injective 2
    exact ConcreteCategory.congr_hom (P022Homological.cochainCyclesToCategorical_i F₀ 2) y
  have he : ordinaryClass x d n hn a ha = z := by
    change ((F₀).homologyπ 2).hom ((P022Homological.cochainCyclesToCategorical F₀ 2).hom y) = z
    rw [hy,hw]
  have hzero : (show Vcc from capValue x d n hn a ha) = 0 := by
    refine (capValue_SC28 x d n hn a ha).trans ?_
    rw [he]
    exact hz
  obtain ⟨b,hb⟩ := factor_boundary (C := relQ P₀) (k := 1) a (vanishes_on_cycles x d n hn a ha hzero)
  rw [← hw]
  exact cohomology_boundary F₀ 1 w b hb

def physicalCapping := LinearEquiv.ofBijective D₀
  ⟨capping_injective x d n hn,capping_surjective x d n hn⟩

#print axioms preimage_rational
#print axioms capping_surjective
#print axioms all_coordinates_trivial
#print axioms vanishes_on_cycles
#print axioms capping_injective
#print axioms physicalCapping
end Knot036.Membrane
end
