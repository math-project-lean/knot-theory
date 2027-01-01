import K036CapDiagonalIncoming
import K036CapDiagonalOutgoing
import K036SourceExtensionality
import K036CompactDiagonal
import OutgoingMass
import LeftBackEnergy
import SliceGreen036
import CoordinateSymbol
import AddedMove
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
import SegmentEdge036
import LegGeometry036
import PolarSlide036
import TestStokes036
import NativeDifferential036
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

open SourceCapAngularNormalBox SourceCapSmallRadialBody SourceActualCapSlitSheets SourceCapOriginBall
open KnotHolonomy.Dots.SharedGeometry
local notation "Σ₂" => (↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
local notation "Z₂" => (↥ComplexUnitDisk)

private def complexPair (i j : Fin 4) : E4 →L[ℝ] ℂ :=
  (EuclideanSpace.proj i).smulRight (1 : ℂ) +
    (EuclideanSpace.proj j).smulRight Complex.I

private theorem complexPair_apply (i j : Fin 4) (v : E4) : complexPair i j v = ⟨v i, v j⟩ := by
  apply Complex.ext <;>
    simp [complexPair, ContinuousLinearMap.smulRight_apply, Complex.add_re, Complex.add_im,
      Complex.smul_re, Complex.smul_im, smul_eq_mul]


theorem leftC_apply (v : E4) : leftC v = ⟨v 0,v 1⟩ := complexPair_apply 0 1 v
theorem rightC_apply (v : E4) : rightC v = ⟨v 2,v 3⟩ := complexPair_apply 2 3 v

private theorem disk_denominator_pos (u : ℂ) : 0 < max 1 ‖u‖ :=
  zero_lt_one.trans_le (le_max_left _ _)

def diskPart (u : ℂ) : Z₂ := by
  refine ⟨(max 1 ‖u‖)⁻¹ • u, ?_⟩
  change (max 1 ‖u‖)⁻¹ • u ∈ Metric.closedBall 0 1
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (disk_denominator_pos u).le), ← div_eq_inv_mul]
  exact (div_le_one (disk_denominator_pos u)).2 (le_max_right _ _)

theorem diskPart_continuous : Continuous diskPart := by
  have h : Continuous (fun u : ℂ => max 1 ‖u‖) := continuous_const.max continuous_norm
  exact ((h.inv₀ (fun u => (disk_denominator_pos u).ne')).smul continuous_id).subtype_mk _

theorem diskPart_val (u : ℂ) (hu : ‖u‖ < 1) : (diskPart u).val = u := by
  change (max 1 ‖u‖)⁻¹ • u = u
  rw [max_eq_left hu.le, inv_one, one_smul]

theorem diskPart_zero (u : ℂ) : (diskPart u).val = 0 ↔ u = 0 := by
  change (max 1 ‖u‖)⁻¹ • u = 0 ↔ u = 0
  constructor
  · intro h
    exact (smul_eq_zero.mp h).resolve_left (inv_ne_zero (disk_denominator_pos u).ne')
  · rintro rfl
    exact smul_zero _

def diskPair (F G : C(unitInterval × Z₂, Σ₂)) : C(unitInterval × E4, Σ₂ × Σ₂) where
  toFun w := (F (w.1, diskPart (leftC w.2)), G (w.1, diskPart (rightC w.2)))
  continuous_toFun :=
    (F.continuous.comp (continuous_fst.prodMk
      (diskPart_continuous.comp (leftC.continuous.comp continuous_snd)))).prodMk
    (G.continuous.comp (continuous_fst.prodMk
      (diskPart_continuous.comp (rightC.continuous.comp continuous_snd))))

theorem diskPair_hit (F G : C(unitInterval × Z₂, Σ₂)) (b c : Bool)
    (hf : ∀ s u k, F (s, u) = pole k ↔ u.val = 0 ∧ k = b)
    (hg : ∀ s u k, G (s, u) = pole k ↔ u.val = 0 ∧ k = c)
    (s : unitInterval) (v : E4) (i j : Bool) :
    diskPair F G (s, v) = (pole i, pole j) ↔ v = 0 ∧ i = b ∧ j = c := by
  change (F (s, diskPart (leftC v)), G (s, diskPart (rightC v))) =
      (pole i, pole j) ↔ _
  rw [Prod.mk.injEq, hf s _ i, hg s _ j, diskPart_zero, diskPart_zero]
  constructor
  · rintro ⟨⟨hl, hi⟩, ⟨hr, hj⟩⟩
    refine ⟨?_, hi, hj⟩
    rw [leftC_apply] at hl
    rw [rightC_apply] at hr
    apply (WithLp.ext_iff 2).mpr
    funext k
    fin_cases k
    · exact congrArg Complex.re hl
    · exact congrArg Complex.im hl
    · exact congrArg Complex.re hr
    · exact congrArg Complex.im hr
  · rintro ⟨rfl, hi, hj⟩
    exact ⟨⟨map_zero leftC, hi⟩, ⟨map_zero rightC, hj⟩⟩

#print axioms leftC_apply
#print axioms rightC_apply
#print axioms diskPart
#print axioms diskPart_continuous
#print axioms diskPart_val
#print axioms diskPart_zero
#print axioms diskPair
#print axioms diskPair_hit
end Knot036.Membrane
end
