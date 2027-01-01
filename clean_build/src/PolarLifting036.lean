import MakeScalar036
import ThreeTest036
import StarSlots036
import RetainedLift
import VerticalPart036
import FlatSourceMatch036
import GradientReading036
import FlatClosedSourceFrame036
import RetainedClosedIntegral
import RetainedEndIntegral
import PhysicalControls
import TargetReading036
import OriginalSamples
import RightCapTarget
import ReverseCapBound
import CapSamples
import RankTurn
import ClosedTargetFrame
import IncomingWeighted
import IncomingProjected
import OutgoingProjected
import OutgoingWeighted
import BothSlices
import AddedData
import FlatClosedTargetFrame036
import FlatBothSlices036
import CapTangentSquare
import OrdinaryProjected
import OutgoingCentre
import FlatSlots
import IncomingSlots
import OutgoingZone
import OutgoingSlots

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2900000
set_option synthInstance.maxHeartbeats 340000
set_option maxRecDepth 20000

namespace Knot036.Membrane

open CategoryTheory CategoryTheory.Limits Topology Set Function Metric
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
open KnotHolonomy.Handoff20261011.IntegralSingularLoopClass

private theorem norm_polar (t : unitInterval) (z : Circle) :
    ‖(polarDiskPoint t z : ℂ)‖ = (t : ℝ) := by
  change ‖((t : ℝ) : ℂ) * (z : ℂ)‖ = (t : ℝ)
  rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg t.property.1]

theorem polar_onto (u : ↥ComplexUnitDisk) : ∃ t z, polarDiskPoint t z = u := by
  by_cases hu : (u : ℂ) = 0
  · refine ⟨0, 1, Subtype.ext ?_⟩
    change (((0 : unitInterval) : ℝ) : ℂ) * (↑(1 : Circle) : ℂ) = (u : ℂ)
    simp [hu]
  · let r : ℝ := ‖(u : ℂ)‖
    have hNonneg : 0 ≤ r := norm_nonneg _
    have hr : r ≠ 0 := fun h => hu (norm_eq_zero.mp h)
    have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
    have hBound : r ≤ 1 := by
      simpa only [ComplexUnitDisk, Metric.mem_closedBall, dist_zero_right] using u.property
    let t : unitInterval := ⟨r, hNonneg, hBound⟩
    let z : Circle := ⟨(r : ℂ)⁻¹ * (u : ℂ), mem_sphere_zero_iff_norm.mpr (by
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hNonneg]
      change r⁻¹ * r = 1
      exact inv_mul_cancel₀ hr)⟩
    refine ⟨t, z, Subtype.ext ?_⟩
    change (r : ℂ) * ((r : ℂ)⁻¹ * (u : ℂ)) = (u : ℂ)
    rw [← mul_assoc, mul_inv_cancel₀ hrC, one_mul]

theorem polar_lifting {Y : Type*} [TopologicalSpace Y] (f : C(unitInterval × Circle, Y))
    (h : ∀ z w : Circle, f (0, z) = f (0, w)) :
    ∃ p : C(↥ComplexUnitDisk, Y), ∀ (t : unitInterval) (z : Circle),
      p (polarDiskPoint t z) = f (t, z) := by
  let P : C(unitInterval × Circle, ↥ComplexUnitDisk) :=
    ⟨fun x => polarDiskPoint x.1 x.2, by
      have hRadius : Continuous (fun x : unitInterval × Circle => ((x.1 : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)
      have hAngle : Continuous (fun x : unitInterval × Circle => (x.2 : ℂ)) :=
        continuous_subtype_val.comp continuous_snd
      exact (hRadius.mul hAngle).subtype_mk _⟩
  have hSurj : Surjective P := by
    intro u
    obtain ⟨t, z, htz⟩ := polar_onto u
    exact ⟨(t, z), htz⟩
  have hQ : IsQuotientMap P := IsQuotientMap.of_surjective_continuous hSurj P.continuous
  have hF : FactorsThrough f P := by
    rintro ⟨t, z⟩ ⟨s, w⟩ he
    change polarDiskPoint t z = polarDiskPoint s w at he
    have hRadius := congrArg (fun v : ↥ComplexUnitDisk => ‖(v : ℂ)‖) he
    change ‖(polarDiskPoint t z : ℂ)‖ = ‖(polarDiskPoint s w : ℂ)‖ at hRadius
    rw [norm_polar, norm_polar] at hRadius
    have hTime : t = s := Subtype.ext hRadius
    subst s
    by_cases hAtZero : t = (0 : unitInterval)
    · subst t
      exact h z w
    · have hReal : (t : ℝ) ≠ 0 := fun hZero => hAtZero (Subtype.ext hZero)
      have hComplex : ((t : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hReal
      have hProd : ((t : ℝ) : ℂ) * (z : ℂ) = ((t : ℝ) : ℂ) * (w : ℂ) :=
        congrArg (fun v : ↥ComplexUnitDisk => (v : ℂ)) he
      have hAngle : z = w := Circle.coe_injective (mul_left_cancel₀ hComplex hProd)
      rw [hAngle]
  refine ⟨hQ.lift f hF, ?_⟩
  intro t z
  exact congrArg (fun g : C(unitInterval × Circle, Y) => g (t, z)) (hQ.lift_comp f hF)

#print axioms polar_onto
#print axioms polar_lifting

end Knot036.Membrane
end
