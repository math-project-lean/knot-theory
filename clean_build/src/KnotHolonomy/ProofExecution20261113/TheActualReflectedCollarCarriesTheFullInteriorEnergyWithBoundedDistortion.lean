import KnotHolonomy.ProofExecution20261113.TheTwoRadialReflectionsControlActualThreeBallVolumeAndRemainInsideTheBall
import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceHasItsActualPerturbedEndRestrictions
import KnotHolonomy.ProofExecution20261113.NativeBoundaryNormalFormDescentAndHessian
import KnotHolonomy.ProofExecution20261113.OriginalASDDiagonalBoundaryHasItsActualMeridionalCartanInvariants
import KnotHolonomy.ProofExecution20261113.OriginalCompactInteriorHolonomyNativeSupport

noncomputable section
open Set Function Filter Topology Manifold MeasureTheory Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.GaugeGeometry KnotHolonomy.Dots.Development.ManifoldConnections KnotHolonomy.Dots.Development.ReferenceConnection KnotHolonomy.Dots.Development.SingularAnalysis KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone KnotHolonomy.Dots.Development.FixedConeBridge KnotHolonomy.Dots.Development.FixedConeFamilyBridge KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone KnotHolonomy.Unknotting.DiagramEquivalence KnotHolonomy.FullContracts20261013
open scoped Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise BigOperators Topology
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Dots.Development.RepresentationDeformation
open KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Family.KnotBoundaryTorus
open KnotHolonomy.Family
open KnotHolonomy.Dots.Development.SmoothTorusDescent
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 16500000
set_option maxRecDepth 14000
open KnotHolonomy.Dots.Development.BoundaryTransport (planeToTorus)
open KnotHolonomy.Analysis.SU2BoundaryAngular (transportPhase boundaryTransportMatrix)
open KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover

open KnotHolonomy.Dots.Development.BoundaryTransport
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
open KnotHolonomy.FullContracts20261013.BoundaryFloerGauge
open KnotHolonomy.ProofExecution20261113.B2853CompactTupleTransport
open scoped Classical
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open scoped unitInterval
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.FullContracts20261013.CobordismPerturbations
open KnotHolonomy.Dots.Development.GaugeGeometry
open scoped ENNReal NNReal ComplexConjugate
open KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement (act)
open KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace
open KnotHolonomy.Geometry
open KnotHolonomy.ProofExecution20261113.TheTwoRadialReflectionsControlActualThreeBallVolumeAndRemainInsideTheBall

namespace KnotHolonomy.ProofExecution20261113.TheActualReflectedCollarCarriesTheFullInteriorEnergyWithBoundedDistortion

universe u

theorem the_two_distinct_reflected_samples_control_every_nonnegative_continuous_density_on_the_true_collar :
  let E := EuclideanSpace ℝ (Fin 3)
    let B := Metric.ball (0 : E) 1
    let A := {p : E | 1 < ‖p‖ ∧ ‖p‖ ≤ 9/8}
    let ρ := fun (s : ℝ) (p : E) => (1+s-s*‖p‖) • p
    ∀ h : E → ℝ, Continuous h → (∀ p, 0 ≤ h p) →
      (∫ p in A, (h (ρ 2 p) + h (ρ 3 p))) ≤ 16 * (∫ p in B, h p) := by
  dsimp only
  intro h hh hnonneg
  let E := EuclideanSpace ℝ (Fin 3)
  let B : Set E := Metric.ball 0 1
  let A : Set E := {p | 1 < ‖p‖ ∧ ‖p‖ ≤ 9/8}
  let ρ (s : ℝ) (p : E) : E := (1 + s - s * ‖p‖) • p
  change (∫ p in A, (h (ρ 2 p) + h (ρ 3 p))) ≤ 16 * (∫ p in B, h p)
  have hρ (s : ℝ) : Continuous (ρ s) := by
    dsimp [ρ]
    fun_prop
  have hBint : Integrable h ((volume : Measure E).restrict B) := by
    have hK : IsCompact (Metric.closedBall (0 : E) 1) := isCompact_closedBall _ _
    have hi : IntegrableOn h (Metric.closedBall (0 : E) 1) (volume : Measure E) :=
      hh.continuousOn.integrableOn_compact hK
    exact hi.mono_set Metric.ball_subset_closedBall
  have hAint (s : ℝ) :
      Integrable (fun p => h (ρ s p)) ((volume : Measure E).restrict A) := by
    have hK : IsCompact (Metric.closedBall (0 : E) (9/8)) := isCompact_closedBall _ _
    have hi : IntegrableOn (fun p => h (ρ s p)) (Metric.closedBall (0 : E) (9/8))
        (volume : Measure E) :=
      (hh.comp (hρ s)).continuousOn.integrableOn_compact hK
    refine hi.mono_set ?_
    intro p hp
    have hpnorm : ‖p‖ ≤ 9/8 := hp.2
    simpa only [Metric.mem_closedBall, dist_zero_right] using hpnorm
  have hmajorInt : Integrable h ((8 : ENNReal) • ((volume : Measure E).restrict B)) :=
    hBint.smul_measure (by norm_num)
  have hmajorNonneg : 0 ≤ᵐ[(8 : ENNReal) • ((volume : Measure E).restrict B)] h :=
    Filter.Eventually.of_forall hnonneg
  have hreflect (s : ℝ) (hs : 2 ≤ s) (ht : s ≤ 3) :
      (∫ p in A, h (ρ s p)) ≤ 8 * (∫ p in B, h p) := by
    have hdom : Measure.map (ρ s) ((volume : Measure E).restrict A) ≤
        (8 : ENNReal) • ((volume : Measure E).restrict B) :=
      (the_three_dimensional_radial_reflection_controls_distances_and_the_full_restricted_volume
        s hs ht).2.2
    calc
      (∫ p in A, h (ρ s p)) = ∫ y, h y ∂Measure.map (ρ s) ((volume : Measure E).restrict A) :=
        (integral_map (hρ s).measurable.aemeasurable hh.aestronglyMeasurable).symm
      _ ≤ ∫ y, h y ∂((8 : ENNReal) • ((volume : Measure E).restrict B)) :=
        integral_mono_measure hdom hmajorNonneg hmajorInt
      _ = 8 * (∫ p in B, h p) := by
        rw [integral_smul_measure]
        norm_num [smul_eq_mul]
  have htwo := hreflect 2 (by norm_num) (by norm_num)
  have hthree := hreflect 3 (by norm_num) (by norm_num)
  rw [integral_add (hAint 2) (hAint 3)]
  linarith only [htwo, hthree]

end KnotHolonomy.ProofExecution20261113.TheActualReflectedCollarCarriesTheFullInteriorEnergyWithBoundedDistortion
