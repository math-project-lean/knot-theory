import KnotHolonomy.ProofExecution20261113.AFirstOrderTwoSampleReflectionProducesACompactExtensionOnTheTrueThreeBall
import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceHasItsActualPerturbedEndRestrictions
import KnotHolonomy.ProofExecution20261113.NativeBoundaryNormalFormDescentAndHessian
import KnotHolonomy.ProofExecution20261113.OriginalASDDiagonalBoundaryHasItsActualMeridionalCartanInvariants
import KnotHolonomy.ProofExecution20261113.OriginalCompactInteriorHolonomyNativeSupport
import KnotHolonomy.ProofExecution20261113.TheTwoRadialReflectionsControlActualThreeBallVolumeAndRemainInsideTheBall
import KnotHolonomy.ProofExecution20261113.TheActualReflectedCollarCarriesTheFullInteriorEnergyWithBoundedDistortion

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
open KnotHolonomy.ProofExecution20261113.AFirstOrderTwoSampleReflectionProducesACompactExtensionOnTheTrueThreeBall
open KnotHolonomy.ProofExecution20261113.TheTwoRadialReflectionsControlActualThreeBallVolumeAndRemainInsideTheBall
open KnotHolonomy.ProofExecution20261113.TheActualReflectedCollarCarriesTheFullInteriorEnergyWithBoundedDistortion

namespace KnotHolonomy.ProofExecution20261113.TheReflectedExtensionBoundsItsEntireDerivativeEnergyByTheInteriorFirstJet

universe u

theorem the_compact_extension_on_the_actual_three_ball_has_its_full_derivative_energy_controlled_uniformly :
  ∀ (F : Type u) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F],
    let E := EuclideanSpace ℝ (Fin 3)
    let B := Metric.ball (0 : E) 1
    let J := fun (u : E → F) (p : E) => ‖u p‖ ^ 2 + ‖fderiv ℝ u p‖ ^ 2
    ∃ C : ℝ, 0 < C ∧ ∀ u : E → F, ContDiff ℝ 1 u →
      ∃ w : E → F, ContDiff ℝ 1 w ∧ HasCompactSupport w ∧
        EqOn w u (Metric.closedBall (0 : E) 1) ∧
        (∫ p, ‖fderiv ℝ w p‖ ^ 2) ≤ C * (∫ p in B, J u p) := by
  intro F _ _ _
  dsimp only
  let E := EuclideanSpace ℝ (Fin 3)
  let B := Metric.ball (0 : E) 1
  let S := Metric.closedBall (0 : E) 1
  let A := {p : E | 1 < ‖p‖ ∧ ‖p‖ ≤ 9/8}
  let T := Metric.sphere (0 : E) 1
  let K := Metric.closedBall (0 : E) (9/8)
  let ρ := fun (s : ℝ) (p : E) => (1+s-s*‖p‖) • p
  obtain ⟨C, hC, hExt⟩ :=
    the_two_radial_samples_match_the_sphere_first_derivative_and_give_a_compact_controlled_extension F
  refine ⟨1 + 16 * C, by positivity, ?_⟩
  intro f hf
  let J : E → ℝ := fun p => ‖f p‖ ^ 2 + ‖fderiv ℝ f p‖ ^ 2
  obtain ⟨w, hw, hwc, hEq, hw_zero, hPt⟩ := hExt f hf
  refine ⟨w, hw, hwc, hEq, ?_⟩
  let D : E → ℝ := fun p => ‖fderiv ℝ w p‖ ^ 2
  let H : E → ℝ := fun p => J (ρ 2 p) + J (ρ 3 p)
  change (∫ p, D p) ≤ (1 + 16 * C) * (∫ p in B, J p)
  have hD : Continuous D := (hw.continuous_fderiv (by simp)).norm.pow 2
  have hJ : Continuous J :=
    (hf.continuous.norm.pow 2).add ((hf.continuous_fderiv (by simp)).norm.pow 2)
  have hJ₀ (p : E) : 0 ≤ J p := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hρ (s : ℝ) : Continuous (ρ s) := by
    unfold ρ
    fun_prop
  have hH : Continuous H := (hJ.comp (hρ 2)).add (hJ.comp (hρ 3))
  have hDc (p : E) (hp : p ∈ Kᶜ) : D p = 0 := by
    have hloc : w =ᶠ[𝓝 p] fun _ => (0 : F) := by
      filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hp] with q hq
      exact hw_zero q (by simpa [K, Metric.mem_closedBall, dist_zero_right] using hq)
    change ‖fderiv ℝ w p‖ ^ 2 = 0
    rw [((hasFDerivAt_const (0 : F) p).congr_of_eventuallyEq hloc).fderiv]
    simp
  have hDI : Integrable D := hD.integrable_of_hasCompactSupport
    (HasCompactSupport.intro (isCompact_closedBall _ _) hDc)
  have hK : MeasurableSet K := Metric.isClosed_closedBall.measurableSet
  have hB : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hT : MeasurableSet T := Metric.isClosed_sphere.measurableSet
  have hA : MeasurableSet A := (isOpen_lt continuous_const continuous_norm).measurableSet.inter
    (isClosed_le continuous_norm continuous_const).measurableSet
  have hAS : Disjoint S A := Set.disjoint_left.mpr (by
    intro p hpS hpA
    exact (not_lt_of_ge ((by simpa [S, Metric.mem_closedBall, dist_zero_right] using hpS) :
      ‖p‖ ≤ 1)) hpA.1)
  have hST : Disjoint B T := Set.disjoint_left.mpr (by
    intro p hpB hpT
    have hb : ‖p‖ < 1 := by simpa [B, Metric.mem_ball, dist_zero_right] using hpB
    have ht : ‖p‖ = 1 := by simpa [T, Metric.mem_sphere, dist_zero_right] using hpT
    exact hb.ne ht)
  have hKsplit : K = S ∪ A := by
    ext p
    simp only [K, S, A, Metric.mem_closedBall, dist_zero_right, Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · intro hp
      exact (le_or_gt ‖p‖ 1).elim Or.inl (fun hp' => Or.inr ⟨hp', hp⟩)
    · rintro (hp | hp)
      · exact hp.trans (by norm_num)
      · exact hp.2
  have hSsplit : S = B ∪ T := by
    ext p
    simp [S, B, T, Metric.mem_closedBall,
      dist_zero_right, le_iff_lt_or_eq]
  have hTnull : volume T = 0 := Measure.addHaar_sphere_of_ne_zero volume (0 : E) (by norm_num)
  have hDout : (∫ p in Kᶜ, D p) = 0 := by
    rw [setIntegral_congr_fun hK.compl hDc]
    simp
  have hDT : (∫ p in T, D p) = 0 := by
    rw [Measure.restrict_eq_zero.mpr hTnull]
    simp
  have hDB₀ : EqOn D (fun p => ‖fderiv ℝ f p‖^2) B := by
    intro p hp
    have hloc : w =ᶠ[𝓝 p] f := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hp] with q hq
      exact hEq (Metric.ball_subset_closedBall hq)
    change ‖fderiv ℝ w p‖^2 = ‖fderiv ℝ f p‖^2
    rw [(((hf.differentiable (by simp)) p).hasFDerivAt.congr_of_eventuallyEq hloc).fderiv]
  have hJI : IntegrableOn J B :=
    (hJ.continuousOn.integrableOn_compact (isCompact_closedBall (0 : E) 1)).mono_set Metric.ball_subset_closedBall
  have hHI : IntegrableOn H A := by
    apply (hH.continuousOn.integrableOn_compact (isCompact_closedBall (0 : E) (9/8))).mono_set
    intro p hp
    simpa [Metric.mem_closedBall, dist_zero_right] using hp.2
  have hDB : (∫ p in B, D p) ≤ ∫ p in B, J p := by
    refine setIntegral_mono_on hDI.integrableOn hJI hB ?_
    intro p hp
    rw [hDB₀ hp]
    exact le_add_of_nonneg_left (sq_nonneg _)
  have hDA : (∫ p in A, D p) ≤ C * (16 * (∫ p in B, J p)) := by
    calc
      _ ≤ ∫ p in A, C * H p :=
        setIntegral_mono_on hDI.integrableOn (hHI.const_mul C) hA hPt
      _ = C * (∫ p in A, H p) := integral_const_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (the_two_distinct_reflected_samples_control_every_nonnegative_continuous_density_on_the_true_collar
          J hJ hJ₀) hC.le
  have hsum : (∫ p, D p) = (∫ p in B, D p) + ∫ p in A, D p := by
    rw [← integral_add_compl hK hDI, hDout, add_zero, hKsplit,
      setIntegral_union hAS hA hDI.integrableOn hDI.integrableOn, hSsplit,
      setIntegral_union hST hT hDI.integrableOn hDI.integrableOn, hDT, add_zero]
  rw [hsum]
  exact (add_le_add hDB hDA).trans_eq (by ring)

end KnotHolonomy.ProofExecution20261113.TheReflectedExtensionBoundsItsEntireDerivativeEnergyByTheInteriorFirstJet

