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

namespace KnotHolonomy.ProofExecution20261113.TheCompactReflectionAndSharpThreeDimensionalExponentControlFirstJetsWithoutBoundaryData

universe u


local notation "Spatial" => EuclideanSpace ℝ (Fin 3)
local notation "axis" => (fun i : Fin 3 => EuclideanSpace.single i (1 : ℝ))
local notation "unitBall" => Metric.ball (0 : Spatial) 1
local notation "ballMeasure" => Measure.restrict (volume : Measure Spatial) unitBall

section Estimates

variable {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The operator norm is controlled by the three columns of the genuine Euclidean basis. -/
private theorem opNorm_sq_le_three_slots (L : Spatial →L[ℝ] F) :
    ‖L‖ ^ 2 ≤ 3 * ∑ i : Fin 3, ‖L (axis i)‖ ^ 2 := by
  let a : Fin 3 → ℝ := fun i => ‖L (axis i)‖
  have ha : 0 ≤ ∑ i, a i := Finset.sum_nonneg fun i _ => norm_nonneg _
  have hExpand (x : Spatial) :
      (∑ i : Fin 3, x i • axis i) = x := by
    simpa only [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr] using
      (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr x
  have hNorm : ‖L‖ ≤ ∑ i, a i := by
    apply ContinuousLinearMap.opNorm_le_bound _ ha
    intro x
    calc
      ‖L x‖ = ‖∑ i : Fin 3, x i • L (axis i)‖ := by
        conv_lhs => rw [← hExpand x]
        rw [map_sum]
        simp only [map_smul]
      _ ≤ ∑ i : Fin 3, ‖x i • L (axis i)‖ := norm_sum_le _ _
      _ ≤ ∑ i : Fin 3, ‖x‖ * a i := by
        apply Finset.sum_le_sum
        intro i _
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_right (PiLp.norm_apply_le x i) (norm_nonneg _)
      _ = _ := by rw [← Finset.mul_sum, mul_comm]
  calc
    ‖L‖ ^ 2 ≤ (∑ i, a i) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hNorm 2
    _ ≤ 3 * ∑ i, a i ^ 2 := by
      simpa using
        (Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 3))
          (fun _ => (1 : ℝ)) a)

local notation "fullEnergy" => (fun (f : Spatial → F) (x : Spatial) =>
  ‖f x‖ ^ 2 + ‖fderiv ℝ f x‖ ^ 2)
local notation "slotEnergy" => (fun (f : Spatial → F) (x : Spatial) =>
  ‖f x‖ ^ 2 + ∑ i : Fin 3, ‖fderiv ℝ f x (axis i)‖ ^ 2)

/-- On the same restricted Euclidean volume, the full first-order energy is controlled by
the sum of the value and coordinate derivative energies. -/
private theorem integral_full_energy_le_three_slots {f : Spatial → F} (hf : ContDiff ℝ 1 f) :
    (∫ x, fullEnergy f x ∂ballMeasure) ≤
      3 * (∫ x, slotEnergy f x ∂ballMeasure) := by
  have hD : Continuous (fderiv ℝ f) := hf.continuous_fderiv one_ne_zero
  have hValue : Continuous (fun x => ‖f x‖ ^ 2) := hf.continuous.norm.pow 2
  have hFull : Continuous (fullEnergy f) := hValue.add (hD.norm.pow 2)
  have hSlots : Continuous (slotEnergy f) := by
    refine hValue.add (continuous_finsetSum _ fun i _ => ?_)
    exact (hD.clm_apply continuous_const).norm.pow 2
  have hInt (g : Spatial → ℝ) (hg : Continuous g) : Integrable g ballMeasure :=
    (hg.continuousOn.integrableOn_compact (isCompact_closedBall (0 : Spatial) 1)).mono_set
      Metric.ball_subset_closedBall
  rw [← integral_const_mul]
  apply integral_mono (hInt _ hFull) (hInt _ (continuous_const.mul hSlots))
  intro x
  change fullEnergy f x ≤ 3 * slotEnergy f x
  calc
    _ ≤ ‖f x‖ ^ 2 + 3 * ∑ i : Fin 3, ‖fderiv ℝ f x (axis i)‖ ^ 2 :=
      add_le_add le_rfl (opNorm_sq_le_three_slots (fderiv ℝ f x))
    _ ≤ _ := by
      dsimp only
      linarith [sq_nonneg ‖f x‖]

/-- The finite real-valued L² norm is the square root of the Bochner integral of the
squared pointwise norm. -/
private theorem eLpNorm_two_toReal_eq_sqrt
    {G : Type u} [NormedAddCommGroup G] {g : Spatial → G} {μ : Measure Spatial}
    (hg : MemLp g 2 μ) :
    (eLpNorm g 2 μ).toReal = Real.sqrt (∫ x, ‖g x‖ ^ 2 ∂μ) := by
  have hRpowNonneg : 0 ≤ ∫ x, ‖g x‖ ^ (2 : ℝ) ∂μ :=
    integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) _
  have hTwo : (2 : ℝ≥0∞).toReal = (2 : ℝ) := by norm_num
  rw [hg.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num), hTwo,
    ENNReal.toReal_ofReal (Real.rpow_nonneg hRpowNonneg _), Real.sqrt_eq_rpow, one_div]
  exact congrArg (fun t : ℝ => t ^ (2 : ℝ)⁻¹)
    (integral_congr_ae (Eventually.of_forall fun x => Real.rpow_two ‖g x‖))

/-- The compact extension is in L⁶ for ambient volume and satisfies the critical estimate
with the actual full derivative energy. -/
private theorem compact_critical_estimate [FiniteDimensional ℝ F] :
    ∃ S : ℝ, 0 < S ∧ ∀ w : Spatial → F, ContDiff ℝ 1 w → HasCompactSupport w →
      MemLp w 6 (volume : Measure Spatial) ∧
        (eLpNorm w 6 (volume : Measure Spatial)).toReal ≤
          S * Real.sqrt (∫ x, ‖fderiv ℝ w x‖ ^ 2) := by
  let c : ℝ≥0 := SNormLESNormFDerivOfEqConst F (volume : Measure Spatial) (2 : ℝ)
  refine ⟨(c : ℝ) + 1, by positivity, ?_⟩
  intro w hw hwCompact
  have hw6 : MemLp w 6 (volume : Measure Spatial) :=
    hw.continuous.memLp_of_hasCompactSupport hwCompact
  have hD2 : MemLp (fderiv ℝ w) 2 (volume : Measure Spatial) :=
    (hw.continuous_fderiv one_ne_zero).memLp_of_hasCompactSupport (hwCompact.fderiv ℝ)
  have hDim : Module.finrank ℝ Spatial = 3 := by simp
  have hGNS : eLpNorm w 6 (volume : Measure Spatial) ≤ c * eLpNorm (fderiv ℝ w) 2 volume := by
    simpa [c] using
      (eLpNorm_le_eLpNorm_fderiv_of_eq (volume : Measure Spatial) hw hwCompact
        (p := (2 : ℝ≥0)) (p' := (6 : ℝ≥0)) (by norm_num)
        (by rw [hDim]; norm_num) (by rw [hDim]; norm_num))
  have hFinite : (c : ℝ≥0∞) * eLpNorm (fderiv ℝ w) 2 volume ≠ (∞ : ℝ≥0∞) :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top hD2.eLpNorm_ne_top
  have hReal := ENNReal.toReal_mono hFinite hGNS
  rw [ENNReal.toReal_mul, ENNReal.coe_toReal, eLpNorm_two_toReal_eq_sqrt hD2] at hReal
  refine ⟨hw6, hReal.trans ?_⟩
  exact mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)

end Estimates

/-- The value agreement of the extension transfers both L⁶ membership and the finite norm
bound from ambient volume to volume restricted to the open ball. -/
private theorem restrict_extension_six {F : Type u} [NormedAddCommGroup F]
    {f w : Spatial → F}
    (hEq : EqOn w f (Metric.closedBall (0 : Spatial) 1))
    (hw6 : MemLp w 6 (volume : Measure Spatial)) :
    MemLp f 6 ballMeasure ∧
      (eLpNorm f 6 ballMeasure).toReal ≤ (eLpNorm w 6 (volume : Measure Spatial)).toReal := by
  have hOn : w =ᵐ[ballMeasure] f := by
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
    exact hEq (Metric.ball_subset_closedBall hx)
  have hRestrict : ballMeasure ≤ (volume : Measure Spatial) := Measure.restrict_le_self
  refine ⟨(memLp_congr_ae hOn).1 (hw6.mono_measure hRestrict), ?_⟩
  rw [← eLpNorm_congr_ae hOn]
  exact ENNReal.toReal_mono hw6.eLpNorm_ne_top (eLpNorm_mono_measure w hRestrict)

theorem compact_extension_energy_gives_the_endpoint_vector_sobolev_estimate_with_every_actual_derivative_slot :
  ∀ (F : Type u) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F],
    let E := EuclideanSpace ℝ (Fin 3)
    let B := Metric.ball (0 : E) 1
    let e := fun i : Fin 3 => EuclideanSpace.single i (1 : ℝ)
    let μ := (volume : Measure E).restrict B
    let J := fun (u : E → F) (p : E) => ‖u p‖ ^ 2 + ‖fderiv ℝ u p‖ ^ 2
    (∃ C : ℝ, 0 < C ∧ ∀ u : E → F, ContDiff ℝ 1 u →
      ∃ w : E → F, ContDiff ℝ 1 w ∧ HasCompactSupport w ∧
        EqOn w u (Metric.closedBall (0 : E) 1) ∧
        (∫ p, ‖fderiv ℝ w p‖ ^ 2) ≤ C * (∫ p in B, J u p)) →
    ∃ K : ℝ, 0 < K ∧ ∀ u : E → F, ContDiff ℝ 1 u →
      MemLp u 6 μ ∧
      (eLpNorm u 6 μ).toReal ≤ K * Real.sqrt
        (∫ p in B, ‖u p‖ ^ 2 + ∑ i, ‖fderiv ℝ u p (e i)‖ ^ 2) := by
  intro F _ _ _
  dsimp only
  rintro ⟨C, hC, extend⟩
  obtain ⟨S, hS, sobolev⟩ := compact_critical_estimate (F := F)
  let K : ℝ := S * Real.sqrt (C * 3)
  have hK : 0 < K := mul_pos hS (Real.sqrt_pos.2 (mul_pos hC (by norm_num)))
  refine ⟨K, hK, ?_⟩
  intro f hf
  obtain ⟨w, hw, hwCompact, hOn, hEnergy⟩ := extend f hf
  obtain ⟨hw6, hSob⟩ := sobolev w hw hwCompact
  obtain ⟨hf6, hNorm⟩ := restrict_extension_six hOn hw6
  refine ⟨hf6, ?_⟩
  let energy : ℝ := ∫ x, ‖f x‖ ^ 2 +
    ∑ i : Fin 3, ‖fderiv ℝ f x (axis i)‖ ^ 2 ∂ballMeasure
  change (eLpNorm f 6 ballMeasure).toReal ≤ K * Real.sqrt energy
  have hFull :
      (∫ x, ‖f x‖ ^ 2 + ‖fderiv ℝ f x‖ ^ 2 ∂ballMeasure) ≤ 3 * energy :=
    integral_full_energy_le_three_slots hf
  have hDeriv : (∫ x, ‖fderiv ℝ w x‖ ^ 2) ≤ (C * 3) * energy := by
    calc
      _ ≤ C * (∫ x, ‖f x‖ ^ 2 + ‖fderiv ℝ f x‖ ^ 2 ∂ballMeasure) := hEnergy
      _ ≤ C * (3 * energy) := mul_le_mul_of_nonneg_left hFull hC.le
      _ = _ := by rw [mul_assoc]
  calc
    _ ≤ (eLpNorm w 6 (volume : Measure Spatial)).toReal := hNorm
    _ ≤ S * Real.sqrt (∫ x, ‖fderiv ℝ w x‖ ^ 2) := hSob
    _ ≤ S * Real.sqrt ((C * 3) * energy) :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hDeriv) hS.le
    _ = K * Real.sqrt energy := by
      rw [Real.sqrt_mul (show 0 ≤ C * 3 from by positivity), ← mul_assoc]

end KnotHolonomy.ProofExecution20261113.TheCompactReflectionAndSharpThreeDimensionalExponentControlFirstJetsWithoutBoundaryData
