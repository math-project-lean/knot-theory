import KnotHolonomy.ProofExecution20261113.OriginalPositiveMeridianHasTheSameConjugacyClassOnEveryActualSlice
import KnotHolonomy.ProofExecution20261113.OriginalFlatComplementTransportHasTheActualL1Bound
import KnotHolonomy.ProofExecution20261113.OriginalTrueConnectionDifferenceIsArbitrarilySmallOnPositiveMeridians

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle Module
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold BigOperators Bundle ENNReal NNReal InnerProductSpace
open KnotHolonomy.ProofExecution20261113
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
open OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open OriginalNativeCompactInteriorHolonomyEnergy B2853PhysicalInteriorBudget
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development
open SphereIntegration SingularAnalysis.FixedCone BoundaryTransport ManifoldConnections
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.FullContracts20261013.CobordismPerturbations
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalFullPerturbedBodyHasItsActualEnergyControl
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 600000
open scoped Matrix Matrix.Norms.Elementwise
attribute [local instance] LieRing.ofAssociativeRing
set_option maxHeartbeats 9500000
open KnotHolonomy.Family.KnotComplement
open SingularAnalysis SU2HilbertTrace SU2OneForm GaugeGeometry FixedConeBridge
open KnotHolonomy.Handoff20261011.BirthOriginalCompactPhysicalCore
open KnotHolonomy.Handoff20261011.BirthOriginalPhysicalClosedness
attribute [local instance] nativeSU2Module
set_option maxHeartbeats 11500000
open KnotHolonomy.Dots.Development.RepresentationDeformation
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Topology.CircleFundamentalGroup
open KnotHolonomy.Unknotting.DiagramEquivalence
open OriginalPhysicalL2DifferencesHaveTheSameSmallNativeMeridians
open OriginalPhysicalMeridianMatrixIntegralIsControlledByItsAngularEnergy
open OriginalNormalizedThreeRowCubicHasTheExactMixedTransgression
open OriginalDifferenceOfActualConnectionsReadsTheNativeLinearizedCurvature
open private suForm su_read from
  KnotHolonomy.ProofExecution20261113.OriginalDifferenceOfActualConnectionsReadsTheNativeLinearizedCurvature
attribute [local instance] coreFiber_topologicalAddGroup coreFiber_continuousSMul
local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 12500000
open KnotHolonomy.FullContracts20261013.FloerConstruction.SmoothFlat
open KnotHolonomy.ProofExecution20261020
open OriginalFlatComplementTransportHasTheActualL1Bound
open OriginalTrueConnectionDifferenceIsArbitrarilySmallOnPositiveMeridians
open OriginalPositiveMeridianHasTheSameConjugacyClassOnEveryActualSlice
open private positive_circle_velocity from
  KnotHolonomy.ProofExecution20261020.Task0505MeridionalRadialPeriod
local instance (K : Representative) : LocallyPathConnectedSpace (Complement K) :=
  complement_locallyPathConnected K
set_option maxHeartbeats 15500000

namespace KnotHolonomy.ProofExecution20261113.OriginalL2FlatDifferencesHaveTheSameFullMeridianTrace

private theorem trace_conjugate (u X : SU2) :
    Matrix.trace ((u * X * u⁻¹ : SU2) : Matrix2) = Matrix.trace (X : Matrix2) := by
  change Matrix.trace (((u * X : SU2) : Matrix2) * ((u⁻¹ : SU2) : Matrix2)) = _
  rw [Matrix.trace_mul_comm]
  change Matrix.trace ((u⁻¹ * (u * X) : SU2) : Matrix2) = _
  rw [inv_mul_cancel_left]

private theorem trace_bound (X Y : Matrix2) :
    ‖Matrix.trace X - Matrix.trace Y‖ ≤ 2 * ‖X - Y‖ := by
  rw [← Matrix.trace_sub, Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply, Matrix.diag_apply,
    two_mul]
  exact (norm_add_le _ _).trans (add_le_add (Matrix.norm_entry_le_entrywise_sup_norm _)
    (Matrix.norm_entry_le_entrywise_sup_norm _))

theorem the_original_flat_meridian_traces_are_equal_under_the_unmodified_physical_l2_hypothesis :
  ∀ (K : Representative) (ν : ℕ) (A D : FlatConnection K), 0 < (ν : ℝ) →
    MemLp (fun p => formRows ν A.val p - formRows ν D.val p) 2 (patchedConeMeasure K (ν : ℝ)) →
    ∀ (b : Complement K) (p : (x : Complement K) → Path.Homotopic.Quotient b x),
      let μ := collarBasedPositiveMeridian K b p
      Matrix.trace (holonomy A b μ : Matrix2) = Matrix.trace (holonomy D b μ : Matrix2) := by
  intro K ν A D hν hL b p μ
  let τ := fun F : FlatConnection K => Matrix.trace (holonomy F b μ : Matrix2)
  change τ A = τ D
  by_contra hne
  have hd : 0 < ‖τ A - τ D‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  let ε := ‖τ A - τ D‖ / 32
  have hε : 0 < ε := div_pos hd (by norm_num)
  obtain ⟨s, hs⟩ :=
    the_actual_matrix_l1_distance_is_arbitrarily_small_on_full_positive_meridians_on_one_longitude
      K ν A.val D.val hν hL (collarBaseRadius K) (collarBaseRadius_pos K) le_rfl
  obtain ⟨r, hr, hle, _, hsmall⟩ := hs ε hε
  let Φ := radialMeridianCircleMap K r hr (hle.trans_lt (collarBaseRadius_lt_tube K)) s
  let γ : C(ℝ, Complement K) :=
    ⟨fun t => Φ (Circle.exp (2 * Real.pi * t)),
      Φ.contMDiff.continuous.comp (Circle.exp.continuous.comp (continuous_const.mul continuous_id))⟩
  have hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ γ :=
    Φ.contMDiff.comp (contMDiff_circleExp.comp
      ((contMDiff_const.mul contMDiff_id) :
        ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun t : ℝ => 2 * Real.pi * t)))
  let T := fun F : FlatConnection K =>
    complementFlatTransport K F.val.val F.val.property.1 F.val.property.2 F.property
      (Path.Homotopic.Quotient.mk (frameRealCurvePath γ))
  have ht (F : FlatConnection K) : τ F = Matrix.trace (T F : Matrix2) := by
    obtain ⟨u, hu⟩ :=
      each_full_positive_circle_transport_is_conjugate_to_the_original_based_meridian
        K F b p s r hr hle
    exact (congrArg (fun x : SU2 => Matrix.trace (x : Matrix2)) hu).trans (trace_conjugate u (T F))
  let v := fun t : unitInterval => (2 * Real.pi) •
    mfderiv (𝓡 1) (𝓡 3) Φ (positiveLoop t)
      (DiagramReparametrization.angularDirection (positiveLoop t))
  have hv (t : unitInterval) : realCurveTangent (𝓡 3) γ (t : ℝ) = v t :=
    positive_circle_velocity K Φ (t : ℝ)
  have hdist : ‖(T A : Matrix2) - (T D : Matrix2)‖ < 8 * ε := by
    refine (actual_flat_transport_on_the_full_curve_has_the_same_uniform_l1_bound
      K A D γ hγ).trans_lt (mul_lt_mul_of_pos_left ?_ (by norm_num : (0 : ℝ) < 8))
    simp_rw [hv]
    exact hsmall.2
  have hgap : ‖τ A - τ D‖ < 2 * (8 * ε) := by
    rw [ht A, ht D]
    exact (trace_bound _ _).trans_lt (mul_lt_mul_of_pos_left hdist (by norm_num))
  unfold ε at hgap
  linarith only [hd, hgap]

end KnotHolonomy.ProofExecution20261113.OriginalL2FlatDifferencesHaveTheSameFullMeridianTrace
