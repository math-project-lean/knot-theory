import KnotHolonomy.ProofExecution20261113.OriginalUniformCubicRemainderHasZeroIntegralDerivativeOnTheActualInterval
import KnotHolonomy.ProofExecution20261113.OriginalTwoNativeCollarsMakeTheFlatCubicCompactlySupportedWithOneGlobalBound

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
open KnotHolonomy.Family.KnotComplement KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.ProofExecution20261021.SourceOriginalCollarGaugeNormalization
open SingularAnalysis.DiagonalCutoff ReferenceConnection
open OriginalCollarFormInThePositiveConeFrameHasItsTrueSpeedAndActualAngularRate
open OriginalLocalAxisBoundsGiveGlobalBoundsOnTheVerySamePhysicalRows
open OriginalPhysicalQuadraticRowsComeFromOneContinuousBilinearMap
set_option maxHeartbeats 18900000
set_option maxRecDepth 11200
open OriginalUniformCubicRemainderHasZeroIntegralDerivativeOnTheActualInterval
open OriginalTwoNativeCollarsMakeTheFlatCubicCompactlySupportedWithOneGlobalBound

namespace KnotHolonomy.ProofExecution20261113.OriginalSameFamilyFlatCubicsHaveZeroDerivativeInBothOrders

theorem the_actual_two_orders_of_the_cubic_have_zero_derivative_from_commuting_or_uniformly_small_differences :
  ∀ (K : Representative) (ν : ℕ), 0 < (ν : ℝ) →
    let μ := patchedConeMeasure K (ν : ℝ)
    let D := fun (X Y : SmoothConnection K) p =>
      -(1/3 : ℝ) * inner ℝ (formRows ν X p - formRows ν Y p) (quadraticRows ν X Y p)
    let U := fun (X Y : SmoothConnection K) => ∫ p, D X Y p ∂μ
    ∀ (J : Set ℝ) (A : ℝ → SmoothConnection K) (u : ℝ), u ∈ J →
      (∀ t ∈ J, ∃ (f : ℝ) (α : CircleForm) (R : ℝ), 0 < R ∧ R ≤ tubeRadius K ∧
        NativeCollarNormalForm K (A t).val f α R) →
      (∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t in 𝓝[J] u, ∀ p,
        (quadraticRows ν (A t) (A u) p = 0 ∧ quadraticRows ν (A u) (A t) p = 0) ∨
        ‖formRows ν (A t) p - formRows ν (A u) p‖ ≤ C * |t - u|) →
      HasDerivWithinAt (fun t => U (A t) (A u)) 0 J u ∧
      HasDerivWithinAt (fun t => U (A u) (A t)) 0 J u := by
  intro K ν hν μ D U J A u hu hcollar hlocal
  let _ : IsFiniteMeasure μ := patchedConeMeasure_isFinite K hν
  obtain ⟨M, hM, hcubic, hcommon⟩ :=
    the_physical_cubic_is_uniformly_bounded_by_the_cube_of_the_difference_and_vanishes_throughout_the_actual_common_collar
      K ν hν
  have hint (s t : ℝ) (hs : s ∈ J) (ht : t ∈ J) : Integrable (D (A s) (A t)) μ := by
    obtain ⟨f, α, R, hR, hRt, hα⟩ := hcollar s hs
    obtain ⟨g, β, S, hS, _, hβ⟩ := hcollar t ht
    exact (hcommon (A s) (A t) f g α β (min R S) (lt_min hR hS)
      ((min_le_left R S).trans hRt)
      (fun x hx => hα x (hx.trans_le (min_le_left R S)))
      (fun x hx => hβ x (hx.trans_le (min_le_right R S)))).2.2.1
  obtain ⟨C, hC, hnear⟩ := hlocal
  have hnonneg : 0 ≤ M * C ^ 3 := mul_nonneg hM (pow_nonneg hC _)
  have hsmall (X Y : SmoothConnection K) (p : Complement K) (t : ℝ)
      (h : ‖formRows ν X p - formRows ν Y p‖ ≤ C * |t - u|) :
      |D X Y p| ≤ M * C ^ 3 * |t - u| ^ 3 := by
    refine (hcubic X Y p).trans ?_
    rw [mul_assoc M (C ^ 3), ← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h 3) hM
  have hpair : ∀ᶠ t in 𝓝[J] u, ∀ p,
      |D (A t) (A u) p| ≤ M * C ^ 3 * |t - u| ^ 3 ∧
      |D (A u) (A t) p| ≤ M * C ^ 3 * |t - u| ^ 3 := by
    filter_upwards [hnear] with t ht
    intro p
    rcases ht p with ⟨h₁, h₂⟩ | h
    · have hz : 0 ≤ M * C ^ 3 * |t - u| ^ 3 :=
        mul_nonneg hnonneg (pow_nonneg (abs_nonneg _) _)
      simp only [D, h₁, h₂, inner_zero_right, mul_zero, abs_zero]
      exact ⟨hz, hz⟩
    · refine ⟨hsmall _ _ p t h, hsmall _ _ p t ?_⟩
      rw [norm_sub_rev]
      exact h
  constructor
  · exact a_uniform_third_order_bound_on_a_finite_measure_space_suffices_at_every_point_even_at_an_endpoint
      (Complement K) μ J u (fun t => D (A t) (A u)) hu (fun t ht => hint t u ht hu)
      ⟨M * C ^ 3, hnonneg, hpair.mono (fun _ ht p => (ht p).1)⟩
  · exact a_uniform_third_order_bound_on_a_finite_measure_space_suffices_at_every_point_even_at_an_endpoint
      (Complement K) μ J u (fun t => D (A u) (A t)) hu (fun t ht => hint u t hu ht)
      ⟨M * C ^ 3, hnonneg, hpair.mono (fun _ ht p => (ht p).2)⟩

end KnotHolonomy.ProofExecution20261113.OriginalSameFamilyFlatCubicsHaveZeroDerivativeInBothOrders
