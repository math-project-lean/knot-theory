import KnotHolonomy.ProofExecution20261113.OriginalFlatCubicTriangleKeepsTheFullSignedPhysicalBoundaryIntegral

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

open HolonomyPerturbation GaugeGeometry
open OriginalFlatCubicTriangleKeepsTheFullSignedPhysicalBoundaryIntegral
set_option maxHeartbeats 23400000

namespace KnotHolonomy.ProofExecution20261113.OriginalFourActualFlatConnectionsGiveTheExactTwoTimeRectangle

theorem the_actual_two_time_cubic_rectangle_has_both_same_family_terms_and_the_sum_of_the_two_signed_period_differences :
  ∀ (K : Representative) (ν : ℕ), 0 < (ν : ℝ) →
    let μ := patchedConeMeasure K (ν : ℝ)
    let D := fun (X Y : SmoothConnection K) p =>
      -(1/3 : ℝ) * inner ℝ (formRows ν X p - formRows ν Y p) (quadraticRows ν X Y p)
    let U := fun (X Y : SmoothConnection K) => ∫ p, D X Y p ∂μ
    let z : ℝ → Circle := fun t => Circle.exp (2 * Real.pi * t)
    let P := fun (a : CircleForm) => ∫ t in (0 : ℝ)..1,
      a (z t) (realCurveTangent (𝓡 1) z t)
    ∀ (J : Set ℝ) (R F : ℝ → SmoothConnection K) (Ω : ℝ → ℝ)
      (βR βF : ℝ → CircleForm) (r : ℝ), 0 < r → r ≤ innerRadius K →
      (∀ u ∈ J, (∀ p, spatialRows ν (R u) p = 0) ∧ (∀ p, spatialRows ν (F u) p = 0) ∧
        BetaSmooth (βR u) ∧ BetaSmooth (βF u) ∧
        NativeCollarNormalForm K (R u).val (Ω u) (βR u) r ∧
        NativeCollarNormalForm K (F u).val (Ω u) (βF u) r) →
      let S := fun t => U (F t) (R t)
      let d := fun t => P (βF t) - P (βR t)
      ∀ s ∈ J, ∀ t ∈ J,
        S t - S s = (U (F t) (F s) + U (R s) (R t)) +
          2 * Real.pi * (Ω t - Ω s) * (d t + d s) := by
  intro K ν hν μ D U z P J R F Ω βR βF r hr hinner hdata S d s hs t ht
  obtain ⟨hsR,hsF,hsβR,hsβF,hsNR,hsNF⟩ := hdata s hs
  obtain ⟨htR,htF,htβR,htβF,htNR,htNF⟩ := hdata t ht
  have h₁ : U (F t) (R t) - U (F t) (R s) - U (R s) (R t) =
      -(2 * Real.pi * ((Ω t - Ω t) * (P (βR s) - P (βR t)) -
        (P (βF t) - P (βR t)) * (Ω t - Ω s))) :=
    the_original_three_physical_flat_cubics_differ_by_the_exact_signed_longitude_period_term
      K ν hν (F t) (R t) (R s) (Ω t) (Ω t) (Ω s) (βF t) (βR t) (βR s)
      r hr hinner htβF htβR hsβR htF htR hsR htNF htNR hsNR
  have h₂ : U (F t) (R s) - U (F t) (F s) - U (F s) (R s) =
      -(2 * Real.pi * ((Ω s - Ω t) * (P (βF s) - P (βR s)) -
        (P (βF t) - P (βR s)) * (Ω s - Ω s))) :=
    the_original_three_physical_flat_cubics_differ_by_the_exact_signed_longitude_period_term
      K ν hν (F t) (R s) (F s) (Ω t) (Ω s) (Ω s) (βF t) (βR s) (βF s)
      r hr hinner htβF hsβR hsβF htF hsR hsF htNF hsNR hsNF
  unfold S d
  calc
    _ = (U (F t) (F s) + U (R s) (R t)) +
        ((U (F t) (R t) - U (F t) (R s) - U (R s) (R t)) +
         (U (F t) (R s) - U (F t) (F s) - U (F s) (R s))) := by ring
    _ = _ := by rw [h₁,h₂]; ring

end KnotHolonomy.ProofExecution20261113.OriginalFourActualFlatConnectionsGiveTheExactTwoTimeRectangle
