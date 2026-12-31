import KnotHolonomy.ProofExecution20261113.OriginalTwoNativeCollarsMakeTheFlatCubicCompactlySupportedWithOneGlobalBound
import KnotHolonomy.ProofExecution20261113.OriginalThreeFlatConnectionsGiveTheExactCompactCubicTriangleAndItsCutoffTerm
import KnotHolonomy.ProofExecution20261113.OriginalCompactWedgeFluxIntegratesToTheActualThreeLongitudePeriods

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
open OriginalTwoNativeCollarsMakeTheFlatCubicCompactlySupportedWithOneGlobalBound
open OriginalThreeFlatConnectionsGiveTheExactCompactCubicTriangleAndItsCutoffTerm
open OriginalCompactWedgeFluxIntegratesToTheActualThreeLongitudePeriods
open HolonomyPerturbation GaugeGeometry
set_option maxHeartbeats 23400000

namespace KnotHolonomy.ProofExecution20261113.OriginalFlatCubicTriangleKeepsTheFullSignedPhysicalBoundaryIntegral

theorem the_original_three_physical_flat_cubics_differ_by_the_exact_signed_longitude_period_term :
  ∀ (K : Representative) (ν : ℕ), 0 < (ν : ℝ) →
    let μ := patchedConeMeasure K (ν : ℝ)
    let D := fun (X Y : SmoothConnection K) p =>
      -(1/3 : ℝ) * inner ℝ (formRows ν X p - formRows ν Y p) (quadraticRows ν X Y p)
    let U := fun (X Y : SmoothConnection K) => ∫ p, D X Y p ∂μ
    let z : ℝ → Circle := fun t => Circle.exp (2 * Real.pi * t)
    let P := fun (a : CircleForm) => ∫ t in (0 : ℝ)..1,
      a (z t) (realCurveTangent (𝓡 1) z t)
    ∀ (A B C : SmoothConnection K) (f g h : ℝ) (α β γ : CircleForm) (R : ℝ),
      0 < R → R ≤ innerRadius K → BetaSmooth α → BetaSmooth β → BetaSmooth γ →
      (∀ p, spatialRows ν A p = 0) → (∀ p, spatialRows ν B p = 0) →
      (∀ p, spatialRows ν C p = 0) → NativeCollarNormalForm K A.val f α R →
      NativeCollarNormalForm K B.val g β R → NativeCollarNormalForm K C.val h γ R →
      U A B - U A C - U C B =
        -(2 * Real.pi * ((g - f) * (P γ - P β) - (P α - P β) * (g - h))) := by
  intro K ν hν μ D U z P A B C f g h α β γ R hR hinner hα hβ hγ hAf hBf hCf hA hB hC
  have hRt : R ≤ tubeRadius K :=
    hinner.trans ((innerRadius_lt_outerRadius K).trans (outerRadius_lt_tubeRadius K)).le
  let L := |Real.log R| + 1
  have hL : 0 < L := by unfold L; positivity
  have hLR : Real.exp (-L) < R := by
    have hlog : -L < Real.log R := by
      unfold L
      linarith [neg_le_abs (Real.log R)]
    exact (Real.exp_lt_exp.mpr hlog).trans_eq (Real.exp_log hR)
  have hsm := nativeCutoff_contMDiff K hL
    ((hLR.trans_le hinner).trans (innerRadius_lt_outerRadius K)).le
  have hc : HasCompactSupport (nativeCutoff K L) :=
    nativeCutoff_hasCompactSupport K hL
      ((Real.exp_le_exp.mpr (by linarith : -2 * L ≤ -L)).trans (hLR.le.trans hRt))
  obtain ⟨_, _, _, hpair⟩ :=
    the_physical_cubic_is_uniformly_bounded_by_the_cube_of_the_difference_and_vanishes_throughout_the_actual_common_collar
      K ν hν
  obtain ⟨_, _, hAB, _, eAB⟩ := hpair A B f g α β R hR hRt hA hB
  obtain ⟨_, _, hAC, _, eAC⟩ := hpair A C f h α γ R hR hRt hA hC
  obtain ⟨_, _, hCB, _, eCB⟩ := hpair C B h g γ β R hR hRt hC hB
  have he (p : Complement K) :
      nativeCutoff K L p * (D A B p - D A C p - D C B p) = D A B p - D A C p - D C B p := by
    rw [mul_sub, mul_sub]
    exact congrArg₂ (· - ·)
      (congrArg₂ (· - ·) (eAB L hL hLR p) (eAC L hL hLR p)) (eCB L hL hLR p)
  obtain ⟨a, b, ha, hb, hgreen⟩ :=
    the_three_actual_flat_cubic_densities_and_the_whole_native_cutoff_flux_have_integral_zero
      K B ν hν A C hAf hBf hCf
  obtain ⟨hflux, hperiod⟩ :=
    the_actual_smooth_native_cutoff_flux_integrates_to_the_signed_cross_terms_of_the_original_three_periods
      K (ν : ℝ) hν A.val B.val C.val f g h α β γ R hinner hα hβ hγ hA hB hC
        a b ha hb L hL hLR
  have hsum (F : Complement K → ℝ) (hF : Integrable F μ)
      (hzero : (∫ p, nativeCutoff K L p * (D A B p - D A C p - D C B p) + F p ∂μ) = 0) :
      U A B - U A C - U C B = -(∫ p, F p ∂μ) := by
    have hi₁ : Integrable (D A B) μ := hAB
    have hi₂ : Integrable (D A C) μ := hAC
    have hi₃ : Integrable (D C B) μ := hCB
    have hi₄ : Integrable (fun p => D A B p - D A C p) μ := hi₁.sub hi₂
    have hi₅ : Integrable (fun p => D A B p - D A C p - D C B p) μ := hi₄.sub hi₃
    simp only [he] at hzero
    rw [integral_add hi₅ hF, integral_sub hi₄ hi₃,
      integral_sub hi₁ hi₂] at hzero
    exact eq_neg_of_add_eq_zero_left hzero
  exact (hsum _ hflux (hgreen (nativeCutoff K L) hsm hc).2).trans (congrArg Neg.neg hperiod)

end KnotHolonomy.ProofExecution20261113.OriginalFlatCubicTriangleKeepsTheFullSignedPhysicalBoundaryIntegral
