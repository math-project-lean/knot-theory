import KnotHolonomy.ProofExecution20261113.OriginalFullPerturbedBodyHasItsActualEnergyControl
import KnotHolonomy.ProofExecution20261113.OriginalFullZeroTraceIsSaturatedInItsOrdinaryGaugeCharts

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle TopologicalSpace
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
open KnotHolonomy.ProofExecution20261113.OriginalFullZeroTraceIsSaturatedInItsOrdinaryGaugeCharts
open OriginalOrdinaryCoulombSlicesSupplyTheirFullGaugeRealCharts
open OriginalFullPerturbedBodyHasItsActualEnergyControl
open OriginalNativeWeakGaugeOrbitHasItsExactSmoothGraphClosureTest
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 5300000
set_option synthInstance.maxHeartbeats 650000
open private pointwise_original_signed_split from
  KnotHolonomy.ProofExecution20261113.OriginalPerturbedBodyHasItsSignedFiniteEnergy

namespace KnotHolonomy.ProofExecution20261113.OriginalEveryRegionReadsItsActualSignedChargeAndEnergy

universe u

private theorem signed_integrals_on_sets {P : Type u} [MeasurableSpace P]
    {μ : Measure P} {A B κ : P → ℝ}
    (hA : Integrable A μ) (hB : Integrable B μ) (hκ : Integrable κ μ)
    (ha : ∀ q, 0 ≤ A q) (hb : ∀ q, 0 ≤ B q)
    (h : ∀ q, A q = 4 * Real.pi^2 * κ q + 2 * B q) (s : Set P) :
    (∫ q in s, A q ∂μ) = 4 * Real.pi^2 * (∫ q in s, κ q ∂μ) + 2 * (∫ q in s, B q ∂μ) ∧
    4 * Real.pi^2 * (∫ q in s, κ q ∂μ) ≤ (∫ q in s, A q ∂μ) ∧
    (∫ q in s, A q ∂μ) ≤ (∫ q, A q ∂μ) ∧
    ∀ (γ H : ℝ), 2 * (∫ q in s, B q ∂μ) ≤ γ^2 * (∫ q in s, A q ∂μ) + H →
      (1 - γ^2) * (∫ q in s, A q ∂μ) - H ≤ 4 * Real.pi^2 * (∫ q in s, κ q ∂μ) := by
  have hId : (∫ q in s, A q ∂μ) =
      4 * Real.pi^2 * (∫ q in s, κ q ∂μ) + 2 * (∫ q in s, B q ∂μ) := by
    calc
      _ = ∫ q in s, 4 * Real.pi^2 * κ q + 2 * B q ∂μ :=
        integral_congr_ae (Filter.Eventually.of_forall h)
      _ = _ := by
        rw [integral_add ((hκ.restrict (s := s)).const_mul (4 * Real.pi^2))
          ((hB.restrict (s := s)).const_mul (2 : ℝ)), integral_const_mul, integral_const_mul]
  refine ⟨hId, ?_, setIntegral_le_integral hA (Filter.Eventually.of_forall ha), ?_⟩
  · rw [hId]
    exact le_add_of_nonneg_right (mul_nonneg (by norm_num) (integral_nonneg hb))
  · intro γ H hbound
    linarith only [hId, hbound]

theorem the_same_original_weak_curvature_has_its_signed_energy_on_every_region :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI : MeasurableSpace (NativeP S) := borel _
    0 < ν → S.GeometryConditions → ActualFlatNormalConvention S → S.BoundaryIsFlat →
    OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
    ∀ (x : S.Configuration) (F : ASDClosedGraph.TwoForm S.bundle),
      sameNativeWeakCurvature S x F →
      let μ := S.measure
      let κ := ASDClosedGraph.curvatureKappaDensity S.bundle S.metricData.metric F
      let A := fun q => ‖readOriginalFullCurvature S F q‖^2 / (2 : ℝ)
      let B := fun q => ‖readOriginalFullCurvature S
        (ASDClosedGraph.selfDualPart S.bundle S.metricData.metric F) q‖^2 / (2 : ℝ)
      Integrable A μ ∧ Integrable B μ ∧ Integrable κ μ ∧
      nativeKappa S x (∫ q, κ q ∂μ) ∧
      (∀ q, A q = 4 * Real.pi^2 * κ q + 2 * B q) ∧
      ∀ s : Set (NativeP S),
        (∫ q in s, A q ∂μ) = 4 * Real.pi^2 * (∫ q in s, κ q ∂μ) + 2 * (∫ q in s, B q ∂μ) ∧
        4 * Real.pi^2 * (∫ q in s, κ q ∂μ) ≤ (∫ q in s, A q ∂μ) ∧
        (∫ q in s, A q ∂μ) ≤ (∫ q, A q ∂μ) ∧
        ∀ (γ H : ℝ), 2 * (∫ q in s, B q ∂μ) ≤ γ^2 * (∫ q in s, A q ∂μ) + H →
          (1 - γ^2) * (∫ q in s, A q ∂μ) - H ≤ 4 * Real.pi^2 * (∫ q in s, κ q ∂μ) := by
  intro K disk ν omega S
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI : MeasurableSpace (NativeP S) := borel _
  intro hν hGeom hNormal hFlat hFrames x F hRepr
  obtain ⟨raw,proj,_,_,_,hBoth⟩ :=
    actual_continuous_reads S hν hGeom hNormal hFlat hFrames
  obtain ⟨hf,hp⟩ := hBoth x F hRepr
  have hF := MemLp.ae_eq hf (Lp.memLp (raw x))
  have hPlus := MemLp.ae_eq hp (Lp.memLp (proj x))
  let μ := S.measure
  let read := readOriginalFullCurvature S
  let plus := ASDClosedGraph.selfDualPart S.bundle S.metricData.metric
  let κ := ASDClosedGraph.curvatureKappaDensity S.bundle S.metricData.metric F
  let A := fun q => ‖read F q‖^2 / (2 : ℝ)
  let B := fun q => ‖read (plus F) q‖^2 / (2 : ℝ)
  have hPoint (q : NativeP S) :
      κ q = (‖read F q‖^2 - 2 * ‖read (plus F) q‖^2) / (8 * Real.pi^2) :=
    pointwise_original_signed_split S hν hGeom F q
  have hIntF := hF.integrable_norm_pow (p := 2) (by decide)
  have hIntP := hPlus.integrable_norm_pow (p := 2) (by decide)
  have hIntκ : Integrable κ μ := by
    have h := (hIntF.sub (hIntP.const_mul (2 : ℝ))).const_mul (8 * Real.pi ^ 2)⁻¹
    apply h.congr
    filter_upwards with q
    change (8 * Real.pi ^ 2)⁻¹ * (‖read F q‖ ^ 2 - 2 * ‖read (plus F) q‖ ^ 2) = κ q
    simpa only [div_eq_inv_mul] using (hPoint q).symm
  have hA : Integrable A μ := by
    simpa only [A, div_eq_inv_mul] using hIntF.const_mul (2 : ℝ)⁻¹
  have hB : Integrable B μ := by
    simpa only [B, div_eq_inv_mul] using hIntP.const_mul (2 : ℝ)⁻¹
  have hDensity (q : NativeP S) : A q = 4 * Real.pi^2 * κ q + 2 * B q := by
    have h := (eq_div_iff (by positivity : (8 * Real.pi ^ 2 : ℝ) ≠ 0)).mp (hPoint q)
    unfold A B
    linear_combination -(1/2 : ℝ) * h
  refine ⟨hA,hB,hIntκ,⟨F,hRepr,hIntκ,rfl⟩,hDensity,?_⟩
  exact signed_integrals_on_sets hA hB hIntκ
    (fun q => div_nonneg (sq_nonneg _) (by norm_num))
    (fun q => div_nonneg (sq_nonneg _) (by norm_num)) hDensity

end KnotHolonomy.ProofExecution20261113.OriginalEveryRegionReadsItsActualSignedChargeAndEnergy
