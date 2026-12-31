import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceHasItsActualPerturbedEndRestrictions
import KnotHolonomy.ProofExecution20261113.NativeBoundaryNormalFormDescentAndHessian
import KnotHolonomy.ProofExecution20261113.OriginalASDDiagonalBoundaryHasItsActualMeridionalCartanInvariants
import KnotHolonomy.ProofExecution20261113.OriginalCompactInteriorHolonomyNativeSupport
import KnotHolonomy.ProofExecution20261113.OriginalBoundaryIntrinsicCylindersHaveTheirActualCountableDenseCatalogue
import KnotHolonomy.ProofExecution20261113.OriginalBoundaryIntrinsicGeneratorsHaveTheirActualHigherCompactObservableJets
import KnotHolonomy.ProofExecution20261113.OriginalBoundaryCompactTestsHaveTheirActualFirstPhysicalVariation
import KnotHolonomy.ProofExecution20261113.OriginalBoundaryDenseCatalogueHasItsActualDominatingWeightedSeries
import KnotHolonomy.ProofExecution20261113.OriginalNativeFiniteBoundaryCatalogueHasItsActualGaugeCovariantGradient
import KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyCatalogueHasItsActualBanachSmoothness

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
open KnotHolonomy.Dots.Development.SingularAnalysis.SU2OneForm (RealForm)
open KnotHolonomy.Dots.Development.EuclideanDirac
open KnotHolonomy.Dots.Development.SingularAnalysis.SU2OneForm
open KnotHolonomy.Dots.Development.SingularAnalysis.SpatialHessian
open scoped SchwartzMap LineDeriv
open scoped FourierTransform
open KnotHolonomy.ProofContracts20261013.AnalyticRegularity
open KnotHolonomy.ProofExecution20261020
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open TopologicalSpace

open KnotHolonomy.ProofExecution20261113.OriginalBoundaryIntrinsicGeneratorHasItsActualCompactObservableStability
open KnotHolonomy.ProofExecution20261113.OriginalBoundaryIntrinsicGeneratorsHaveTheirActualHigherCompactObservableJets
open KnotHolonomy.ProofExecution20261113.OriginalBoundaryIntrinsicCylindersHaveTheirActualCountableDenseCatalogue
open KnotHolonomy.ProofExecution20261113.OriginalBoundaryCompactTestsHaveTheirActualFirstPhysicalVariation
open KnotHolonomy.ProofExecution20261113.OriginalBoundaryDenseCatalogueHasItsActualDominatingWeightedSeries
open KnotHolonomy.ProofExecution20261113.OriginalNativeFiniteBoundaryCatalogueHasItsActualGaugeCovariantGradient
open KnotHolonomy.FullContracts20261013.FloerGeometricContracts
open KnotHolonomy.ProofExecution20261113.OriginalBoundarySignedAtomsAndFinitePerturbationsAreBanachSmooth
open KnotHolonomy.ProofExecution20261113.OriginalBoundarySobolevHasItsActualBanachModel
open KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyCatalogueHasItsActualBanachSmoothness
open KnotHolonomy.FullContracts20261013.FloerCriticalContracts
open KnotHolonomy.Dots.Development.SingularAnalysis.DiagonalCutoff

namespace KnotHolonomy.ProofExecution20261113.TheNativeCurlGreenPairingExtendsToOneBoundedDirectionAndTwoSquareIntegrableGraphs

universe u


local notation "PhysicalRows" => PiLp 2 (fun _ : Fin 3 => HilbertSU2)

private theorem curl_read_continuous (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (a : ConeSmoothOneForm K HilbertSU2) :
    Continuous (fun p : Complement K =>
      (WithLp.toLp 2 (fun i => a p (patchedConeFrame K nu 1 p i)) : PhysicalRows)) := by
  have ha : ContMDiff (𝓡 3).tangent 𝓘(ℝ, HilbertSU2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => a z.proj z.2) := by
    intro z
    exact (Bundle.contMDiffAt_totalSpace.mp (nativeSmoothOneForm_evaluation_contMDiff a z)).2
  exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i =>
    (ha.comp (patchedConeFrame_contMDiff K hnu 1 i)).continuous)

private theorem integral_inner_facts {P : Type*} [MeasurableSpace P] {μ : Measure P}
    {v w : P → PhysicalRows} (hv : MemLp v 2 μ) (hw : MemLp w 2 μ) :
    Integrable (fun p => ⟪v p, w p⟫_ℝ) μ ∧
      (∫ p, ⟪v p, w p⟫_ℝ ∂μ) = ⟪hv.toLp v, hw.toLp w⟫_ℝ := by
  have h : (fun p => ⟪hv.toLp v p, hw.toLp w p⟫_ℝ) =ᵐ[μ]
      (fun p => ⟪v p, w p⟫_ℝ) := by
    filter_upwards [hv.coeFn_toLp, hw.coeFn_toLp] with p hp hq
    rw [hp, hq]
  refine ⟨(L2.integrable_inner (𝕜 := ℝ) (hv.toLp v) (hw.toLp w)).congr h, ?_⟩
  rw [L2.inner_def]
  exact integral_congr_ae h.symm

private theorem pairing_vanishes_with_energy {P : Type*} [MeasurableSpace P] {μ : Measure P}
    {v : P → PhysicalRows} (hv : MemLp v 2 μ) (w : ℕ → P → PhysicalRows)
    (hw : ∀ n, MemLp (w n) 2 μ)
    (hSq : Tendsto (fun n => ∫ p, ‖w n p‖ ^ 2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ p, ⟪w n p, v p⟫_ℝ ∂μ) atTop (𝓝 0) := by
  let W (n : ℕ) := (hw n).toLp (w n)
  have hEnergy (n : ℕ) : ‖W n‖ ^ 2 = ∫ p, ‖w n p‖ ^ 2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq, ← (integral_inner_facts (hw n) (hw n)).2]
    simp only [real_inner_self_eq_norm_sq]
  have hNormSq : Tendsto (fun n => ‖W n‖ ^ 2) atTop (𝓝 (0 : ℝ)) := by
    simpa only [hEnergy] using hSq
  have hNorm : Tendsto (fun n => ‖W n‖) atTop (𝓝 (0 : ℝ)) := by
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto (0 : ℝ)).comp hNormSq
  have hSmall : Tendsto W atTop (𝓝 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simpa only [sub_zero] using hNorm
  have hLimit := hSmall.inner (tendsto_const_nhds (x := hv.toLp v)) (𝕜 := ℝ)
  rw [inner_zero_left] at hLimit
  exact hLimit.congr fun n => (integral_inner_facts (hw n) hv).2.symm

private theorem cutoff_pairing (K : Representative) (nu : ℝ)
    {w v : Complement K → PhysicalRows}
    (hw : MemLp w 2 (patchedConeMeasure K nu)) (hv : MemLp v 2 (patchedConeMeasure K nu)) :
    (∀ n : ℕ, MemLp (fun p => nativeCutoff K (nativeCutoffWidth K n) p • w p) 2
      (patchedConeMeasure K nu)) ∧
    Tendsto (fun n : ℕ => ∫ p, ⟪nativeCutoff K (nativeCutoffWidth K n) p • w p, v p⟫_ℝ
      ∂patchedConeMeasure K nu) atTop (𝓝 (∫ p, ⟪w p,v p⟫_ℝ ∂patchedConeMeasure K nu)) := by
  let μ := patchedConeMeasure K nu
  let χ (n : ℕ) := nativeCutoff K (nativeCutoffWidth K n)
  let loss (n : ℕ) (p : Complement K) := nativeCutoffError K (nativeCutoffWidth K n) p • w p
  have hCut (n : ℕ) : MemLp (fun p => χ n p • w p) 2 μ := by
    have hSmooth := nativeCutoff_contMDiff K (nativeCutoffWidth_pos K n)
      ((nativeCutoffWidth_small K n).trans (innerRadius_lt_outerRadius K)).le
    refine hw.of_le (hSmooth.continuous.aestronglyMeasurable.smul hw.aestronglyMeasurable)
      (Eventually.of_forall fun p => ?_)
    have hp := nativeCutoff_range K (nativeCutoffWidth K n) p
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hp.1]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hp.2 (norm_nonneg (w p))
  have hLoss (n : ℕ) : MemLp (loss n) 2 μ := by
    have hEq : loss n = w - fun p => χ n p • w p := by
      funext p
      change (1 - χ n p) • w p = w p - χ n p • w p
      rw [sub_smul, one_smul]
    rw [hEq]
    exact hw.sub (hCut n)
  have hWeight := (memLp_two_iff_integrable_sq_norm hw.aestronglyMeasurable).mp hw
  have hSq : Tendsto (fun n => ∫ p, ‖loss n p‖ ^ 2 ∂μ) atTop (𝓝 0) := by
    apply (nativeCutoff_weighted_error_tendsto K nu _ hWeight).congr'
    filter_upwards with n
    apply integral_congr_ae
    filter_upwards with p
    have hp := nativeCutoffError_range K (nativeCutoffWidth K n) p
    change _ = ‖nativeCutoffError K (nativeCutoffWidth K n) p • w p‖ ^ 2
    rw [norm_smul, mul_pow, Real.norm_eq_abs, abs_of_nonneg hp.1]
  have hLossLimit := pairing_vanishes_with_energy hv loss hLoss hSq
  have hPoint (n : ℕ) (p : Complement K) :
      ⟪χ n p • w p, v p⟫_ℝ = ⟪w p, v p⟫_ℝ - ⟪loss n p, v p⟫_ℝ := by
    rw [real_inner_smul_left]
    change χ n p * ⟪w p, v p⟫_ℝ = ⟪w p, v p⟫_ℝ - ⟪(1 - χ n p) • w p, v p⟫_ℝ
    rw [real_inner_smul_left]
    ring
  have hLimit := (tendsto_const_nhds (x := ∫ p, ⟪w p, v p⟫_ℝ ∂μ)).sub hLossLimit
  rw [sub_zero] at hLimit
  refine ⟨hCut, hLimit.congr fun n => ?_⟩
  rw [← integral_sub (integral_inner_facts hw hv).1 (integral_inner_facts (hLoss n) hv).1]
  exact integral_congr_ae (Eventually.of_forall fun p => (hPoint n p).symm)

private theorem cutoff_curl_wedge_energy (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (L : ℝ) (p : Complement K) (b : NativeOneForm K p) :
    let dχ := mvfderiv (𝓡 3) (nativeCutoff K L) p
    let wedge := patchedConeHodgeTwo K nu 1 p (scalarColoredWedge K p dχ b)
    ‖(WithLp.toLp 2 (fun i => wedge (patchedConeFrame K nu 1 p i)) : PhysicalRows)‖ ^ 2 ≤
      nativeEnergy K nu 1 L p *
        ‖(WithLp.toLp 2 (fun i => b (patchedConeFrame K nu 1 p i)) : PhysicalRows)‖ ^ 2 := by
  intro dχ wedge
  let u : ExtendedFiber K p := (0, b)
  let cu := nativeClifford K nu 1 p dχ u
  have hComponents (x : ExtendedFiber K p) :
      ‖fiberCoordinates K nu 1 p x‖ ^ 2 =
        ‖x.1‖ ^ 2 +
          ‖(WithLp.toLp 2 (fun i => x.2 (patchedConeFrame K nu 1 p i)) : PhysicalRows)‖ ^ 2 := by
    simp only [fiberCoordinates_norm_sq K hnu, extendedInner, coloredCometric_frame K hnu,
      PiLp.norm_sq_eq_of_L2, real_inner_self_eq_norm_sq]
  have hWedge : cu.2 = wedge := by
    change -dχ.smulRight (0 : HilbertSU2) + wedge = wedge
    have hZero : dχ.smulRight (0 : HilbertSU2) = 0 := by
      ext v
      simp
    rw [hZero, neg_zero, zero_add]
  calc
    _ ≤ ‖fiberCoordinates K nu 1 p cu‖ ^ 2 := by
      rw [hComponents, hWedge]
      exact le_add_of_nonneg_left (sq_nonneg _)
    _ = _ := by
      change ‖fiberCoordinates K nu 1 p (nativeClifford K nu 1 p dχ u)‖ ^ 2 = _
      rw [nativeClifford_norm_sq K hnu, hComponents]
      change _ * (‖(0 : HilbertSU2)‖ ^ 2 + _) = _
      simp only [norm_zero, zero_pow (by decide : 2 ≠ 0), zero_add]
      rfl

theorem the_smooth_cone_curl_has_the_integrable_green_identity_with_one_bounded_input :
  ∀ (K : Representative) (R : SmoothConnection K) (ν : ℕ) (hν : 0 < (ν : ℝ)),
    let μ := patchedConeMeasure K (ν : ℝ)
    let V := PiLp 2 (fun _ : Fin 3 => HilbertSU2)
    let read := fun (a : ConeSmoothOneForm K HilbertSU2) (p : Complement K) =>
      (WithLp.toLp 2 (fun i => a p (patchedConeFrame K (ν : ℝ) 1 p i)) : V)
    let cov := hilbertNativeAdjointConnection (𝓡 3) R.val R.property.1
    let hcov := hilbertNativeAdjointConnection_contMDiff (𝓡 3) R.val R.property.1 R.property.2
    let curl := nativeSmoothHodgeD1 K hν.ne' 1 cov hcov
    ∀ a b : ConeSmoothOneForm K HilbertSU2,
      MemLp (read a) 2 μ → MemLp (read b) 2 μ →
      MemLp (read (curl a)) 2 μ → MemLp (read (curl b)) 2 μ →
      ∀ M : ℝ, 0 ≤ M → (∀ᵐ p ∂μ, ‖read a p‖ ≤ M) →
        let f := fun p => ⟪read (curl a) p, read b p⟫_ℝ
        let g := fun p => ⟪read a p, read (curl b) p⟫_ℝ
        Integrable f μ ∧ Integrable g μ ∧
          (∫ p, f p ∂μ) = ∫ p, g p ∂μ := by
  intro K R ν hν μ V read cov hcov curl a b ha hb hca hcb M hM hBound f g
  let χ (n : ℕ) := nativeCutoff K (nativeCutoffWidth K n)
  let energy (n : ℕ) := nativeEnergy K (ν : ℝ) 1 (nativeCutoffWidth K n)
  have hχ (n : ℕ) : ContMDiff (𝓡 3) 𝓘(ℝ,ℝ) ∞ (χ n) :=
    nativeCutoff_contMDiff K (nativeCutoffWidth_pos K n)
      ((nativeCutoffWidth_small K n).trans (innerRadius_lt_outerRadius K)).le
  let cut (n : ℕ) := smoothOneFormMultiply K (χ n) (hχ n) a
  let corr (n : ℕ) (p : Complement K) : V :=
    WithLp.toLp 2 (fun i =>
      patchedConeHodgeTwo K (ν : ℝ) 1 p
        (scalarColoredWedge K p (mvfderiv (𝓡 3) (χ n) p) (a p))
        (patchedConeFrame K (ν : ℝ) 1 p i))
  have hRead (n : ℕ) (p : Complement K) : read (cut n) p = χ n p • read a p := by
    apply PiLp.ext
    intro i
    rfl
  have hCurl (n : ℕ) (p : Complement K) :
      read (curl (cut n)) p = χ n p • read (curl a) p + corr n p := by
    apply PiLp.ext
    intro i
    exact congrArg (fun α : NativeOneForm K p => α (patchedConeFrame K (ν : ℝ) 1 p i))
      (nativeCurl_scalar_product K hν.ne' 1 cov hcov (χ n) (hχ n) a p)
  have hEnergyInt (n : ℕ) : Integrable (energy n) μ :=
    nativeEnergy_integrable K (nativeCutoffWidth_pos K n) hν 1 (nativeCutoffWidth_small K n)
  have hCorrBound (n : ℕ) : ∀ᵐ p ∂μ, ‖corr n p‖ ^ 2 ≤ energy n p * M ^ 2 := by
    filter_upwards [hBound] with p hp
    calc
      _ ≤ energy n p * ‖read a p‖ ^ 2 :=
        cutoff_curl_wedge_energy K hν.ne' (nativeCutoffWidth K n) p (a p)
      _ ≤ _ := mul_le_mul_of_nonneg_left
        ((sq_le_sq₀ (norm_nonneg _) hM).mpr hp)
        (nativeEnergy_nonneg K (nativeCutoffWidth_pos K n) hν.ne' 1 (nativeCutoffWidth_small K n) p)
  have hCorr (n : ℕ) : MemLp (corr n) 2 μ := by
    have hEq : corr n = fun p => read (curl (cut n)) p - χ n p • read (curl a) p := by
      funext p
      rw [hCurl, add_sub_cancel_left]
    have hm : AEStronglyMeasurable (corr n) μ := by
      rw [hEq]
      exact (curl_read_continuous K hν.ne' (curl (cut n))).aestronglyMeasurable.sub
        ((hχ n).continuous.aestronglyMeasurable.smul hca.aestronglyMeasurable)
    apply (memLp_two_iff_integrable_sq_norm hm).mpr
    refine ((hEnergyInt n).mul_const (M ^ 2)).mono' (hm.norm.pow 2) ?_
    filter_upwards [hCorrBound n] with p hp
    simpa only [Real.norm_of_nonneg (sq_nonneg ‖corr n p‖)] using hp
  have hCorrEnergy (n : ℕ) :
      (∫ p, ‖corr n p‖ ^ 2 ∂μ) ≤ (∫ p, energy n p ∂μ) * M ^ 2 := by
    rw [← integral_mul_const]
    apply integral_mono_ae
      ((memLp_two_iff_integrable_sq_norm (hCorr n).aestronglyMeasurable).mp (hCorr n))
      ((hEnergyInt n).mul_const (M ^ 2))
      (hCorrBound n)
  have hEnergyLimit : Tendsto (fun n => (∫ p, energy n p ∂μ) * M ^ 2) atTop (𝓝 (0 : ℝ)) := by
    simpa only [Function.comp_def, zero_mul, energy] using
      ((nativeEnergy_tendsto_zero K hν 1).comp (nativeCutoffWidth_tendsto K)).mul_const (M ^ 2)
  let F (n : ℕ) := ∫ p, ⟪χ n p • read (curl a) p, read b p⟫_ℝ ∂μ
  let G (n : ℕ) := ∫ p, ⟪χ n p • read a p, read (curl b) p⟫_ℝ ∂μ
  let Q (n : ℕ) := ∫ p, ⟪corr n p, read b p⟫_ℝ ∂μ
  have hQ : Tendsto Q atTop (𝓝 0) :=
    pairing_vanishes_with_energy hb corr hCorr
      (squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) hCorrEnergy hEnergyLimit)
  have hF := cutoff_pairing K (ν : ℝ) hca hb
  have hG := cutoff_pairing K (ν : ℝ) ha hcb
  have hGreen (n : ℕ) : G n = F n + Q n := by
    have hCompact : HasCompactSupport (χ n) := by
      apply nativeCutoff_hasCompactSupport K (nativeCutoffWidth_pos K n)
      refine (Real.exp_le_exp.mpr ?_).trans
        (((nativeCutoffWidth_small K n).trans
          ((innerRadius_lt_outerRadius K).trans (outerRadius_lt_tubeRadius K))).le)
      linarith [nativeCutoffWidth_pos K n]
    have hCompactCut (i : Fin 3) : HasCompactSupport
        (fun p => cut n p (complementCoordinateFrame K 1 p (Pi.single i 1))) := by
      change HasCompactSupport (fun p => χ n p • a p (complementCoordinateFrame K 1 p (Pi.single i 1)))
      exact hCompact.smul_right
    have hNative :=
      (nativeConeCurlGreen_integral K hν 1 R.val R.property.1 R.property.2 (cut n) b hCompactCut).2.2
    have hInner (x y : ConeSmoothOneForm K HilbertSU2) (p : Complement K) :
        nativeConeOneFormInner K (ν : ℝ) 1 p (x p) (y p) = ⟪read x p, read y p⟫_ℝ := by
      rw [PiLp.inner_apply]
      rfl
    have hLeft : G n = ∫ p, nativeConeOneFormInner K (ν : ℝ) 1 p
        (cut n p) (curl b p) ∂μ := by
      apply integral_congr_ae
      refine Eventually.of_forall fun p => ?_
      change ⟪χ n p • read a p, read (curl b) p⟫_ℝ =
        nativeConeOneFormInner K (ν : ℝ) 1 p (cut n p) (curl b p)
      rw [hInner (cut n) (curl b), hRead]
    have hRight :
        (∫ p, nativeConeOneFormInner K (ν : ℝ) 1 p (b p) (curl (cut n) p) ∂μ) =
          F n + Q n := by
      change (∫ p, nativeConeOneFormInner K (ν : ℝ) 1 p (b p) (curl (cut n) p) ∂μ) =
        (∫ p, ⟪χ n p • read (curl a) p, read b p⟫_ℝ ∂μ) + ∫ p, ⟪corr n p, read b p⟫_ℝ ∂μ
      rw [← integral_add (integral_inner_facts (hF.1 n) hb).1 (integral_inner_facts (hCorr n) hb).1]
      apply integral_congr_ae
      refine Eventually.of_forall fun p => ?_
      change nativeConeOneFormInner K (ν : ℝ) 1 p (b p) (curl (cut n) p) =
        ⟪χ n p • read (curl a) p, read b p⟫_ℝ + ⟪corr n p, read b p⟫_ℝ
      rw [hInner b (curl (cut n)), real_inner_comm (read (curl (cut n)) p) (read b p),
        hCurl, inner_add_left]
    exact hLeft.trans (hNative.trans hRight)
  have hFlimit : Tendsto F atTop (𝓝 (∫ p, f p ∂μ)) := hF.2
  have hGlimit : Tendsto G atTop (𝓝 (∫ p, g p ∂μ)) := hG.2
  have hSum := hFlimit.add hQ
  rw [add_zero] at hSum
  refine ⟨(integral_inner_facts hca hb).1, (integral_inner_facts ha hcb).1, ?_⟩
  exact tendsto_nhds_unique (hSum.congr fun n => (hGreen n).symm) hGlimit

end KnotHolonomy.ProofExecution20261113.TheNativeCurlGreenPairingExtendsToOneBoundedDirectionAndTwoSquareIntegrableGraphs
