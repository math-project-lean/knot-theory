import KnotHolonomy.ProofExecution20261113.OriginalASDClosedReferenceHasTheActualAmbientCompactGreenEquation
import KnotHolonomy.ProofExecution20261113.OriginalASDActualWeightedInverseSuppliesItsFullAxisReferencePair
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularWeightSuppliesItsSamePositiveAxisLiftAndExactEndDrift
import KnotHolonomy.ProofExecution20261113.OriginalASDActualOpenEndsSupplyTheSameGlobalTimeAndProductCylinder
import KnotHolonomy.ProofExecution20261113.OriginalASDSameMovingFullAxisCutoffSuppliesEveryActualGreenTest
import KnotHolonomy.ProofExecution20261113.OriginalASDActualSmoothFullAxisTestsEnterTheCompactPhysicalStripCore
import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceScalarWeightHasItsActualReciprocalGreenAdjoint
import KnotHolonomy.ProofExecution20261113.OriginalASDArbitraryCenterAxisBodyHasItsActualHigherWindows
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularInverseHasItsSameShiftedHighSource
import KnotHolonomy.ProofExecution20261113.OriginalASDCompactBodyHighNativeReturn
import KnotHolonomy.ProofExecution20261113.OriginalASDActualFiniteBodyAtlasReturnsTheSameHighInverseBody
import KnotHolonomy.ProofExecution20261113.OriginalASDScalarHigherJetRestrictsToTheSameLowerPhysicalDomain
import KnotHolonomy.ProofExecution20261113.OriginalBothActualScalarEndsLiftTheirSameLowSolution
import KnotHolonomy.ProofExecution20261113.OriginalASDLinearRankZeroPhysicalRepresentativesFeedItsSameEndGraph
import KnotHolonomy.ProofExecution20261113.OriginalASDSmoothAdjointAdditionHasTheActualInducedConnection
import KnotHolonomy.ProofExecution20261113.OriginalASDEndSquareCutoffsHaveTheirSameFullAxisFirstAndSecondJets
import KnotHolonomy.ProofExecution20261113.OriginalASDActualExtendedScalarSolutionSatisfiesItsInhomogeneousRegularWeakForm
import KnotHolonomy.ProofExecution20261113.OriginalASDAtlasChartHasItsActualFiniteDeckAndAxisCenter
import KnotHolonomy.ProofExecution20261113.OriginalASDActualUniformizingCokernelChartHasItsMeasureAndDeckInputs
import KnotHolonomy.ProofExecution20261113.OriginalASDWeightedReferenceLaplacianHasItsLiteralFullCoverCoefficients
import KnotHolonomy.ProofExecution20261113.OriginalASDConeDensityPreservesTheActualDeckTestsAndOffAxisMeasure
import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceInhomogeneousWeakEquationEntersEveryActualFullAxisCover
import KnotHolonomy.ProofExecution20261113.OriginalASDExistingFullAxisPairHasItsSameShiftedPrimalEquation
import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceEquationReturnsTheSameOrderedJetsOnShrunkenPhysicalBalls
import KnotHolonomy.ProofExecution20261113.OriginalASDArbitraryCenterAxisBodyPhysicalCoefficients
import KnotHolonomy.ProofExecution20261113.OriginalASDClosedLowSolutionReadMatchesItsSamePhysicalCoverValue
import KnotHolonomy.ProofExecution20261113.OriginalASDHigherScalarTargetReadsTheSameLowForcingValue
import KnotHolonomy.ProofExecution20261113.OriginalASDFullAxisBodyBumpDescendsContinuouslyOnTheAmbient
import KnotHolonomy.ProofExecution20261113.OriginalASDLocalizedEquivariantHighSolutionReturnsItsActualNativePatch
import KnotHolonomy.ProofExecution20261113.OriginalASDActualRegularWeakSolutionGainsTwoOrdersOnItsSameChart
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularBodyBumpsHaveTheirActualAmbientAndFullAxisReads
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularHighNativeReturnHasTheSameNormalizedCutoff
import KnotHolonomy.ProofExecution20261113.OriginalASDCompletedRegularHighTargetHasItsSameOrdinaryJets
import KnotHolonomy.ProofExecution20261113.OriginalASDLocalBodyPlateausGiveTheActualFiniteNativeSquarePartition
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientCoverGeometry
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientNativeScalarSecondJet

/- B3136. Actual finite body and both ends. The physical slot equality is the only equation. -/
noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm KnotHolonomy.ProofExecution20261113 KnotHolonomy.Dots.Development.SingularAnalysis
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix.Norms.Elementwise InnerProductSpace
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
set_option pp.maxSteps 2200
set_option synthInstance.maxHeartbeats 560000

local instance (priority := high) actualGlobalLiftBorel
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk) :
    MeasurableSpace ↥G.complementOpen := borel (ASDGeometry.Complement G)
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.SphereIntegration
open OriginalASDSmoothPhysicalReadoutDeterminesAllItsActualJets
open scoped MatrixOrder
namespace KnotHolonomy.ProofExecution20261113.OriginalBothActualScalarEndsAndBodyReturnTheFullHighLift
universe u

open scoped Matrix
open OriginalASDScalarGreenExtendsAcrossItsActualAxisAndTimeCutoff
open private native_scalar_delta_agrees_on_smooth_tensor_germs integral_inner_toLp dense_closure_inclusion from KnotHolonomy.ProofExecution20261113.OriginalASDClosedReferenceHasTheActualAmbientCompactGreenEquation
open private abstract_cover_fields from KnotHolonomy.ProofExecution20261113.OriginalASDActualWeightedInverseSuppliesItsFullAxisReferencePair

set_option linter.unusedTactic false in
set_option linter.style.haveILetI false in
theorem full_ambient_green_of_the_same_core_reference :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega),
    S.GeometryConditions →
    KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S
      (fun _ : Bool => True) →
    let P := ASDGeometry.Complement S.completion;
    letI := S.completion.ambientCharts;
    letI := S.completion.ambientManifold;
    letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q;
    letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q;
    letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q;
    letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q;
    letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q;
    letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberCompleteSpace S.bundle q;
    letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
    letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
    letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
    letI := S.adjoint.fiberBundle;
    letI := S.adjoint.vectorBundle;
    letI := S.adjoint.smoothBundle;
    letI : MeasurableSpace P := borel P;
    let Adj := ASDAdjoint.AdjointModel;
    let AdjV := ASDAdjoint.Fiber S.bundle;
    let Tan := TangentSpace (𝓡 4) (M := P);
    let AdjMap := Adj →L[ℝ] Adj;
    let TanMap := Model 4 →L[ℝ] Model 4;
    let preferredAdj := fun a q : P =>
      ((trivializationAt Adj AdjV q).continuousLinearMapAt ℝ q).comp
        ((trivializationAt Adj AdjV a).symmL ℝ q);
    let fixedAdj := fun a q : P =>
      ((trivializationAt Adj AdjV a).continuousLinearMapAt ℝ q).comp
        ((trivializationAt Adj AdjV q).symmL ℝ q);
    let preferredTan := fun a q : P =>
      ((trivializationAt (Model 4) Tan q).continuousLinearMapAt ℝ q).comp
        ((trivializationAt (Model 4) Tan a).symmL ℝ q);
    let fixedTan := fun a q : P =>
      ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
        ((trivializationAt (Model 4) Tan q).symmL ℝ q);
      (∀ a : P,
        @Measurable P AdjMap (borel P) (borel AdjMap) (preferredAdj a) ∧
        @Measurable P AdjMap (borel P) (borel AdjMap) (fixedAdj a) ∧
        @Measurable P TanMap (borel P) (borel TanMap) (preferredTan a) ∧
        @Measurable P TanMap (borel P) (borel TanMap) (fixedTan a)) →
    let W := fun (degree k : ℕ) => ASDDomains.Sobolev S.bundle S.adjoint S.atlas
        S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint degree k;
    let Tensor := fun k : ℕ => ASDAdjoint.CovariantTensor S.bundle k;
    let Phys := fun (k j : ℕ) (φ : P → ℝ) (x : W k j) (c : Tensor k) =>
      ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint k j φ x c;
    let g := S.metricData.metric;
    let μ := S.measure;
    let Aref := S.reference.val.val;
    let Dref := S.nativeAdjoint;
    let φ := S.weight;
    let Core2 := ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas g μ Aref Dref 0 2;
    let Jet0 := ASDDomains.JetSpace μ 0 0;
    let Native0 := ASDDomains.SobolevJetSet S.bundle S.adjoint S.atlas g μ Aref Dref 0 0;
    let Δref := scalarNativeDeltaCore S.bundle S.adjoint g Aref Dref;
    let co := fun (T : Tensor 0) (p : P) =>
      CFCMetricReadout.originalTensorReadout (V := AdjV) (p := 0)
        Adj g p ASDDomains.coefficientBasis (T p);
    let adjTest := fun (v : Tensor 0) (p : P) =>
      φ p • Δref (fun q => (φ q)⁻¹ • v q) p;
    ∀ (X : Submodule ℝ (ASDDomains.JetSpace μ 0 2)) (Y : Submodule ℝ Jet0)
      (encX : X ≃ₜ W 0 2),
    let liftCore := fun (b : Core2) =>
      encX.symm (ASDDomains.ofCore S.bundle S.adjoint S.atlas g μ Aref Dref 0 2 b);
    ∀ Nref : X →L[ℝ] Y,
      (∀ b : Core2, ∃ v : ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas g μ Aref Dref 0 0,
        v.val.val = (fun q : P => (φ q)⁻¹ • Δref (fun p => φ p • b.val.val p) q) ∧
        (Nref (liftCore b)).val = ASDDomains.jetMap S.bundle S.adjoint S.atlas g μ Aref Dref 0 0 v) →
    ∀ (a : Core2) (Kc : Set (Completion.Ambient disk)),
      IsCompact Kc → (∀ q : P, q.val ∉ Kc → a.val.val q = 0) →
      let ξ : Tensor 0 := fun p : P => (φ p)^2 • a.val.val p;
      MemLp (co ξ) 2 μ ∧ MemLp (co (adjTest ξ)) 2 μ ∧
      ∀ x : X,
        (∫ p : P, inner ℝ ((encX x).val.ofLp 0 p) (co (adjTest ξ) p) ∂μ) =
          ∫ p : P, inner ℝ ((Nref x).val.ofLp 0 p) (co ξ p) ∂μ := by
  classical
  intro K disk ν omega S hGeom hRegular P
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace P := borel P
  letI := S.completion.ambientT2
  letI := S.completion.ambientSecondCountable
  letI : BorelSpace P := ⟨rfl⟩
  intro Adj AdjV Tan AdjMap TanMap preferredAdj fixedAdj preferredTan fixedTan hFrames
    W Tensor Phys g μ Aref Dref φ Core2 Jet0 Native0 Δref co adjTest
    X Y encX liftCore Nref hNref a Kc hKc haZero ξ
  let Z := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 0
  let Jt (T : Tensor 0) (k : ℕ) :=
    CovariantSobolev.weightedJet Adj g Dref.val ASDDomains.coefficientBasis (fun _ => 1) T k
  obtain ⟨_, hWeightSmooth, hPositive, hWeightLift⟩ :=
    OriginalASDRegularWeightSuppliesItsSamePositiveAxisLiftAndExactEndDrift.the_original_regular_weight_has_the_same_positive_full_axis_lift_and_signed_end_jets
      S hGeom (fun _ : Bool => True) hRegular
  have hΦ (p : P) : φ p ≠ 0 := (hPositive p).1.ne'
  have hΦMeas : Measurable φ := hWeightSmooth.continuous.measurable
  have hcoScale (w : P → ℝ) (b : Tensor 0) (p : P) :
      co (fun q => w q • b q) p = w p • co b p :=
    (CFCMetricReadout.originalTensorReadout (V := AdjV) (p := 0)
      Adj g p ASDDomains.coefficientBasis).map_smul (w p) (b p)
  have hcoZero (b : Tensor 0) : Jt b 0 = co b := by
    funext p
    have hJ : CovariantSobolev.jetAt Adj g Dref.val b 0 p = fun x => b p x := by
      funext x
      simp only [CovariantSobolev.jetAt, CovariantSobolev.iteratedCovariantJet,
        FiberBundle.extend_apply_self]
    change Jt b 0 p = co b p
    rw [show Jt b 0 p = _ from
      LiteralJetReadout.weightedJet_eq_smul_originalTensorReadout Adj g Dref.val
        ASDDomains.coefficientBasis (fun _ => 1) b 0 p (b p) hJ]
    exact one_smul ℝ _
  have hScale (f : P → Z) (hf : MemLp f 2 μ) : MemLp (fun p => φ p • f p) 2 μ := by
    apply hf.of_le (hΦMeas.aestronglyMeasurable.smul hf.aestronglyMeasurable)
    exact ae_of_all μ fun p => by
      change ‖φ p • f p‖ ≤ ‖f p‖
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hPositive p).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (hPositive p).2
  have hScaleCo (b : Tensor 0) (hb : MemLp (co b) 2 μ) :
      MemLp (co (fun q => φ q • b q)) 2 μ :=
    MemLp.ae_eq (ae_of_all μ fun p => (hcoScale φ b p).symm) (hScale _ hb)
  have hCoreZero (b : Core2) : MemLp (co b.val.val) 2 μ := by
    have hb : MemLp (Jt b.val.val 0) 2 μ := b.val.property.2 (0 : Fin 3)
    rwa [hcoZero] at hb
  let φb (b : Tensor 0) : Tensor 0 := fun q => φ q • b q
  have hNormCore (b : Core2) :
      (fun p : P => (Nref (liftCore b)).val.ofLp 0 p) =ᵐ[μ]
        fun p => (φ p)⁻¹ • co (Δref (φb b.val.val)) p := by
    obtain ⟨v,hv,hNv⟩ := hNref b
    rw [hNv]
    refine (v.val.property.2 (0 : Fin 1)).coeFn_toLp.trans ?_
    change (Jt v.val.val 0) =ᵐ[μ] _
    rw [hcoZero,hv]
    exact ae_of_all μ fun p => hcoScale (fun q => (φ q)⁻¹) (Δref (φb b.val.val)) p
  have hDeltaMem (b : Core2) : MemLp (co (Δref (φb b.val.val))) 2 μ := by
    refine MemLp.ae_eq ?_ (hScale _ (Lp.memLp ((Nref (liftCore b)).val.ofLp 0)))
    filter_upwards [hNormCore b] with p hp
    change φ p • (Nref (liftCore b)).val.ofLp 0 p = co (Δref (φb b.val.val)) p
    rw [hp, smul_smul, mul_inv_cancel₀ (hΦ p), one_smul]
  have hReciprocal : (fun q => (φ q)⁻¹ • ξ q) = φb a.val.val := by
    funext q
    change (φ q)⁻¹ • ((φ q) ^ 2 • a.val.val q) = φ q • a.val.val q
    rw [smul_smul, pow_two, ← mul_assoc, inv_mul_cancel₀ (hΦ q), one_mul]
  have hξMem : MemLp (co ξ) 2 μ := by
    simpa only [ξ, φb, pow_two, mul_smul] using hScaleCo (φb a.val.val) (hScaleCo a.val.val (hCoreZero a))
  have hAdjMem : MemLp (co (adjTest ξ)) 2 μ := by
    change MemLp (co (fun p => φ p • Δref (fun q => (φ q)⁻¹ • ξ q) p)) 2 μ
    rw [hReciprocal]
    exact hScaleCo _ (hDeltaMem a)
  refine ⟨hξMem, hAdjMem, ?_⟩
  run_tac liftM (recordBoundary "TEST_AND_ADJOINT_GLOBAL_L2")
  let H := OriginalASDLinearizationToNativeFredholm.actualCompletedHeight disk
  have hH : Continuous H :=
    OriginalASDLinearizationToNativeFredholm.actualCompletedHeight_continuous disk
  obtain ⟨region, readTime, _anchor, _hregionEq, hdisj, hopen, hregion, _htimeEq,
      _htimeMeas, htime, _⟩ :=
    OriginalASDActualOpenEndsSupplyTheSameGlobalTimeAndProductCylinder.the_original_two_open_ends_supply_the_literal_region_time_origins_and_product_measure
      S hGeom
  obtain ⟨Λ, _hAnchor, hΛ, hcutoffs⟩ :=
    OriginalASDSameMovingFullAxisCutoffSuppliesEveryActualGreenTest.the_same_original_moving_two_end_cutoff_has_compact_full_cover_green_data
      S (fun p => (hFrames p).2.2.2) hGeom region readTime hopen hdisj hregion htime
  dsimp only at hcutoffs
  obtain ⟨_, _, _, _, hχData, _⟩ := hcutoffs
  obtain ⟨upper, hUpper⟩ := hKc.bddAbove_image hH.continuousOn
  obtain ⟨n, hn⟩ := exists_nat_gt upper
  let threshold : ℝ := 3 + (n : ℝ)
  have hθ : 1 < threshold := by
    dsimp [threshold]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  let χA : Completion.Ambient disk → ℝ := fun y => 1 - Λ false threshold y - Λ true threshold y
  let χ : P → ℝ := fun p => χA p.val
  obtain ⟨hχSmoothA, hχCompact, hχLifts, _, _⟩ := hχData n
  have hχSmooth : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ χ :=
    hχSmoothA.comp (contMDiff_subtype_val (I := 𝓡 4) (U := S.completion.complementOpen))
  have hχOn (x : Completion.Ambient disk) (hx : H x < threshold) : χA x = 1 := by
    have hzero (e : Bool) : Λ e threshold x = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro hmem
      obtain ⟨z, hz, hxz⟩ := (hΛ e threshold hθ).2.2 hmem
      have hzH : H (ASDGeometry.openEndMap (d := disk) e z) = z.2.val :=
        OriginalASDLinearizationToNativeFredholm.actualCompletedHeight_openEnd disk e z
      change ASDGeometry.openEndMap (d := disk) e z = x at hxz
      rw [hxz] at hzH
      exact (not_le_of_gt hx) (hz.trans_eq hzH.symm)
    simp only [χA, hzero, sub_zero]
  have hχNear (p : P) (hp : p.val ∈ Kc) : χ =ᶠ[𝓝 p] (fun _ => 1) := by
    have hpH : H p.val ≤ upper := hUpper (mem_image_of_mem H hp)
    have hpθ : H p.val < threshold := by dsimp [threshold]; linarith
    have hopen : IsOpen {q : P | H q.val < threshold} :=
      isOpen_lt (hH.comp continuous_subtype_val) continuous_const
    filter_upwards [hopen.mem_nhds hpθ] with q hq
    exact hχOn q.val hq
  let ScalarLift (w : P → ℝ) : Prop :=
    ∀ s : Completion.Surface disk,
      let C := S.atlas.charts s
      let U := ASDGeometry.uniformizingSource S.completion ν C.chart
      ∃ f : Model 4 → ℝ, ContDiffOn ℝ ∞ f U ∧
        (∀ z : ASDAdjoint.OffAxisSource (G := S.completion) ν C.chart,
          f z.val = w (ASDAdjoint.coverPoint ν C.chart z)) ∧
        ∀ j : ℤ, ∀ z ∈ U, f (ASDAdjoint.deckCoordinates ν j z) = f z
  have hφLift : ScalarLift φ := by
    intro s C U
    obtain ⟨w, hw, hRead, hDeck, _, _, _⟩ := hWeightLift s
    exact ⟨w, hw, hRead, hDeck⟩
  have hχLift : ScalarLift χ := by
    intro s C U
    let F := ASDGeometry.uniformizingMap S.completion ν C.chart
    obtain ⟨hl, hd⟩ := hχLifts s
    exact ⟨χA ∘ F, hl, fun _ => rfl, fun j _ hz => hd j hz⟩
  have hsmul (w : P → ℝ) (T : Tensor 0) (hw : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ w)
      (hwL : ScalarLift w) (hT : CovariantSobolev.SmoothTensor Adj T)
      (hTL : ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas 0 T) :
      CovariantSobolev.SmoothTensor Adj (fun p => w p • T p) ∧
        ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas 0 (fun p => w p • T p) := by
    constructor
    · exact original_smooth_scalar_mul_tensor S.bundle S.adjoint w hw 0 T hT
    · intro s
      let C := S.atlas.charts s
      obtain ⟨η, hη, hηRead, hηDeck⟩ := hTL s
      obtain ⟨f, hf, hfRead, hfDeck⟩ := hwL s
      refine ⟨fun x => f x • η x, hf.smul hη, ?_, ?_⟩
      · intro z y
        let q := ASDAdjoint.coverPoint ν C.chart z
        change f z.val • η z.val y = C.fiberIsometry z
          (w q • T q (fun i => ASDAdjoint.coverTangent ν C.chart z (y i)))
        rw [map_smul, hηRead z y, hfRead z]
      · intro j z hz y
        change f (ASDAdjoint.deckCoordinates ν j z) •
          η (ASDAdjoint.deckCoordinates ν j z)
            (fun i => fderiv ℝ (ASDAdjoint.deckCoordinates ν j) z (y i)) =
          C.isotropy j (f z • η z y)
        rw [map_smul, hfDeck j z hz, hηDeck j z hz y]
  have hmakeCore :=
    OriginalASDActualSmoothFullAxisTestsEnterTheCompactPhysicalStripCore.the_same_full_axis_ambient_compact_scalar_is_an_actual_core_value
      S hGeom (fun p => (hFrames p).1) (fun p => (hFrames p).2.2.2)
  have hφCore (b : Core2) (C : Set (Completion.Ambient disk)) (hC : IsCompact C)
      (hb : ∀ p : P, p.val ∉ C → b.val.val p = 0) :
      ∃ c : Core2, c.val.val = φb b.val.val := by
    obtain ⟨hs, ho⟩ := hsmul φ b.val.val hWeightSmooth hφLift b.val.property.1 b.property
    refine hmakeCore (φb b.val.val) C hC ?_ hs ho
    intro p hp
    change φ p • b.val.val p = 0
    rw [hb p hp, smul_zero]
  have hχCore (b : Core2) :
      ∃ c : Core2, c.val.val = fun p => χ p • b.val.val p := by
    obtain ⟨hs, ho⟩ := hsmul χ b.val.val hχSmooth hχLift b.val.property.1 b.property
    refine hmakeCore (fun p => χ p • b.val.val p) (tsupport χA) hχCompact ?_ hs ho
    intro p hp
    have hz : χ p = 0 := image_eq_zero_of_notMem_tsupport (f := χA) hp
    rw [hz, zero_smul]
  run_tac liftM (recordBoundary "AMBIENT_COMPACT_CUTOFF_AND_ORBIFOLD_CORE")
  let Core1 := ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas g μ Aref Dref 0 1
  let lower (b : Core2) : Core1 :=
    ⟨⟨b.val.val, b.val.property.1,
        fun i => b.val.property.2 (Fin.castLE (by decide : 2 ≤ 3) i)⟩, b.property⟩
  let grad (b : Tensor 0) (p : P) :=
    originalScalarGradientCoefficientIsometry ASDDomains.coefficientDimension (Jt b 1 p)
  have hgrad (b : Core2) : MemLp (grad b.val.val) 2 μ := by
    let I := originalScalarGradientCoefficientIsometry ASDDomains.coefficientDimension
    have hb : MemLp (Jt b.val.val 1) 2 μ := b.val.property.2 (1 : Fin 3)
    apply hb.of_le (I.continuous.comp_aestronglyMeasurable hb.aestronglyMeasurable)
    exact ae_of_all μ fun p => (I.norm_map (Jt b.val.val 1 p)).le
  have hcompact (T : Tensor 0) (C : Set (Completion.Ambient disk)) (hC : IsCompact C)
      (hT : ∀ p : P, p.val ∉ C → T p = 0) :
      IsCompact (closure ((Subtype.val : P → Completion.Ambient disk) '' {p : P | T p 0 ≠ 0})) := by
    apply hC.of_isClosed_subset isClosed_closure
    apply closure_minimal _ hC.isClosed
    rintro _ ⟨p, hp, rfl⟩
    by_contra h
    exact hp (by rw [hT p h]; rfl)
  obtain ⟨ap, hap⟩ := hφCore a Kc hKc haZero
  have hapZero (p : P) (hp : p.val ∉ Kc) : ap.val.val p = 0 := by
    rw [hap]
    change φ p • a.val.val p = 0
    rw [haZero p hp, smul_zero]
  have hξzero (p : P) (hp : p.val ∉ Kc) : ξ p = 0 := by
    change (φ p)^2 • a.val.val p = 0
    rw [haZero p hp, smul_zero]
  have hΔzero (p : P) : Δref (0 : Tensor 0) p 0 = 0 := by
    change -(∑ i : Fin 4, ∑ j : Fin 4, (CovariantSobolev.metricGram g p)⁻¹ i j •
      CovariantSobolev.jetAt Adj g Dref.val (0 : Tensor 0) 2 p
        ![CovariantSobolev.tangentFrame p i, CovariantSobolev.tangentFrame p j]) = 0
    simp only [CovariantSobolev.jetAt_zero, smul_zero, Finset.sum_const_zero, neg_zero]
  have hΔaZero (p : P) (hp : p.val ∉ Kc) : Δref (φb a.val.val) p 0 = 0 := by
    have hClosed : IsClosed ((Subtype.val : P → Completion.Ambient disk) ⁻¹' Kc) :=
      hKc.isClosed.preimage continuous_subtype_val
    have hGerm : ∀ᶠ q in 𝓝 p, ap.val.val q = (0 : Tensor 0) q := by
      filter_upwards [hClosed.isOpen_compl.eventually_mem hp] with q hq
      exact hapZero q hq
    rw [← hap]
    exact (native_scalar_delta_agrees_on_smooth_tensor_germs S.bundle S.adjoint g Aref Dref
      ap.val.val 0 ap.val.property.1 (CovariantSobolev.SmoothTensor_zero Adj 0) p hGerm).trans
      (hΔzero p)
  have hValInner (T U : Tensor 0) (p : P) :
      inner ℝ (co T p) (co U p) = inner ℝ (T p 0) (U p 0) := by
    let I := CFCMetricReadout.originalFiberIsometry (V := AdjV) Adj p ASDDomains.coefficientBasis
    calc
      _ = inner ℝ (I (T p 0)) (I (U p 0)) := by
        rw [PiLp.inner_apply, PiLp.inner_apply, Fintype.sum_prod_type, Fintype.sum_unique]
        apply Finset.sum_congr rfl
        intro i _
        apply congrArg₂ (inner ℝ)
        all_goals
          change CovariantSobolev.metricFiberCoefficient Adj (V := AdjV)
              ASDDomains.coefficientBasis p (_ : AdjV p) i =
            CovariantSobolev.metricFiberCoefficient Adj (V := AdjV)
              ASDDomains.coefficientBasis p (_ : AdjV p) i
          apply congrArg (fun v : AdjV p => CovariantSobolev.metricFiberCoefficient Adj
            ASDDomains.coefficientBasis p v i)
          apply congrArg
          exact Subsingleton.elim _ _
      _ = _ := I.inner_map_map _ _
  let ofCore := ASDDomains.ofCore S.bundle S.adjoint S.atlas g μ Aref Dref 0 2
  let zeroX (x : X) : Lp Z 2 μ := (encX x).val.ofLp 0
  let zeroY (y : Y) : Lp Z 2 μ := y.val.ofLp 0
  have hReadCore (b : Core2) :
      (fun p : P => zeroX (liftCore b) p) =ᵐ[μ] co b.val.val := by
    change (fun p : P => ((encX (encX.symm (ofCore b))).val.ofLp 0) p) =ᵐ[μ] _
    rw [encX.apply_symm_apply]
    exact (b.val.property.2 (0 : Fin 3)).coeFn_toLp.trans
      (ae_of_all μ (congrFun (hcoZero b.val.val)))
  have hCoreGreen (b : Core2) :
      (∫ p : P, inner ℝ (zeroX (liftCore b) p) (co (adjTest ξ) p) ∂μ) =
        ∫ p : P, inner ℝ (zeroY (Nref (liftCore b)) p) (co ξ p) ∂μ := by
    obtain ⟨bc, hbc⟩ := hχCore b
    have hbcZero (p : P) (hp : p.val ∉ tsupport χA) : bc.val.val p = 0 := by
      rw [hbc]
      change χ p • b.val.val p = 0
      rw [show χ p = 0 from image_eq_zero_of_notMem_tsupport (f := χA) hp, zero_smul]
    obtain ⟨bp, hbp⟩ := hφCore bc (tsupport χA) hχCompact hbcZero
    have hbpZero (p : P) (hp : p.val ∉ tsupport χA) : bp.val.val p = 0 := by
      rw [hbp]
      change φ p • bc.val.val p = 0
      rw [hbcZero p hp, smul_zero]
    have hCutNear (p : P) (hp : p.val ∈ Kc) : ∀ᶠ q in 𝓝 p, bc.val.val q = b.val.val q := by
      filter_upwards [hχNear p hp] with q hq
      change χ q = 1 at hq
      rw [hbc]
      change χ q • b.val.val q = b.val.val q
      rw [hq, one_smul]
    have hΔeq (p : P) (hp : p.val ∈ Kc) :
        Δref (φb bc.val.val) p 0 = Δref (φb b.val.val) p 0 := by
      apply native_scalar_delta_agrees_on_smooth_tensor_germs S.bundle S.adjoint g Aref Dref
        (φb bc.val.val) (φb b.val.val)
        (hbp ▸ bp.val.property.1)
        (original_smooth_scalar_mul_tensor S.bundle S.adjoint φ hWeightSmooth 0 b.val.val b.val.property.1)
        p
      filter_upwards [hCutNear p hp] with q hq
      exact congrArg (fun v => φ q • v) hq
    have hΔbp : MemLp (Jt (Δref bp.val.val) 0) 2 μ := by
      rw [hbp, hcoZero]
      exact hDeltaMem bc
    have hΔap : MemLp (Jt (Δref ap.val.val) 0) 2 μ := by
      rw [hap, hcoZero]
      exact hDeltaMem a
    have hGreen := OriginalASDReferenceScalarWeightHasItsActualReciprocalGreenAdjoint.the_actual_weighted_reference_operator_and_reciprocal_weight_have_their_same_volume_green_identity
      S (fun p => (hFrames p).2.2.2) hGeom bc.val.val ξ (lower bp) (lower ap)
        hbp (hap.trans hReciprocal.symm)
        (hcompact bp.val.val (tsupport χA) hχCompact hbpZero)
        (hcompact ap.val.val Kc hKc hapZero)
        (hΔbp.mono_measure Measure.restrict_le_self)
        ((hgrad bp).mono_measure Measure.restrict_le_self)
        (hΔap.mono_measure Measure.restrict_le_self)
        ((hgrad ap).mono_measure Measure.restrict_le_self)
    have hPair :
        (∫ p : P, inner ℝ ((φ p)⁻¹ • Δref (φb bc.val.val) p 0) (ξ p 0) ∂μ) =
          ∫ p : P, inner ℝ (bc.val.val p 0) (φ p • Δref (φb a.val.val) p 0) ∂μ := by
      have h := hGreen.2.2
      change (∫ p : P, inner ℝ ((φ p)⁻¹ • Δref (φb bc.val.val) p 0) (ξ p 0) ∂μ) =
        ∫ p : P, inner ℝ (bc.val.val p 0)
          (φ p • Δref (fun q => (φ q)⁻¹ • ξ q) p 0) ∂μ at h
      rwa [hReciprocal] at h
    calc
      _ = ∫ p : P, inner ℝ (co b.val.val p) (co (adjTest ξ) p) ∂μ := by
        apply integral_congr_ae
        filter_upwards [hReadCore b] with p hp
        exact congrArg (fun z : Z => inner ℝ z (co (adjTest ξ) p)) hp
      _ = ∫ p : P, inner ℝ (b.val.val p 0) (φ p • Δref (φb a.val.val) p 0) ∂μ := by
        apply integral_congr_ae
        exact ae_of_all μ fun p => by
          dsimp only
          rw [hValInner]
          change inner ℝ (b.val.val p 0) (φ p • Δref (fun q => (φ q)⁻¹ • ξ q) p 0) = _
          rw [hReciprocal]
      _ = ∫ p : P, inner ℝ (bc.val.val p 0) (φ p • Δref (φb a.val.val) p 0) ∂μ := by
        apply integral_congr_ae
        exact ae_of_all μ fun p => by
          dsimp only
          by_cases hp : p.val ∈ Kc
          · rw [(hCutNear p hp).self_of_nhds]
          · rw [hΔaZero p hp, smul_zero, inner_zero_right, inner_zero_right]
      _ = ∫ p : P, inner ℝ ((φ p)⁻¹ • Δref (φb bc.val.val) p 0) (ξ p 0) ∂μ := hPair.symm
      _ = ∫ p : P, inner ℝ ((φ p)⁻¹ • Δref (φb b.val.val) p 0) (ξ p 0) ∂μ := by
        apply integral_congr_ae
        exact ae_of_all μ fun p => by
          dsimp only
          by_cases hp : p.val ∈ Kc
          · rw [hΔeq p hp]
          · rw [hξzero p hp]
            simp
      _ = ∫ p : P, inner ℝ ((φ p)⁻¹ • co (Δref (φb b.val.val)) p) (co ξ p) ∂μ := by
        apply integral_congr_ae
        exact ae_of_all μ fun p => by
          dsimp only
          rw [real_inner_smul_left, real_inner_smul_left, hValInner]
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [hNormCore b] with p hp
        exact (congrArg (fun z : Z => inner ℝ z (co ξ p)) hp).symm
  run_tac liftM (recordBoundary "GREEN_ON_ACTUAL_SMOOTH_CORE")
  have hcX : Continuous zeroX :=
    (PiLp.continuous_apply 2 _ (0 : Fin 3)).comp (continuous_subtype_val.comp encX.continuous)
  have hcY : Continuous zeroY :=
    (PiLp.continuous_apply 2 _ (0 : Fin 1)).comp continuous_subtype_val
  have hDenseSob : DenseRange ofCore :=
    dense_closure_inclusion (ASDDomains.jetMap S.bundle S.adjoint S.atlas g μ Aref Dref 0 2)
  have hDenseX : DenseRange liftCore :=
    encX.symm.surjective.denseRange.comp hDenseSob encX.symm.continuous
  intro x
  change (∫ p : P, inner ℝ (zeroX x p) (co (adjTest ξ) p) ∂μ) =
    ∫ p : P, inner ℝ (zeroY (Nref x) p) (co ξ p) ∂μ
  rw [← integral_inner_toLp _ hAdjMem, ← integral_inner_toLp _ hξMem]
  refine hDenseX.induction_on (p := fun y =>
    inner ℝ (zeroX y) (hAdjMem.toLp _) =
      inner ℝ (zeroY (Nref y)) (hξMem.toLp _)) x ?_ ?_
  · exact isClosed_eq (hcX.inner continuous_const)
      ((hcY.comp Nref.continuous).inner continuous_const)
  · intro b
    rw [integral_inner_toLp _ hAdjMem, integral_inner_toLp _ hξMem]
    exact hCoreGreen b

open private arbitrary_center_ball_has_centered_box from KnotHolonomy.ProofExecution20261113.OriginalASDArbitraryCenterAxisBodyHasItsActualHigherWindows
open private KnotHolonomy.ProofExecution20261113.OriginalASDArbitraryCenterAxisBodyHasItsActualHigherWindows.PhysicalForcingStep.off_axis_read_measure from KnotHolonomy.ProofExecution20261113.OriginalASDArbitraryCenterAxisBodyHasItsActualHigherWindows
open private KnotHolonomy.ProofExecution20261113.OriginalASDArbitraryCenterAxisBodyHasItsActualHigherWindows.PhysicalForcingStep.ae_of_conull_inclusion from KnotHolonomy.ProofExecution20261113.OriginalASDArbitraryCenterAxisBodyHasItsActualHigherWindows
open private KnotHolonomy.ProofExecution20261113.OriginalASDArbitraryCenterAxisBodyHasItsActualHigherWindows.PhysicalReferenceForcing.same_weak_right_hand_side from KnotHolonomy.ProofExecution20261113.OriginalASDArbitraryCenterAxisBodyHasItsActualHigherWindows
open private affine_weak_transport reindex_weak from KnotHolonomy.ProofExecution20261113.OriginalASDRegularInverseHasItsSameShiftedHighSource
open private radial_plateau compact_affine_cutoff from KnotHolonomy.ProofExecution20261113.OriginalASDCompactBodyHighNativeReturn
open private coe_jet_sum from KnotHolonomy.ProofExecution20261113.OriginalASDActualFiniteBodyAtlasReturnsTheSameHighInverseBody

def ExpectedActualFullHighLift : Prop :=
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := S.adjoint.fiberBundle;
  letI := S.adjoint.vectorBundle;
  letI := S.adjoint.smoothBundle;
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q;
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q;
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q;
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q;
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q;
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q;
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : MeasurableSpace P := borel P;
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let Aref := S.reference.val.val;
  let Dref := S.nativeAdjoint;
  let μ := S.measure;
  let ad := ASDAdjoint.AdjointModel;
  let endMap := fun e : Bool => ASDGeometry.openEndMap (d := disk) e;
  S.GeometryConditions →
  0 < ν →
  let reducible : Bool → Prop := fun _ => True;
    KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S reducible →
  let Adj := ASDAdjoint.AdjointModel;
  let AdjV := ASDAdjoint.Fiber S.bundle;
  let Tan := TangentSpace (𝓡 4) (M := P);
  let AdjMap := Adj →L[ℝ] Adj;
  let TanMap := Model 4 →L[ℝ] Model 4;
  let preferredAdj := fun a q : P =>
    ((trivializationAt Adj AdjV q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt Adj AdjV a).symmL ℝ q);
  let fixedAdj := fun a q : P =>
    ((trivializationAt Adj AdjV a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt Adj AdjV q).symmL ℝ q);
  let preferredTan := fun a q : P =>
    ((trivializationAt (Model 4) Tan q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) Tan a).symmL ℝ q);
  let fixedTan := fun a q : P =>
    ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) Tan q).symmL ℝ q);
    (∀ a : P,
      @Measurable P AdjMap (borel P) (borel AdjMap) (preferredAdj a) ∧
      @Measurable P AdjMap (borel P) (borel AdjMap) (fixedAdj a) ∧
      @Measurable P TanMap (borel P) (borel TanMap) (preferredTan a) ∧
      @Measurable P TanMap (borel P) (borel TanMap) (fixedTan a)) →
      let Z := CovariantSobolev.JetValue (n := 4)
        (r := ASDDomains.coefficientDimension) 0 0;
      let b := ASDDomains.coefficientBasis;
      let Tensor := ASDAdjoint.CovariantTensor E 0;
      let native0 := fun (T : Tensor) (q : P) =>
        CFCMetricReadout.originalTensorReadout (V := AdjV) (p := 0) ad g q b (T q);
      let Jet := ASDDomains.JetSpace μ 0;
      let Native := ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref 0;
      let Core2 := ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 0 2;
      let jet2 := ASDDomains.jetMap E J S.atlas g μ Aref Dref 0 2;
      let Δref := scalarNativeDeltaCore E J g Aref Dref;
      let φ := S.weight;
  let s := S.order;
  let k := s+1;
  let h := s-1;
  let M := Completion.Ambient disk;
  let cyl := UnitS3 × Completion.PositiveTime;
  ∀ (XA : Submodule ℝ (ASDDomains.JetSpace μ 1 s)),
    (XA : Set (ASDDomains.JetSpace μ 1 s)) =
      ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref 1 s →
  ∀ (Xs : (j : ℕ) → Submodule ℝ (Jet j)), (∀ j, (Xs j : Set (Jet j)) = Native j) →
  let X := Xs 2;
  let Y := Xs 0;
  let zeroY := fun (y : Y) => y.val.ofLp 0;
  ∀ (β : ASDAdjoint.CovariantTensor E 1),
  let A := ASDAdjoint.addToConnection E Aref β;
  ∀ (DA : ASDAdjoint.NativeAdjointConnection E J A)
    (aH : ASDDomains.Sobolev E J S.atlas g μ Aref Dref 1 S.order),
  ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 S.order φ aH β →
  let Δ := scalarNativeDeltaCore E J g A DA;
  ∀ L : X →L[ℝ] Y,
    (∀ (a : Core2) (x : X), x.val = jet2 a → ∀ᵐ q : P ∂μ,
      zeroY (L x) q = (φ q)⁻¹ • native0 (Δ (fun p => φ p • a.val.val p)) q) →
  ∃ loX : Xs k →L[ℝ] X,
    (∀ v, (loX v).val.ofLp 0 = v.val.ofLp 0) ∧
    (∃ hk : 2 ≤ k, ∀ v : Xs k, ∀ j : Fin 3,
      (loX v).val.ofLp j = v.val.ofLp (Fin.castLE (Nat.succ_le_succ hk) j)) ∧
    Function.Injective loX ∧
    (∀ loX' : Xs k →L[ℝ] X, (∀ v, (loX' v).val.ofLp 0 = v.val.ofLp 0) → loX' = loX) ∧
    ∀ (x : X) (y : Xs h), (L x).val.ofLp 0 = y.val.ofLp 0 →
      ∃! xHi : Xs k, loX xHi = x

theorem the_same_two_reducible_ends_and_body_give_the_actual_full_high_scalar_lift : ExpectedActualFullHighLift.{u} := by
  classical
  intro K disk ν omega S G P
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : MeasurableSpace P := borel P
  intro E J g Aref Dref μ ad endMap hGeom hν reducible hRegular
    Adj AdjV Tan AdjMap TanMap preferredAdj fixedAdj preferredTan fixedTan hFrames
  letI : BorelSpace P := ⟨rfl⟩
  intro Z b Tensor native0 Jet Native Core2 jet2 Δref φ s k h M cyl XA hXA Xs hXs X Y
    zeroY β A DA aH hAW Δ L hL
  have hX : (X : Set (Jet 2)) = Native 2 := hXs 2
  have hY : (Y : Set (Jet 0)) = Native 0 := hXs 0
  have hOrder : 4 ≤ S.order := hGeom.order_admissible
  have hk : 2 ≤ k := by unfold k s; omega
  obtain ⟨restrict,hrestrict,hinj,_⟩ :=
    OriginalASDScalarHigherJetRestrictsToTheSameLowerPhysicalDomain.the_same_original_completed_scalar_jet_has_a_bounded_faithful_order_restriction
      S hGeom Xs hXs
  have hfaith (x z : X) (hzero : x.val.ofLp 0 = z.val.ofLp 0) : x = z := by
    apply hinj 0 2 (Nat.zero_le 2)
    apply Subtype.ext
    apply PiLp.ext
    intro i
    rw [Fin.eq_zero i,hrestrict,hrestrict]
    exact hzero
  let loX := restrict 2 k hk
  have hlo (z : Xs k) : (loX z).val.ofLp 0 = z.val.ofLp 0 :=
    hrestrict 2 k hk z 0
  refine ⟨loX, hlo, ⟨hk, hrestrict 2 k hk⟩, hinj 2 k hk, ?_, ?_⟩
  · intro loX' hX'
    ext v : 1
    exact hfaith _ _ ((hX' v).trans (hlo v).symm)
  intro x y hxy
  have hEndA := KnotHolonomy.ProofExecution20261113.OriginalBothActualScalarEndsLiftTheirSameLowSolution.the_same_low_solution_has_both_actual_high_end_weighted_pieces
      S hGeom hν hRegular hFrames XA hXA Xs hXs β DA aH hAW L hL
  refine Exists.elim hEndA ?_
  intro N₀ hEndB
  refine Exists.elim hEndB ?_
  intro Kc hEndC
  have hCoreN := hEndC.2.2.1
  have hWeakN := hEndC.2.2.2.2.1
  refine Exists.elim hEndC.2.2.2.2.2 ?_
  intro ends hEndD
  refine Exists.elim hEndD ?_
  intro bodyWeight hEndE
  have hAt := hEndE.2.2.2.1
  have hOff := hEndE.2.2.2.2.1
  have hsq := hEndE.2.2.2.2.2.1
  obtain ⟨v, hEach, hSum⟩ := hEndE.2.2.2.2.2.2 x y hxy
  suffices hBody : ∃ body : Xs k, (fun q : P => body.val.ofLp 0 q) =ᵐ[μ]
      fun q => bodyWeight q.val ^ 2 • x.val.ofLp 0 q by
    obtain ⟨body,hbody⟩ := hBody
    let v₀ := v false + v true
    have htotal : loX (body + v₀) = x := by
      apply hfaith
      rw [hlo]
      apply Lp.ext
      change (fun q : P => (body.val.ofLp 0 + v₀.val.ofLp 0) q) =ᵐ[μ] _
      filter_upwards [Lp.coeFn_add (body.val.ofLp 0) (v₀.val.ofLp 0),hbody,hSum]
        with q hq h₁ h₂
      change v₀.val.ofLp 0 q = _ at h₂
      have hcoeff : bodyWeight q.val ^ 2 + (ends false q.val ^ 2 + ends true q.val ^ 2) = 1 := by
        rw [← add_assoc]; exact hsq q.val
      rw [hq, Pi.add_apply, h₁, h₂, ← add_smul, hcoeff, one_smul]
    exact ⟨body + v₀, htotal, fun z hz => hinj 2 k hk (hz.trans htotal.symm)⟩
  clear hEach hSum v hEndE hEndD hEndC hEndB hEndA Kc

  let coef := native0
  have hAdj (a : P) := (hFrames a).1
  have hTan (a : P) := (hFrames a).2.2.2
  have hReg :=
    OriginalASDRegularWeightSuppliesItsSamePositiveAxisLiftAndExactEndDrift.the_original_regular_weight_has_the_same_positive_full_axis_lift_and_signed_end_jets
      S hGeom (fun _ => True) hRegular
  have hW : S.EndWeightConditions (fun _ => True) := hReg.1
  have hφ : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ φ := hW.1.1
  have hPos (p : P) : 0 < φ p := (hReg.2.2.1 p).1
  have hWeightLift := hReg.2.2.2
  have hz (V : Tensor) (p : P) :
      CovariantSobolev.weightedJet ad g Dref.val b (fun _ => 1) V 0 p = coef V p := by
    rw [original_zero_weighted_jet_eq_weighted_tensor E J g Aref Dref V]
    apply PiLp.ext
    intro i
    exact one_mul _
  let t0 := ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 0 0
  let j0 := ASDDomains.jetMap E J S.atlas g μ Aref Dref 0 0
  let W0 := ASDDomains.Sobolev E J S.atlas g μ Aref Dref 0 0
  let encY : Y ≃ₜ W0 := Homeomorph.setCongr hY
  let encX : X ≃ₜ ASDDomains.Sobolev E J S.atlas g μ Aref Dref 0 2 := Homeomorph.setCongr hX
  have hEncX (z : X) : (encX z).val = z.val := rfl
  have hEncY (z : Y) : (encY z).val = z.val := rfl
  let coreIn := fun (a : Core2) => encX.symm (ASDDomains.ofCore E J S.atlas g μ Aref Dref 0 2 a)
  have hCoreN' (a : Core2) := hCoreN a (coreIn a) rfl
  have hNormCore (a : Core2) :
      (fun p : P => (N₀ (coreIn a)).val.ofLp 0 p) =ᵐ[μ]
        fun p => (φ p)⁻¹ • native0 (Δref (fun q => φ q • a.val.val q)) p := by
    obtain ⟨v,hv,hNv⟩ := hCoreN' a
    rw [hNv]
    refine (v.val.property.2 (0 : Fin 1)).coeFn_toLp.trans ?_
    apply ae_of_all
    intro p
    refine (hz v.val.val p).trans ((congrArg (fun U : Tensor => native0 U p) hv).trans ?_)
    exact (CFCMetricReadout.originalTensorReadout (V := AdjV) (p := 0) ad g p b).map_smul
      ((φ p)⁻¹) (Δref (fun q => φ q • a.val.val q) p)
  have hAmbient := full_ambient_green_of_the_same_core_reference
    S hGeom hRegular hFrames X Y encX N₀ hCoreN'
  let toZero := restrict 0 2 (Nat.zero_le 2)
  let loY := restrict 0 h (Nat.zero_le h)
  have hToZero (x : X) : (toZero x).val.ofLp 0 = x.val.ofLp 0 :=
    hrestrict 0 2 (Nat.zero_le 2) x 0
  have hSolve : L x = loY y := by
    apply Subtype.ext
    apply PiLp.ext
    intro i
    rw [Fin.eq_zero i, show (loY y).val.ofLp 0 = y.val.ofLp 0 from
      hrestrict 0 h (Nat.zero_le h) y 0]
    exact hxy
  obtain ⟨_,Phys,_,hlin,_,hPhys⟩ :=
    OriginalASDLinearRankZeroPhysicalRepresentativesFeedItsSameEndGraph.the_actual_weighted_scalar_completions_have_one_linear_physical_representative_choice S
  let readY (y : Y) : Tensor := Phys (y.val.ofLp 0)
  let readX (z : X) : Tensor := Phys (z.val.ofLp 0)
  have hReadXY (z : X) : readY (toZero z) = readX z := congrArg Phys (hToZero z)
  have hPhysY (z : Y) := hPhys 0 (encY z)
  have hPhysX (z : X) := hPhys 2 (encX z)
  let coeff := ASDDomains.coefficientBasis
  let val := native0
  have hReadX (x : X) :
      val (readX x) =ᵐ[μ] (fun p => S.weight p • (encX x).val.ofLp 0 p) := by
    have h := hPhysX x
    change (fun p : P => CovariantWeakSobolev.weightedTensor ad g coeff (fun _ => 1) (readX x) p)
      =ᵐ[μ] (fun p => S.weight p • (encX x).val.ofLp 0 p) at h
    simpa only [val, native0, readY, readX, coeff, b, CovariantWeakSobolev.weightedTensor,
      CFCMetricReadout.originalTensorReadout_full_value, one_mul] using h
  have hReadY (y : Y) :
      val (readY y) =ᵐ[μ] (fun p => S.weight p • y.val.ofLp 0 p) := by
    have h := hPhysY y
    change (fun p : P => CovariantWeakSobolev.weightedTensor ad g coeff (fun _ => 1) (readY y) p)
      =ᵐ[μ] (fun p => S.weight p • (encY y).val.ofLp 0 p) at h
    rw [hEncY y] at h
    simpa only [val, native0, readY, readX, coeff, b, CovariantWeakSobolev.weightedTensor,
      CFCMetricReadout.originalTensorReadout_full_value, one_mul] using h
  have hValInj (T U : Tensor) (p : P) (h : val T p = val U p) : T p 0 = U p 0 := by
    let I := CFCMetricReadout.originalFiberIsometry (V := AdjV) ad p coeff
    apply I.injective
    apply PiLp.ext
    intro i
    have hi := congrArg (fun z : Z => z.ofLp (Fin.elim0, i)) h
    change CovariantSobolev.metricFiberCoefficient ad (V := AdjV) coeff p
        (T p (fun j : Fin 0 => CovariantSobolev.metricFrame g p (Fin.elim0 j))) i =
      CovariantSobolev.metricFiberCoefficient ad (V := AdjV) coeff p
        (U p (fun j : Fin 0 => CovariantSobolev.metricFrame g p (Fin.elim0 j))) i at hi
    change CovariantSobolev.metricFiberCoefficient ad (V := AdjV) coeff p (T p 0) i =
      CovariantSobolev.metricFiberCoefficient ad (V := AdjV) coeff p (U p 0) i
    have h0 : (fun j : Fin 0 => CovariantSobolev.metricFrame g p (Fin.elim0 j)) = 0 := by
      funext j
      exact Fin.elim0 j
    rwa [h0] at hi
  have hNormY (u : Y) :
      val (fun p : P => (S.weight p)⁻¹ • readY u p) =ᵐ[μ] (fun p => u.val.ofLp 0 p) := by
    filter_upwards [hReadY u] with p hp
    change (CFCMetricReadout.originalTensorReadout (V := AdjV) (p := 0) ad g p coeff)
      ((S.weight p)⁻¹ • readY u p) = u.val.ofLp 0 p
    rw [map_smul]
    change (S.weight p)⁻¹ • val (readY u) p = u.val.ofLp 0 p
    change val (readY u) p = S.weight p • u.val.ofLp 0 p at hp
    rw [hp, smul_smul, inv_mul_cancel₀ (hPos p).ne', one_smul]
  have hPoint (z : Y) (T : Tensor)
      (hr : (fun p : P => z.val.ofLp 0 p) =ᵐ[μ] fun p => (φ p)⁻¹ • native0 T p) :
      ∀ᵐ p ∂μ, readY z p 0 = T p 0 := by
    filter_upwards [hReadY z,hr] with p hp hp'
    apply hValInj
    change val (readY z) p = φ p • z.val.ofLp 0 p at hp
    change z.val.ofLp 0 p = (φ p)⁻¹ • val T p at hp'
    rw [hp,hp', smul_smul, mul_inv_cancel₀ (hPos p).ne',one_smul]
  have hReadN (a : Core2) := hPoint (N₀ (coreIn a))
    (Δref (fun q => φ q • a.val.val q)) (hNormCore a)
  have hReadL (a : Core2) := hPoint (L (coreIn a))
    (Δ (fun q => φ q • a.val.val q)) (hL a (coreIn a) rfl)
  let model := KnotHolonomy.ProofExecution20261113.AdjointModelIdentification.modelIdentification
  have hRefSmooth : CovariantSobolev.SmoothTensor ad β :=
    original_actual_adjoint_connection_difference_oneform_is_native_smooth E J model Aref Dref β DA
  obtain ⟨Aactual,hAc,_⟩ :=
    OriginalASDSmoothAdjointAdditionHasTheActualInducedConnection.the_actual_smooth_adjoint_one_form_gives_the_original_su2_and_native_adjoint_connections
      S β hRefSmooth
  let smoothA : E.SmoothConnection := ⟨A, by
    have hAeq : Aactual.val.val = A := hAc
    rw [← hAeq]
    exact Aactual.val.property⟩
  have hSmoothConnection : Aactual.val = smoothA := Subtype.ext hAc
  let Aphys : ASDConfiguration.SmoothSU2Connection E :=
    ⟨smoothA, hSmoothConnection ▸ Aactual.property⟩

  let T : Tensor := fun q => (φ q)⁻¹ • readX x q
  let Fy : Tensor := fun q => (φ q)⁻¹ • readY (loY y) q
  have hTzero : val T =ᵐ[μ] fun q => x.val.ofLp 0 q := by
    have ht := hNormY (toZero x)
    rw [hToZero, hReadXY] at ht
    exact ht
  have hT : MemLp (val T) 2 μ := (Lp.memLp _).ae_eq hTzero.symm
  have hFzero : val Fy =ᵐ[μ] fun q => (L x).val.ofLp 0 q := by
    rw [hSolve]
    exact hNormY _
  have hF : MemLp (val Fy) 2 μ := (Lp.memLp _).ae_eq hFzero.symm
  have hNativeRead (χ : P → ℝ) (out : Xs k)
      (heq : (fun q : P => out.val.ofLp 0 q) =ᵐ[μ]
        native0 (fun q => (χ q)^2 • T q)) :
      (fun q : P => out.val.ofLp 0 q) =ᵐ[μ] fun q => (χ q)^2 • x.val.ofLp 0 q := by
    filter_upwards [heq, hTzero] with q hq hz
    have hsmul : native0 (fun p => (χ p)^2 • T p) q = (χ q)^2 • native0 T q :=
      (CFCMetricReadout.originalTensorReadout (V := AdjV) (p := 0)
        ad g q ASDDomains.coefficientBasis).map_smul ((χ q)^2) (T q)
    exact hq.trans (hsmul.trans (congrArg ((χ q)^2 • ·) hz))
  let V := Model 4
  let Xhigh := Xs k
  have hXhigh := hXs k
  have hWeightSmooth := hφ
  let em := endMap
  obtain ⟨_, _, _, _, _, _, _, _, _, endWeight, nativeBody, _, hNativeBodySmooth,
    hNativeBodyCompact, _, hNativeBodyNonneg, hNativeBodyEnd, hNativeBodyMid, hNativePartition,
    _, _, hNativeBodyLift⟩ :=
    OriginalASDEndSquareCutoffsHaveTheirSameFullAxisFirstAndSecondJets.the_same_original_end_and_body_cutoffs_have_actual_full_axis_covariant_jets
      S hGeom
  have hSameBody : nativeBody = bodyWeight := by
    funext p
    by_cases hEnds : p ∈ Set.range (em false) ∪ Set.range (em true)
    · rcases hEnds with (⟨z,rfl⟩|⟨z,rfl⟩)
      · exact (hNativeBodyEnd false z).2.2.trans (hAt false z).2.2.symm
      · exact (hNativeBodyEnd true z).2.2.trans (hAt true z).2.2.symm
    · exact (hNativeBodyMid p hEnds).1.trans (hOff p hEnds).1.symm
  let supportBody := tsupport nativeBody
  let bodyCut := fun q : P => nativeBody q.val
  let C := S.atlas.charts
  let U (s : Completion.Surface disk) := ASDGeometry.uniformizingSource G ν (C s).chart
  let cover (s : Completion.Surface disk) := ASDGeometry.uniformizingMap G ν (C s).chart
  let Lift (f : P → ℝ) (s : Completion.Surface disk) (v : V → ℝ) :=
    ContDiffOn ℝ ∞ v (U s) ∧
    (∀ (j : ℤ) (x : V), x ∈ U s → v (ASDAdjoint.deckCoordinates ν j x) = v x) ∧
    ∀ z : ASDAdjoint.OffAxisSource (G := G) ν (C s).chart,
      v z.val = f (ASDAdjoint.coverPoint ν (C s).chart z)
  have hbodyCutSmooth : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ bodyCut :=
    hNativeBodySmooth.comp (contMDiff_subtype_val (I := 𝓡 4) (U := G.complementOpen))
  have hbodyCutOff (q : P) (hq : q.val ∉ supportBody) : bodyCut q = 0 := by
    by_contra hne
    exact hq (subset_closure hne)
  have hbodyCutLift (s : Completion.Surface disk) :
      ∃ f : V → ℝ, Lift bodyCut s f ∧ ∀ x ∈ U s, cover s x ∉ supportBody → f x = 0 := by
    obtain ⟨hSmooth, _, hDeck, hOff, _⟩ := hNativeBodyLift s
    exact ⟨nativeBody ∘ cover s, ⟨hSmooth, fun j x hx => (hDeck j).1 hx, fun _ => rfl⟩, hOff⟩
  let Return (site : Option (Completion.Surface disk)) (Q : Set V) (wide : Set M) :=
    ∀ (χ : P → ℝ),
      ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ χ →
      (∀ q, 0 ≤ χ q ∧ χ q ≤ 1) →
      (∀ q : P, q.val ∉ wide → χ q = 0) →
      (∀ s, site = some s → ∃ ci : V → ℝ, Lift χ s ci ∧ ContDiff ℝ ∞ ci ∧ tsupport ci ⊆ Q) →
      ∃ out : Xs k, (fun q : P => out.val.ofLp 0 q) =ᵐ[μ]
        fun q => (χ q)^2 • x.val.ofLp 0 q

  let Test := fun (U : Set P) (v : Tensor) =>
    CovariantSobolev.SmoothTensor ad v ∧
    ∃ Kc : Set P, IsCompact Kc ∧ Kc ⊆ U ∧ ∀ q : P, q ∉ Kc → v q = 0
  let AdjTest := fun (v : Tensor) (q : P) => φ q • Δ (fun p => (φ p)⁻¹ • v p) q
  have hZero : ∀ q, Δ (0 : Tensor) q = 0 := by
    intro q
    apply ContinuousMultilinearMap.ext
    intro v
    change -(∑ i : Fin 4, ∑ j : Fin 4, (CovariantSobolev.metricGram g q)⁻¹ i j •
      CovariantSobolev.jetAt ad g DA.val (0 : Tensor) 2 q
        ![CovariantSobolev.tangentFrame q i,CovariantSobolev.tangentFrame q j]) = 0
    simp only [CovariantSobolev.jetAt_zero, smul_zero, Finset.sum_const_zero, neg_zero]
  have hEmpty (t : ℝ) :
      (fun p : P => ((0 : ℝ →L[ℝ] Y) t).val.ofLp 0 p) =ᵐ[μ]
        fun p => (φ p)⁻¹ • native0 (Δ (t • (0 : Tensor))) p := by
    filter_upwards [Lp.coeFn_zero Z 2 μ] with p hp
    let C := CFCMetricReadout.originalTensorReadout (V := AdjV) (p := 0) ad g p b
    change (0 : Lp Z 2 μ) p = (φ p)⁻¹ • C (Δ (t • (0 : Tensor)) p)
    have hzt : t • (0 : Tensor) = 0 := smul_zero (A := Tensor) t
    rw [hzt, hZero, map_zero, smul_zero]
    exact hp
  let Xup : Type u := ULift.{u} X
  let down : Xup ≃L[ℝ] X :=
    (LinearIsometryEquiv.ulift ℝ X).toContinuousLinearEquiv
  let encUp := down.toHomeomorph.trans encX
  let Lup : Xup →L[ℝ] Y := L.comp down.toContinuousLinearMap
  let forget : WithLp 2 (Xup × ℝ) →L[ℝ] Xup :=
    (ContinuousLinearMap.fst ℝ Xup ℝ).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ Xup ℝ).toContinuousLinearMap
  have hRead0 (a : Core2) := hL a
    (encX.symm (ASDDomains.ofCore E J S.atlas g μ Aref Dref 0 2 a)) rfl
  have hForget (d : WithLp 2 (Xup × ℝ)) :
      (Lup.comp forget) d = Lup (WithLp.ofLp d).1 +
        (0 : ℝ →L[ℝ] Y) (WithLp.ofLp d).2 :=
    (add_zero (Lup (WithLp.ofLp d).1)).symm
  have ordinaryGreen (U : Set P) (hU : IsOpen U) (v : Tensor) (hv : Test U v) :
      MemLp (coef v) 2 μ ∧ MemLp (coef (AdjTest v)) 2 μ ∧
      (∫ q : P, inner ℝ (coef T q) (coef (AdjTest v) q) ∂(μ.restrict U)) =
        ∫ q : P, inner ℝ (coef Fy q) (coef v q) ∂(μ.restrict U) := by
    have hGreen :=
      OriginalASDActualExtendedScalarSolutionSatisfiesItsInhomogeneousRegularWeakForm.the_same_original_extended_scalar_solution_has_the_actual_normalized_inhomogeneous_weak_form
        S hGeom reducible hW hAdj hTan Aphys DA Xup Y hY encUp Lup
        hRead0 (0 : Tensor) (0 : ℝ →L[ℝ] Y) (Lup.comp forget) hEmpty hForget U hU v hv
    refine ⟨hGreen.1,hGreen.2.1,?_⟩
    calc
      _ = ∫ q : P, inner ℝ (x.val.ofLp 0 q) (coef (AdjTest v) q) ∂(μ.restrict U) := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_of_ae hTzero] with q hq
        exact congrArg (fun z => inner ℝ z (coef (AdjTest v) q)) hq
      _ = ∫ q : P, inner ℝ ((L x).val.ofLp 0 q) (coef v q) ∂(μ.restrict U) :=
        hGreen.2.2.2.1 (down.symm x)
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_of_ae hFzero] with q hq
        exact congrArg (fun z => inner ℝ z (coef v q)) hq.symm

  have hAxisWindows :
        ∀ s : Completion.Surface disk,
      let C := S.atlas.charts s;
      let V := Model 4;
      let U := ASDGeometry.uniformizingSource S.completion ν C.chart;
      let φ := ASDGeometry.uniformizingMap S.completion ν C.chart;
      let Off := ASDAdjoint.OffAxisSource (G := S.completion) ν C.chart;
      let pc := ASDAdjoint.coverPoint ν C.chart;
      let x₀ := C.chart.chart.symm (Completion.surfaceMap disk s);
      let nF := Module.finrank ℝ ad;
      let F := EuclideanSpace ℝ (Fin nF);
      let e : ad ≃ₗᵢ[ℝ] F := (stdOrthonormalBasis ℝ ad).repr;
      let dir := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
      let δ := fun (i : Fin 4) (v : V → F) x => fderiv ℝ v x (dir i);
      let vol := (volume : Measure V);
      let box : Set V := {x | ∀ i : Fin 4, x.ofLp i ∈ Set.Ioo (-Real.pi) Real.pi};
      let ρ := originalConeVolumeDensity ν (S.metricData.surfaceMetrics s);
      ∃ (Gamma : Subgroup ((V ≃ₗᵢ[ℝ] V) × (ad ≃ₗᵢ[ℝ] ad))) (finiteΓ : Fintype Gamma)
        (q₀ : P) (R : ℝ), 0 < R ∧
        let ec := originalComplementAdaptedChart S.completion C.chart q₀;
        let isDeck := fun (a : Gamma) (j : ℤ) =>
          (∀ x : V, a.val.1 x = ASDAdjoint.deckCoordinates ν j x) ∧
          (∀ v : ad, a.val.2 v = C.isotropy j v);
        let act := fun (a : Gamma) (f : V → ad) (x : V) => a.val.2 (f (a.val.1.symm x));
        let B := Metric.ball x₀ R;
        let flat := vol.restrict B;
        let phys := flat.withDensity (fun x => ENNReal.ofReal (ρ x));
        let mZ := ((vol.comap (Subtype.val : Off → V)).withDensity
          (fun z => ENNReal.ofReal (ρ z.val))).restrict ((Subtype.val : Off → V) ⁻¹' B);
        (∀ a : Gamma, ∃ j : ℤ, isDeck a j) ∧ (∀ j : ℤ, ∃ a : Gamma, isDeck a j) ∧
        (∀ a : Gamma, a.val.1 x₀ = x₀) ∧
        x₀ ∈ U ∧ φ x₀ = Completion.surfaceMap disk s ∧
        Metric.closedBall x₀ R ⊆ U ∧ Metric.closedBall (0 : V) R ⊆ box ∧
        (∀ z : Off, z.val ∈ Metric.closedBall x₀ R → pc z ∈ ec.target) ∧
        (∀ r : ℝ, 0 < r → r < R →
          let Q := Metric.closedBall x₀ r;
          let Ph := {q : P | q.val ∈ φ '' Q};
          Ph ⊆ ec.target ∧ (∀ z : Off, pc z ∈ Ph ↔ z.val ∈ Q)) ∧
          ∃ (u : Lp ad 2 phys) (jets : List (Fin 4) → Lp F 2 flat),
            (∀ a : Gamma, act a (fun p : V => u p) =ᵐ[phys] (fun p : V => u p)) ∧
            ((fun z : Off => u z.val) =ᵐ[mZ] fun z => C.fiberIsometry z (T (pc z) 0)) ∧
            ((fun p : V => jets [] p) =ᵐ[flat] fun p => e (u p)) ∧
            (∀ (word : List (Fin 4)) (i : Fin 4), word.length < k →
              ∀ v : V → F, ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ B →
                (∫ p : V, inner ℝ (jets (i :: word) p) (v p) ∂flat) =
                  -(∫ p : V, inner ℝ (jets word p) (δ i v p) ∂flat)) := by
    intro s C V U cover Off pc x₀ nF F e dir δ vol box ρ
    have hU : IsOpen U := C.uniformizing_open
    obtain ⟨hx₀, hxAxis, hxCover, Γ₀, hFin₀, hDeckFrom₀, hDeckTo₀, hFix₀, _, _⟩ :=
      OriginalASDAtlasChartHasItsActualFiniteDeckAndAxisCenter.same_original_axis_chart_has_its_actual_finite_free_punctured_deck S s
    obtain ⟨offAnchor, hOffAnchorU, hOffAnchorN⟩ :=
      Measure.exists_mem_of_measure_ne_zero_of_ae ((hU.measure_pos (volume : Measure V) ⟨x₀,hx₀⟩).ne')
        (ae_restrict_of_ae original_normal_axis_ae_nonzero)
    have hAnchor : offAnchor ∈ Off := by
      change offAnchor ∈ ASDAdjoint.OffAxisSource (G := G) ν C.chart
      rw [original_off_axis_source_eq]
      exact ⟨hOffAnchorU, hOffAnchorN⟩
    let q₀ := pc ⟨offAnchor, hAnchor⟩
    let ec := originalComplementAdaptedChart G C.chart q₀
    let Mat := Matrix (Fin 4) (Fin 4) ℝ
    let EndA := ad →L[ℝ] ad
    obtain ⟨w, hw, hwRead, hwDeckZ, hwPos, _, _⟩ := hWeightLift s
    obtain ⟨_, _, _, Γ, hFin, hDeckFrom, hDeckTo, hCenter, hFree, _⟩ :=
      OriginalASDAtlasChartHasItsActualFiniteDeckAndAxisCenter.same_original_axis_chart_has_its_actual_finite_free_punctured_deck S s
    letI : Fintype Γ := hFin
    have hMoves (h : Γ) : MapsTo (h.val.1 : V → V) U U := (hCenter h).2
    have hDeckWeight (h : Γ) (x : V) (hx : x ∈ U) : w (h.val.1 x) = w x := by
      obtain ⟨j, hj, _⟩ := hDeckFrom h
      rw [hj x]
      exact hwDeckZ j x hx

    obtain ⟨_, _, hQuasi, _, hNeighborhood, _⟩ :=
      OriginalASDActualUniformizingCokernelChartHasItsMeasureAndDeckInputs.the_same_actual_cone_cover_preserves_the_native_measure_and_reciprocal_deck_read
        S hGeom s Γ hDeckFrom hDeckTo q₀
    obtain ⟨gc, B, hConnB, hMetricB, hB1156⟩ :=
      OriginalASDWeightedReferenceLaplacianHasItsLiteralFullCoverCoefficients.the_actual_normalized_reference_scalar_laplacian_has_its_same_full_cover_principal_and_lower_fields
        S hGeom hWeightSmooth s w hw hwPos hwRead
    obtain ⟨gram, lower, zero, hGram, hGramPos, hLower, hZero, hNativeRead⟩ :=
      abstract_cover_fields
        (U := U)
        (PosDef := Matrix.PosDef)
        (SmoothT := CovariantSobolev.SmoothTensor ad)
        (ReadT := fun (T : Tensor) (v : V → ad) =>
          ∀ z : Off, v z.val = C.fiberIsometry z (T (pc z) 0))
        (LHS := fun (T : Tensor) (_ : V → ad) (z : Off) =>
          C.fiberIsometry z (((S.weight (pc z))⁻¹) • Δref (fun p => S.weight p • T p) (pc z) 0))
        (Op := fun (g0 : V → Mat) (l0 : Fin 4 → V → EndA) (z0 : V → EndA) (v : V → ad) (z : Off) =>
          -(∑ i : Fin 4, ∑ j : Fin 4,
            ((@Inv.inv Mat Matrix.inv (g0 z.val)) i j) •
              fderiv ℝ (fun y => fderiv ℝ v y (dir j)) z.val (dir i)) +
            (∑ i : Fin 4, l0 i z.val (fderiv ℝ v z.val (dir i))) + z0 z.val (v z.val))
        hB1156
    clear hB1156 hMetricB hConnB gc B
    obtain ⟨hρSmooth, hρPos, _, _⟩ :=
      OriginalASDConeDensityPreservesTheActualDeckTestsAndOffAxisMeasure.the_same_original_cone_density_controls_full_cover_and_punctured_tests
        ν hν (S.metricData.surfaceMetrics s)
    obtain ⟨hPcoverDeck, hB1419Local⟩ :=
      OriginalASDReferenceInhomogeneousWeakEquationEntersEveryActualFullAxisCover.the_two_native_values_satisfy_the_same_inhomogeneous_reference_weak_equation_on_the_full_axis
        S hGeom s (fun a => (hFrames a).1) (fun a => (hFrames a).2.2.2) hWeightSmooth hPos
        Γ hMoves hDeckFrom hDeckTo hFree
        gram lower zero hGram hGramPos hLower hZero hNativeRead
    have hCenterDeck (a : Γ) : a.val.1 x₀ = x₀ := by
      obtain ⟨j, hj, _⟩ := hDeckFrom a
      obtain ⟨a₀, ha₀, _⟩ := hDeckTo₀ j
      rw [hj x₀, ← ha₀ x₀]
      exact (hFix₀ a₀).1
    obtain ⟨Wc,hWc,hxWc,hCompactWc,hWcU,hWcDeck,hWcTarget⟩ := hNeighborhood x₀ hx₀
    obtain ⟨Rmax, hRmax, hRmaxWc, hRmaxBox⟩ :=
      arbitrary_center_ball_has_centered_box Wc x₀ hWc hxWc
    have hWcSub : Wc ⊆ U := subset_closure.trans hWcU
    have hRmaxU : Metric.closedBall x₀ Rmax ⊆ U := hRmaxWc.trans hWcSub
    have hRmaxChart (z : Off) (hz : z.val ∈ Metric.closedBall x₀ Rmax) : pc z ∈ ec.target :=
      hWcTarget z (subset_closure (hRmaxWc hz))
    let flatWc := vol.restrict Wc
    let physWc := flatWc.withDensity (fun x => ENNReal.ofReal (ρ x))
    let inc : Off → V := Subtype.val
    let mFull := (vol.comap inc).withDensity (fun z => ENNReal.ofReal (ρ z.val))
    let mWc := mFull.restrict (inc ⁻¹' Wc)
    let fY := N₀ x
    let f : Tensor := fun q => (φ q)⁻¹ • readY fY q
    let adjTest (u : Tensor) (p : P) := S.weight p • Δref (fun q => (S.weight q)⁻¹ • u q) p
    have hAmbientGreen :
        ∀ a : Core2,
          (∃ Kc : Set (Completion.Ambient disk), IsCompact Kc ∧
            ∀ p : P, p.val ∉ Kc → a.val.val p = 0) →
          let ξ : Tensor := fun p : P => (S.weight p) ^ 2 • a.val.val p
          MemLp (val ξ) 2 μ ∧ MemLp (val (adjTest ξ)) 2 μ ∧
          (∫ p : P, inner ℝ (val (fun q => (S.weight q)⁻¹ • readY (toZero x) q) p)
              (val (adjTest ξ) p) ∂μ) =
            ∫ p : P, inner ℝ (val f p) (val ξ p) ∂μ := by
      rintro a ⟨Kc, hKc, haZero⟩ ξ
      obtain ⟨hξMem, hAdjMem, hEqAll⟩ := hAmbient a Kc hKc haZero
      refine ⟨hξMem, hAdjMem, ?_⟩
      calc
        _ = ∫ p : P, inner ℝ ((encX x).val.ofLp 0 p) (val (adjTest ξ) p) ∂μ := by
          apply integral_congr_ae
          filter_upwards [hNormY (toZero x)] with p hp
          rw [hToZero x] at hp
          exact congrArg (fun z : Z => inner ℝ z (val (adjTest ξ) p)) hp
        _ = ∫ p : P, inner ℝ ((N₀ x).val.ofLp 0 p) (val ξ p) ∂μ := hEqAll x
        _ = _ := by
          apply integral_congr_ae
          filter_upwards [hNormY fY] with p hp
          exact (congrArg (fun z : Z => inner ℝ z (val ξ p)) hp).symm
    obtain ⟨uW, fW, hvGRead', hfWRead, huFlatW, hfFlatW, hActW, hTests⟩ :=
      hB1419Local q₀ Wc hWc hCompactWc hWcU hWcDeck hWcTarget w hw hwPos hwRead hDeckWeight
        Y hY readY (toZero x) fY (hReadY (toZero x)) (hReadY fY) hAmbientGreen
    have hUExact : (fun z : Off => uW z.val) =ᵐ[mWc] fun z => C.fiberIsometry z (T (pc z) 0) := by
      rw [hReadXY x] at hvGRead'
      exact hvGRead'
    let ρShift := fun z : V => ρ z * (w z) ^ 2
    let Test := fun (B : Set V) (v : V → F) =>
      ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ B
    let Weak := fun (B : Set V) (k : ℕ) (jets : List (Fin 4) → Lp F 2 (vol.restrict B)) =>
      ∀ (word : List (Fin 4)) (i : Fin 4), word.length < k →
      ∀ v, Test B v →
        (∫ x : V, inner ℝ (jets (i :: word) x) (v x) ∂(vol.restrict B)) =
          -(∫ x : V, inner ℝ (jets word x) (δ i v x) ∂(vol.restrict B))
    obtain ⟨hShiftSmooth,hShiftPos,_,_,_,_,_,Dshift,hDshift,shiftPair⟩ :=
      OriginalASDExistingFullAxisPairHasItsSameShiftedPrimalEquation.the_same_actual_full_axis_pair_changes_to_the_weight_squared_density
        S s hν Wc hWc hCompactWc hWcU w hw hwPos hwRead gram lower zero
    obtain ⟨Rgain,η,hRgain,hη,hηlt,_,gain⟩ :=
      OriginalASDReferenceEquationReturnsTheSameOrderedJetsOnShrunkenPhysicalBalls.the_same_original_reference_pair_has_two_more_jet_orders_on_each_shrunken_physical_ball
        Wc x₀ hWc hxWc gram lower zero ρShift (hGram.mono hWcSub) (fun z hz => hGramPos z (hWcSub hz))
        (fun i => (hLower i).mono hWcSub) (hZero.mono hWcSub)
        (hShiftSmooth.mono hWcSub) (fun x hx => hShiftPos x (hWcSub hx))
    let R₀ := min Rgain Rmax
    have hR₀ : 0 < R₀ := lt_min hRgain hRmax
    have hR₀Max : R₀ ≤ Rmax := min_le_right _ _
    have hR₀Gain : R₀ ≤ Rgain := min_le_left _ _
    let r (n : ℕ) : ℝ := R₀ * (η / 2)^n
    let B (n : ℕ) : Set V := Metric.ball x₀ (r n)
    let mid (n : ℕ) := (r n + r n / 2) / 2
    have hHalfEta : 0 < η / 2 := half_pos hη
    have hHalfEtaLe : η / 2 ≤ 1 := by linarith
    have hrPos (n : ℕ) : 0 < r n := mul_pos hR₀ (pow_pos hHalfEta _)
    have hrLe (n : ℕ) : r n ≤ R₀ :=
      mul_le_of_le_one_right hR₀.le (pow_le_one₀ hHalfEta.le hHalfEtaLe)
    have hHalfPos (n : ℕ) : 0 < r n / 2 := half_pos (hrPos n)
    have hHalfMid (n : ℕ) : r n / 2 < mid n := by dsimp only [mid]; linarith [hrPos n]
    have hMidR (n : ℕ) : mid n < r n := by dsimp only [mid]; linarith [hrPos n]
    have hNext (n : ℕ) : η * (r n / 2) = r (n+1) := by simp only [r, pow_succ]; ring
    have hClosedR (n : ℕ) : Metric.closedBall x₀ (r n) ⊆ Metric.closedBall x₀ Rmax :=
      Metric.closedBall_subset_closedBall ((hrLe n).trans hR₀Max)
    have hB (n : ℕ) : B n ⊆ Wc := (Metric.ball_subset_closedBall.trans (hClosedR n)).trans hRmaxWc
    have hHalfW (n : ℕ) : Metric.ball x₀ (r n / 2) ⊆ Wc :=
      (Metric.ball_subset_ball (half_le_self (hrPos n).le)).trans (hB n)
    obtain ⟨uShift,fShift,_,_,huFlat,hfFlat,_,_,hPrimal⟩ :=
      shiftPair uW fW (fun v hv => (hTests v hv).2.2)
    have forcing (n : ℕ) :
        ∃ init : List (Fin 4) → Lp F 2 (vol.restrict (B n)), Weak (B n) 2 init ∧
          ((fun z : V => init [] z) =ᵐ[vol.restrict (B n)] e ∘ (fun z => uW z)) ∧
          ∀ m ≤ h, ∀ current : List (Fin 4) → Lp F 2 (vol.restrict (B n)),
            Weak (B n) (m+1) current → current [] = init [] →
            let innerBall := Metric.ball x₀ (r n / 2)
            ∃ src : List (Fin 4) → Lp F 2 (vol.restrict innerBall),
              Weak innerBall m src ∧
              ((fun z : V => src [] z) =ᵐ[vol.restrict innerBall] e ∘ (fun z => fW z)) := by
      let R := r n
      let r₁ := mid n
      let r₂ := r n / 2
      have hr₂ := hHalfPos n
      have hr₂₁ := hHalfMid n
      have hr₁R := hMidR n
      have hClosed := (hClosedR n).trans hRmaxU
      have hBox : Metric.closedBall (0 : V) R ⊆ box :=
        (Metric.closedBall_subset_closedBall ((hrLe n).trans hR₀Max)).trans hRmaxBox
      have hChart (z : Off) (hz : z.val ∈ Metric.closedBall x₀ R) := hRmaxChart z (hClosedR n hz)
      let outer := B n
      let inner := Metric.ball x₀ r₂
      let outerFlat := vol.restrict outer
      let innerFlat := vol.restrict inner
      have hOuterW := hB n
      have hClosedU : Metric.closedBall x₀ R ⊆ U := hClosed
      have hr₂R : r₂ < R := hr₂₁.trans hr₁R
      have hR : 0 < R := hr₂.trans hr₂R
      have hSmall : Metric.closedBall x₀ r₂ ⊆ Metric.closedBall x₀ R :=
        Metric.closedBall_subset_closedBall hr₂R.le
      have hSmallU : Metric.closedBall x₀ r₂ ⊆ U := hSmall.trans hClosedU
      have hInnerOuter : inner ⊆ outer := Metric.ball_subset_ball hr₂R.le
      have hInnerW : inner ⊆ Wc := hInnerOuter.trans hOuterW
      have hOuterU : outer ⊆ U := Metric.ball_subset_closedBall.trans hClosedU
      have hInnerU : inner ⊆ U := hInnerOuter.trans hOuterU
      let outerOff := (vol.comap inc).restrict (inc ⁻¹' outer)
      let innerOff := (vol.comap inc).restrict (inc ⁻¹' inner)
      have hOff : IsOpen Off := C.offAxis_open
      have hInc : MeasurableEmbedding inc := MeasurableEmbedding.subtype_coe hOff.measurableSet
      have hConull (B : Set V) (hB : MeasurableSet B) (hBU : B ⊆ U) :
          ∀ᵐ z ∂(vol.restrict B), z ∈ Off := by
        filter_upwards [ae_restrict_mem (μ := vol) hB,
          ae_restrict_of_ae original_normal_axis_ae_nonzero] with z hz hn
        change z ∈ ASDAdjoint.OffAxisSource (G := G) ν C.chart
        rw [original_off_axis_source_eq]
        exact ⟨hBU hz,hn⟩
      have hOuterOpen : IsOpen outer := Metric.isOpen_ball
      have hInnerOpen : IsOpen inner := Metric.isOpen_ball
      have hACOuter : outerOff ≪ mWc :=
        (KnotHolonomy.ProofExecution20261113.OriginalASDArbitraryCenterAxisBodyHasItsActualHigherWindows.PhysicalForcingStep.off_axis_read_measure hOff.measurableSet hOuterOpen.measurableSet
          (hConull outer hOuterOpen.measurableSet hOuterU) hOuterW ρ hρSmooth.continuous hρPos).2
      obtain ⟨hMPInner,hACInner⟩ := KnotHolonomy.ProofExecution20261113.OriginalASDArbitraryCenterAxisBodyHasItsActualHigherWindows.PhysicalForcingStep.off_axis_read_measure hOff.measurableSet hInnerOpen.measurableSet
        (hConull inner hInnerOpen.measurableSet hInnerU) hInnerW ρ hρSmooth.continuous hρPos
      obtain ⟨RX,RY,hRXWeak,hRXCore,hRY,hPerturb⟩ :=
        KnotHolonomy.ProofExecution20261113.OriginalASDArbitraryCenterAxisBodyPhysicalCoefficients.ClosedPhysicalDifference.the_actual_closed_weighted_connection_difference_has_the_same_local_higher_jets
          S hν hGeom hOrder hWeightSmooth hPos s w hw hwPos hwRead
          q₀ x₀ R r₁ r₂ hr₂ hr₂₁ hr₁R hClosed hBox hChart XA hXA aH β hAW Aactual hAc DA model
          X Y hX hY encX encY L N₀ readY hEncX hEncY hPhysY hReadL hReadN
      obtain ⟨_,hBase⟩ :=
        OriginalASDClosedLowSolutionReadMatchesItsSamePhysicalCoverValue.the_same_native_two_order_solution_has_its_actual_normalized_zero_slot_on_every_ball
          S hν hGeom hPos s w hwRead q₀ x₀ R hR hClosedU hChart X hX encX readX hEncX hPhysX (RX [])
          (fun a θ hθ hRead => hRXCore a θ hθ hRead [] (by simp))
      obtain ⟨Dtarget,hDtarget,high,hHighWeak,hHighZero,hHighBound,_⟩ :=
        OriginalASDHigherScalarTargetReadsTheSameLowForcingValue.the_same_high_scalar_target_has_its_original_cover_jets_and_the_low_zero_slot
          S hν hGeom hPos s w hw hwPos hwRead q₀ x₀ r₂ hr₂ hSmallU
          (fun z hz => hChart z (hSmall hz)) h Y (Xs h) hY (hXs h) loY (fun v => hrestrict 0 h (Nat.zero_le h) v 0) encY readY hEncY hPhysY RY hRY
      have huPhys : (fun z : Off => uW z.val) =ᵐ[mWc]
          fun z => (w z.val)⁻¹ • C.fiberIsometry z (readX x (pc z) 0) := by
        filter_upwards [hUExact] with z hz
        rw [hz, hwRead z]
        exact (C.fiberIsometry z).map_smul ((S.weight (pc z))⁻¹) (readX x (pc z) 0)
      have hBaseZero : (fun z : V => RX [] x z) =ᵐ[outerFlat] e ∘ (fun z => uW z) :=
        (hBase x).2 mWc (fun z => uW z) hACOuter huPhys
      refine ⟨fun word => RX word x,hRXWeak x,hBaseZero,?_⟩
      intro m hmHigh current hCurrent hCurrentZero
      obtain ⟨_,_,hStep⟩ := hPerturb m (by change m ≤ S.order - 1 at hmHigh; omega)
      obtain ⟨pert,hPertWeak,hPertZero,_⟩ := hStep x current hCurrent hCurrentZero
      let target := fun word => high word y
      have hTargetWeak : Weak inner m target := by
        intro word i hword v hv
        exact hHighWeak y word i (hword.trans_le hmHigh) v hv
      let src := fun word => target word - pert word
      have hSrcWeak : Weak inner m src := by
        have hh := KnotHolonomy.ProofExecution20261113.OriginalASDArbitraryCenterAxisBodyHasItsActualHigherWindows.PhysicalReferenceForcing.same_weak_right_hand_side (B := inner) (m := m)
          (0:ℝ) target target target pert hTargetWeak hTargetWeak hTargetWeak hPertWeak
        simp only [zero_smul, sub_zero] at hh
        exact hh
      have hSrcZero : src [] = RY (N₀ x) := by
        change high [] y - pert [] = _
        rw [hHighZero y,hPertZero, ← hSolve,ContinuousLinearMap.sub_apply,map_sub,sub_sub_cancel]
      have hSrcRead : (fun z : V => src [] z) =ᵐ[innerFlat] e ∘ (fun z => fW z) := by
        apply KnotHolonomy.ProofExecution20261113.OriginalASDArbitraryCenterAxisBodyHasItsActualHigherWindows.PhysicalForcingStep.ae_of_conull_inclusion hInc hMPInner
        filter_upwards [hRY (N₀ x),hACInner.ae_eq hfWRead] with z hz hF
        change src [] z.val = e (fW z.val)
        rw [hSrcZero]
        refine hz.trans (congrArg e ?_)
        calc
          (w z.val)⁻¹ • C.fiberIsometry z (readY (N₀ x) (pc z) 0) =
            (S.weight (pc z))⁻¹ • C.fiberIsometry z (readY (N₀ x) (pc z) 0) := by rw [hwRead z]
          _ = _ := ((C.fiberIsometry z).map_smul _ _).symm.trans hF.symm
      exact ⟨src,hSrcWeak,hSrcRead⟩
    have level (n : ℕ) (hn : n ≤ h) :
        ∃ jets : List (Fin 4) → Lp F 2 (vol.restrict (B n)),
          Weak (B n) (n+2) jets ∧
          ((fun z : V => jets [] z) =ᵐ[vol.restrict (B n)] e ∘ (fun z => uW z)) := by
      induction n with
      | zero =>
        obtain ⟨init,hInit,hBase,_⟩ := forcing 0
        exact ⟨init,hInit,hBase⟩
      | succ n ih =>
        obtain ⟨current,hCurrent,hCurrentRead⟩ := ih (Nat.le_of_succ_le hn)
        obtain ⟨init,_,hInit,hSrc⟩ := forcing n
        have hz : current [] = init [] := Lp.ext (hCurrentRead.trans hInit.symm)
        obtain ⟨src,hSrcWeak,hSrcRead⟩ := hSrc (n+1) hn current hCurrent hz
        have hHalfLe : r n / 2 ≤ Rgain :=
          (half_le_self (hrPos n).le).trans ((hrLe n).trans hR₀Gain)
        obtain ⟨Dgain,hDgain,solveGain⟩ := gain (r n / 2) (hHalfPos n) hHalfLe (n+1)
        have hSourceZero : (fun z : V => src [] z) =ᵐ[vol.restrict (Metric.ball x₀ (r n / 2))]
            fun z => e (fShift z) := by
          filter_upwards [hSrcRead,ae_mono (Measure.restrict_mono (hHalfW n) le_rfl) hfFlat] with z hz hz'
          exact hz.trans (congrArg e hz'.symm)
        have hReturn := solveGain uShift fShift
          (fun v hvs hvc hvW => (hPrimal v ⟨hvs,hvc,hvW⟩).2.2) src hSourceZero hSrcWeak
        rw [hNext n] at hReturn
        obtain ⟨jets,hJetsRead,hJets,hJetsBound⟩ := hReturn
        have hJetsZero : (fun z : V => jets [] z) =ᵐ[vol.restrict (B (n+1))]
            (e ∘ (fun z => uW z)) := by
          filter_upwards [hJetsRead,ae_mono (Measure.restrict_mono (hB (n+1)) le_rfl) huFlat] with z hz hz'
          exact hz.trans (congrArg e hz')
        exact ⟨jets,hJets,hJetsZero⟩
    obtain ⟨jets,hWeak',hZero'⟩ := level h le_rfl
    have heq : h+2=k := by change S.order-1+2=S.order+1; omega
    rw [heq] at hWeak'
    have hFinal := hrPos h
    have hFinal₀ := hrLe h
    let R := R₀ * (η / 2)^h
    have hR : 0 < R := hFinal
    have hRRmax : R ≤ Rmax := hFinal₀.trans hR₀Max
    have hClosed : Metric.closedBall x₀ R ⊆ U := (Metric.closedBall_subset_closedBall hRRmax).trans hRmaxU
    have hBox : Metric.closedBall (0 : V) R ⊆ box :=
      (Metric.closedBall_subset_closedBall hRRmax).trans hRmaxBox
    have hChart (z : Off) (hz : z.val ∈ Metric.closedBall x₀ R) : pc z ∈ ec.target :=
      hRmaxChart z (Metric.closedBall_subset_closedBall hRRmax hz)
    refine ⟨Γ, hFin, q₀, R, hR, hDeckFrom, hDeckTo, hCenterDeck, hx₀, hxCover,
      hClosed, hBox, hChart, ?_, ?_⟩
    · intro r hr hrR
      let Q := Metric.closedBall x₀ r
      let Ph := {q : P | q.val ∈ cover '' Q}
      have hQU : Q ⊆ U := (Metric.closedBall_subset_closedBall hrR.le).trans hClosed
      refine ⟨?_, ?_⟩
      · rintro q ⟨z, hz, hzq⟩
        have hOff : z ∈ Off := ⟨hQU hz, by change cover z ∉ _; rw [hzq]; exact q.property⟩
        let zz : Off := ⟨z, hOff⟩
        have heq : pc zz = q := Subtype.ext hzq
        exact heq ▸ hChart zz (Metric.closedBall_subset_closedBall hrR.le hz)
      · intro z
        constructor
        · rintro ⟨v, hv, hvz⟩
          have hCoord :
              ASDGeometry.normalUniformizingCoordinates ν v =
                ASDGeometry.normalUniformizingCoordinates ν z.val :=
            C.chart.chart.injOn (hQU hv) z.property.1 hvz
          have hEq : dist v x₀ = dist z.val x₀ := by
            rw [← original_normal_uniformizing_dist_from_axis ν x₀ v hxAxis, hCoord,
              original_normal_uniformizing_dist_from_axis ν x₀ z.val hxAxis]
          exact Metric.mem_closedBall.mpr (hEq ▸ Metric.mem_closedBall.mp hv)
        · intro hz
          exact ⟨z.val, hz, rfl⟩
    · let B := Metric.ball x₀ R
      let flatB := vol.restrict B
      let physB := flatB.withDensity (fun z => ENNReal.ofReal (ρ z))
      let mB := mFull.restrict (inc ⁻¹' B)
      let axis : Set V := {z | ASDGeometry.normalProjection z = 0}
      have hBWc : B ⊆ Wc :=
        Metric.ball_subset_closedBall.trans ((Metric.closedBall_subset_closedBall hRRmax).trans hRmaxWc)
      have hBCompact : IsCompact (closure B) := by
        change IsCompact (closure (Metric.ball x₀ R))
        rw [closure_ball _ hR.ne']
        exact isCompact_closedBall _ _
      have hBDeck (a : Γ) : MapsTo (a.val.1 : V → V) B B := by
        intro z hz
        have hd := a.val.1.dist_map z x₀
        rw [hCenterDeck a] at hd
        exact Metric.mem_ball.mpr (hd.trans_lt (Metric.mem_ball.mp hz))
      obtain ⟨_, _, _, densityFacts⟩ :=
        OriginalASDConeDensityPreservesTheActualDeckTestsAndOffAxisMeasure.the_same_original_cone_density_controls_full_cover_and_punctured_tests
          ν hν (S.metricData.surfaceMetrics s)
      have hWhich (a : Γ) : ∃ j : ℤ, ∀ z : V, a.val.1 z = ASDAdjoint.deckCoordinates ν j z := by
        obtain ⟨j, hj, _⟩ := hDeckFrom a
        exact ⟨j, hj⟩
      obtain ⟨_, _, _, _, hIncForW⟩ := densityFacts Γ hWhich Wc hWc hCompactWc hWcDeck
      obtain ⟨_, _, hBDeckMP, _, hIncForB⟩ :=
        densityFacts Γ hWhich B Metric.isOpen_ball hBCompact hBDeck
      have hOffOpen : IsOpen Off := C.offAxis_open
      have hWOff : Wc \ axis ⊆ Off := by
        intro z hz
        change z ∈ ASDAdjoint.OffAxisSource (G := G) ν C.chart
        rw [original_off_axis_source_eq]
        exact ⟨hWcSub hz.1, hz.2⟩
      have hBOff : B \ axis ⊆ Off := fun _ hz => hWOff ⟨hBWc hz.1, hz.2⟩
      have hIncW : MeasurePreserving inc mWc physWc :=
        hIncForW Off hOffOpen.measurableSet hWOff
      have hIncB : MeasurePreserving inc mB physB :=
        hIncForB Off hOffOpen.measurableSet hBOff
      have hPhysEq : physWc.restrict B = physB := by
        change (((vol.restrict Wc).withDensity (fun z => ENNReal.ofReal (ρ z))).restrict B) =
          (vol.restrict B).withDensity (fun z => ENNReal.ofReal (ρ z))
        rw [restrict_withDensity Metric.isOpen_ball.measurableSet, Measure.restrict_restrict_of_subset hBWc]
      have hPhysLe : physB ≤ physWc := hPhysEq ▸ Measure.restrict_le_self
      have hMLe : mB ≤ mWc := Measure.restrict_mono_set _ (preimage_mono hBWc)
      have hFlatAbs : flatB ≪ physB :=
        withDensity_absolutelyContinuous' hρSmooth.continuous.measurable.ennreal_ofReal.aemeasurable
          (ae_of_all _ fun z => (ENNReal.ofReal_pos.mpr (hρPos z)).ne')
      have huMem : MemLp (fun z : V => uW z) 2 physB :=
        (Lp.memLp uW).mono_measure hPhysLe
      let u : Lp ad 2 physB := huMem.toLp _
      have hUae : (fun z : V => u z) =ᵐ[physB] (fun z => uW z) := huMem.coeFn_toLp
      refine ⟨u, jets, ?_, ?_, ?_, ?_⟩
      · intro a
        have hInverse := (hBDeckMP a⁻¹).2.2.quasiMeasurePreserving.ae_eq_comp hUae
        filter_upwards [hInverse, hUae, (hActW a).1.filter_mono (ae_mono hPhysLe)] with z hz hz' ha
        have hFirst : u (a.val.1.symm z) = uW (a.val.1.symm z) := hz
        change a.val.2 (u (a.val.1.symm z)) = u z
        exact (congrArg a.val.2 hFirst).trans (ha.trans hz'.symm)
      · exact (hIncB.quasiMeasurePreserving.ae_eq_comp hUae).trans
          (hUExact.filter_mono (ae_mono hMLe))
      · filter_upwards [hZero', hFlatAbs.ae_eq hUae] with z hz hu
        exact hz.trans (congrArg e hu.symm)
      · intro word i hw v hv hvc hvt
        exact hWeak' word i hw v ⟨hv,hvc,hvt⟩
  have hAtlasAtoms : ∀ x : M,
      ∃ (site : Option (Completion.Surface disk)) (Q : Set V) (seed : V → ℝ)
        (plate wide : Set M) (Φ : M → ℝ),
        IsOpen plate ∧ x ∈ plate ∧ (∀ x ∈ plate, Φ x = 1) ∧
        Continuous Φ ∧ (∀ x, 0 ≤ Φ x) ∧
        ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun p : P => Φ p.val) ∧
        IsCompact wide ∧ (∀ x ∉ wide, Φ x = 0) ∧
        (∀ s, ∃ f : V → ℝ, Lift (fun p : P => Φ p.val) s f ∧
          Set.EqOn f (Φ ∘ cover s) (U s)) ∧
        (∀ s, site = some s → IsCompact Q ∧ Q ⊆ U s ∧ wide ⊆ cover s '' Q ∧
          Lift (fun p : P => Φ p.val) s seed ∧ ContDiff ℝ ∞ seed ∧ tsupport seed ⊆ Q) ∧
        Return site Q wide := by
    intro xo
    by_cases hx : xo ∈ Set.range (Completion.surfaceMap disk)
    · rcases hx with ⟨s, rfl⟩
      obtain ⟨Γ, finiteΓ, q₀, R, hR, hFromDeck, hToDeck, hCenterDeck, hCenterU, hCenter,
        hClosedU, hBox, hChart, hPhysical, hJets⟩ := hAxisWindows s
      letI : Fintype Γ := finiteΓ
      let x₀ := (C s).chart.chart.symm (Completion.surfaceMap disk s)
      let r := R / 2
      let Q := Metric.closedBall x₀ r
      have hr : 0 < r := half_pos hR
      have hrR : r < R := half_lt_self hR
      have hQ : IsCompact Q := isCompact_closedBall x₀ r
      have hQU : Q ⊆ U s := (Metric.closedBall_subset_closedBall hrR.le).trans hClosedU
      obtain ⟨radial, hRadial, hRadialSupp, hBallOne, hRadialIso⟩ := radial_plateau x₀ r hr
      have hRadialDeck (j : ℤ) (z : V) : radial (ASDAdjoint.deckCoordinates ν j z) = radial z := by
        obtain ⟨a, ha, _⟩ := hToDeck j
        rw [← ha z]
        exact hRadialIso a.val.1 (hCenterDeck a) z
      obtain ⟨_, _, _, bumpData⟩ :=
        OriginalASDFullAxisBodyBumpDescendsContinuouslyOnTheAmbient.same_full_axis_scalar_bump_has_the_literal_ambient_plateau_and_all_its_native_lifts
          S hGeom s
      obtain ⟨hWide, hΦSmooth, _, _, _, Φ, hΦCont, _, hΦSupport, hΦNonneg, hΦEq, hΦRead,
        hPlateOpen, hΦOne, hΦLift⟩ := bumpData Q hQ hQU radial hRadial hRadialSupp hRadialDeck
      let wide := cover s '' tsupport radial
      let plate := cover s '' (U s ∩ interior {z : V | radial z = 1})
      let seed : V → ℝ := fun z => (radial z)^2
      have hPlateCenter : Completion.surfaceMap disk s ∈ plate := by
        have hIn : Metric.ball x₀ (r/2) ⊆ interior {z : V | radial z = 1} :=
          interior_maximal hBallOne Metric.isOpen_ball
        exact ⟨x₀, ⟨hCenterU, hIn (Metric.mem_ball_self (half_pos hr))⟩, hCenter⟩
      have hΦOff (x : M) (hx : x ∉ wide) : Φ x = 0 := by
        by_contra hne
        exact hx (hΦSupport (subset_closure hne))
      have hSelectedLift : Lift (fun p : P => Φ p.val) s seed := by
        refine ⟨(hRadial.pow 2).contDiffOn, ?_, ?_⟩
        · intro j z hz
          exact congrArg (fun t : ℝ => t^2) (hRadialDeck j z)
        · intro z
          exact (hΦRead z.val z.property.1).symm
      refine ⟨some s, Q, seed, plate, wide, Φ, hPlateOpen, hPlateCenter, hΦOne,
        hΦCont, hΦNonneg, hΦSmooth.congr hΦEq, hWide, hΦOff, ?_, ?_, ?_⟩
      · intro t
        obtain ⟨ft, hft, _, hDeckft, hReadft, _, hEqft⟩ := hΦLift t
        exact ⟨ft, ⟨hft, hDeckft, fun z => (hReadft z).trans (hΦEq _).symm⟩, hEqft⟩
      · intro t hst
        have he : s = t := Option.some.inj hst
        subst t
        have hSeedSupp : tsupport seed ⊆ Q := by
          simp only [seed, pow_two]
          exact (tsupport_mul_subset_left (f := radial) (g := radial)).trans hRadialSupp
        exact ⟨hQ, hQU, Set.image_mono hRadialSupp, hSelectedLift, hRadial.pow 2, hSeedSupp⟩
      · intro χ hχ hχRange hχOff hχLift
        obtain ⟨cut, ⟨hCutOn, hCutDeckRaw, hCutOff⟩, hCut, hCutSupp⟩ := hχLift s rfl
        have hUMap (a : Γ) : MapsTo (a.val.1 : V → V) (U s) (U s) := by
          obtain ⟨j, hj, _⟩ := hFromDeck a
          intro z hz
          rw [hj z]
          exact (C s).deck_source j z hz
        have hCutZero (z : V) (hz : z ∉ U s) : cut z = 0 := by
          by_contra hne
          exact hz (hQU (hCutSupp (subset_closure hne)))
        have hCutDeck (a : Γ) (z : V) : cut (a.val.1 z) = cut z := by
          by_cases hz : z ∈ U s
          · obtain ⟨j, hj, _⟩ := hFromDeck a
            rw [hj z]
            exact hCutDeckRaw j z hz
          · have hi : a.val.1 z ∉ U s := by
              intro h
              have h' := hUMap a⁻¹ h
              apply hz
              simpa only [Subgroup.coe_inv, Prod.fst_inv, LinearIsometryEquiv.inv_def,
                LinearIsometryEquiv.symm_apply_apply] using h'
            rw [hCutZero _ hi, hCutZero _ hz]
        let cutSq := fun z : V => (cut z)^2
        have hCutSqSupp : tsupport cutSq ⊆ Q := by
          simp only [cutSq, pow_two]
          exact (tsupport_mul_subset_left (f := cut) (g := cut)).trans hCutSupp
        have hSquareRange (q : P) : 0 ≤ (χ q)^2 ∧ (χ q)^2 ≤ 1 := by
          have hq := hχRange q
          exact ⟨sq_nonneg _, by nlinarith only [hq.1, hq.2, mul_nonneg hq.1 (sub_nonneg.mpr hq.2)]⟩
        obtain ⟨hPhEc, hPhOff⟩ := hPhysical r hr hrR
        obtain ⟨Dret, hDret, hRet⟩ :=
          OriginalASDLocalizedEquivariantHighSolutionReturnsItsActualNativePatch.the_same_compact_equivariant_scalar_solution_returns_its_actual_native_higher_patch
            S (by exact_mod_cast hν) hGeom (fun p => (hFrames p).1) (fun p => (hFrames p).2.2.2)
            s Γ hFromDeck hToDeck q₀ k x₀ R r hr hrR hCenterDeck hClosedU hBox hChart
            hPhEc hPhOff (fun q => (χ q)^2) cutSq ((hχ.continuous.pow 2).measurable)
            hSquareRange (fun q hq => by
              rw [hχOff q (fun hqw => hq (Set.image_mono hRadialSupp hqw))]
              simp)
            (hCut.pow 2) hCutSqSupp
            (fun a z => congrArg (fun t : ℝ => t^2) (hCutDeck a z))
            (fun z => congrArg (fun t : ℝ => t^2) (hCutOff z)) Xhigh hXhigh
        obtain ⟨u, jets, hAct, hURead, hZero, hWeak⟩ := hJets
        obtain ⟨out, _, _, _, _, hOut0⟩ := hRet u T hAct hT hURead jets hZero hWeak
        exact ⟨out,hNativeRead χ out hOut0⟩
    · let a : P := ⟨xo, hx⟩
      let c := extChartAt (𝓡 4) a
      let toAmbient := (Subtype.val : P → M) ∘ c.symm
      obtain ⟨L, R, Uhat, hUhat, _, hComp, hInside, hρSmooth, hρPos, hWeightChart, _,
        _, gram, lower, zero, _, _, _, _, _, _, hΩ, radius, hRadius, hClosedBall,
        hHigher⟩ :=
        OriginalASDActualRegularWeakSolutionGainsTwoOrdersOnItsSameChart.the_same_original_solution_and_source_give_the_actual_regular_chart_higher_weak_jets
          S hGeom hφ hPos hAdj hTan Aphys DA a
      let rOut := radius / 2
      let rSmall := rOut / 2
      have hRout : 0 < rOut := half_pos hRadius
      have hSmall : 0 < rSmall := half_pos hRout
      have hrLess : rOut < radius := half_lt_self hRadius
      have hBall : Metric.closedBall (0 : V) rSmall ⊆ Uhat :=
        (Metric.closedBall_subset_closedBall (le_trans (half_le_self hRout.le) hrLess.le)).trans hClosedBall
      let coord (z : V) := c a + L z
      let σ : V ≃ₜ V := L.toHomeomorph.trans (Homeomorph.addLeft (c a))
      have hσ (z : V) : σ z = coord z := rfl
      let W := Metric.ball (0 : V) rSmall
      let coordWindow := σ '' W
      have hCoordWindow : IsOpen coordWindow := σ.isOpenMap _ Metric.isOpen_ball
      have haCoord : c a ∈ coordWindow := by
        refine ⟨0, Metric.mem_ball_self hSmall, ?_⟩
        simp only [hσ, coord, map_zero, add_zero]
      obtain ⟨Q, seed, η, Φ, Ψ, plate, hQ, hQV, _, hSeed, _, _, _, _, hSeedIn,
        hWideCompact, _, hSmoothAmbient, _, hRange, hAmbientSupport, _,
        _, hPlate, haPlate, _, hPlateOne, hLift⟩ :=
        OriginalASDRegularBodyBumpsHaveTheirActualAmbientAndFullAxisReads.same_regular_chart_yields_nested_physical_bumps_with_every_actual_native_lift
          S a Set.univ coordWindow isOpen_univ (mem_univ _) hCoordWindow haCoord
      let wide := toAmbient '' tsupport seed
      have hOffΦ (x : M) (hx : x ∉ wide) : Φ x = 0 := by
        by_contra hne
        exact hx (hAmbientSupport (subset_closure hne))
      have hLiftΦ (s : Completion.Surface disk) :
          ∃ f : V → ℝ, Lift (fun p : P => Φ p.val) s f ∧ Set.EqOn f (Φ ∘ cover s) (U s) := by
        obtain ⟨hDiff, _, hDeck, hRead⟩ := hLift s
        refine ⟨Φ ∘ cover s, ⟨hDiff, ?_, fun z => (hRead z).1⟩, ?_⟩
        · exact fun j z hz => (hDeck j).1 hz
        · exact fun _ _ => rfl
      refine ⟨none, Q, seed, plate, wide, Φ, hPlate, haPlate, hPlateOne,
        hSmoothAmbient.continuous, (fun x => (hRange x).1.1),
        hSmoothAmbient.comp (contMDiff_subtype_val (I := 𝓡 4) (U := G.complementOpen)),
        hWideCompact, hOffΦ, hLiftΦ, (by simp), ?_⟩
      intro χ hχ hχRange hχOff _
      have hQTarget : Q ⊆ c.target := hQV.trans inter_subset_left
      have hQWindow : Q ⊆ coordWindow := hQV.trans inter_subset_right
      have hSeedQ : tsupport seed ⊆ Q := hSeedIn.trans interior_subset
      have hχOffCoord : ∀ q : P, c q ∉ Q → χ q = 0 := by
        intro p hp
        apply hχOff p
        rintro ⟨z, hz, hz'⟩
        have hq : c.symm z = p := Subtype.ext hz'
        apply hp
        rw [← hq, c.right_inv (hQTarget (hSeedQ hz))]
        exact hSeedQ hz
      let f : V → ℝ := c.target.indicator (χ ∘ c.symm)
      have hLocalF : Set.EqOn f (χ ∘ c.symm) c.target :=
        fun z hz => Set.indicator_of_mem hz _
      have hFoff (z : V) (hz : z ∉ Q) : f z = 0 := by
        by_cases ht : z ∈ c.target
        · rw [hLocalF ht]
          apply hχOffCoord
          rwa [c.right_inv ht]
        · exact Set.indicator_of_notMem ht _
      have hFTsupport : tsupport f ⊆ Q :=
        closure_minimal (fun z hz => by by_contra hq; exact hz (hFoff z hq)) hQ.isClosed
      have hf : ContDiff ℝ ∞ f := by
        rw [contDiff_iff_contDiffAt]
        intro z
        by_cases ht : z ∈ c.target
        · have hc : ContDiffOn ℝ ∞ (χ ∘ c.symm) c.target :=
            (hχ.comp_contMDiffOn (contMDiffOn_extChartAt_symm a)).contDiffOn
          exact (hc.contDiffAt ((isOpen_extChartAt_target (I := 𝓡 4) a).mem_nhds ht)).congr_of_eventuallyEq
            (Filter.eventually_of_mem ((isOpen_extChartAt_target (I := 𝓡 4) a).mem_nhds ht) hLocalF)
        · have hz : z ∉ Q := fun hq => ht (hQTarget hq)
          exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
            (Filter.eventually_of_mem (hQ.isClosed.isOpen_compl.mem_nhds hz) (fun x hx => hFoff x hx))
      have hWTarget : coord '' W ⊆ c.target := by
        rintro _ ⟨z, hz, rfl⟩
        exact (hInside (subset_closure (hBall (Metric.ball_subset_closedBall hz)))).1.1
      obtain ⟨Qhat, hQhatEq, hQhat, hQhatW, hSuppHat, hHatEq⟩ :=
        compact_affine_cutoff σ c.symm W Q f χ hQ hQWindow
          (fun _ hz => hLocalF (hWTarget hz)) hFTsupport
      have hχOut (q : P) (hq : q ∉ c.symm '' (coord '' Qhat)) : χ q = 0 := by
        apply hχOff q
        rintro ⟨z, hz, hval⟩
        have hzQ := hSeedQ hz
        exact hq ⟨z, ⟨σ.symm z, by rw [hQhatEq]; exact ⟨z, hzQ, rfl⟩, σ.apply_symm_apply z⟩, Subtype.ext hval⟩
      let cut := f ∘ σ
      have hσSmooth : ContDiff ℝ ∞ (σ : V → V) := contDiff_const.add L.contDiff
      have hCutSqSupp : tsupport (fun z => (cut z)^2) ⊆ Qhat := by
        simp only [pow_two]
        exact (tsupport_mul_subset_left (f := cut) (g := cut)).trans hSuppHat
      let jac := |LinearMap.det L.toLinearEquiv.toLinearMap|
      have hdet : LinearMap.det L.toLinearEquiv.toLinearMap ≠ 0 := L.toLinearEquiv.isUnit_det'.ne_zero
      have hHaar : Measure.map coord (volume : Measure V) = ENNReal.ofReal jac⁻¹ • volume := by
        have hmap : Measure.map (L : V → V) (volume : Measure V) =
            ENNReal.ofReal |(LinearMap.det L.toLinearEquiv.toLinearMap)⁻¹| • volume :=
          Measure.map_linearMap_addHaar_eq_smul_addHaar (μ := volume) hdet
        have ht : Measurable (c a + ·) := measurable_const.add measurable_id
        change Measure.map ((c a + ·) ∘ L) _ = ENNReal.ofReal jac⁻¹ • volume
        rw [← Measure.map_map ht L.continuous.measurable, hmap, Measure.map_smul _ ht.aemeasurable,
          (measurePreserving_add_left (volume : Measure V) (c a)).map_eq, abs_inv]
      obtain ⟨Qout, _, _, _, Dret, hDret, hRet⟩ :=
        OriginalASDRegularHighNativeReturnHasTheSameNormalizedCutoff.the_actual_regular_high_native_return_has_the_same_normalized_zeroth_value
          S hGeom (fun p => (hFrames p).1) (fun p => (hFrames p).2.2.2)
          a L R rSmall hSmall (abs_pos.mpr hdet) hHaar
          (fun _ hz => (hInside (subset_closure (hBall hz))).2)
          (by rintro _ ⟨z,hz,rfl⟩; exact (hInside (subset_closure (hBall hz))).1)
          (hWeightChart.mono (Metric.ball_subset_closedBall.trans hBall))
          hWeightSmooth.continuous.measurable hPos Qhat hQhat hQhatW
          (fun q => (χ q)^2) (fun z => (cut z)^2)
          ((hχ.continuous.pow 2).measurable)
          (fun q hq => by rw [hχOut q hq]; simp)
          ((hf.comp hσSmooth).pow 2) hCutSqSupp
          (fun z hz => congrArg (fun t : ℝ => t^2) (hHatEq z hz))
          k Xhigh hXhigh
      let I0 := TensorHSReadout.Index 4 ASDDomains.coefficientDimension 0
      let F := EuclideanSpace ℝ (Fin (Fintype.card I0))
      let vol := (volume : Measure V)
      let B := Metric.ball (0 : V) rOut
      let flat := vol.restrict B
      let U := AdjointTensorChartReadout.chartDomain E J a
      let ρ := fun z => jac * AdjointCoordinateDensity.density G g a (coord z)
      let phys := (vol.restrict Uhat).withDensity (fun z => ENNReal.ofReal (ρ z))
      let outer := flat.withDensity (fun z => ENNReal.ofReal (ρ z))
      let read0 := AdjointTensorChartReadout.localReadout E J (p := 0) g a (stdOrthonormalBasis ℝ ad)
      have hClose : Metric.closedBall (0 : V) rOut ⊆ Uhat :=
        (Metric.closedBall_subset_closedBall hrLess.le).trans hClosedBall
      have hMaps : MapsTo coord Uhat U := fun _ hz => (hInside (subset_closure hz)).1
      let Q₁ := coord '' Metric.closedBall (0 : V) rOut
      let O := coord '' B
      have hQ₁U : Q₁ ⊆ U := by
        rintro z ⟨x, hx, rfl⟩
        exact hMaps (hClose hx)
      have hQ₁ : IsCompact Q₁ := (isCompact_closedBall (0 : V) rOut).image σ.continuous
      have hO : IsOpen O := σ.isOpenMap B Metric.isOpen_ball
      have hOQ : O ⊆ Q₁ := Set.image_mono Metric.ball_subset_closedBall
      have hPre : coord ⁻¹' O = B := Set.preimage_image_eq _ σ.injective
      obtain ⟨D, hD, native, hNativeBound, _, hNativeWeak, hNativeZero⟩ :=
        OriginalASDCompletedRegularHighTargetHasItsSameOrdinaryJets.the_same_completed_regular_scalar_target_has_every_ordered_read_and_its_actual_physical_zero
          S hGeom hφ hPos a Q₁ O hQ₁ hQ₁U hO hOQ h (Xs h) (hXs h)
      let fld := vol.restrict O
      let rotate (y : (Xs h)) (w : (List (Fin 4))) : Lp F 2 fld :=
        R.toLinearIsometry.toContinuousLinearMap.compLp (native w y)
      have hRotWeak := reindex_weak (B := O) (k := h) (jets := fun w => native w y) R
        (fun w i hl v hv => hNativeWeak y w i hl v hv.1 hv.2.1 hv.2.2)
      have hRead : val Fy =ᵐ[μ] (fun p => y.val.ofLp 0 p) := by
        have hh := hFzero
        rw [hxy] at hh
        exact hh
      obtain ⟨_, _, move, hMoveWeak, hMoveZero, _⟩ :=
        affine_weak_transport (Fintype.card I0) h (c a) L O B hO hPre
      have hRotZero : (fun z : V => rotate y [] z) =ᵐ[fld] (fun z => R (read0 Fy z)) := by
        filter_upwards [R.toLinearIsometry.toContinuousLinearMap.coeFn_compLp (native [] y),
          hNativeZero y Fy hRead] with z hz hy
        exact hz.trans (congrArg R hy)
      let source := move (rotate y)
      have hs := hMoveWeak (rotate y) hRotWeak
      have hsrc : (fun z : V => source [] z) =ᵐ[flat] (fun z => R (read0 Fy (coord z))) :=
        hMoveZero (rotate y) (fun z => R (read0 Fy z)) hRotZero
      have hBsub : B ⊆ Uhat := Metric.ball_subset_closedBall.trans hClose
      have hAc : flat ≪ outer := by
        have hh : AEMeasurable ρ flat :=
          (hρSmooth.continuousOn.mono hBsub).aemeasurable Metric.isOpen_ball.measurableSet
        apply withDensity_absolutelyContinuous' hh.ennreal_ofReal
        filter_upwards [ae_restrict_mem (μ := vol) (s := B) Metric.isOpen_ball.measurableSet] with z hz
        exact (ENNReal.ofReal_pos.mpr (hρPos z (hBsub hz))).ne'
      have hOuter : outer ≤ phys := by
        have heq : phys.restrict B = outer := by
          dsimp only [outer,phys,flat]
          rw [restrict_withDensity Metric.isOpen_ball.measurableSet, Measure.restrict_restrict_of_subset hBsub]
        exact heq ▸ Measure.restrict_le_self
      obtain ⟨_,_,applyGain⟩ := hHigher rOut hRout hrLess h
      obtain ⟨uG,fG,huG,hfG,_,_,_,uB,fB,huB,hfB,_,_,_,gain⟩ :=
        applyGain T Fy hT hF (ordinaryGreen _ hΩ)
      have hSourceRead : (fun z : V => source [] z) =ᵐ[flat] (fun z => fB z) :=
        hsrc.trans (hAc.ae_eq (hfB.trans (hfG.filter_mono (ae_mono hOuter)))).symm
      obtain ⟨jets,hZero,hWeak,_⟩ := gain source hSourceRead hs
      have hZero' := hZero.trans ((hAc.ae_eq (huB.trans (huG.filter_mono (ae_mono hOuter)))).filter_mono
        (ae_mono (Measure.restrict_mono (Metric.ball_subset_ball (half_le_self hRout.le)) le_rfl)))
      have heq : h+2=k := by change S.order-1+2=S.order+1; omega
      rw [heq] at hWeak
      obtain ⟨out, _, _, _, _, hOut0⟩ :=
        hRet T hT jets hZero' (fun w i hw v hv hvc hvs => hWeak w i hw v ⟨hv,hvc,hvs⟩)
      exact ⟨out,hNativeRead χ out hOut0⟩
  choose site Q seed plate wide Φ hPlate hCenter hPlateOne hContinuous hNonneg hSmooth hCompact hOff
    hLift hSeed hReturn using hAtlasAtoms
  have hCover : supportBody ⊆ ⋃ i : ULift.{u} M, plate i.down :=
    fun x _ => Set.mem_iUnion_of_mem (ULift.up x) (hCenter x)
  obtain ⟨n, idx, _, hχSmooth, hχOff, hχPartition, _, hχLift⟩ :=
    OriginalASDLocalBodyPlateausGiveTheActualFiniteNativeSquarePartition.the_actual_compact_body_has_a_finite_native_square_partition_from_its_same_open_plateaus
      S supportBody hNativeBodyCompact bodyCut (fun e q => endWeight e q.val) hbodyCutSmooth
      (fun q => (hNativeBodyNonneg q.val).1) hbodyCutOff (fun q => hNativePartition q.val) hbodyCutLift
      (ULift.{u} M) (fun i => plate i.down) (fun i => Φ i.down) (fun i => wide i.down)
      (fun i => ⟨hPlate i.down, hPlateOne i.down⟩) hCover
      (fun i => ⟨hContinuous i.down, hNonneg i.down, hSmooth i.down⟩)
      (fun i => ⟨hCompact i.down, hOff i.down⟩) (fun i => hLift i.down)
      (fun i => site i.down) (fun i => Q i.down) (fun i => seed i.down)
      (fun i => hSeed i.down)
  let ψ (i : Fin n) (q : P) := Φ (idx i).down q.val
  let χ (i : Fin n) (q : P) := bodyCut q * ψ i q / Real.sqrt (∑ j, (ψ j q)^2)
  have hSquare (q : P) : (∑ i, (χ i q)^2) = (bodyWeight q.val)^2 := by
    have hp := hNativePartition q.val
    rw [hSameBody] at hp
    have hq := hχPartition q
    change (∑ i, (χ i q)^2) + (endWeight false q.val)^2 + (endWeight true q.val)^2 = 1 at hq
    linarith only [hp, hq]
  have hFinite (i : Fin n) :
      ∃ out : Xs k, (fun q : P => out.val.ofLp 0 q) =ᵐ[μ]
        fun q => (χ i q)^2 • x.val.ofLp 0 q :=
    hReturn (idx i).down (χ i) (hχSmooth i).1 (hχSmooth i).2
      (fun q hq => hχOff i q (fun h => hq h.2)) (hχLift i)
  choose piece hPieceZero using hFinite
  let body : Xs k := ∑ i, piece i
  refine ⟨body,?_⟩
  have hAll : ∀ᵐ q ∂μ, ∀ i, (piece i).val.ofLp 0 q = (χ i q)^2 • x.val.ofLp 0 q :=
    ae_all_iff.mpr hPieceZero
  have hSum := coe_jet_sum _ Finset.univ (fun i => (piece i).val) 0
  have hval : body.val = ∑ i, (piece i).val :=
    map_sum (Xs k).subtype piece Finset.univ
  rw [hval]
  filter_upwards [hSum, hAll] with q hq hzero
  rw [hq]
  have hTerms : (∑ i, (piece i).val.ofLp 0 q) = ∑ i, (χ i q)^2 • x.val.ofLp 0 q :=
    Finset.sum_congr rfl fun i _ => hzero i
  rw [hTerms, ← Finset.sum_smul, hSquare q]


open Lean in
run_cmd do
  let env ← getEnv
  let rows : List (Name × List (Name × Nat)) := [
    (``KnotHolonomy.ProofExecution20261113.OriginalBothActualScalarEndsAndBodyReturnTheFullHighLift.full_ambient_green_of_the_same_core_reference, [(``KnotHolonomy.ProofExecution20261113.OriginalASDRegularWeightSuppliesItsSamePositiveAxisLiftAndExactEndDrift.the_original_regular_weight_has_the_same_positive_full_axis_lift_and_signed_end_jets, 8),
      (``KnotHolonomy.ProofExecution20261113.OriginalASDActualOpenEndsSupplyTheSameGlobalTimeAndProductCylinder.the_original_two_open_ends_supply_the_literal_region_time_origins_and_product_measure, 6),
      (``KnotHolonomy.ProofExecution20261113.OriginalASDSameMovingFullAxisCutoffSuppliesEveryActualGreenTest.the_same_original_moving_two_end_cutoff_has_compact_full_cover_green_data, 9),
      (``KnotHolonomy.ProofExecution20261113.OriginalASDActualSmoothFullAxisTestsEnterTheCompactPhysicalStripCore.the_same_full_axis_ambient_compact_scalar_is_an_actual_core_value, 8),
      (``KnotHolonomy.ProofExecution20261113.OriginalASDReferenceScalarWeightHasItsActualReciprocalGreenAdjoint.the_actual_weighted_reference_operator_and_reciprocal_weight_have_their_same_volume_green_identity, 12),
      (``native_scalar_delta_agrees_on_smooth_tensor_germs, 11),
      (``integral_inner_toLp, 2),
      (``dense_closure_inclusion, 1),
      (``KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient.original_smooth_scalar_mul_tensor, 7)]),
    (``KnotHolonomy.ProofExecution20261113.OriginalBothActualScalarEndsAndBodyReturnTheFullHighLift.the_same_two_reducible_ends_and_body_give_the_actual_full_high_scalar_lift, [(``KnotHolonomy.ProofExecution20261113.OriginalASDScalarHigherJetRestrictsToTheSameLowerPhysicalDomain.the_same_original_completed_scalar_jet_has_a_bounded_faithful_order_restriction, 8),
      (``KnotHolonomy.ProofExecution20261113.OriginalBothActualScalarEndsLiftTheirSameLowSolution.the_same_low_solution_has_both_actual_high_end_weighted_pieces, 19),
      (``KnotHolonomy.ProofExecution20261113.OriginalASDRegularWeightSuppliesItsSamePositiveAxisLiftAndExactEndDrift.the_original_regular_weight_has_the_same_positive_full_axis_lift_and_signed_end_jets, 8),
      (``KnotHolonomy.ProofExecution20261113.OriginalBothActualScalarEndsAndBodyReturnTheFullHighLift.full_ambient_green_of_the_same_core_reference, 11),
      (``KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient.original_zero_weighted_jet_eq_weighted_tensor, 6),
      (``KnotHolonomy.ProofExecution20261113.OriginalASDLinearRankZeroPhysicalRepresentativesFeedItsSameEndGraph.the_actual_weighted_scalar_completions_have_one_linear_physical_representative_choice, 5),
      (``KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient.original_actual_adjoint_connection_difference_oneform_is_native_smooth, 7),
      (``KnotHolonomy.ProofExecution20261113.OriginalASDSmoothAdjointAdditionHasTheActualInducedConnection.the_actual_smooth_adjoint_one_form_gives_the_original_su2_and_native_adjoint_connections, 7),
      (``KnotHolonomy.ProofExecution20261113.OriginalASDEndSquareCutoffsHaveTheirSameFullAxisFirstAndSecondJets.the_same_original_end_and_body_cutoffs_have_actual_full_axis_covariant_jets, 6),
      (``KnotHolonomy.ProofExecution20261113.OriginalASDActualExtendedScalarSolutionSatisfiesItsInhomogeneousRegularWeakForm.the_same_original_extended_scalar_solution_has_the_actual_normalized_inhomogeneous_weak_form, 18),
      (``KnotHolonomy.ProofExecution20261113.OriginalASDAtlasChartHasItsActualFiniteDeckAndAxisCenter.same_original_axis_chart_has_its_actual_finite_free_punctured_deck, 6),
      (``KnotHolonomy.ProofExecution20261113.OriginalASDActualUniformizingCokernelChartHasItsMeasureAndDeckInputs.the_same_actual_cone_cover_preserves_the_native_measure_and_reciprocal_deck_read, 11),
      (``KnotHolonomy.ProofExecution20261113.OriginalASDWeightedReferenceLaplacianHasItsLiteralFullCoverCoefficients.the_actual_normalized_reference_scalar_laplacian_has_its_same_full_cover_principal_and_lower_fields, 11),
      (``abstract_cover_fields, 1),
      (``KnotHolonomy.ProofExecution20261113.OriginalASDConeDensityPreservesTheActualDeckTestsAndOffAxisMeasure.the_same_original_cone_density_controls_full_cover_and_punctured_tests, 3),
      (``KnotHolonomy.ProofExecution20261113.OriginalASDReferenceInhomogeneousWeakEquationEntersEveryActualFullAxisCover.the_two_native_values_satisfy_the_same_inhomogeneous_reference_weak_equation_on_the_full_axis, 20),
      (``arbitrary_center_ball_has_centered_box, 4),
      (``KnotHolonomy.ProofExecution20261113.OriginalASDExistingFullAxisPairHasItsSameShiftedPrimalEquation.the_same_actual_full_axis_pair_changes_to_the_weight_squared_density, 17),
      (``KnotHolonomy.ProofExecution20261113.OriginalASDReferenceEquationReturnsTheSameOrderedJetsOnShrunkenPhysicalBalls.the_same_original_reference_pair_has_two_more_jet_orders_on_each_shrunken_physical_ball, 14),
      (``KnotHolonomy.ProofExecution20261113.OriginalASDArbitraryCenterAxisBodyHasItsActualHigherWindows.PhysicalForcingStep.off_axis_read_measure, 7),
      (``KnotHolonomy.ProofExecution20261113.OriginalASDArbitraryCenterAxisBodyPhysicalCoefficients.ClosedPhysicalDifference.the_actual_closed_weighted_connection_difference_has_the_same_local_higher_jets, 40),
      (``KnotHolonomy.ProofExecution20261113.OriginalASDClosedLowSolutionReadMatchesItsSamePhysicalCoverValue.the_same_native_two_order_solution_has_its_actual_normalized_zero_slot_on_every_ball, 22),
      (``KnotHolonomy.ProofExecution20261113.OriginalASDHigherScalarTargetReadsTheSameLowForcingValue.the_same_high_scalar_target_has_its_original_cover_jets_and_the_low_zero_slot, 27),
      (``KnotHolonomy.ProofExecution20261113.OriginalASDArbitraryCenterAxisBodyHasItsActualHigherWindows.PhysicalReferenceForcing.same_weak_right_hand_side, 9),
      (``KnotHolonomy.ProofExecution20261113.OriginalASDArbitraryCenterAxisBodyHasItsActualHigherWindows.PhysicalForcingStep.ae_of_conull_inclusion, 2),
      (``radial_plateau, 3),
      (``KnotHolonomy.ProofExecution20261113.OriginalASDFullAxisBodyBumpDescendsContinuouslyOnTheAmbient.same_full_axis_scalar_bump_has_the_literal_ambient_plateau_and_all_its_native_lifts, 6),
      (``KnotHolonomy.ProofExecution20261113.OriginalASDLocalizedEquivariantHighSolutionReturnsItsActualNativePatch.the_same_compact_equivariant_scalar_solution_returns_its_actual_native_higher_patch, 30),
      (``KnotHolonomy.ProofExecution20261113.OriginalASDActualRegularWeakSolutionGainsTwoOrdersOnItsSameChart.the_same_original_solution_and_source_give_the_actual_regular_chart_higher_weak_jets, 12),
      (``KnotHolonomy.ProofExecution20261113.OriginalASDRegularBodyBumpsHaveTheirActualAmbientAndFullAxisReads.same_regular_chart_yields_nested_physical_bumps_with_every_actual_native_lift, 10),
      (``compact_affine_cutoff, 8),
      (``KnotHolonomy.ProofExecution20261113.OriginalASDRegularHighNativeReturnHasTheSameNormalizedCutoff.the_actual_regular_high_native_return_has_the_same_normalized_zeroth_value, 25),
      (``KnotHolonomy.ProofExecution20261113.OriginalASDCompletedRegularHighTargetHasItsSameOrdinaryJets.the_same_completed_regular_scalar_target_has_every_ordered_read_and_its_actual_physical_zero, 15),
      (``reindex_weak, 2),
      (``affine_weak_transport, 8),
      (``KnotHolonomy.ProofExecution20261113.OriginalASDLocalBodyPlateausGiveTheActualFiniteNativeSquarePartition.the_actual_compact_body_has_a_finite_native_square_partition_from_its_same_open_plateaus, 19),
      (``coe_jet_sum, 4)])]
  for (decl,edges) in rows do
    let some (.thmInfo info) := env.find? decl | throwError "B3136 missing theorem {decl}"
    for (head, minimum) in edges do
      let some app := info.value.find? (fun e => e.getAppFn.isConstOf head && e.getAppNumArgs' ≥ minimum) |
        throwError "B3136 missing applied proof head {decl} {head} {minimum}"
      logInfo m!"B3136_ACTUAL_EDGE {decl} {head} argv={app.getAppNumArgs'}"
    let axs ← Lean.collectAxioms decl
    unless axs.all (fun x => [``propext, ``Classical.choice, ``Quot.sound].contains x) do
      throwError "B3136 unexpected axioms {decl} {axs}"
    logInfo m!"B3136_STD3 {decl} {axs}"

#print axioms the_same_two_reducible_ends_and_body_give_the_actual_full_high_scalar_lift
end KnotHolonomy.ProofExecution20261113.OriginalBothActualScalarEndsAndBodyReturnTheFullHighLift
