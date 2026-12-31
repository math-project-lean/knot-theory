import KnotHolonomy.ProofExecution20261113.OriginalASDOrdinaryProfilesGiveTheSameHighNativeEndReturn
import KnotHolonomy.ProofExecution20261113.OriginalASDActualShiftedAxisSeedsGiveItsUniformHighInputs
import KnotHolonomy.ProofExecution20261113.OriginalASDActualAxisProfilesSupplyTheFiniteNativeReturn
import KnotHolonomy.ProofExecution20261113.OriginalASDActualOrdinaryEndProfilesSupplyItsMixedCoverReturn
import KnotHolonomy.ProofExecution20261113.OriginalASDCanonicalEndReturnsGiveTheActualHigherInverse
import KnotHolonomy.ProofExecution20261113.OriginalASDMixedEndReturnsCompleteItsActualHighInverse
import KnotHolonomy.ProofExecution20261113.OriginalASDActualEndWindowsUseOnlyThreeBaseCutoffs
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndSquareWeightsHaveTheSameExactTimeProfiles
import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceLaplacianPreservesLocalJetEnergy
import KnotHolonomy.ProofExecution20261113.OriginalASDLocallyFiniteNativeJetPatchesSumInTheSameClosedDomain
import KnotHolonomy.ProofExecution20261113.OriginalASDTranslatedEndStripsHaveTheirSameNativeJetEnergyBound
import KnotHolonomy.ProofExecution20261113.OriginalASDActualCompactEndWindowsHaveAnOrbifoldPartition
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndStripCutoffsHaveUniformFullAxisCovariantJets
import KnotHolonomy.ProofExecution20261113.OriginalASDActualOpenEndsSupplyTheSameGlobalTimeAndProductCylinder
import KnotHolonomy.ProofExecution20261113.OriginalASDEndAnalyticWindowsCarryTheirActualFiniteCutoffCover
import KnotHolonomy.ProofExecution20261113.OriginalASDOrderZeroScalarCompletionReadsTheEntireActualCoefficientL2
import KnotHolonomy.ProofExecution20261113.OriginalASDActualExtendedScalarSolutionSatisfiesItsInhomogeneousRegularWeakForm
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularWeightSuppliesItsSamePositiveAxisLiftAndExactEndDrift
import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceEndSlabsHaveLiteralCompactFullAxisPlateaus
import KnotHolonomy.ProofExecution20261113.OriginalBothReducibleEndsHaveTheSameCompactScalarPerturbation
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientCoverGeometry
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientNativeScalarSecondJet

/- B3130: Actual two-end high regularity only. No compact body or full global lift claimed. -/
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

local instance (priority := high) actualTailLiftBorel
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk) :
    MeasurableSpace ↥G.complementOpen := borel (ASDGeometry.Complement G)
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.SphereIntegration
open OriginalASDSmoothPhysicalReadoutDeterminesAllItsActualJets
open scoped MatrixOrder
namespace KnotHolonomy.ProofExecution20261113.OriginalBothActualScalarEndsLiftTheirSameLowSolution
universe u

open private the_original_smooth_base_cutoff_returns_the_same_high_scalar_under_the_canonical_end_shift shifted_profile_eq shifted_small_strip_eq restrict_native_slot_energy_mono from KnotHolonomy.ProofExecution20261113.OriginalASDOrdinaryProfilesGiveTheSameHighNativeEndReturn
open private supportedInSmallerChartBall from KnotHolonomy.ProofExecution20261113.OriginalASDActualOrdinaryEndProfilesSupplyItsMixedCoverReturn
open private pad_finite_end_windows scalar_eq_zero_of_empty_tsupport translated_scalar_eq_zero zero_native_patch finite_positive_bound from KnotHolonomy.ProofExecution20261113.OriginalASDMixedEndReturnsCompleteItsActualHighInverse
open private finite_window_slot_support finite_window_zero_read finite_window_squared_norm from KnotHolonomy.ProofExecution20261113.OriginalASDCanonicalEndReturnsGiveTheActualHigherInverse
open private l2_energy from KnotHolonomy.ProofExecution20261113.OriginalASDTranslatedEndStripsHaveTheirSameNativeJetEnergyBound
open private KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndSquareWeightsHaveTheSameExactTimeProfiles.completed_height_smooth_on_original_end
  from KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndSquareWeightsHaveTheSameExactTimeProfiles


set_option linter.unusedVariables false in
theorem referenceRegularShift :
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
  let Dref := S.nativeAdjoint;
  let μ := S.measure;
  let ad := ASDAdjoint.AdjointModel;
  let endMap := fun e : Bool => ASDGeometry.openEndMap (d := disk) e;
  S.GeometryConditions →
  ∀ reducible : Bool → Prop,
    KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S reducible →
    S.EndWeightConditions reducible →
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
  ∀ (region : Bool → Set P) (readTime : Bool → P → ℝ),
      (∀ e, IsOpen (region e)) →
      (∀ e q, q ∈ region e ↔ ∃ (z : UnitS3 × Completion.PositiveTime)
        (hz : endMap e z ∉ Set.range (Completion.surfaceMap disk)),
        1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
      (∀ e z (hz : endMap e z ∉ Set.range (Completion.surfaceMap disk)), 1 < z.2.val →
        readTime e (ASDGeometry.endPoint G e z hz) = z.2.val) →
      let Z := CovariantSobolev.JetValue (n := 4)
        (r := ASDDomains.coefficientDimension) 0 0;
      let H := SU2HilbertTrace.HilbertSU2;
      let I := AdjointModelIdentification.modelIdentification.val;
      let Tensor := ASDAdjoint.CovariantTensor E 0;
      let val := fun (v : Tensor) (q : P) =>
        (CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) (p := 0)
          ad g q ASDDomains.coefficientBasis (v q) : Z);
      let dref := scalarNativeDeltaCore E J g S.reference.val.val Dref;
      let T := fun (v : Tensor) (q : P) =>
        S.weight q • dref (fun p => (S.weight p)⁻¹ • v p) q;
      let Test := fun (U : Set P) (v : Tensor) =>
        CovariantSobolev.SmoothTensor ad v ∧
        ∃ Kc : Set P, IsCompact Kc ∧ Kc ⊆ U ∧ ∀ q : P, q ∉ Kc → v q = 0;
      ∀ (e : Bool) (a : P) (Uend : Set P), IsOpen Uend → a ∈ Uend → Uend ⊆ region e →
          (∀ q ∈ Uend, readTime e q ∈ Ioo (23/16 : ℝ) (49/16)) →
          Continuous (readTime e) →
          ContMDiffOn (𝓡 4) 𝓘(ℝ, ℝ) ∞ (readTime e) Uend →
          let V := Model 4;
          let c := extChartAt (𝓡 4) a;
          let U := AdjointTensorChartReadout.chartDomain E J a;
          let W0 := EuclideanSpace ℝ (TensorHSReadout.Index 4 ASDDomains.coefficientDimension 0);
          let box := {z : V | ∀ i : Fin 4, z.ofLp i ∈ Set.Ioo (-Real.pi) Real.pi};
            let s := S.order;
            let Jet := fun p k : ℕ => ASDDomains.JetSpace μ p k;
            let Native := fun p k : ℕ => ASDDomains.SobolevJetSet E J S.atlas g μ S.reference.val.val Dref p k;
            let C2 := ASDDomains.OrbifoldCore E J S.atlas g μ S.reference.val.val Dref 0 2;
            let C0 := ASDDomains.OrbifoldCore E J S.atlas g μ S.reference.val.val Dref 0 0;
            let jet2 := ASDDomains.jetMap E J S.atlas g μ S.reference.val.val Dref 0 2;
            let jet0 := ASDDomains.jetMap E J S.atlas g μ S.reference.val.val Dref 0 0;
            4 ≤ s →
            ∀ (XA : Submodule ℝ (Jet 1 s)), (XA : Set (Jet 1 s)) = Native 1 s →
            ∀ (A : ASDAdjoint.CovariantTensor E 1) (aH : XA)
              (DA : ASDAdjoint.NativeAdjointConnection E J (ASDAdjoint.addToConnection E S.reference.val.val A)),
              CovariantSobolev.SmoothTensor ad A →
              (∀ᵐ q ∂μ, CFCMetricReadout.originalTensorReadout
                  (V := AdjV) (p := 1) ad g q ASDDomains.coefficientBasis (A q) = S.weight q • aH.val.ofLp 0 q) →
            ∀ (X : (j : ℕ) → Submodule ℝ (Jet 0 j)),
              (∀ j, (X j : Set (Jet 0 j)) = Native 0 j) →
              ∀ (L₀ Nref : X 2 →L[ℝ] X 0),
                (∀ (u : C2) (x : X 2), x.val = jet2 u →
                  let U := fun q => S.weight q • u.val.val q;
                  ∃ v : C0, v.val.val = (fun q => (S.weight q)⁻¹ • dref U q) ∧
                    (Nref x).val = jet0 v) →
                (∀ (u : C2) (x : X 2), x.val = jet2 u →
                  let U := fun q => S.weight q • u.val.val q;
                  let actual := scalarNativeDeltaCore E J g (ASDAdjoint.addToConnection E S.reference.val.val A) DA U;
                  (fun q => ((L₀-Nref) x).val.ofLp 0 q) =ᵐ[μ]
                    val (fun q => (S.weight q)⁻¹ • (actual q - dref U q))) →
                (∀ (U : Set P), IsOpen U → ∀ (v : Tensor), Test U v →
                  ∀ x : X 2,
                    (∫ q : P, inner ℝ (x.val.ofLp 0 q) (val (T v) q) ∂(μ.restrict U)) =
                      ∫ q : P, inner ℝ ((Nref x).val.ofLp 0 q) (val v q) ∂(μ.restrict U)) →
                ∃ (L : V ≃L[ℝ] V) (R : W0 ≃ₗᵢ[ℝ] ad) (Uhat : Set V) (radius : ℝ),
                  let coord := fun z : V => c a + L z;
                  let qMap := fun z : V => c.symm (coord z);
                  let Ω := c.source ∩ c ⁻¹' (coord '' Uhat);
                  IsOpen Uhat ∧ (0 : V) ∈ Uhat ∧ closure Uhat ⊆ coord ⁻¹' U ∩ box ∧
                  IsOpen Ω ∧ Ω ⊆ Uend ∧
                  0 < radius ∧ Metric.closedBall (0 : V) radius ⊆ Uhat ∧
                  let ball := Metric.ball (0 : V) radius;
                  ∀ (β : Fin 3 → P → ℝ),
                    (∀ j, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (β j) ∧ HasCompactSupport (β j) ∧
                      tsupport (β j) ⊆ qMap '' ball) →
                    ∃ D > (0 : ℝ),
                      ∀ (m : ℕ),
                        let mode := if m = 0 then (0 : Fin 3) else if m = 1 then 1 else 2;
                        let big := {q : P | q ∈ region e ∧ readTime e q ∈ Ioo ((5/4 : ℝ)+m) (13/4+m)};
                        let small := {q : P | q ∈ region e ∧ readTime e q ∈ Ioo ((23/16 : ℝ)+m) (49/16+m)};
                        let tail := {q : P | q ∈ region e ∧ 1+(m : ℝ) < readTime e q};
                        ∀ (f : OpenPartialHomeomorph P P), f.source = region e → f.target = tail →
                          (∀ (z : UnitS3 × Completion.PositiveTime) (ht : 1 < z.2.val)
                            (hz : endMap e z ∉ Set.range (Completion.surfaceMap disk)),
                            let hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg m;
                            f (ASDGeometry.endPoint G e z hz) =
                              ASDGeometry.endPoint G e (originalCylinderTimeShift (m : ℝ) hm z)
                                (original_actual_end_time_shift_preserves_complement G e z hz (m : ℝ) hm)) →
                          ∀ (γ : P → ℝ), ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ γ → tsupport γ ⊆ big →
                            (∀ q ∈ region e, γ (f q) = β mode q) →
                            ∀ (x : X 2) (y : X (s-1)), (L₀ x).val.ofLp 0 = y.val.ofLp 0 →
                              ∃ moved : X (s+1),
                                ((fun q : P => moved.val.ofLp 0 q) =ᵐ[μ] fun q => γ q • x.val.ofLp 0 q) ∧
                                (∀ j : Fin (s+1+1), ∀ᵐ q ∂μ, q ∉ big → moved.val.ofLp j q = 0) ∧
                                ‖moved‖^2 ≤ D *
                                  ((∑ j : Fin 3, ∫ q in big, ‖x.val.ofLp j q‖^2 ∂μ) +
                                    (∑ j : Fin (s-1+1), ∫ q in small, ‖y.val.ofLp j q‖^2 ∂μ)) := by
  classical
  intro K disk ν omega S G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := G.ambientSecondCountable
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
  letI : BorelSpace P := ⟨rfl⟩
  intro E J g Dref μ ad endMap hGeom reducible hRegular hWeights
    Adj AdjV Tan AdjMap TanMap preferredAdj fixedAdj preferredTan fixedTan hFrames
    region readTime hOpenReg hRegion hTime Z H I Tensor val dref T Test
    e a Uend hUendOpen haUend hUendSub hUTime _hTimeContinuous hTimeSmooth
    V c U W0 box s Jet Native C2 C0 jet2 jet0 hs XA hXA A aH DA hASmooth hARead
    X hX L₀ Nref hNativeRef hNativeDiff hRefWeak
  let ATime := Ioo (23/16 : ℝ) (49/16)
  have hATime : MeasurableSet ATime := measurableSet_Ioo
  obtain ⟨L, R, Uhat, radius, hUhat, hCenter, hInside, hΩOpen, hΩUend, hRadius,
    hClosedUhat, hCutoff⟩ :=
    the_original_smooth_base_cutoff_returns_the_same_high_scalar_under_the_canonical_end_shift
      S hGeom reducible hRegular hWeights hFrames region readTime hOpenReg hRegion hTime
      e a Uend hUendOpen haUend hUendSub ATime hATime hUTime hTimeSmooth
      hs XA hXA A aH DA hASmooth hARead X hX L₀ Nref hNativeRef hNativeDiff
  refine ⟨L, R, Uhat, radius, hUhat, hCenter, hInside, hΩOpen, hΩUend, hRadius,
    hClosedUhat, ?_⟩
  intro ball β hβ
  have hProfileBound (j : Fin 3) :=
    hCutoff (β j) (hβ j).1 (hβ j).2.1 (hβ j).2.2
  choose Dprofile hDprofilePos hDprofile using hProfileBound
  let D := ∑ j : Fin 3, Dprofile j
  have hDle (j : Fin 3) : Dprofile j ≤ D :=
    Finset.single_le_sum (fun i _ => (hDprofilePos i).le) (Finset.mem_univ j)
  refine ⟨D, (hDprofilePos 0).trans_le (hDle 0), ?_⟩
  intro m mode big small tail f hfSource hfTarget hfFormula
    γ _hγSmooth hγSupport hMove x y hEq
  have hSmallBig : small ⊆ big := by
    rintro q ⟨hq, hlo, hhi⟩
    exact ⟨hq, by linarith only [hlo], by linarith only [hhi]⟩
  have hBigTail : big ⊆ tail := by
    rintro q ⟨hq, hlo, _⟩
    exact ⟨hq, by linarith only [hlo]⟩
  obtain ⟨_, hWholeOpen, hReturn⟩ :=
    hDprofile mode (m : ℝ) (Nat.cast_nonneg m) f hfSource hfTarget hfFormula
  obtain ⟨moved, hRead, hSlots, hBound⟩ :=
    hReturn x y hEq (fun v hv => hRefWeak _ hWholeOpen v hv x)
  have hAlphaEq (decideTail : DecidablePred (· ∈ tail)) :
      @Set.piecewise P (fun _ => ℝ) tail (β mode ∘ f.symm) 0 decideTail = γ :=
    @shifted_profile_eq P _ f tail big decideTail hfTarget hBigTail (β mode) γ hγSupport
      (fun q hq => hMove q (hfSource ▸ hq))
  have hStripEq :
      {q : P | q ∈ {p : P | p ∈ region e ∧ 1 + (m : ℝ) < readTime e p} ∧
        readTime e q - (m : ℝ) ∈ ATime} = small :=
    shifted_small_strip_eq (region e) (readTime e) (m : ℝ)
  rw [hAlphaEq] at hRead
  rw [hStripEq] at hSlots hBound
  have hSupport (j : Fin (s + 1 + 1)) :
      ∀ᵐ q ∂μ, q ∉ big → moved.val.ofLp j q = 0 := by
    filter_upwards [hSlots j] with q hq
    exact fun hOutside => hq (fun hIn => hOutside (hSmallBig hIn))
  let xSmall := ∑ j : Fin 3, ∫ q in small, ‖x.val.ofLp j q‖ ^ 2 ∂μ
  let xBig := ∑ j : Fin 3, ∫ q in big, ‖x.val.ofLp j q‖ ^ 2 ∂μ
  let ySmall := ∑ j : Fin (s - 1 + 1), ∫ q in small, ‖y.val.ofLp j q‖ ^ 2 ∂μ
  have hLowEnergy : xSmall ≤ xBig := by
    apply Finset.sum_le_sum
    intro j _
    exact restrict_native_slot_energy_mono hSmallBig (x.val.ofLp j)
  have hXNonneg : 0 ≤ xBig :=
    Finset.sum_nonneg (fun j _ => integral_nonneg (fun q => sq_nonneg ‖x.val.ofLp j q‖))
  have hYNonneg : 0 ≤ ySmall :=
    Finset.sum_nonneg (fun j _ => integral_nonneg (fun q => sq_nonneg ‖y.val.ofLp j q‖))
  refine ⟨moved, hRead, hSupport, ?_⟩
  calc
    ‖moved‖ ^ 2 ≤ Dprofile mode * (xSmall + ySmall) := hBound
    _ ≤ Dprofile mode * (xBig + ySmall) :=
      mul_le_mul_of_nonneg_left (add_le_add hLowEnergy le_rfl) (hDprofilePos mode).le
    _ ≤ D * (xBig + ySmall) :=
      mul_le_mul_of_nonneg_right (hDle mode) (add_nonneg hXNonneg hYNonneg)

theorem actualRegular :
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
  let Dref := S.nativeAdjoint;
  let μ := S.measure;
  let ad := ASDAdjoint.AdjointModel;
  let endMap := fun e : Bool => ASDGeometry.openEndMap (d := disk) e;
  S.GeometryConditions →
  ∀ reducible : Bool → Prop,
    KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S reducible →
    S.EndWeightConditions reducible →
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
  ∀ (region : Bool → Set P) (readTime : Bool → P → ℝ),
      (∀ e, IsOpen (region e)) →
      (∀ e q, q ∈ region e ↔ ∃ (z : UnitS3 × Completion.PositiveTime)
        (hz : endMap e z ∉ Set.range (Completion.surfaceMap disk)),
        1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
      (∀ e z (hz : endMap e z ∉ Set.range (Completion.surfaceMap disk)), 1 < z.2.val →
        readTime e (ASDGeometry.endPoint G e z hz) = z.2.val) →
      let Z := CovariantSobolev.JetValue (n := 4)
        (r := ASDDomains.coefficientDimension) 0 0;
      let H := SU2HilbertTrace.HilbertSU2;
      let I := AdjointModelIdentification.modelIdentification.val;
      let Tensor := ASDAdjoint.CovariantTensor E 0;
      let val := fun (v : Tensor) (q : P) =>
        (CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) (p := 0)
          ad g q ASDDomains.coefficientBasis (v q) : Z);
      let dref := scalarNativeDeltaCore E J g S.reference.val.val Dref;
      let T := fun (v : Tensor) (q : P) =>
        S.weight q • dref (fun p => (S.weight p)⁻¹ • v p) q;
      let Test := fun (U : Set P) (v : Tensor) =>
        CovariantSobolev.SmoothTensor ad v ∧
        ∃ Kc : Set P, IsCompact Kc ∧ Kc ⊆ U ∧ ∀ q : P, q ∉ Kc → v q = 0;

      let V := Model 4;
      let M := Completion.Ambient disk;
      let s := S.order;
      let k := s+1;
      let h := s-1;
      let Jet := fun p k : ℕ => ASDDomains.JetSpace μ p k;
      let Native := fun p k : ℕ => ASDDomains.SobolevJetSet E J S.atlas g μ S.reference.val.val Dref p k;
      let C2 := ASDDomains.OrbifoldCore E J S.atlas g μ S.reference.val.val Dref 0 2;
      let C0 := ASDDomains.OrbifoldCore E J S.atlas g μ S.reference.val.val Dref 0 0;
      let jet2 := ASDDomains.jetMap E J S.atlas g μ S.reference.val.val Dref 0 2;
      let jet0 := ASDDomains.jetMap E J S.atlas g μ S.reference.val.val Dref 0 0;
      4 ≤ s →
      ∀ (XA : Submodule ℝ (Jet 1 s)), (XA : Set (Jet 1 s)) = Native 1 s →
      ∀ (A : ASDAdjoint.CovariantTensor E 1) (aH : XA)
        (DA : ASDAdjoint.NativeAdjointConnection E J (ASDAdjoint.addToConnection E S.reference.val.val A)),
        CovariantSobolev.SmoothTensor ad A →
        (∀ᵐ q ∂μ, CFCMetricReadout.originalTensorReadout
            (V := AdjV) (p := 1) ad g q ASDDomains.coefficientBasis (A q) = S.weight q • aH.val.ofLp 0 q) →
      ∀ (X : (j : ℕ) → Submodule ℝ (Jet 0 j)),
        (∀ j, (X j : Set (Jet 0 j)) = Native 0 j) →
        ∀ (L₀ Nref : X 2 →L[ℝ] X 0),
          (∀ (u : C2) (x : X 2), x.val = jet2 u →
            let U := fun q => S.weight q • u.val.val q;
            ∃ v : C0, v.val.val = (fun q => (S.weight q)⁻¹ • dref U q) ∧
              (Nref x).val = jet0 v) →
          (∀ (u : C2) (x : X 2), x.val = jet2 u →
            let U := fun q => S.weight q • u.val.val q;
            let actual := scalarNativeDeltaCore E J g (ASDAdjoint.addToConnection E S.reference.val.val A) DA U;
            (fun q => ((L₀-Nref) x).val.ofLp 0 q) =ᵐ[μ]
              val (fun q => (S.weight q)⁻¹ • (actual q - dref U q))) →
            (∀ (U : Set P), IsOpen U → ∀ (v : Tensor), Test U v →
              ∀ x : X 2,
                (∫ q : P, inner ℝ (x.val.ofLp 0 q) (val (T v) q) ∂(μ.restrict U)) =
                  ∫ q : P, inner ℝ ((Nref x).val.ofLp 0 q) (val v q) ∂(μ.restrict U)) →
            let cyl := UnitS3 × Completion.PositiveTime;
            let off := fun e (z : cyl) => endMap e z ∉ Set.range (Completion.surfaceMap disk);
            let em := endMap;
            let r := readTime;
            let Am := fun e m => em e '' {z : cyl | z.2.val ∈ Icc ((3/2 : ℝ)+m) (3+m)};
            let strip := fun e m => {q : P | q ∈ region e ∧ readTime e q ∈ Ioo ((5/4 : ℝ)+m) (13/4+m)};
            let small := fun e m => {q : P | q ∈ region e ∧ readTime e q ∈ Ioo ((23/16 : ℝ)+m) (49/16+m)};
            let tail := fun e m => {q : P | q ∈ region e ∧ 1+(m : ℝ) < readTime e q};
            let mode := fun m : ℕ => if m = 0 then (0 : Fin 3) else if m = 1 then 1 else 2;
            let SmoothLift := fun (χ : M → ℝ) =>
              ∀ s : Completion.Surface disk,
                let C := S.atlas.charts s;
                let U := ASDGeometry.uniformizingSource G ν C.chart;
                let Φ := ASDGeometry.uniformizingMap G ν C.chart;
                ContDiffOn ℝ ∞ (χ ∘ Φ) U ∧
                  ∀ a : ℤ, Set.EqOn ((χ ∘ Φ) ∘ ASDAdjoint.deckCoordinates ν a) (χ ∘ Φ) U;
            let ShiftData := fun (f : Bool → ℕ → OpenPartialHomeomorph P P) =>
              ∀ e m, (f e m).source = region e ∧ (f e m).target = tail e m ∧
                ContMDiffOn (𝓡 4) (𝓡 4) ∞ (f e m) (f e m).source ∧
                ContMDiffOn (𝓡 4) (𝓡 4) ∞ (f e m).symm (f e m).target ∧
                (∀ q ∈ region e, r e (f e m q) = r e q + m) ∧
                (∀ q ∈ region e, ∀ v w : TangentSpace (𝓡 4) q,
                  g.tensor q v w = g.tensor (f e m q)
                    (mfderiv (𝓡 4) (𝓡 4) (f e m) q v) (mfderiv (𝓡 4) (𝓡 4) (f e m) q w)) ∧
                (∀ (z : cyl) (ht : 1 < z.2.val) (hz : off e z),
                  let hShift : 0 ≤ (m : ℝ) := Nat.cast_nonneg m;
                  f e m (ASDGeometry.endPoint G e z hz) =
                    ASDGeometry.endPoint G e (originalCylinderTimeShift (m : ℝ) hShift z)
                      (original_actual_end_time_shift_preserves_complement G e z hz (m : ℝ) hShift)) ∧
                let push : P → P := by classical exact (region e).piecewise (f e m) id;
                MeasurePreserving push (μ.restrict (region e)) (μ.restrict (tail e m));
            ∀ Ω : Bool → Set M,
              (∀ e, IsOpen (Ω e)) →
              (∀ e, Continuous (readTime e) ∧
                ContMDiffOn (𝓡 4) 𝓘(ℝ,ℝ) ∞ (readTime e) ((Subtype.val : P → M) ⁻¹' Ω e)) →
              (∀ e q, q.val ∈ Ω e → q ∈ region e ∧ readTime e q ∈ Ioo (23/16 : ℝ) (49/16)) →
              ∃ (L : Bool → P → V ≃L[ℝ] V) (rOrd : Bool → P → ℝ),
                (∀ e a, a.val ∈ Ω e → 0 < rOrd e a) ∧
                  let RegularWindow := fun (e : Bool) (W : Set M) =>
                    ∃ (a : P) (r : ℝ), a.val ∈ Ω e ∧ 0 < r ∧ r < rOrd e a ∧
                      let c := extChartAt (𝓡 4) a;
                      let coord := fun z : V => c a + L e a z;
                      let qMap := fun z : V => c.symm (coord z);
                      let shell := Metric.closedBall (0 : V) r;
                      let ball := Metric.ball (0 : V) r;
                      shell ⊆ coord ⁻¹' AdjointTensorChartReadout.chartDomain S.bundle S.adjoint a ∧
                      W = (Subtype.val : P → M) '' (qMap '' ball) ∧
                      IsCompact ((Subtype.val : P → M) '' (qMap '' shell)) ∧
                      (Subtype.val : P → M) '' (qMap '' shell) ⊆ Ω e ∧
                      ∀ (f : M → ℝ), ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ f → HasCompactSupport f → tsupport f ⊆ W →
                        let β := fun q : P => f q.val;
                        ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ β ∧ HasCompactSupport β ∧ tsupport β ⊆ qMap '' ball;
                  let LocalReturn := fun (e : Bool) (W : Set M) =>
                    ∀ β : Fin 3 → M → ℝ,
                      (∀ j, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (β j) ∧ HasCompactSupport (β j) ∧
                        tsupport (β j) ⊆ W ∧ tsupport (β j) ⊆ Am e 0 ∧ SmoothLift (β j) ∧
                        (∀ q : M, 0 ≤ β j q ∧ β j q ≤ 1)) →
                      ∃ D > (0 : ℝ),
                        ∀ (f : Bool → ℕ → OpenPartialHomeomorph P P), ShiftData f →
                          ∀ (m : ℕ) (γ : P → ℝ),
                            ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ γ → tsupport γ ⊆ strip e m →
                            (∀ q ∈ region e, γ (f e m q) = β (mode m) q.val) →
                            ∀ (x : X 2) (yCorrected : X h), (L₀ x).val.ofLp 0 = yCorrected.val.ofLp 0 →
                              ∃ patch : X k,
                                ((fun q : P => patch.val.ofLp 0 q) =ᵐ[μ] fun q => γ q • x.val.ofLp 0 q) ∧
                                (∀ (j : Fin (k+1)), ∀ᵐ q ∂μ,
                                  q ∉ strip e m → patch.val.ofLp j q = 0) ∧
                                ‖patch‖^2 ≤ D *
                                  ((∑ j : Fin 3, ∫ q in strip e m, ‖x.val.ofLp j q‖^2 ∂μ) +
                                   (∑ j : Fin (h+1), ∫ q in small e m, ‖yCorrected.val.ofLp j q‖^2 ∂μ));
                  ∀ e W, IsOpen W → closure W ⊆ Ω e → RegularWindow e W → LocalReturn e W := by
  classical
  intro K disk ν omega S G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := G.ambientSecondCountable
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
  letI : BorelSpace P := ⟨rfl⟩
  intro E J g Dref μ ad endMap hGeom reducible hRegular hWeights
    Adj AdjV Tan AdjMap TanMap preferredAdj fixedAdj preferredTan fixedTan hFrames
    region readTime hOpenRegion hRegion hTime Z H I Tensor val dref T Test
    V M s k h Jet Native C2 C0 jet2 jet0 hs XA hXA A aH DA hASmooth hARead
    X hX L₀ Nref hNativeRef hNativeDiff hGreen
    cyl off em r Am strip small tail mode SmoothLift ShiftData
    Ω hΩOpen hΩTime hΩInside
  let Uend (e : Bool) := (Subtype.val : P → M) ⁻¹' Ω e
  let Anchor (e : Bool) := {a : P // a.val ∈ Ω e}
  have hUOpen (e : Bool) : IsOpen (Uend e) := (hΩOpen e).preimage continuous_subtype_val
  have hURegion (e : Bool) : Uend e ⊆ region e := fun q hq => (hΩInside e q hq).1
  have hUTime (e : Bool) (q : P) (hq : q ∈ Uend e) :
      readTime e q ∈ Ioo (23/16 : ℝ) (49/16) := (hΩInside e q hq).2
  have hAnalytic (e : Bool) (a : Anchor e) :=
    referenceRegularShift
      S hGeom reducible hRegular hWeights hFrames region readTime hOpenRegion hRegion hTime
      e a.val (Uend e) (hUOpen e) a.property (hURegion e) (hUTime e)
      (hΩTime e).1 (hΩTime e).2
      hs XA hXA A aH DA hASmooth hARead X hX L₀ Nref hNativeRef hNativeDiff
      hGreen
  choose Llocal Rlocal UhatLocal rLocal hWindowLocal using hAnalytic
  let L (e : Bool) (a : P) : V ≃L[ℝ] V :=
    if ha : a.val ∈ Ω e then Llocal e ⟨a, ha⟩ else ContinuousLinearEquiv.refl ℝ V
  let rOrd (e : Bool) (a : P) : ℝ :=
    if ha : a.val ∈ Ω e then rLocal e ⟨a, ha⟩ else 1
  have hL (e : Bool) (a : P) (ha : a.val ∈ Ω e) : L e a = Llocal e ⟨a, ha⟩ := by
    simp [L, ha]
  have hR (e : Bool) (a : P) (ha : a.val ∈ Ω e) : rOrd e a = rLocal e ⟨a, ha⟩ := by
    simp [rOrd, ha]
  have hRadius (e : Bool) (a : P) (ha : a.val ∈ Ω e) : 0 < rOrd e a := by
    rw [hR e a ha]
    exact (hWindowLocal e ⟨a, ha⟩).2.2.2.2.2.1
  refine ⟨L, rOrd, hRadius, ?_⟩
  intro RegularWindow LocalReturn e W _hWOpen _hWClosure hW β hβ
  obtain ⟨a, rSmall, ha, _hrSmall, hSmallLt, _hShell, _hWValue, _hCompact, _hShellΩ, hPull⟩ :=
    hW
  let anchor : Anchor e := ⟨a, ha⟩
  obtain ⟨_, _, _, _, _, _, _, hReturn⟩ := hWindowLocal e anchor
  have hEqL : L e a = Llocal e anchor := hL e a ha
  have hLt : rSmall < rLocal e anchor := (hR e a ha) ▸ hSmallLt
  let c := extChartAt (𝓡 4) a
  let qMap (z : V) : P := c.symm (c a + Llocal e anchor z)
  let βP (j : Fin 3) (q : P) : ℝ := β j q.val
  have hProfiles (j : Fin 3) :
      ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (βP j) ∧ HasCompactSupport (βP j) ∧
        tsupport (βP j) ⊆ qMap '' Metric.ball (0 : V) (rLocal e anchor) := by
    have hj := hβ j
    obtain ⟨hSmooth, hCompact, hSmallSupport⟩ := hPull (β j) hj.1 hj.2.1 hj.2.2.1
    have hSupport : tsupport (βP j) ⊆ qMap '' Metric.ball (0 : V) rSmall := by
      change tsupport (βP j) ⊆
        (fun z : V => c.symm (c a + L e a z)) '' Metric.ball (0 : V) rSmall at hSmallSupport
      rw [hEqL] at hSmallSupport
      exact hSmallSupport
    exact ⟨hSmooth, hCompact, supportedInSmallerChartBall qMap (βP j) hLt hSupport⟩
  obtain ⟨D, hD, hAllShifts⟩ := hReturn βP hProfiles
  refine ⟨D, hD, ?_⟩
  intro f hf m γ hγ hγStrip hγMoved x yCorrected hEq
  obtain ⟨hfSource, hfTarget, _, _, _, _, hfCylinder, _⟩ := hf e m
  exact hAllShifts m (f e m) hfSource hfTarget hfCylinder γ hγ hγStrip hγMoved x yCorrected hEq


def ExpectedActualBothEndsHighPieces : Prop :=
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
  let JY : Y →L[ℝ] Lp Z 2 μ := originalJetComponent μ Y.subtypeL (0 : Fin 1);
  let Core0 := ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 0 0;
  let jet0 := ASDDomains.jetMap E J S.atlas g μ Aref Dref 0 0;
  let AdjTest := fun (v : Tensor) (q : P) => φ q • Δref (fun p => (φ p)⁻¹ • v p) q;
  let Test := fun (U : Set P) (v : Tensor) =>
    CovariantSobolev.SmoothTensor ad v ∧
    ∃ Kc : Set P, IsCompact Kc ∧ Kc ⊆ U ∧ ∀ q : P, q ∉ Kc → v q = 0;
  let cut := fun t : ℝ => Real.sin ((Real.pi/2) * Real.smoothTransition (t-2));
  let residual := fun t : ℝ => Real.cos ((Real.pi/2) * Real.smoothTransition (t-2));
  ∃ (N₀ : X →L[ℝ] Y) (Kc : X →L[ℝ] Lp Z 2 μ),
    JY.comp L = JY.comp N₀ + Kc ∧ IsCompactOperator Kc ∧
    (∀ (a : Core2) (x : X), x.val = jet2 a →
      ∃ v : Core0, v.val.val = (fun q => (φ q)⁻¹ • Δref (fun p => φ p • a.val.val p) q) ∧
        (N₀ x).val = jet0 v) ∧
    (∀ (a : Core2) (x : X), x.val = jet2 a →
      let U := fun q => φ q • a.val.val q;
      (fun q : P => ((L-N₀) x).val.ofLp 0 q) =ᵐ[μ]
        native0 (fun q => (φ q)⁻¹ • (Δ U q - Δref U q))) ∧
    (∀ (U : Set P), IsOpen U → ∀ (v : Tensor), Test U v → ∀ x : X,
      (∫ q : P, inner ℝ (x.val.ofLp 0 q) (native0 (AdjTest v) q) ∂(μ.restrict U)) =
        ∫ q : P, inner ℝ ((N₀ x).val.ofLp 0 q) (native0 v q) ∂(μ.restrict U)) ∧
    ∃ (endWeight : Bool → M → ℝ) (bodyWeight : M → ℝ),
      (∀ e, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (endWeight e)) ∧
      ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ bodyWeight ∧ HasCompactSupport bodyWeight ∧
      (∀ e (z : cyl), endWeight e (endMap e z) = cut z.2.val ∧
        endWeight (!e) (endMap e z) = 0 ∧ bodyWeight (endMap e z) = residual z.2.val) ∧
      (∀ q ∉ Set.range (endMap false) ∪ Set.range (endMap true),
        bodyWeight q = 1 ∧ ∀ e, endWeight e q = 0) ∧
      (∀ q, bodyWeight q ^ 2 + endWeight false q ^ 2 + endWeight true q ^ 2 = 1) ∧
      ∀ (x : X) (y : Xs h), (L x).val.ofLp 0 = y.val.ofLp 0 →
      ∃ v : Bool → Xs k,
        (∀ e, (fun q : P => (v e).val.ofLp 0 q) =ᵐ[μ]
          fun q => endWeight e q.val ^ 2 • x.val.ofLp 0 q) ∧
        ((fun q : P => (v false + v true).val.ofLp 0 q) =ᵐ[μ]
          fun q => (endWeight false q.val ^ 2 + endWeight true q.val ^ 2) • x.val.ofLp 0 q)

theorem the_same_low_solution_has_both_actual_high_end_weighted_pieces : ExpectedActualBothEndsHighPieces.{u} := by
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
    zeroY β A DA aH hAW Δ L hL JY Core0 jet0 AdjTest Test cut residual
  have hX : (X : Set (Jet 2)) = Native 2 := hXs 2
  have hY : (Y : Set (Jet 0)) = Native 0 := hXs 0
  have hOrder : 4 ≤ S.order := hGeom.order_admissible
  let coef := native0
  have hAdj (a : P) := (hFrames a).1
  have hTan (a : P) := (hFrames a).2.2.2
  obtain ⟨Nref,Kc,hDecomp,hCompact,hReadR⟩ :=
    OriginalBothReducibleEndsHaveTheSameCompactScalarPerturbation.the_actual_two_reducible_end_operator_differs_compactly_from_the_same_reference
      S hGeom hTan hRegular X Y hX hY β DA aH hAW L hL
  have hReg :=
    OriginalASDRegularWeightSuppliesItsSamePositiveAxisLiftAndExactEndDrift.the_original_regular_weight_has_the_same_positive_full_axis_lift_and_signed_end_jets
      S hGeom (fun _ => True) hRegular
  have hW : S.EndWeightConditions (fun _ => True) := hReg.1
  have hφ : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ φ := hW.1.1
  have hφinv : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun q : P => (φ q)⁻¹) :=
    hφ.inv₀ (fun q => (hW.1.2.1 q).1.ne')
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
  obtain ⟨hbij,hnorm,_⟩ :=
    OriginalASDOrderZeroScalarCompletionReadsTheEntireActualCoefficientL2.the_actual_normalized_scalar_zero_jet_is_bijective_on_the_original_measured_target
      S hGeom hAdj hTan
  let I₀ : Y →ₗᵢ[ℝ] Lp Z 2 μ := ⟨JY.toLinearMap, fun y => hnorm (encY y)⟩
  have honto : Function.Surjective I₀ := by
    intro z
    obtain ⟨v,hv⟩ := hbij.surjective z
    exact ⟨encY.symm v,hv⟩
  let I : Y ≃ₗᵢ[ℝ] Lp Z 2 μ := LinearIsometryEquiv.ofSurjective I₀ honto
  let N0 : X →L[ℝ] Y := I.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp Nref
  have hnormN (x : X) : ‖N0 x‖ = ‖Nref x‖ := I.symm.norm_map _
  have hInv : ASDDomains.OrbifoldScalar E S.atlas (fun q => (φ q)⁻¹) :=
    same_full_positive_lift_supplies_the_same_inverse_weight S (fun s => by
      obtain ⟨f,hf,hfr,hfd,hfp,_⟩ := hReg.2.2.2 s
      exact ⟨f,hf,hfr,hfd,hfp⟩)
  let J₀ (V : Tensor) := CovariantSobolev.weightedJet ad g Dref.val b (fun _ => 1) V 0
  have hJ (V : Tensor) (m : P → ℝ) (q : P) :
      J₀ (fun p => m p • V p) q = m q • J₀ V q := by
    dsimp only [J₀]
    rw [original_zero_weighted_jet_eq_weighted_tensor E J g Aref Dref,
        original_zero_weighted_jet_eq_weighted_tensor E J g Aref Dref]
    exact original_tensor_variable_scalar_readout E J g m 0 V q
  have hRead (a : t0) :
      (fun p => (j0 a).ofLp 0 p) =ᵐ[μ] J₀ a.val.val :=
    (a.val.property.2 (0 : Fin 1)).coeFn_toLp
  have hNative (a : Core2) :
      ∃ v : t0,
        v.val.val = (fun q => (φ q)⁻¹ • Δref (fun p => φ p • a.val.val p) q) ∧
        ∀ x : X, x.val = jet2 a → (N0 x).val = j0 v := by
    let V : Tensor := fun p => φ p • a.val.val p
    let D : Tensor := Δref V
    let U : Tensor := fun p => (φ p)⁻¹ • D p
    have hV := original_smooth_scalar_mul_tensor E J φ hφ 0 a.val.val a.val.property.1
    have hVo := original_orbifold_scalar_mul_tensor E S.atlas φ hW.2 0 a.val.val a.property
    obtain ⟨hD,hDo⟩ := same_original_raw_literal_scalar_delta_orbifold S hGeom V hV hVo
    have hU := original_smooth_scalar_mul_tensor E J _ hφinv 0 D hD
    have hUo := original_orbifold_scalar_mul_tensor E S.atlas _ hInv 0 D hDo
    have he (x : X) (hx : x.val = jet2 a) :
        (fun p => Nref x p) =ᵐ[μ] J₀ U := by
      filter_upwards [hReadR a x hx] with p hp
      exact hp.trans (((hJ D (fun q => (φ q)⁻¹) p).trans
        (congrArg (fun z : Z => (φ p)⁻¹ • z) (hz D p))).symm)
    let xₐ : X := encX.symm (ASDDomains.ofCore E J S.atlas g μ Aref Dref 0 2 a)
    have hmem : MemLp (J₀ U) 2 μ := (memLp_congr_ae (he xₐ rfl)).mp (Lp.memLp (Nref xₐ))
    let v : t0 := ⟨⟨U,hU,fun j => by rw [Fin.eq_zero j]; exact hmem⟩,hUo⟩
    refine ⟨v,rfl,?_⟩
    intro x hx
    apply PiLp.ext
    intro j
    rw [Fin.eq_zero j]
    change I (I.symm (Nref x)) = (j0 v).ofLp 0
    rw [I.apply_symm_apply]
    exact Lp.ext ((he x hx).trans (hRead v).symm)
  have hJRef : JY.comp N0 = Nref := by
    apply ContinuousLinearMap.ext
    exact fun x => I.apply_symm_apply (Nref x)
  have hNativeRef (a : Core2) (x : X) (hx : x.val = jet2 a) :
      ∃ v : Core0, v.val.val = (fun q => (φ q)⁻¹ • Δref (fun p => φ p • a.val.val p) q) ∧
        (N0 x).val = jet0 v := by
    obtain ⟨v,he,hv⟩ := hNative a
    exact ⟨v,he,hv x hx⟩
  have hPhysR (a : Core2) (x : X) (hx : x.val = jet2 a) :
      (fun q : P => (N0 x).val.ofLp 0 q) =ᵐ[μ]
        fun q => (φ q)⁻¹ • native0 (Δref (fun p => φ p • a.val.val p)) q := by
    change (fun q => JY.comp N0 x q) =ᵐ[μ] _
    rw [hJRef]
    exact hReadR a x hx
  have hNativeDiff (a : Core2) (x : X) (hx : x.val = jet2 a) :
      let U := fun q => φ q • a.val.val q
      (fun q : P => ((L-N0) x).val.ofLp 0 q) =ᵐ[μ]
        native0 (fun q => (φ q)⁻¹ • (Δ U q - Δref U q)) := by
    intro U
    have hSub : ((L-N0) x).val.ofLp 0 = (L x).val.ofLp 0 - (N0 x).val.ofLp 0 := rfl
    rw [hSub]
    filter_upwards [Lp.coeFn_sub ((L x).val.ofLp 0) ((N0 x).val.ofLp 0),
      hL a x hx, hPhysR a x hx] with q hq hqL hqN
    rw [hq, Pi.sub_apply]
    change zeroY (L x) q - (N0 x).val.ofLp 0 q = _
    rw [hqL, hqN]
    let C := CFCMetricReadout.originalTensorReadout (V := AdjV) (p := 0) ad g q b
    change (φ q)⁻¹ • C (Δ U q) - (φ q)⁻¹ • C (Δref U q) =
      C ((φ q)⁻¹ • (Δ U q - Δref U q))
    rw [map_smul, map_sub, smul_sub]
  have hZero : ∀ q, Δref (0 : Tensor) q = 0 := by
    intro q
    apply ContinuousMultilinearMap.ext
    intro v
    change -(∑ i : Fin 4, ∑ j : Fin 4, (CovariantSobolev.metricGram g q)⁻¹ i j •
      CovariantSobolev.jetAt ad g Dref.val (0 : Tensor) 2 q
        ![CovariantSobolev.tangentFrame q i,CovariantSobolev.tangentFrame q j]) = 0
    simp only [CovariantSobolev.jetAt_zero, smul_zero, Finset.sum_const_zero, neg_zero]
  have hEmpty (t : ℝ) :
      (fun p : P => ((0 : ℝ →L[ℝ] Y) t).val.ofLp 0 p) =ᵐ[μ]
        fun p => (φ p)⁻¹ • native0 (Δref (t • (0 : Tensor))) p := by
    filter_upwards [Lp.coeFn_zero Z 2 μ] with p hp
    let C := CFCMetricReadout.originalTensorReadout (V := AdjV) (p := 0) ad g p b
    change (0 : Lp Z 2 μ) p = (φ p)⁻¹ • C (Δref (t • (0 : Tensor)) p)
    have hzt : t • (0 : Tensor) = 0 := smul_zero (A := Tensor) t
    rw [hzt, hZero, map_zero, smul_zero]
    exact hp
  let Xup : Type u := ULift.{u} X
  let down : Xup ≃L[ℝ] X :=
    (LinearIsometryEquiv.ulift ℝ X).toContinuousLinearEquiv
  let encUp := down.toHomeomorph.trans encX
  let Nup : Xup →L[ℝ] Y := N0.comp down.toContinuousLinearMap
  let forget : WithLp 2 (Xup × ℝ) →L[ℝ] Xup :=
    (ContinuousLinearMap.fst ℝ Xup ℝ).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ Xup ℝ).toContinuousLinearMap
  have hRead0 (a : Core2) := hPhysR a
    (encX.symm (ASDDomains.ofCore E J S.atlas g μ Aref Dref 0 2 a)) rfl
  have hForget (d : WithLp 2 (Xup × ℝ)) :
      (Nup.comp forget) d = Nup (WithLp.ofLp d).1 +
        (0 : ℝ →L[ℝ] Y) (WithLp.ofLp d).2 :=
    (add_zero (Nup (WithLp.ofLp d).1)).symm
  have hRefGreen (U : Set P) (hU : IsOpen U) (v : Tensor) (hv : Test U v) (x : X) :
      (∫ q : P, inner ℝ (x.val.ofLp 0 q) (native0 (AdjTest v) q) ∂(μ.restrict U)) =
        ∫ q : P, inner ℝ ((N0 x).val.ofLp 0 q) (native0 v q) ∂(μ.restrict U) := by
    have hGreen :=
      OriginalASDActualExtendedScalarSolutionSatisfiesItsInhomogeneousRegularWeakForm.the_same_original_extended_scalar_solution_has_the_actual_normalized_inhomogeneous_weak_form
        S hGeom reducible hW hAdj hTan S.reference Dref Xup Y hY encUp Nup
        hRead0 (0 : Tensor) (0 : ℝ →L[ℝ] Y) (Nup.comp forget) hEmpty hForget U hU v hv
    exact hGreen.2.2.2.1 (down.symm x)
  have hD0 : JY.comp L = JY.comp N0 + Kc :=
    hDecomp.trans (congrArg (fun D : X →L[ℝ] Lp Z 2 μ => D + Kc) hJRef.symm)
  refine ⟨N0, Kc, hD0, hCompact, hNativeRef, hNativeDiff, hRefGreen, ?_⟩
  have hOpenW0 :=
    OriginalASDActualOpenEndsSupplyTheSameGlobalTimeAndProductCylinder.the_original_two_open_ends_supply_the_literal_region_time_origins_and_product_measure S hGeom
  refine Exists.elim hOpenW0 ?_
  intro region hOpenW1
  refine Exists.elim hOpenW1 ?_
  intro r hOpenW2
  refine Exists.elim hOpenW2 ?_
  intro p₀ hOpenW3
  have hd := hOpenW3.2.1
  have hOpen := hOpenW3.2.2.1
  have hRegion := hOpenW3.2.2.2.1
  have hHeight := hOpenW3.2.2.2.2.1
  have hm := hOpenW3.2.2.2.2.2.1
  have hTime := hOpenW3.2.2.2.2.2.2.1
  have hp := hOpenW3.2.2.2.2.2.2.2.1
  let q₀ := ASDGeometry.endPoint G false (p₀ false) (hp false).1
  let V := Model 4
  let em := endMap
  let off := fun e (z : cyl) => endMap e z ∉ Set.range (Completion.surfaceMap disk)
  have hReadCont (e : Bool) := (hm e).1
  have hNonempty (e : Bool) : ∃ z : cyl, off e z := ⟨p₀ e,(hp e).1⟩
  let model := KnotHolonomy.ProofExecution20261113.AdjointModelIdentification.modelIdentification
  have hRefSmooth : CovariantSobolev.SmoothTensor ad β :=
    original_actual_adjoint_connection_difference_oneform_is_native_smooth E J model Aref Dref β DA
  let aNative : XA := ⟨aH.val, (Set.ext_iff.mp hXA aH.val).2 aH.property⟩
  have hARead :
      ∀ᵐ q ∂μ, CFCMetricReadout.originalTensorReadout (V := AdjV) (p := 1)
        ad g q ASDDomains.coefficientBasis (β q) = S.weight q • aNative.val.ofLp 0 q := by
    have hRead := hAW
    change (fun q : P => CovariantWeakSobolev.weightedTensor ad g
      ASDDomains.coefficientBasis (fun _ => 1) β q)
        =ᵐ[μ] (fun q => S.weight q • aH.val.ofLp 0 q) at hRead
    change (fun q : P => CFCMetricReadout.originalTensorReadout (V := AdjV) (p := 1)
      ad g q ASDDomains.coefficientBasis (β q)) =ᵐ[μ]
      (fun q => S.weight q • aNative.val.ofLp 0 q)
    simpa only [aNative, CovariantWeakSobolev.weightedTensor,
      CFCMetricReadout.originalTensorReadout_full_value, one_mul] using hRead
  have hNE0 :=
    OriginalASDReferenceLaplacianPreservesLocalJetEnergy.the_same_weight_conjugated_reference_laplacian_has_locality_and_all_order_native_energy
      S hGeom hTan reducible hRegular region hOpen hRegion Xs hXs N0 hNativeRef
  refine Exists.elim hNE0 ?_
  intro Nenergy hNE1
  refine Exists.elim hNE1 ?_
  intro Cenergy hNE2
  have hSameN := hNE2.1
  have hEnergy := hNE2.2.2
  have hCref : 0 < Cenergy 0 := (hEnergy 0).1
  have hLocal (target : Set P) (hTarget : MeasurableSet target) (x : X) :
      (∫ q in target, ‖(N0 x).val.ofLp 0 q‖ ^ 2 ∂μ) ≤
        Cenergy 0 * (∑ i : Fin 3, ∫ q in target, ‖x.val.ofLp i q‖ ^ 2 ∂μ) := by
    have h := ((hEnergy 0).2.2 target hTarget).1 x
    rw [hSameN] at h
    change (∑ j : Fin 1, ∫ q in target, ‖(N0 x).val.ofLp j q‖ ^ 2 ∂μ) ≤
      Cenergy 0 * (∑ i : Fin 3, ∫ q in target, ‖x.val.ofLp i q‖ ^ 2 ∂μ) at h
    simpa only [Fin.sum_univ_one] using h
  let Am (e : Bool) (m : ℕ) := em e '' {z : cyl | z.2.val ∈ Icc ((3/2 : ℝ)+m) (3+m)}
  let Bm (e : Bool) (m : ℕ) := em e '' {z : cyl | z.2.val ∈ Ioo ((5/4 : ℝ)+m) (13/4+m)}
  let Ω (e : Bool) : Set M :=
    Bm e 0 ∩ (actualCompletedHeight disk) ⁻¹' Ioo (23/16 : ℝ) (49/16)
  have hSlabs :=
    OriginalASDReferenceEndSlabsHaveLiteralCompactFullAxisPlateaus.the_actual_original_reference_and_translated_end_slabs_have_compact_full_axis_plateaus
      S hGeom
  have hHeightAt (e : Bool) (z : cyl) : actualCompletedHeight disk (em e z) = z.2.val :=
    actualCompletedHeight_openEnd disk e z
  have hΩCover (e : Bool) : IsOpen (Ω e) ∧ Am e 0 ⊆ Ω e := by
    refine ⟨(hSlabs.1 e 0).2.1.inter
      (isOpen_Ioo.preimage (actualCompletedHeight_continuous disk)), ?_⟩
    intro q hq
    have hLarge : q ∈ Bm e 0 := (hSlabs.1 e 0).2.2 hq
    obtain ⟨z, hz, rfl⟩ := hq
    have hz₁ : (3/2 : ℝ) ≤ z.2.val := by simpa only [Nat.cast_zero, add_zero] using hz.1
    have hz₂ : z.2.val ≤ (3 : ℝ) := by simpa only [Nat.cast_zero, add_zero] using hz.2
    refine ⟨hLarge, ?_⟩
    change actualCompletedHeight disk (em e z) ∈ Ioo (23/16 : ℝ) (49/16)
    rw [hHeightAt]
    exact ⟨by linarith only [hz₁], by linarith only [hz₂]⟩
  have hΩInside (e : Bool) (q : P) (hq : q.val ∈ Ω e) :
      q ∈ region e ∧ r e q ∈ Ioo (23/16 : ℝ) (49/16) := by
    obtain ⟨⟨z, hz, hFace⟩, hBand⟩ := hq
    have hOff : off e z := by
      change em e z ∉ Set.range (Completion.surfaceMap disk)
      rw [hFace]
      exact q.property
    have hLo : (5/4 : ℝ) < z.2.val := by simpa only [Nat.cast_zero, add_zero] using hz.1
    have hzOne : (1 : ℝ) < z.2.val := by linarith only [hLo]
    have hEnd : ASDGeometry.endPoint G e z hOff = q := Subtype.ext hFace
    refine ⟨(hRegion e q).2 ⟨z, hOff, hzOne, hEnd⟩, ?_⟩
    rw [hHeight e q]
    exact hBand
  have hΩTime (e : Bool) :
      Continuous (r e) ∧
        ContMDiffOn (𝓡 4) 𝓘(ℝ,ℝ) ∞ (r e) ((Subtype.val : P → M) ⁻¹' Ω e) := by
    refine ⟨hReadCont e, ?_⟩
    have hToRange :
        MapsTo (Subtype.val : P → M) ((Subtype.val : P → M) ⁻¹' Ω e) (range (em e)) :=
      fun _ hq => image_subset_range _ _ hq.1
    have hHeightOn :=
      KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndSquareWeightsHaveTheSameExactTimeProfiles.completed_height_smooth_on_original_end
        G e
    have hSmooth :=
      hHeightOn.comp
        (contMDiff_subtype_val (I := 𝓡 4) (U := G.complementOpen)).contMDiffOn hToRange
    exact hSmooth.congr (fun q _ => hHeight e q)
  have hOrdRet0 :=
    actualRegular
      S hGeom reducible hRegular hW hFrames region r hOpen hRegion hTime
      hOrder XA hXA β aNative DA hRefSmooth hARead Xs hXs L N0 hNativeRef hNativeDiff
      hRefGreen Ω (fun e => (hΩCover e).1) hΩTime hΩInside
  refine Exists.elim hOrdRet0 ?_
  intro Lchart hOrdRet1
  refine Exists.elim hOrdRet1 ?_
  intro rOrd hOrdRet2
  have hOrdRadius := hOrdRet2.1
  have hRegularReturn := hOrdRet2.2
  have hASeed0 :=
    OriginalASDActualShiftedAxisSeedsGiveItsUniformHighInputs.the_same_actual_weighted_axis_seed_supplies_uniform_high_inputs_to_the_native_return
      S hGeom hν hφ hOrder reducible hRegular
      hFrames region r hOpen hRegion hTime XA hXA β aH DA model hAW hRefSmooth
      Xs hXs L N0 q₀ hNativeDiff hRefGreen (Cenergy 0) hCref hLocal
      Ω (fun e => (hΩCover e).1) hΩInside hNonempty
  refine Exists.elim hASeed0 ?_
  intro rAxis hASeed1
  have hAxisRadius := hASeed1.1
  have hAxisSeeds := hASeed1.2
  have hAxisReturn :=
    OriginalASDActualAxisProfilesSupplyTheFiniteNativeReturn.the_same_three_original_axis_profiles_return_the_actual_high_native_end_pieces
      S hν hGeom (fun a => (hFrames a).1) (fun a => (hFrames a).2.2.2)
      reducible hW region r hOpen hRegion hTime
      Xs hXs L q₀ Ω rAxis (fun e => (hΩCover e).1) hΩInside hNonempty hAxisSeeds
  have hΩForFinal (e : Bool) :
      IsOpen (Ω e) ∧
        em e '' {z : cyl | z.2.val ∈ Icc ((3/2 : ℝ) + (0 : ℝ)) (3 + (0 : ℝ))} ⊆ Ω e := by
    simpa only [Am, Nat.cast_zero, add_zero] using hΩCover e
  let AmCore := fun e (m : ℝ) => em e '' {z : cyl | z.2.val ∈ Icc ((3/2 : ℝ)+m) (3+m)}
  let strip := fun e (m : ℕ) => {q : P | q ∈ region e ∧ r e q ∈ Ioo ((5/4 : ℝ)+m) (13/4+m)}
  let small := fun e (m : ℕ) => {q : P | q ∈ region e ∧ r e q ∈ Ioo ((23/16 : ℝ)+m) (49/16+m)}
  let tail := fun e (m : ℕ) => {q : P | q ∈ region e ∧ 1+(m : ℝ) < r e q}
  let mode := fun m : ℕ => if m = 0 then (0 : Fin 3) else if m = 1 then 1 else 2
  let bump := fun (m : ℕ) (t : ℝ) => Real.smoothTransition (2 * ((t-m)-3/2)) -
    Real.smoothTransition (2 * ((t-(m+1 : ℕ))-3/2))
  let base := fun (j : Fin 3) (t : ℝ) => (cut (t+j.val))^2 * bump 0 t
  let SmoothLift := fun (χ : M → ℝ) =>
    ∀ s : Completion.Surface disk,
      let C := S.atlas.charts s;
      let U := ASDGeometry.uniformizingSource G ν C.chart;
      let Φ := ASDGeometry.uniformizingMap G ν C.chart;
      ContDiffOn ℝ ∞ (χ ∘ Φ) U ∧
        ∀ a : ℤ, Set.EqOn ((χ ∘ Φ) ∘ ASDAdjoint.deckCoordinates ν a) (χ ∘ Φ) U
  let CutoffData := fun (γ₀ : Bool → Fin 3 → M → ℝ) =>
    ∀ e j, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (γ₀ e j) ∧ HasCompactSupport (γ₀ e j) ∧
      tsupport (γ₀ e j) ⊆ AmCore e 0 ∧ SmoothLift (γ₀ e j) ∧
      (∀ q : M, 0 ≤ γ₀ e j q ∧ γ₀ e j q ≤ 1) ∧
      ∀ z : cyl, γ₀ e j (em e z) = base j z.2.val
  let ShiftData := fun (f : Bool → ℕ → OpenPartialHomeomorph P P) =>
    ∀ e m, (f e m).source = region e ∧ (f e m).target = tail e m ∧
      ContMDiffOn (𝓡 4) (𝓡 4) ∞ (f e m) (f e m).source ∧
      ContMDiffOn (𝓡 4) (𝓡 4) ∞ (f e m).symm (f e m).target ∧
      (∀ q ∈ region e, r e (f e m q) = r e q + m) ∧
      (∀ q ∈ region e, ∀ v w : TangentSpace (𝓡 4) q,
        g.tensor q v w = g.tensor (f e m q)
          (mfderiv (𝓡 4) (𝓡 4) (f e m) q v) (mfderiv (𝓡 4) (𝓡 4) (f e m) q w)) ∧
      (∀ (z : cyl) (ht : 1 < z.2.val) (hz : off e z),
        let hShift : 0 ≤ (m : ℝ) := Nat.cast_nonneg m;
        f e m (ASDGeometry.endPoint G e z hz) =
          ASDGeometry.endPoint G e (originalCylinderTimeShift (m : ℝ) hShift z)
            (original_actual_end_time_shift_preserves_complement G e z hz (m : ℝ) hShift)) ∧
      let push : P → P := by classical exact (region e).piecewise (f e m) id;
      MeasurePreserving push (μ.restrict (region e)) (μ.restrict (tail e m))
  let RegularWindow := fun (e : Bool) (W : Set M) =>
    ∃ (a : P) (r : ℝ), a.val ∈ Ω e ∧ 0 < r ∧ r < rOrd e a ∧
      let c := extChartAt (𝓡 4) a;
      let coord := fun z : V => c a + Lchart e a z;
      let qMap := fun z : V => c.symm (coord z);
      let shell := Metric.closedBall (0 : V) r;
      let ball := Metric.ball (0 : V) r;
      shell ⊆ coord ⁻¹' AdjointTensorChartReadout.chartDomain S.bundle S.adjoint a ∧
      W = (Subtype.val : P → M) '' (qMap '' ball) ∧
      IsCompact ((Subtype.val : P → M) '' (qMap '' shell)) ∧
      (Subtype.val : P → M) '' (qMap '' shell) ⊆ Ω e ∧
      ∀ (f : M → ℝ), ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ f → HasCompactSupport f → tsupport f ⊆ W →
        let β := fun q : P => f q.val;
        ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ β ∧ HasCompactSupport β ∧ tsupport β ⊆ qMap '' ball
  let AxisWindow := fun (e : Bool) (W : Set M) =>
    ∃ (s : Completion.Surface disk) (r : ℝ), Completion.surfaceMap disk s ∈ Ω e ∧
      0 < r ∧ r < rAxis e s ∧
      let C := S.atlas.charts s;
      let U := ASDGeometry.uniformizingSource S.completion ν C.chart;
      let Φ := ASDGeometry.uniformizingMap S.completion ν C.chart;
      let x₀ := C.chart.chart.symm (Completion.surfaceMap disk s);
      let shell := Metric.closedBall x₀ r;
      let ball := Metric.ball x₀ r;
      x₀ ∈ U ∧ Φ x₀ = Completion.surfaceMap disk s ∧
      (∀ j : ℤ, ASDAdjoint.deckCoordinates ν j x₀ = x₀) ∧
      shell ⊆ U ∧ W = Φ '' ball ∧ IsCompact (Φ '' shell) ∧ Φ '' shell ⊆ Ω e ∧
      (∀ z ∈ U, Φ z ∈ Φ '' ball ↔ z ∈ ball) ∧
      (∀ z ∈ U, Φ z ∈ Φ '' shell ↔ z ∈ shell) ∧
      ∀ (f : M → ℝ), ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ f → HasCompactSupport f → tsupport f ⊆ W →
        SmoothLift f →
        ∃ χ : V → ℝ,
          ContDiff ℝ ∞ χ ∧ tsupport χ ⊆ shell ∧
          (∀ z ∈ U, χ z = f (Φ z)) ∧
          (∀ z ∉ U, χ z = 0) ∧
          (∀ (j : ℤ) (z : V), χ (ASDAdjoint.deckCoordinates ν j z) = χ z)
  let LocalReturn := fun (e : Bool) (W : Set M) =>
    ∀ β : Fin 3 → M → ℝ,
      (∀ j, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (β j) ∧ HasCompactSupport (β j) ∧
        tsupport (β j) ⊆ W ∧ tsupport (β j) ⊆ AmCore e 0 ∧ SmoothLift (β j) ∧
        (∀ q : M, 0 ≤ β j q ∧ β j q ≤ 1)) →
      ∃ D > (0 : ℝ),
        ∀ (f : Bool → ℕ → OpenPartialHomeomorph P P), ShiftData f →
          ∀ (m : ℕ) (γ : P → ℝ),
            ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ γ → tsupport γ ⊆ strip e m →
            (∀ q ∈ region e, γ (f e m q) = β (mode m) q.val) →
            ∀ (x : X) (yCorrected : Xs h), (L x).val.ofLp 0 = yCorrected.val.ofLp 0 →
              ∃ patch : Xs k,
                ((fun q : P => patch.val.ofLp 0 q) =ᵐ[μ] fun q => γ q • x.val.ofLp 0 q) ∧
                (∀ (j : Fin (k+1)), ∀ᵐ q ∂μ,
                  q ∉ strip e m → patch.val.ofLp j q = 0) ∧
                ‖patch‖^2 ≤ D *
                  ((∑ j : Fin 3, ∫ q in strip e m, ‖x.val.ofLp j q‖^2 ∂μ) +
                   (∑ j : Fin (h+1), ∫ q in small e m, ‖yCorrected.val.ofLp j q‖^2 ∂μ))
  have hBaseCover (e : Bool) :
      ∃ (n : ℕ) (W : Fin n → Set M),
        (∀ i, IsOpen (W i) ∧ closure (W i) ⊆ Ω e ∧
          (RegularWindow e (W i) ∨ AxisWindow e (W i))) ∧ AmCore e 0 ⊆ ⋃ i, W i := by
    have hCompact : IsCompact (AmCore e 0) := by
      simpa only [AmCore, em, Nat.cast_zero, add_zero] using (hSlabs.1 e 0).1
    obtain ⟨n, W, hW, hCover, _⟩ :=
      OriginalASDEndAnalyticWindowsCarryTheirActualFiniteCutoffCover.the_actual_ordinary_and_axis_windows_cover_the_same_compact_strip_with_original_profiles
        S hν hGeom (AmCore e 0) (Ω e) hCompact
        (hΩForFinal e).1 (hΩForFinal e).2 (Lchart e) (rOrd e) (rAxis e) (hOrdRadius e) (hAxisRadius e)
    exact ⟨n, W, hW, hCover⟩
  obtain ⟨N, Wpatch, hWindows, hCover⟩ :=
    pad_finite_end_windows (fun e => AmCore e 0) Ω
      (fun e W => RegularWindow e W ∨ AxisWindow e W) hBaseCover

  have hStripTail (e : Bool) (m : ℕ) : strip e m ⊆ tail e m := by
    rintro q ⟨hq, hlo, _⟩
    exact ⟨hq, by linarith only [hlo]⟩
  have hEnergyNonnegative (x : X) (yCorrected : Xs h) (e : Bool) (m : ℕ) :
      0 ≤ (∑ j : Fin 3, ∫ q in strip e m, ‖x.val.ofLp j q‖ ^ 2 ∂μ) +
        (∑ j : Fin (h + 1), ∫ q in small e m, ‖yCorrected.val.ofLp j q‖ ^ 2 ∂μ) :=
    add_nonneg
      (Finset.sum_nonneg fun j _ => integral_nonneg fun q => sq_nonneg ‖x.val.ofLp j q‖)
      (Finset.sum_nonneg fun j _ => integral_nonneg fun q => sq_nonneg ‖yCorrected.val.ofLp j q‖)
  obtain ⟨hShells,endWeight,bodyWeight,localCut,hEnd,hBody,hCompactBody,hOn,hOutside,hLocalCut,hSeries,hOne,_⟩ :=
    OriginalASDPhysicalEndStripCutoffsHaveUniformFullAxisCovariantJets.the_same_original_end_strip_cutoffs_have_supported_uniform_full_axis_covariant_jets S hGeom
  have hSquare (q : M) : bodyWeight q ^ 2 + endWeight false q ^ 2 + endWeight true q ^ 2 = 1 := by
    have hf : HasSum (fun m => localCut false (1 : Fin 2) m q) (endWeight false q ^ 2) :=
      hSeries false 1 q
    have ht : HasSum (fun m => localCut true (1 : Fin 2) m q) (endWeight true q ^ 2) :=
      hSeries true 1 q
    rw [← hf.tsum_eq, ← ht.tsum_eq]
    exact hOne q
  refine ⟨endWeight, bodyWeight, hEnd, hBody, hCompactBody, hOn, hOutside, hSquare, ?_⟩
  let αM (e : Bool) (m : ℕ) := localCut e (1 : Fin 2) m
  have hαM (e : Bool) (m : ℕ) : tsupport (αM e m) ⊆ AmCore e m ∧
      ∀ z : cyl, αM e m (em e z) = cut z.2.val ^ 2 * bump m z.2.val :=
    ⟨(hLocalCut e (1 : Fin 2) m).2.2.1, (hLocalCut e (1 : Fin 2) m).2.2.2.2.1⟩
  obtain ⟨f, γ₀, cylHomeo, hF, ⟨hCylPoint, _hCylTime, hCylData⟩, hGamma₀, _hTransport, hGammaSupply⟩ :=
    OriginalASDActualEndWindowsUseOnlyThreeBaseCutoffs.the_same_actual_end_cutoffs_and_windows_come_from_three_fixed_base_profiles
      S hGeom hAdj hTan reducible hW region r
      hOpen hRegion hTime hNonempty αM hαM
  have hEmInjective (e : Bool) : Function.Injective (em e) := by
    cases e
    · exact G.innerOpenEnd_openEmbedding.injective
    · exact G.outerOpenEnd_openEmbedding.injective
  have hShiftData : ShiftData f := by
    intro e m
    obtain ⟨hSource, hTarget, hSmooth, hSmoothInv, hTimeShift⟩ := hF e m
    obtain ⟨hMetric, hCylShift, hPush⟩ := hCylData e m
    refine ⟨hSource, hTarget, hSmooth, hSmoothInv, hTimeShift, hMetric, ?_, hPush⟩
    intro z hzTime hz hm
    have hq : ASDGeometry.endPoint G e z hz ∈ region e :=
      (hRegion e _).2 ⟨z, hz, hzTime, rfl⟩
    let w := (cylHomeo e).symm ⟨ASDGeometry.endPoint G e z hz, hq⟩
    have hw : (cylHomeo e w).val = ASDGeometry.endPoint G e z hz :=
      congrArg Subtype.val ((cylHomeo e).apply_symm_apply ⟨_, hq⟩)
    have hwTime : (1 : ℝ) < w.2.val := Set.mem_Ioi.mp w.2.property
    let p : cyl := (w.1.val, ⟨w.2.val, lt_trans (by norm_num : (0 : ℝ) < 1) hwTime⟩)
    have hpRead : (((cylHomeo e w).val : P).val : M) = em e p := hCylPoint e w
    have hp : p = z :=
      hEmInjective e (hpRead.symm.trans (congrArg (fun q : P => q.val) hw))
    let wShift : KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) e) ×
        ↥(Ioi (1 : ℝ)) :=
      (w.1, ⟨w.2.val + (m : ℝ), lt_of_lt_of_le hwTime (le_add_of_nonneg_right hm)⟩)
    calc
      f e m (ASDGeometry.endPoint G e z hz) = f e m (cylHomeo e w).val :=
        congrArg (f e m) hw.symm
      _ = (cylHomeo e wShift).val := hCylShift w
      _ = _ := by
        apply Subtype.ext
        have hPointShift : (((cylHomeo e wShift).val : P).val : M) =
            em e (originalCylinderTimeShift (m : ℝ) hm p) := hCylPoint e wShift
        exact hPointShift.trans (congrArg (fun p => em e (originalCylinderTimeShift (m : ℝ) hm p)) hp)

  let AmNat (e : Bool) (m : ℕ) := AmCore e (m : ℝ)
  have hAmZero (e : Bool) : AmNat e 0 = AmCore e 0 := by simp only [AmNat, Nat.cast_zero]
  have hCutoffData : CutoffData γ₀ := by
    intro e j
    obtain ⟨hSmooth, hCompact, hSupport, hRange, hLift, hProfile⟩ := hGamma₀ e j
    have hSupportN : tsupport (γ₀ e j) ⊆ AmNat e 0 := hSupport
    exact ⟨hSmooth, hCompact, hAmZero e ▸ hSupportN, hLift, hRange, hProfile⟩
  have hPartition (e : Bool) :=
    OriginalASDActualCompactEndWindowsHaveAnOrbifoldPartition.the_same_actual_compact_windows_admit_a_finite_partition_smooth_in_every_original_axis_cover
      S hν hGeom (AmNat e 0) (hShells e 0).1 N (Wpatch e) (fun i => (hWindows e i).1) (by rw [hAmZero]; exact hCover e)
  choose ρ hPartition using hPartition
  have hRho e := (hPartition e).1
  have hRhoSum e := (hPartition e).2.1
  have hRhoSumZero (e : Bool) (q : M) (hq : q ∈ AmCore e 0) : ∑ i, ρ e i q = 1 :=
    hRhoSum e q ((hAmZero e).symm ▸ hq)
  obtain ⟨_hGammaBase, γ, hGamma, hGammaSum⟩ :=
    hGammaSupply N Wpatch ρ
      (fun e i => ⟨(hRho e i).1, (hRho e i).2.2.1, (hRho e i).2.2.2.1, (hRho e i).2.2.2.2⟩)
      hRhoSum
  let γbase (e : Bool) (j : Fin 3) (i : Fin N) := γ₀ e j * ρ e i
  have hγ (e : Bool) (m : ℕ) (i : Fin N) : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (γ e m i) ∧
      tsupport (γ e m i) ⊆ strip e m ∧
      ∀ q ∈ region e, γ e m i (f e m q) = γbase e (mode m) i q.val :=
    ⟨(hGamma e m i).1, (hGamma e m i).2.2.1, (hGamma e m i).2.2.2.2⟩
  have hBase (e : Bool) (i : Fin N) (j : Fin 3) :
      ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (γbase e j i) ∧
      HasCompactSupport (γbase e j i) ∧ tsupport (γbase e j i) ⊆ Wpatch e i ∧
      tsupport (γbase e j i) ⊆ AmCore e 0 ∧ SmoothLift (γbase e j i) ∧
      (∀ q : M, 0 ≤ γbase e j i q ∧ γbase e j i q ≤ 1) := by
    have hBaseCut := hCutoffData e j
    have hPartitionCut := hRho e i
    refine ⟨hBaseCut.1.mul hPartitionCut.1, hBaseCut.2.1.mul_right,
      tsupport_mul_subset_right.trans hPartitionCut.2.2.1,
      tsupport_mul_subset_left.trans hBaseCut.2.2.1, ?_, ?_⟩
    · intro t
      have hLeft := hBaseCut.2.2.2.1 t
      have hRight := hPartitionCut.2.2.2.2 t
      refine ⟨hLeft.1.mul hRight.1, ?_⟩
      intro a z hz
      exact congrArg₂ (fun x y : ℝ => x * y) (hLeft.2 a hz) (hRight.2 a hz)
    · intro q
      have hLeft := hBaseCut.2.2.2.2.1 q
      have hRight := hPartitionCut.2.2.2.1 q
      exact ⟨mul_nonneg hLeft.1 hRight.1,
        (mul_le_mul_of_nonneg_right hLeft.2 hRight.1).trans (by simpa using hRight.2)⟩

  let PatchReturn (e : Bool) (i : Fin N) (d : ℝ) (m : ℕ) (x : X) (yCorrected : Xs h) :=
    ∃ patch : Xs k,
      ((fun q : P => patch.val.ofLp 0 q) =ᵐ[μ] fun q => γ e m i q • x.val.ofLp 0 q) ∧
      (∀ j : Fin (k + 1), ∀ᵐ q ∂μ, q ∉ strip e m → patch.val.ofLp j q = 0) ∧
      ‖patch‖ ^ 2 ≤ d *
        ((∑ j : Fin 3, ∫ q in strip e m, ‖x.val.ofLp j q‖ ^ 2 ∂μ) +
          (∑ j : Fin (h + 1), ∫ q in small e m, ‖yCorrected.val.ofLp j q‖ ^ 2 ∂μ))
  have hWindowBounds (e : Bool) (i : Fin N) :
      ∃ d > (0 : ℝ), ∀ (m : ℕ) (x : X) (yCorrected : Xs h),
        (L x).val.ofLp 0 = yCorrected.val.ofLp 0 → PatchReturn e i d m x yCorrected := by
    have hWindow := hWindows e i
    rcases hWindow.2.2 with hEmpty | hOccupied
    · refine ⟨1, zero_lt_one, ?_⟩
      intro m x yCorrected hMatch
      have hBaseSupport : tsupport (γbase e (mode m) i) ⊆ ∅ := by
        simpa only [hEmpty] using (hBase e i (mode m)).2.2.1
      have hBaseZero := scalar_eq_zero_of_empty_tsupport hBaseSupport
      have hMovedZero : γ e m i = 0 :=
        translated_scalar_eq_zero (f e m) (region e) (tail e m) (strip e m)
          (hShiftData e m).1 (hShiftData e m).2.1 (hStripTail e m) (hγ e m i).2.1
          (fun q hq => ((hγ e m i).2.2 q hq).trans (congrFun hBaseZero q.val))
      exact zero_native_patch (Xs k) (strip e m) (γ e m i) hMovedZero x.val
        (hEnergyNonnegative x yCorrected e m)
    · have hReturn : LocalReturn e (Wpatch e i) :=
        hOccupied.elim
          (hRegularReturn e (Wpatch e i) hWindow.1 hWindow.2.1)
          (hAxisReturn e (Wpatch e i) hWindow.1 hWindow.2.1)
      obtain ⟨d, hd, hUse⟩ := hReturn (fun j => γbase e j i) (hBase e i)
      refine ⟨d, hd, ?_⟩
      intro m x yCorrected hMatch
      exact hUse f hShiftData m (γ e m i) (hγ e m i).1 (hγ e m i).2.1
        (hγ e m i).2.2 x yCorrected hMatch
  choose d hdPatch hReturn using hWindowBounds

  obtain ⟨hMeas,hOverlap,hSq⟩ :=
    OriginalASDTranslatedEndStripsHaveTheirSameNativeJetEnergyBound.the_actual_two_end_strips_have_overlap_two_and_square_summable_native_jet_reads
      S region r hOpen hd hRegion hHeight hReadCont
  have hOverlapOne (e : Bool) (q : P) (I : Finset ℕ) (hI : ∀ m ∈ I, q ∈ strip e m) : I.card ≤ 2 := by
    let ι : ℕ ↪ Bool × ℕ := ⟨fun m => (e,m), fun _ _ h => congrArg Prod.snd h⟩
    suffices (I.map ι).card ≤ 2 by simpa only [Finset.card_map] using this
    apply hOverlap q
    intro s hs
    obtain ⟨m,hm,rfl⟩ := Finset.mem_map.mp hs
    exact hI m hm
  have hSums (e : Bool) (n : ℕ) (j : Fin (n+1))
      (z : Lp (CovariantSobolev.JetValue (n := 4)
        (r := ASDDomains.coefficientDimension) 0 j.val) 2 μ) :
      Summable (fun m : ℕ => ∫ q in strip e m, ‖z q‖ ^ 2 ∂μ) := by
    obtain ⟨slots, hSlot, _, hs, _⟩ := hSq 0 n j z
    have hinj : Function.Injective (fun m : ℕ => (e,m)) :=
      fun _ _ h => congrArg Prod.snd h
    apply (hs.comp_injective hinj).congr
    intro m
    change ‖slots (e,m)‖ ^ 2 = _
    rw [l2_energy]
    exact integral_congr_ae ((hSlot (e,m)).mono (fun _ hz => congrArg (fun u => ‖u‖^2) hz))
  intro x y hxy
  have hEndPiece (e : Bool) : ∃ w : Xs k,
      (fun q : P => w.val.ofLp 0 q) =ᵐ[μ] fun q => endWeight e q.val ^ 2 • x.val.ofLp 0 q := by
    have hAll (m : ℕ) (i : Fin N) := hReturn e i m x y hxy
    unfold PatchReturn at hAll
    choose patch hp using hAll
    let piece (m : ℕ) := ∑ i, patch m i
    let F (j : ℕ) := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 j
    let readSlot (j : Fin (k+1)) : Xs k →L[ℝ] Lp (F j.val) 2 μ :=
      (PiLp.proj (𝕜 := ℝ) 2 _ j).comp (Xs k).subtypeL
    have hsupp (m : ℕ) (j : Fin (k+1)) : ∀ᵐ q ∂μ, q ∉ strip e m → (piece m).val.ofLp j q = 0 :=
      finite_window_slot_support μ (readSlot j) (patch m) (strip e m)
        (fun i => (hp m i).2.1 j)
    have hval (m : ℕ) : (fun q : P => (piece m).val.ofLp 0 q) =ᵐ[μ]
        fun q => αM e m q.val • x.val.ofLp 0 q :=
      finite_window_zero_read μ (readSlot 0) (patch m) (fun q => x.val.ofLp 0 q) (γ e m)
        (fun q => αM e m q.val) (hGammaSum e m) (fun i => (hp m i).1)
    let Ex (m : ℕ) := ∑ j : Fin 3, ∫ q in strip e m, ‖x.val.ofLp j q‖^2 ∂μ
    let Ey (m : ℕ) := ∑ j : Fin (h+1), ∫ q in strip e m, ‖y.val.ofLp j q‖^2 ∂μ
    have hEx : Summable Ex :=
      summable_sum (s := Finset.univ) (fun j _ => hSums e 2 j (x.val.ofLp j))
    have hEy : Summable Ey :=
      summable_sum (s := Finset.univ) (fun j _ => hSums e h j (y.val.ofLp j))
    have hSqPatch (i : Fin N) : Summable (fun m => ‖patch m i‖ ^ 2) := by
      refine Summable.of_nonneg_of_le (fun m => sq_nonneg _) ?_ ((hEx.add hEy).mul_left (d e i))
      intro m
      refine le_trans (hp m i).2.2 (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (hdPatch e i).le)
      unfold Ey
      apply Finset.sum_le_sum
      intro j _
      apply restrict_native_slot_energy_mono _ (y.val.ofLp j)
      rintro q ⟨hq, hlo, hhi⟩
      exact ⟨hq, by linarith only [hlo], by linarith only [hhi]⟩
    have hSqPiece : Summable (fun m => ‖piece m‖ ^ 2) := by
      have hs : Summable (fun m => ∑ i, ‖patch m i‖ ^ 2) :=
        summable_sum (s := Finset.univ) (fun i _ => hSqPatch i)
      exact Summable.of_nonneg_of_le (fun m => sq_nonneg _)
        (fun m => finite_window_squared_norm (patch m)) (hs.mul_left (N : ℝ))
    obtain ⟨_, w, _, _, hread⟩ :=
      OriginalASDLocallyFiniteNativeJetPatchesSumInTheSameClosedDomain.the_actual_bounded_overlap_native_jet_patches_sum_to_the_same_global_completed_tensor
        S hGeom 0 k (Xs k) (hXs k) (strip e) (fun m => hMeas (e,m)) 2
        (hOverlapOne e) piece hsupp hSqPiece
    refine ⟨w,?_⟩
    filter_upwards [hread 0, ae_all_iff.mpr hval] with q hq hq'
    have hα : HasSum (fun m => αM e m q.val) (endWeight e q.val ^ 2) := hSeries e 1 q.val
    exact hq.trans ((tsum_congr hq').trans (hα.smul_const (x.val.ofLp 0 q)).tsum_eq)
  choose v hv using hEndPiece
  refine ⟨v,hv,?_⟩
  change (fun q : P => ((v false).val.ofLp 0 + (v true).val.ofLp 0) q) =ᵐ[μ] _
  filter_upwards [Lp.coeFn_add ((v false).val.ofLp 0) ((v true).val.ofLp 0),
      hv false, hv true] with q hq hf ht
  rw [hq, Pi.add_apply, hf, ht, add_smul]

open Lean in
run_cmd do
  let env ← getEnv
  let rows : List (Name × List (Name × Nat)) := [
    (``KnotHolonomy.ProofExecution20261113.OriginalBothActualScalarEndsLiftTheirSameLowSolution.referenceRegularShift, [(``the_original_smooth_base_cutoff_returns_the_same_high_scalar_under_the_canonical_end_shift, 26),
      (``shifted_profile_eq, 11),
      (``shifted_small_strip_eq, 4),
      (``restrict_native_slot_energy_mono, 2)]),
    (``KnotHolonomy.ProofExecution20261113.OriginalBothActualScalarEndsLiftTheirSameLowSolution.actualRegular, [(``KnotHolonomy.ProofExecution20261113.OriginalBothActualScalarEndsLiftTheirSameLowSolution.referenceRegularShift, 31),
      (``supportedInSmallerChartBall, 4)]),
    (``KnotHolonomy.ProofExecution20261113.OriginalBothActualScalarEndsLiftTheirSameLowSolution.the_same_low_solution_has_both_actual_high_end_weighted_pieces, [(``KnotHolonomy.ProofExecution20261113.OriginalBothReducibleEndsHaveTheSameCompactScalarPerturbation.the_actual_two_reducible_end_operator_differs_compactly_from_the_same_reference, 16),
      (``KnotHolonomy.ProofExecution20261113.OriginalASDRegularWeightSuppliesItsSamePositiveAxisLiftAndExactEndDrift.the_original_regular_weight_has_the_same_positive_full_axis_lift_and_signed_end_jets, 8),
      (``KnotHolonomy.ProofExecution20261113.OriginalASDOrderZeroScalarCompletionReadsTheEntireActualCoefficientL2.the_actual_normalized_scalar_zero_jet_is_bijective_on_the_original_measured_target, 6),
      (``KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient.original_zero_weighted_jet_eq_weighted_tensor, 6),
      (``KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient.same_full_positive_lift_supplies_the_same_inverse_weight, 2),
      (``KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient.original_tensor_variable_scalar_readout, 7),
      (``KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient.original_smooth_scalar_mul_tensor, 7),
      (``KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient.original_orbifold_scalar_mul_tensor, 7),
      (``KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient.same_original_raw_literal_scalar_delta_orbifold, 5),
      (``KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient.original_actual_adjoint_connection_difference_oneform_is_native_smooth, 7),
      (``KnotHolonomy.ProofExecution20261113.OriginalASDActualExtendedScalarSolutionSatisfiesItsInhomogeneousRegularWeakForm.the_same_original_extended_scalar_solution_has_the_actual_normalized_inhomogeneous_weak_form, 18),
      (``KnotHolonomy.ProofExecution20261113.OriginalASDActualOpenEndsSupplyTheSameGlobalTimeAndProductCylinder.the_original_two_open_ends_supply_the_literal_region_time_origins_and_product_measure, 6),
      (``KnotHolonomy.ProofExecution20261113.OriginalASDReferenceLaplacianPreservesLocalJetEnergy.the_same_weight_conjugated_reference_laplacian_has_locality_and_all_order_native_energy, 14),
      (``KnotHolonomy.ProofExecution20261113.OriginalASDReferenceEndSlabsHaveLiteralCompactFullAxisPlateaus.the_actual_original_reference_and_translated_end_slabs_have_compact_full_axis_plateaus, 6),
      (``KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndSquareWeightsHaveTheSameExactTimeProfiles.completed_height_smooth_on_original_end, 4),
      (``KnotHolonomy.ProofExecution20261113.OriginalBothActualScalarEndsLiftTheirSameLowSolution.actualRegular, 26),
      (``KnotHolonomy.ProofExecution20261113.OriginalASDActualShiftedAxisSeedsGiveItsUniformHighInputs.the_same_actual_weighted_axis_seed_supplies_uniform_high_inputs_to_the_native_return, 22),
      (``KnotHolonomy.ProofExecution20261113.OriginalASDActualAxisProfilesSupplyTheFiniteNativeReturn.the_same_three_original_axis_profiles_return_the_actual_high_native_end_pieces, 20),
      (``KnotHolonomy.ProofExecution20261113.OriginalASDEndAnalyticWindowsCarryTheirActualFiniteCutoffCover.the_actual_ordinary_and_axis_windows_cover_the_same_compact_strip_with_original_profiles, 17),
      (``pad_finite_end_windows, 4),
      (``KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndStripCutoffsHaveUniformFullAxisCovariantJets.the_same_original_end_strip_cutoffs_have_supported_uniform_full_axis_covariant_jets, 6),
      (``KnotHolonomy.ProofExecution20261113.OriginalASDActualEndWindowsUseOnlyThreeBaseCutoffs.the_same_actual_end_cutoffs_and_windows_come_from_three_fixed_base_profiles, 12),
      (``KnotHolonomy.ProofExecution20261113.OriginalASDActualCompactEndWindowsHaveAnOrbifoldPartition.the_same_actual_compact_windows_admit_a_finite_partition_smooth_in_every_original_axis_cover, 9),
      (``scalar_eq_zero_of_empty_tsupport, 1),
      (``translated_scalar_eq_zero, 5),
      (``zero_native_patch, 5),
      (``KnotHolonomy.ProofExecution20261113.OriginalASDTranslatedEndStripsHaveTheirSameNativeJetEnergyBound.the_actual_two_end_strips_have_overlap_two_and_square_summable_native_jet_reads, 12),
      (``l2_energy, 6),
      (``finite_window_slot_support, 6),
      (``finite_window_zero_read, 7),
      (``finite_window_squared_norm, 1),
      (``KnotHolonomy.ProofExecution20261113.OriginalASDLocallyFiniteNativeJetPatchesSumInTheSameClosedDomain.the_actual_bounded_overlap_native_jet_patches_sum_to_the_same_global_completed_tensor, 14)])]
  for (decl,edges) in rows do
    let some (.thmInfo info) := env.find? decl | throwError "B3130 missing theorem {decl}"
    for (head, minimum) in edges do
      let some app := info.value.find? (fun e => e.getAppFn.isConstOf head && e.getAppNumArgs' ≥ minimum) |
        throwError "B3130 missing applied proof head {decl} {head} {minimum}"
      logInfo m!"B3130_ACTUAL_EDGE {decl} {head} argv={app.getAppNumArgs'}"
    let axs ← Lean.collectAxioms decl
    unless axs.all (fun x => [``propext, ``Classical.choice, ``Quot.sound].contains x) do
      throwError "B3130 unexpected axioms {decl} {axs}"
    logInfo m!"B3130_STD3 {decl} {axs}"

#print axioms the_same_low_solution_has_both_actual_high_end_weighted_pieces
end KnotHolonomy.ProofExecution20261113.OriginalBothActualScalarEndsLiftTheirSameLowSolution
