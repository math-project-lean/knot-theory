import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002OrdinaryNativeSolutionAssembly
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalHodgePreservesItsNativeSmoothTwoForms
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisSignedPrincipal
import KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholmPRO002LocalOrdinaryRows
import KnotHolonomy.ProofExecution20261113.OriginalASDFrozenOrdinaryBodyShowsItsNativeCoordinateRows
import KnotHolonomy.ProofExecution20261113.OriginalASDNormalizedOrdinaryChartHasItsActualMetricAndFirstConnectionCoefficients
import KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationHasItsActualPointwiseNativeRows
import KnotHolonomy.ProofExecution20261113.OriginalASDFrozenConnectionHasTheSameCompactNativeGraphDifference
import KnotHolonomy.ProofExecution20261113.OriginalASDActualWeightedConnectionDifferenceHasItsFirstOrderFullCoverFormula
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherHodgeLocalFrame
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisOrientationSmooth
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularEndPatchReadsItsActualPerturbationAndGainsOrder
import Mathlib.Topology.Order.IntermediateValue
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherActualLocalGraphRows
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherOrdinaryTwelveCoordinates
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherOrdinaryPhysicalWeakJets
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherWeightOperators
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002OrdinaryNativeFirstReturnAssembly
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualAxisCutoffRoundtrip

/- BEGIN preserved fragment KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002SignedOrdinaryCoreRows -/
section
noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient KnotHolonomy.ProofExecution20261113 KnotHolonomy.Dots.Development.SingularAnalysis
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix.Norms.Elementwise InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 1500000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002SignedOrdinaryCoreRows

universe u

open OriginalASDRegularSourcePRO002HigherFullAxisSignedPrincipal

def SignedOrdinaryCoreRowsExpected : Prop :=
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
  let _μ := S.measure;
  let ad := ASDAdjoint.AdjointModel;
  S.GeometryConditions →
  ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ S.weight →
  (∀ q : P, 0 < S.weight q) →
  let V := Model 4;
  let F := EuclideanSpace ℝ (Fin (Module.finrank ℝ ad));
  let b := stdOrthonormalBasis ℝ ad;
  let d := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
  let T0 := ASDAdjoint.CovariantTensor E 0;
  ∀ (a₀ : P) (L : V ≃L[ℝ] V) (Uhat : Set V),
    let c := extChartAt (𝓡 4) a₀;
    let coord := fun x : V => c a₀ + L x;
    let qMap := fun x : V => c.symm (coord x);
    let U := coord ⁻¹' (AdjointTensorChartReadout.chartDomain E J a₀);
    let fiber := fun x : V =>
      (trivializationAt ad (ASDAdjoint.Fiber E) a₀).continuousLinearMapAt ℝ (qMap x);
    let _read0 := fun (T : T0) (x : V) => b.repr (fiber x (T (qMap x) 0));
    let dir := fun (x : V) (i : Fin 4) =>
      mfderiv (𝓘(ℝ, V)) (𝓡 4) qMap x (d i);
    let gram : V → Matrix (Fin 4) (Fin 4) ℝ := fun x : V =>
      (fun i j : Fin 4 => g.tensor (qMap x) (dir x i) (dir x j) : Matrix (Fin 4) (Fin 4) ℝ);
    IsOpen Uhat → IsCompact (closure Uhat) → closure Uhat ⊆ U →

    let T1 := ASDAdjoint.CovariantTensor E 1;
    let read1 := fun (T : T1) (i : Fin 4) (x : V) =>
      b.repr (fiber x (T (qMap x) ![dir x i]));
    let frameMat : V → Matrix (Fin 4) (Fin 4) ℝ := fun x : V => (fun i j : Fin 4 =>
      ((ASDGeometry.tangentCoordinates G (qMap x)) (dir x j)).ofLp i : Matrix (Fin 4) (Fin 4) ℝ);
    ∀ (epsilon : ℝ),
    (∀ x ∈ Uhat, ASDGeometry.volumeCoefficient G g (qMap x) * Matrix.det (frameMat x) =
      epsilon * Real.sqrt (Matrix.det (gram x))) →
    ∃ (gV : SmoothMetric (n := 4) V) (B : Fin 4 → V → F →L[ℝ] F)
      (H : V → F →L[ℝ] F →L[ℝ] F),
      (∀ x ∈ Uhat, Matrix.PosDef (gram x)) ∧
      (∀ x ∈ Uhat, ∀ i j : Fin 4,
        gV.tensor x ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (d i))
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (d j)) = gram x i j) ∧
      (∀ i, ContDiffOn ℝ ∞ (B i) Uhat) ∧ ContDiffOn ℝ ∞ H Uhat ∧
      ContDiffOn ℝ ∞ gram Uhat ∧
      (∀ x ∈ Uhat, qMap x ∈ (trivializationAt ad (ASDAdjoint.Fiber E) a₀).baseSet) ∧
      (∀ x ∈ Uhat, ContMDiffAt (𝓡 4) (𝓡 4) ∞ qMap x) ∧
      (∀ x ∈ Uhat, ∀ i : Fin 4, ∀ j k : Fin (Module.finrank ℝ ad),
        (B i x (EuclideanSpace.single k (1 : ℝ))) j =
          AdjointConnectionCoordinates.connectionCoefficient E J S.reference.val.val Dref a₀ b
            j k (qMap x) (dir x i)) ∧
      (∀ x ∈ Uhat, ∀ a b₀ : ASDAdjoint.Fiber E (qMap x),
        H x (b.repr (fiber x a)) (b.repr (fiber x b₀)) =
          b.repr (fiber x (originalAdjointCommutator (E.Fiber (qMap x)) a b₀))) ∧
      (∀ (T : T1), CovariantSobolev.SmoothTensor ad T → ∀ j : Fin 4,
        ContDiffOn ℝ ∞ (read1 T j) Uhat) ∧
      let Γ := fun (i j k : Fin 4) (x : V) =>
        (originalCoverChristoffelLinear gV x (d i) (d j)).ofLp k;
      let partialF := fun (i : Fin 4) (v : V → F) (x : V) => fderiv ℝ v x (d i);
      let φ := fun x : V => S.weight (qMap x);
      (∀ (T : T1), CovariantSobolev.SmoothTensor ad T → ∀ i j : Fin 4, ∀ x ∈ Uhat,
        b.repr (fiber x (CovariantSobolev.jetAt ad g Dref.val T 1 (qMap x)
          ![dir x i,dir x j])) =
          partialF i (read1 T j) x + B i x (read1 T j x) -
            ∑ k : Fin 4, Γ i j k x • read1 T k x) ∧
      ∀ (a : T1) (freeze : P → ℝ),
        let a₀ : T1 := fun q => freeze q • a q;
        let cov := fun (T : T1) (i j : Fin 4) (x : V) =>
          partialF i (read1 T j) x + B i x (read1 T j x) -
            (∑ k : Fin 4, Γ i j k x • read1 T k x) +
            H x (read1 a₀ i x) (read1 T j x) +
            (fderiv ℝ φ x (d i) / φ x) • read1 T j x;
        let ext := fun (T : T1) (i j : Fin 4) (x : V) => cov T i j x - cov T j i x;
        ∀ (k : ℕ) (T : ASDLinearization.InputCore E J S.atlas g S.measure S.reference Dref k),
          let u := T.val.val;
          let v := ASDLinearization.physicalVariation E J S.atlas g S.measure S.reference Dref k S.weight T;
          ∃ (r₀ : T0) (r₂ : ASDClosedGraph.TwoForm E),
            ASDLinearization.ExteriorDerivativeRepresents E J g S.measure S.reference Dref a₀ v r₂ ∧
            (∀ q : P, ∀ t : E.Fiber q,
              ASDAdjoint.AdjointFiber.toEnd _ (r₀ q 0) t =
                ASDLinearization.negativeCodifferentialAction E J g S.reference Dref a₀ v q t) ∧
            ∀ x ∈ Uhat,
              (φ x)⁻¹ • b.repr (fiber x (r₀ (qMap x) 0)) =
                (∑ i : Fin 4, ∑ j : Fin 4, ((gram x)⁻¹ i j) • cov u i j x) ∧
              (∀ i j : Fin 4,
                (φ x)⁻¹ • b.repr (fiber x (r₂ (qMap x) ![dir x i,dir x j])) = ext u i j x) ∧
              (∀ l : Fin 6,
                (2 / φ x) • b.repr (fiber x (ASDClosedGraph.selfDualPart E g r₂ (qMap x)
                  ![dir x (ASDGeometry.pairFirst l),dir x (ASDGeometry.pairSecond l)])) =
                ext u (ASDGeometry.pairFirst l) (ASDGeometry.pairSecond l) x +
                  ∑ t : Fin 6, (epsilon *
                    FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient (gram x) l t) •
                    ext u (ASDGeometry.pairFirst t) (ASDGeometry.pairSecond t) x)


open scoped Matrix MatrixOrder
open private coordinate_sum axis from
  KnotHolonomy.ProofExecution20261113.OriginalASDNormalizedOrdinaryChartHasItsActualMetricAndFirstConnectionCoefficients
open private ordinaryAffineLocalDiffeo globalSmoothFieldInSameLocalDirection from
  KnotHolonomy.ProofExecution20261113.OriginalASDRegularEndPatchReadsItsActualPerturbationAndGainsOrder
open private cover_gram_is_metric_gram trace_through_cover from
  KnotHolonomy.ProofExecution20261113.OriginalASDWeightedReferenceLaplacianHasItsLiteralFullCoverCoefficients
open private oneSlot oneSlot_value composedTwoSlots from
  KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationHasItsActualPointwiseNativeRows
open private unitVec wedgeCoeff wedge_value mulVec_unitVec raisedRow coordinateHodge
  coordinateHodge_change inverse_sqrt_gram alternating_swap bilinear_slots from
  KnotHolonomy.ProofExecution20261113.OriginalASDFrozenConnectionHasTheSameCompactNativeGraphDifference
open private pairSign raisedWeight alternating_pair_expansion distribute_raised_coefficients from
  KnotHolonomy.ProofExecution20261113.FourCoordinatePhysicalHodgeCoefficients

private abbrev V4 := Model 4
private abbrev M4 := Matrix (Fin 4) (Fin 4) ℝ
private abbrev R4 := Fin 4 → ℝ

open private metricFromAxes sectionFrameDerivative removeWeightFromSlot from
  KnotHolonomy.ProofExecution20261113.OriginalASDFrozenOrdinaryBodyShowsItsNativeCoordinateRows

open private hodge_in_physical_axes physical_volume_coefficient_in_actual_axes
  native_ambient_inclusion_orientation_ne_zero from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalHodgePreservesItsNativeSmoothTwoForms

/-- The retained signed volume identity is inherited from the same actual
native Hodge construction, in these exact coordinate axes. -/
theorem same_actual_ordinary_frame_supplies_its_signed_volume_factor
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk)
    (g : ASDGeometry.Metric G) (q : ASDGeometry.Complement G) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (e : Model 4 ≃L[ℝ] TangentSpace (𝓡 4) q),
    let v := fun i : Fin 4 => e (EuclideanSpace.single i (1 : ℝ))
    let M : Matrix (Fin 4) (Fin 4) ℝ := fun i j =>
      (ASDGeometry.tangentCoordinates G q (v j)).ofLp i
    let A : Matrix (Fin 4) (Fin 4) ℝ := fun i j => g.tensor q (v i) (v j)
    A.PosDef →
      ASDGeometry.volumeCoefficient G g q * M.det =
        (if 0 < ASDGeometry.orientationForm G q v then (1 : ℝ) else -1) * Real.sqrt A.det := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro e v M A hPos
  exact physical_volume_coefficient_in_actual_axes G g q e hPos
    (native_ambient_inclusion_orientation_ne_zero G q)

theorem same_actual_hodge_preserves_the_retained_orientation_in_every_ordinary_frame
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk)
    (g : ASDGeometry.Metric G) (q : ASDGeometry.Complement G) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
      (e : V4 ≃L[ℝ] TangentSpace (𝓡 4) q)
      (T : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] F),
      let v := fun i : Fin 4 => e (axis i)
      let M : M4 := fun i j => (ASDGeometry.tangentCoordinates G q (v j)).ofLp i
      let A : M4 := fun i j => g.tensor q (v i) (v j)
      ∀ (epsilon : ℝ), Matrix.PosDef A →
      ASDGeometry.volumeCoefficient G g q * M.det = epsilon * Real.sqrt A.det →
      ∀ l : Fin 6,
        ASDGeometry.hodgeAt G g q T ![v (ASDGeometry.pairFirst l),v (ASDGeometry.pairSecond l)] =
          ∑ k : Fin 6, (epsilon * FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient A l k) •
            T ![v (ASDGeometry.pairFirst k),v (ASDGeometry.pairSecond k)] := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro F _ _ e T v M A epsilon hApos hOrientation l
  have h := hodge_in_physical_axes G g q e T hApos epsilon hOrientation l
  simp only [Finset.smul_sum,smul_smul] at h
  change ASDGeometry.hodgeAt G g q T
      ![v (ASDGeometry.pairFirst l),v (ASDGeometry.pairSecond l)] =
    ∑ k : Fin 6, (epsilon * FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient A l k) •
      T ![v (ASDGeometry.pairFirst k),v (ASDGeometry.pairSecond k)] at h
  exact h

theorem same_weighted_frozen_asd_core_has_its_actual_signed_ordinary_matrix_rows :
    SignedOrdinaryCoreRowsExpected := by
  classical
  intro K disk ν omega S G P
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
  intro E J g Dref _μ ad hGeo hWeight hWeightPos V F b d T0 a₀ L Uhat c coord qMap U fiber
    _read0 dir gram hUhat hCompact hClosure T1 read1 frameMat epsilon hOriented

  obtain ⟨U',gV,B,H,hU',hCU',hU'U,hGramSmooth,hPositive,hMetricAxes,hB,hH,hBValue,hHValue,_⟩ :=
    OriginalASDNormalizedOrdinaryChartHasItsActualMetricAndFirstConnectionCoefficients.the_same_original_ordinary_chart_has_the_literal_smooth_metric_and_reference_coefficients
      S hGeo a₀ L Uhat hUhat hCompact hClosure
  have hSub : Uhat ⊆ U' := subset_closure.trans hCU'
  have hBase (x : V) (hx : x ∈ U') :
      qMap x ∈ (trivializationAt ad (ASDAdjoint.Fiber E) a₀).baseSet := (hU'U hx).2
  obtain ⟨raw, hRaw, hRawData⟩ := ordinaryAffineLocalDiffeo G a₀ L
  let part := raw.toPartialEquiv.copy qMap hRaw raw.symm rfl raw.source rfl raw.target rfl
  let chart := raw.replacePartialEquiv part (PartialEquiv.copy_eq _ _ _ _ _ _ _ _ _).symm
  have hChartEq : chart = raw := raw.replacePartialEquiv_eq_self _ _
  have hChart (x : V) (hx : x ∈ U') :
      x ∈ chart.source ∧ ContMDiffAt (𝓡 4) (𝓡 4) ∞ chart x ∧
        ContMDiffAt (𝓡 4) (𝓡 4) ∞ chart.symm (chart x) := by
    rw [hChartEq]
    exact hRawData x (hU'U hx).1
  have hMap (x : V) (hx : x ∈ U') : ContMDiffAt (𝓡 4) (𝓡 4) ∞ qMap x := (hChart x hx).2.1
  have hDiff (x : V) (hx : x ∈ U') : (mfderiv (𝓡 4) (𝓡 4) qMap x).IsInvertible :=
    original_smooth_local_coordinate_mfderiv_invertible chart x (hChart x hx).1
      (hChart x hx).2.1 (hChart x hx).2.2
  let R (x : V) : V →L[ℝ] TangentSpace (𝓡 4) (qMap x) :=
    (mfderiv (𝓡 4) (𝓡 4) qMap x).comp
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm.toContinuousLinearMap
  have hEqv (x : V) (hx : x ∈ U') :
      ∃ e : V ≃L[ℝ] TangentSpace (𝓡 4) (qMap x), e.toContinuousLinearMap = R x := by
    obtain ⟨Lx,hLx⟩ := hDiff x hx
    refine ⟨(NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm.trans Lx, ?_⟩
    ext u
    exact congrArg (fun M : TangentSpace (𝓡 4) x →L[ℝ] TangentSpace (𝓡 4) (qMap x) =>
      M ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm u)) hLx
  have hMetric (x : V) (hx : x ∈ U') (v w : V) :
      originalCoverMetricLinear gV x v w = g.tensor (qMap x) (R x v) (R x w) :=
    metricFromAxes g gV (qMap x) x (R x) (hMetricAxes x hx) v w
  have hMetricNative (x : V) (hx : x ∈ U') (v w : TangentSpace (𝓡 4) x) :
      gV.tensor x v w = g.tensor (qMap x)
        (mfderiv (𝓡 4) (𝓡 4) qMap x v) (mfderiv (𝓡 4) (𝓡 4) qMap x w) := by
    let e := NormedSpace.fromTangentSpace (𝕜 := ℝ) x
    have hM := hMetric x hx (e v) (e w)
    rw [original_cover_metric_linear_value] at hM
    change gV.tensor x (e.symm (e v)) (e.symm (e w)) =
      g.tensor (qMap x) (mfderiv (𝓡 4) (𝓡 4) qMap x (e.symm (e v)))
        (mfderiv (𝓡 4) (𝓡 4) qMap x (e.symm (e w))) at hM
    rw [e.symm_apply_apply v, e.symm_apply_apply w] at hM
    exact hM
  have hDirection (x : V) (hx : x ∈ U') (v : V) :
      ∃ X : CovariantSobolev.VectorField (n := 4) (M := P),
        ContMDiff (𝓡 4) (𝓡 4).tangent ∞ (fun q => (⟨q, X q⟩ : TangentBundle (𝓡 4) P)) ∧
        ∀ᶠ z in 𝓝 x, X (qMap z) = R z v :=
    globalSmoothFieldInSameLocalDirection G chart U' hU' (fun _ hz => (hChart _ hz).1)
      (fun z hz => (hChart z hz).2.1) (fun z hz => (hChart z hz).2.2) x hx v
  have hPull (x : V) (hx : x ∈ U') (X : CovariantSobolev.VectorField (n := 4) (M := P))
      (v : V) (hX : ∀ᶠ z in 𝓝 x, X (qMap z) = R z v) :
      (fun z => NormedSpace.fromTangentSpace (𝕜 := ℝ) z
        (_root_.VectorField.mpullback (𝓡 4) (𝓡 4) qMap X z)) =ᶠ[𝓝 x] fun _ => v := by
    filter_upwards [hX, hU'.mem_nhds hx] with z hXz hz
    let e := NormedSpace.fromTangentSpace (𝕜 := ℝ) z
    have hPullZ : _root_.VectorField.mpullback (𝓡 4) (𝓡 4) qMap X z = e.symm v := by
      rw [_root_.VectorField.mpullback_apply, hXz]
      exact (hDiff z hz).inverse_apply_eq.mpr rfl
    rw [hPullZ]
    exact e.apply_symm_apply v

  let Γ := fun (i j k : Fin 4) (x : V) =>
    (originalCoverChristoffelLinear gV x (d i) (d j)).ofLp k
  let partialF := fun (i : Fin 4) (f : V → F) (x : V) => fderiv ℝ f x (d i)
  let φ := fun x : V => S.weight (qMap x)
  let Rf (x : V) : ASDAdjoint.Fiber E (qMap x) →L[ℝ] F :=
    b.repr.toContinuousLinearMap.comp (fiber x)
  have hFirst (T : T1) (hT : CovariantSobolev.SmoothTensor ad T) (i j : Fin 4)
      (x : V) (hx : x ∈ U') :
      DifferentiableAt ℝ (read1 T j) x ∧
      Rf x (CovariantSobolev.jetAt ad g Dref.val T 1 (qMap x) ![dir x i,dir x j]) =
        partialF i (read1 T j) x + B i x (read1 T j x) -
          ∑ k : Fin 4, Γ i j k x • read1 T k x := by
    as_aux_lemma =>
      obtain ⟨X,hX,hXg⟩ := hDirection x hx (d i)
      obtain ⟨Y,hY,hYg⟩ := hDirection x hx (d j)
      have hXi : X (qMap x) = dir x i := hXg.self_of_nhds
      have hYj : Y (qMap x) = dir x j := hYg.self_of_nhds
      let Xc := _root_.VectorField.mpullback (𝓡 4) (𝓡 4) qMap X
      let Yc := _root_.VectorField.mpullback (𝓡 4) (𝓡 4) qMap Y
      let LC := CovariantSobolev.leviCivitaFormula g Y X
      let γ := originalCoverChristoffelLinear gV x (d i) (d j)
      let e := NormedSpace.fromTangentSpace (𝕜 := ℝ) x
      have hLC := original_native_levi_civita_pullback gV g qMap U' hU' x hx
        (hMap x hx) hDiff hMetricNative X Y
        (hX.contMDiffAt.mdifferentiableAt (by simp)) (hY.contMDiffAt.mdifferentiableAt (by simp))
      have hXx : e (Xc x) = d i := (hPull x hx X (d i) hXg).self_of_nhds
      have hYx : e (Yc x) = d j := (hPull x hx Y (d j) hYg).self_of_nhds
      have hLCc : e (_root_.VectorField.mpullback (𝓡 4) (𝓡 4) qMap LC x) = γ := by
        rw [← hLC, original_model_levi_civita_derivative_add_christoffel,
          (hPull x hx Y (d j) hYg).fderiv_eq, hXx, hYx, ← original_cover_christoffel_linear_value]
        simp [γ]
      have hLCn : LC (qMap x) = R x γ := by
        have hP : _root_.VectorField.mpullback (𝓡 4) (𝓡 4) qMap LC x = e.symm γ :=
          e.injective (hLCc.trans (e.apply_symm_apply γ).symm)
        rw [_root_.VectorField.mpullback_apply] at hP
        exact (hDiff x hx).inverse_apply_eq.mp hP
      let σ : ASDAdjoint.Section E := fun q => T q (fun _ => Y q)
      have hσ := original_smooth_one_form_evaluated_on_global_vector E J T hT Y hY
      let readσ := fun z => Rf z (σ (qMap z))
      have hs : DifferentiableAt ℝ readσ x ∧
          Rf x (Dref.val σ (qMap x) (dir x i)) = partialF i readσ x + B i x (readσ x) :=
        sectionFrameDerivative E J S.reference.val.val Dref a₀ b qMap U' x
          hU' hx (hMap x hx) hBase (d i) (B i x) (hBValue x hx i) σ hσ
      have hsGerm : read1 T j =ᶠ[𝓝 x] readσ := by
        filter_upwards [hYg] with z hz
        change Rf z (T (qMap z) ![dir z j]) = Rf z (T (qMap z) (fun _ => Y (qMap z)))
        rw [hz]
        apply congrArg (Rf z)
        apply congrArg (T (qMap z))
        funext t
        fin_cases t
        rfl
      refine ⟨hs.1.congr_of_eventuallyEq hsGerm, ?_⟩
      have hEval := original_native_one_form_derivative_evaluation E J g Dref.val
        T hT (qMap x) X Y (hX.contMDiffAt.mdifferentiableAt (by simp))
        (hY.contMDiffAt.mdifferentiableAt (by simp))
      rw [hXi, hYj] at hEval
      have hJet :
          CovariantSobolev.jetAt ad g Dref.val T 1 (qMap x) ![dir x i,dir x j] =
            Dref.val σ (qMap x) (dir x i) - T (qMap x) (fun _ => LC (qMap x)) := by
        have hj := congrFun (AdjointHigherCovariantJets.smoothJetTensor_full_value
          E J g S.reference.val.val Dref T hT 1 (qMap x)) ![dir x i,dir x j]
        rw [← hj]
        have hstep := AdjointHigherCovariantJets.smoothJetTensor_succ
          E J g S.reference.val.val Dref T hT 0
        change AdjointHigherCovariantJets.smoothJetTensor E J g S.reference.val.val Dref T hT (0+1)
          (qMap x) ![dir x i,dir x j] = _
        rw [hstep]
        exact hEval
      have hΓsum :
          Rf x (T (qMap x) (fun _ => LC (qMap x))) =
            ∑ k : Fin 4, Γ i j k x • read1 T k x := by
        rw [hLCn]
        let D := (Rf x).comp ((oneSlot (T (qMap x))).comp (R x))
        have hD (v : V) : D v = Rf x (T (qMap x) (fun _ => R x v)) := by
          change Rf x (oneSlot (T (qMap x)) (R x v)) = _
          rw [oneSlot_value]
          apply congrArg (Rf x)
          apply congrArg (T (qMap x))
          funext t
          fin_cases t
          rfl
        rw [← hD γ, ← coordinate_sum γ, map_sum]
        apply Finset.sum_congr rfl
        intro k _
        rw [map_smul, hD]
        change Γ i j k x • Rf x (T (qMap x) (fun _ => R x (d k))) =
          Γ i j k x • Rf x (T (qMap x) ![dir x k])
        apply congrArg (fun y : F => Γ i j k x • y)
        apply congrArg (Rf x)
        apply congrArg (T (qMap x))
        funext t
        fin_cases t
        rfl
      change Rf x _ = fderiv ℝ (read1 T j) x (d i) + B i x (read1 T j x) - _
      rw [hJet, map_sub, hΓsum, hs.2, hsGerm.fderiv_eq, hsGerm.self_of_nhds]

  have hReadSmooth (T : T1) (hT : CovariantSobolev.SmoothTensor ad T)
      (j : Fin 4) : ContDiffOn ℝ ∞ (read1 T j) U' := by
    intro x hx
    obtain ⟨Y, hY, hYg⟩ := hDirection x hx (d j)
    let σ : ASDAdjoint.Section E := fun q => T q (fun _ => Y q)
    have hσ := original_smooth_one_form_evaluated_on_global_vector E J T hT Y hY
    let frame := trivializationAt ad (ASDAdjoint.Fiber E) a₀
    apply ContDiffAt.contDiffWithinAt
    apply (contDiffAt_piLp 2).2
    intro l
    let C := AdjointConnectionCoordinates.sectionComponent E J a₀ b σ l
    have hC := AdjointConnectionCoordinates.sectionComponent_contMDiffOn E J a₀ b
      frame.baseSet frame.open_baseSet (subset_refl _) σ hσ.contMDiffOn l
    have hCAt := (hC.contMDiffAt (frame.open_baseSet.mem_nhds (hBase x hx)))
    apply ((hCAt.comp x (hMap x hx)).contDiffAt).congr_of_eventuallyEq
    filter_upwards [hYg, hU'.mem_nhds hx] with z hzY hz
    change b.repr (fiber z (T (qMap z) ![dir z j])) l =
      AdjointConnectionCoordinates.sectionComponent E J a₀ b σ l (qMap z)
    rw [AdjointConnectionCoordinates.sectionComponent_eq_inner E J a₀ b _ (hBase z hz)]
    change _ = inner ℝ (fiber z (T (qMap z) (fun _ => Y (qMap z)))) (b l)
    have hSlot : (![dir z j] : Fin 1 → TangentSpace (𝓡 4) (qMap z)) =
        fun _ => Y (qMap z) := by
      funext i
      fin_cases i
      exact hzY.symm
    rw [hSlot, OrthonormalBasis.repr_apply_apply, real_inner_comm]

  refine ⟨gV,B,H,fun x hx => hPositive x (hSub hx),
    fun x hx i j => hMetricAxes x (hSub hx) i j,
    fun i => (hB i).mono hSub, hH.mono hSub, hGramSmooth.mono hSub,
    fun x hx => hBase x (hSub hx), fun x hx => hMap x (hSub hx),
    fun x hx => hBValue x (hSub hx), fun x hx => hHValue x (hSub hx),
    fun T hT j => (hReadSmooth T hT j).mono hSub, ?_, ?_⟩
  · intro T hT i j x hx
    exact (hFirst T hT i j x (hSub hx)).2
  · intro a freeze a₁ cov ext k T u v


    obtain ⟨br,hBracket,_,hRows⟩ :=
      OriginalASDLinearizationHasItsActualPointwiseNativeRows.the_original_weighted_variation_has_actual_trace_and_exterior_rows_on_its_core S
    obtain ⟨_,r₀,r₂,hTrace,hExt,hR₂,hR₀⟩ := hRows hWeight k a₁ T
    have hu : CovariantSobolev.SmoothTensor ad u := T.val.property.1
    have hv : CovariantSobolev.SmoothTensor ad v :=
      original_smooth_scalar_mul_tensor E J S.weight hWeight 1 u hu
    have hComm (q : P) (a b : ASDAdjoint.Fiber E q) :
        br q a b = originalAdjointCommutator (E.Fiber q) a b := by
      apply Subtype.ext
      apply ContinuousLinearMap.ext
      intro t
      exact hBracket q a b t
    let jet (q : P) :
        ContinuousMultilinearMap ℝ (fun _ : Fin 2 => TangentSpace (𝓡 4) q) (ASDAdjoint.Fiber E q) :=
      AdjointHigherCovariantJets.smoothJetTensor E J g S.reference.val.val Dref v hv 1 q
    let rows (q : P) :
        ContinuousMultilinearMap ℝ (fun _ : Fin 2 => TangentSpace (𝓡 4) q) (ASDAdjoint.Fiber E q) :=
      jet q + composedTwoSlots (br q) (oneSlot (a₁ q)) (oneSlot (v q))
    have hRowsValue (q : P) (X Y : TangentSpace (𝓡 4) q) :
        rows q ![X,Y] = CovariantSobolev.jetAt ad g Dref.val v 1 q ![X,Y] +
          br q (a₁ q ![X]) (v q ![Y]) := by
      change jet q ![X,Y] + br q (oneSlot (a₁ q) X) (oneSlot (v q) Y) = _
      rw [oneSlot_value, oneSlot_value]
      exact congrArg (fun z => z + br q (a₁ q ![X]) (v q ![Y]))
        (congrFun (AdjointHigherCovariantJets.smoothJetTensor_full_value
          E J g S.reference.val.val Dref v hv 1 q) ![X,Y])
    have hReadV (j : Fin 4) (z : V) : read1 v j z = φ z • read1 u j z := by
      change Rf z ((S.weight (qMap z) • u (qMap z)) ![dir z j]) =
        φ z • Rf z (u (qMap z) ![dir z j])
      simp only [smul_apply, map_smul, φ]
    refine ⟨r₀,r₂,hR₂,hR₀,?_⟩
    intro x hx
    have hx' := hSub hx
    let q := qMap x
    have hφ₀ : φ x ≠ 0 := (hWeightPos q).ne'
    have hφ : DifferentiableAt ℝ φ x :=
      (hWeight.contMDiffAt.comp x (hMap x hx')).contDiffAt.differentiableAt (by simp)
    have hWeightedRow (i j : Fin 4) :
        (φ x)⁻¹ • Rf x (rows q ![dir x i,dir x j]) = cov u i j x := by
      as_aux_lemma =>
        have hd := (hFirst u hu i j x hx').1
        have hD := congrArg (fun D : V →L[ℝ] F => D (d i))
          (hφ.hasFDerivAt.smul hd.hasFDerivAt).fderiv
        change fderiv ℝ (fun z => φ z • read1 u j z) x (d i) =
          φ x • partialF i (read1 u j) x + fderiv ℝ φ x (d i) • read1 u j x at hD
        have hDV : partialF i (read1 v j) x =
            φ x • partialF i (read1 u j) x + fderiv ℝ φ x (d i) • read1 u j x := by
          change fderiv ℝ (read1 v j) x (d i) = _
          rw [funext (hReadV j)]
          exact hD
        have hb : Rf x (br q (a₁ q ![dir x i]) (v q ![dir x j])) =
            H x (read1 a₁ i x) (read1 v j x) := by
          rw [hComm]
          exact (hHValue x hx' _ _).symm
        rw [hRowsValue, map_add, (hFirst v hv i j x hx').2, hb, hDV]
        simp only [hReadV]
        exact removeWeightFromSlot (φ x) (fderiv ℝ φ x (d i)) hφ₀
          (B i x) (H x (read1 a₁ i x)) (fun k => Γ i j k x)
          (fun k => read1 u k x) j (partialF i (read1 u j) x)
    have hExterior (i j : Fin 4) :
        (φ x)⁻¹ • Rf x (r₂ q ![dir x i,dir x j]) = ext u i j x := by
      have h : r₂ q ![dir x i,dir x j] =
          rows q ![dir x i,dir x j] - rows q ![dir x j,dir x i] := by
        rw [hExt, hRowsValue, hRowsValue]
      rw [h, map_sub, smul_sub, hWeightedRow, hWeightedRow]
    obtain ⟨e, he⟩ := hEqv x hx'
    have heDir (i : Fin 4) : e (axis i) = dir x i :=
      DFunLike.congr_fun he (axis i)
    have heMetric (v w : V) :
        originalCoverMetricLinear gV x v w = g.tensor q (e v) (e w) := by
      change originalCoverMetricLinear gV x v w =
        g.tensor q (e.toContinuousLinearMap v) (e.toContinuousLinearMap w)
      rw [he]
      exact hMetric x hx' v w
    have hGram : CovariantSobolev.metricGram gV x = gram x := by
      rw [← cover_gram_is_metric_gram gV x]
      ext i j
      exact hMetricAxes x hx' i j
    have hTr : r₀ q 0 = ∑ i : Fin 4, ∑ j : Fin 4,
        ((gram x)⁻¹ i j) • rows q ![dir x i,dir x j] := by
      calc
        _ = ∑ i : Fin 4, ∑ j : Fin 4,
            ((CovariantSobolev.metricGram g q)⁻¹ i j) •
              rows q ![CovariantSobolev.tangentFrame q i,CovariantSobolev.tangentFrame q j] := by
          simp only [hRowsValue]
          exact hTrace q
        _ = _ := by
          have h := trace_through_cover g gV q x e heMetric (rows q)
          change _ = ∑ i : Fin 4, ∑ j : Fin 4,
            (CovariantSobolev.metricGram gV x)⁻¹ i j • rows q ![e (axis i),e (axis j)] at h
          simpa only [hGram, heDir] using h
    refine ⟨?_,hExterior,?_⟩
    · change (φ x)⁻¹ • Rf x (r₀ q 0) = _
      rw [hTr]
      simp only [map_sum, map_smul, Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [smul_comm (φ x)⁻¹ ((gram x)⁻¹ i j), hWeightedRow]
    · intro l
      let pair := fun k : Fin 6 => ![dir x (ASDGeometry.pairFirst k),dir x (ASDGeometry.pairSecond k)]
      let ge : M4 := fun i j => g.tensor q (e (axis i)) (e (axis j))
      let me : M4 := fun i j => (ASDGeometry.tangentCoordinates G q (e (axis j))).ofLp i
      have hge : ge = gram x := by
        ext i j
        change g.tensor q (e (axis i)) (e (axis j)) = _
        rw [heDir, heDir]
      have hme : me = frameMat x := by
        ext i j
        change (ASDGeometry.tangentCoordinates G q (e (axis j))).ofLp i = _
        rw [heDir]
      have hgePos : Matrix.PosDef ge := by rw [hge]; exact hPositive x hx'
      have hor : ASDGeometry.volumeCoefficient G g q * Matrix.det me = epsilon * Real.sqrt (Matrix.det ge) := by
        rw [hme, hge]
        exact hOriented x hx
      have hh := same_actual_hodge_preserves_the_retained_orientation_in_every_ordinary_frame G g q e (r₂ q) epsilon hgePos hor l
      change ASDGeometry.hodgeAt G g q (r₂ q)
          ![e (axis (ASDGeometry.pairFirst l)),e (axis (ASDGeometry.pairSecond l))] =
        ∑ k : Fin 6, (epsilon * FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient ge l k) •
          r₂ q ![e (axis (ASDGeometry.pairFirst k)), e (axis (ASDGeometry.pairSecond k))] at hh
      simp only [hge, heDir] at hh
      have hC :
          (φ x)⁻¹ • Rf x (ASDGeometry.hodgeAt G g q (r₂ q) (pair l)) =
            ∑ k : Fin 6, (epsilon * FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient (gram x) l k) •
              ext u (ASDGeometry.pairFirst k) (ASDGeometry.pairSecond k) x := by
        change (φ x)⁻¹ • Rf x (ASDGeometry.hodgeAt G g q (r₂ q)
          ![dir x (ASDGeometry.pairFirst l),dir x (ASDGeometry.pairSecond l)]) = _
        rw [hh]
        simp only [map_sum, map_smul, Finset.smul_sum]
        apply Finset.sum_congr rfl
        intro k _
        rw [smul_comm (φ x)⁻¹, hExterior]
      change (2 / φ x) • Rf x (ASDClosedGraph.selfDualPart E g r₂ q (pair l)) = _
      change (2 / φ x) • Rf x
          ((1 / 2 : ℝ) • (r₂ q (pair l) + ASDGeometry.hodgeAt G g q (r₂ q) (pair l))) = _
      have hFactor : (2 / φ x) * (1 / 2 : ℝ) = (φ x)⁻¹ := by
        rw [div_eq_mul_inv]
        ring
      rw [map_smul, smul_smul, hFactor, map_add, smul_add, hC]
      exact congrArg (fun z => z + _) (hExterior (ASDGeometry.pairFirst l) (ASDGeometry.pairSecond l))


open private actualFixedFrameComm from
  KnotHolonomy.ProofExecution20261113.OriginalASDRegularEndPatchReadsItsActualPerturbationAndGainsOrder
def SignedOrdinaryMatrixRowsExpected : Prop :=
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
  let _μ := S.measure;
  let ad := ASDAdjoint.AdjointModel;
  S.GeometryConditions →
  ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ S.weight →
  (∀ q : P, 0 < S.weight q) →
  let V := Model 4;
  let F := EuclideanSpace ℝ (Fin (Module.finrank ℝ ad));
  let b := stdOrthonormalBasis ℝ ad;
  let d := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
  let T0 := ASDAdjoint.CovariantTensor E 0;
  ∀ (hcolor : Module.finrank ℝ ad = 3),
  let colorIdx := fun i : Fin 3 => Fin.cast hcolor.symm i;
  let κ := fun (i j l : Fin 3) =>
    b.repr (originalModelCommutatorBilinear (b (colorIdx j)) (b (colorIdx l))) (colorIdx i);
  ∀ (a₀ : P) (L : V ≃L[ℝ] V) (Uhat : Set V),
    let c := extChartAt (𝓡 4) a₀;
    let coord := fun x : V => c a₀ + L x;
    let qMap := fun x : V => c.symm (coord x);
    let U := coord ⁻¹' (AdjointTensorChartReadout.chartDomain E J a₀);
    let fiber := fun x : V =>
      (trivializationAt ad (ASDAdjoint.Fiber E) a₀).continuousLinearMapAt ℝ (qMap x);
    let read0 := fun (T : T0) (x : V) => b.repr (fiber x (T (qMap x) 0));
    let dir := fun (x : V) (i : Fin 4) =>
      mfderiv (𝓘(ℝ, V)) (𝓡 4) qMap x (d i);
    let gram : V → Matrix (Fin 4) (Fin 4) ℝ := fun x : V =>
      (fun i j : Fin 4 => g.tensor (qMap x) (dir x i) (dir x j) : Matrix (Fin 4) (Fin 4) ℝ);
    IsOpen Uhat → IsCompact (closure Uhat) → closure Uhat ⊆ U →

    let T1 := ASDAdjoint.CovariantTensor E 1;
    let read1 := fun (T : T1) (i : Fin 4) (x : V) =>
      b.repr (fiber x (T (qMap x) ![dir x i]));
    let frameMat : V → Matrix (Fin 4) (Fin 4) ℝ := fun x : V => (fun i j : Fin 4 =>
      ((ASDGeometry.tangentCoordinates G (qMap x)) (dir x j)).ofLp i : Matrix (Fin 4) (Fin 4) ℝ);
    ∀ (epsilon : ℝ),
    (∀ x ∈ Uhat, ASDGeometry.volumeCoefficient G g (qMap x) * Matrix.det (frameMat x) =
      epsilon * Real.sqrt (Matrix.det (gram x))) →
    let I := Fin 3 × Fin 4;
    let C := EuclideanSpace ℝ I;
    let G4 := Matrix (Fin 4) (Fin 4) ℝ;
    let Hodge := FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient
    let loPair := fun r : Fin 3 => (Fin.castLE (by decide : 3 ≤ 6) r : Fin 6)
    let a := fun (g : G4) (j : Fin 4) => signedPrincipal g epsilon j
    let Aphys := fun (j : Fin 4) (x : V) => a (gram x) j;
    let φ := fun x : V => S.weight (qMap x);
    let read := fun (T : T1) (x : V) =>
      (WithLp.toLp 2 (fun r : I => read1 T r.2 x (colorIdx r.1)) : C);
    let target := fun (r₀ : T0) (r₂ : ASDClosedGraph.TwoForm E) (x : V) =>
      (WithLp.toLp 2 (fun r : I =>
        Fin.cases (read0 r₀ x (colorIdx r.1))
          (fun j : Fin 3 => 2 * b.repr (fiber x ((ASDClosedGraph.selfDualPart E g r₂)
            (qMap x) ![dir x (ASDGeometry.pairFirst (loPair j)),dir x (ASDGeometry.pairSecond (loPair j))]))
            (colorIdx r.1)) r.2) : C);
    ∃ (gV : SmoothMetric (n := 4) V) (A₀ : V → Fin 3 → Fin 4 → ℝ),
      ContDiffOn ℝ ∞ gram Uhat ∧ (∀ x ∈ Uhat, Matrix.PosDef (gram x)) ∧
      (∀ x ∈ Uhat, ∀ i j : Fin 4,
        gV.tensor x ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (d i))
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (d j)) = gram x i j) ∧
      ContDiffOn ℝ ∞ φ Uhat ∧ (∀ x ∈ Uhat, 0 < φ x) ∧
      ContDiffOn ℝ ∞ A₀ Uhat ∧
      (∀ x ∈ Uhat, ∀ (j : Fin 4) (i l : Fin 3),
        AdjointConnectionCoordinates.connectionCoefficient E J S.reference.val.val Dref a₀ b
          (colorIdx i) (colorIdx l) (qMap x) (dir x j) =
          ∑ c : Fin 3, κ i c l * A₀ x c j) ∧
      let Γ := fun (x : V) (i j k : Fin 4) =>
        (originalCoverChristoffelLinear gV x (d i) (d j)).ofLp k;
      ContDiffOn ℝ ∞ Γ Uhat ∧
      ∀ (aPhys : T1) (freeze : P → ℝ),
        let frozen : T1 := fun q => freeze q • aPhys q;
        let Aref := fun (x : V) (c : Fin 3) (j : Fin 4) =>
          A₀ x c j + freeze (qMap x) * read1 aPhys j x (colorIdx c);
        let cov := fun (j : Fin 4) (x : V) =>
          Matrix.toEuclideanCLM (n := I) (𝕜 := ℝ) (fun (r s : I) =>
            (if r.2 = s.2 then ∑ c : Fin 3, κ r.1 c s.1 * Aref x c j else 0) -
            (if r.1 = s.1 then Γ x j r.2 s.2 else 0));
        let lower := fun x => ∑ j : Fin 4, (Aphys j x).comp
          (cov j x + (fderiv ℝ φ x (d j) / φ x) • ContinuousLinearMap.id ℝ C);
        (∀ j, ContDiffOn ℝ ∞ (Aphys j) Uhat) ∧
        ∀ (k : ℕ) (T : ASDLinearization.InputCore E J S.atlas g S.measure S.reference Dref k),
          let u := T.val.val;
          let v := ASDLinearization.physicalVariation E J S.atlas g S.measure S.reference Dref k S.weight T;
          ∃ (r₀ : T0) (r₂ : ASDClosedGraph.TwoForm E),
            ASDLinearization.ExteriorDerivativeRepresents E J g S.measure S.reference Dref frozen v r₂ ∧
            (∀ q : P, ∀ t : E.Fiber q,
              ASDAdjoint.AdjointFiber.toEnd _ (r₀ q 0) t =
                ASDLinearization.negativeCodifferentialAction E J g S.reference Dref frozen v q t) ∧
            ∀ x ∈ Uhat,
              (φ x)⁻¹ • target r₀ r₂ x =
                (∑ j : Fin 4, Aphys j x (fderiv ℝ (read u) x (d j))) + lower x (read u x)


set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

open private actualFixedFrameComm from
  KnotHolonomy.ProofExecution20261113.OriginalASDRegularEndPatchReadsItsActualPerturbationAndGainsOrder
open private pair3 rawCoefficient principalCoefficient matrixRead matrixRead_apply smooth_principal from
  KnotHolonomy.ProofExecution20261113.OriginalASDBodyChartParametrix
open private euclidean_sum_apply preferredFrameDerivation recoverActualCoefficient
  colorBracketAxis colorBracketComponents lowerCovariantMatrixRow physicalPrincipalRows from
  KnotHolonomy.ProofExecution20261113.OriginalASDActualBodySuppliesItsPeriodicMatrixCoefficients
open private bodyEncode encode_coordinate from
  KnotHolonomy.ProofExecution20261113.OriginalASDBodyHasItsExactTwelveSelfDualCoordinates

theorem same_actual_signed_ordinary_matrix_rows_hold_for_the_original_rough_connection :
    SignedOrdinaryMatrixRowsExpected := by
  classical
  intro K disk ν omega S G P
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
  intro E J g Dref _μ ad hGeo hWeight hWeightPos V F b d T0 hColor colorIdx κ
    a₀ L Uhat c coord qMap U fiber read0 dir gram hOpen hCompact hClosure T1 read1
    frameMat epsilon hOriented I C G4 Hodge loPair a Aphys φ read target
  obtain ⟨gV, B, H, hPos, hMetric, hB, _, hGram, hBase, hMap,
    hBValue, hHValue, hReadSmooth, _, hNativeRows⟩ :=
    same_weighted_frozen_asd_core_has_its_actual_signed_ordinary_matrix_rows
      S hGeo hWeight hWeightPos a₀ L Uhat hOpen hCompact hClosure epsilon hOriented

  let Bmodel (j : Fin 4) (x : V) : ad →L[ℝ] ad :=
    b.repr.symm.toContinuousLinearMap.comp ((B j x).comp b.repr.toContinuousLinearMap)
  let aNative (j : Fin 4) (x : V) : ad := originalModelAdjointCoefficientRecovery (Bmodel j x)
  let A₀ (x : V) (i : Fin 3) (j : Fin 4) : ℝ := b.repr (aNative j x) (colorIdx i)
  have hPhi : ContDiffOn ℝ ∞ φ Uhat := fun x hx =>
    ((hWeight.contMDiffAt.comp x (hMap x hx)).contDiffAt).contDiffWithinAt
  have hPhiPos (x : V) (_hx : x ∈ Uhat) : 0 < φ x := hWeightPos (qMap x)
  have hNativeSmooth (j : Fin 4) : ContDiffOn ℝ ∞ (aNative j) Uhat := by
    apply originalModelAdjointCoefficientRecovery.contDiff.comp_contDiffOn
    exact contDiffOn_const.clm_comp ((hB j).clm_comp contDiffOn_const)
  have hA₀Smooth : ContDiffOn ℝ ∞ A₀ Uhat := by
    apply contDiffOn_pi.2
    intro i
    apply contDiffOn_pi.2
    intro j
    exact ((PiLp.proj 2 _ (colorIdx i)).contDiff.comp b.repr.toContinuousLinearMap.contDiff).comp_contDiffOn
      (hNativeSmooth j)
  have hBModelValue (x : V) (hx : x ∈ Uhat) (j : Fin 4) :
      Bmodel j x = originalModelCommutatorBilinear (aNative j x) := by
    apply recoverActualCoefficient
    exact preferredFrameDerivation E J S.reference.val.val Dref a₀ (qMap x)
      (hBase x hx) b (dir x j) (B j x) (hBValue x hx j)
  have hBOp (x : V) (hx : x ∈ Uhat) (j : Fin 4) (y : F) :
      B j x y = b.repr (originalModelCommutatorBilinear (aNative j x) (b.repr.symm y)) := by
    have h := congrArg (fun B : ad →L[ℝ] ad => B (b.repr.symm y)) (hBModelValue x hx j)
    change b.repr.symm (B j x (b.repr (b.repr.symm y))) = _ at h
    rw [LinearIsometryEquiv.apply_symm_apply] at h
    simpa only [LinearIsometryEquiv.apply_symm_apply] using congrArg b.repr h
  have hA₀Value (x : V) (hx : x ∈ Uhat) (j : Fin 4) (i l : Fin 3) :
      AdjointConnectionCoordinates.connectionCoefficient E J S.reference.val.val Dref a₀ b
        (colorIdx i) (colorIdx l) (qMap x) (dir x j) =
      ∑ c : Fin 3, κ i c l * A₀ x c j := by
    rw [← hBValue x hx j, hBOp x hx j]
    rw [← b.repr_self, LinearIsometryEquiv.symm_apply_apply]
    exact colorBracketAxis hColor b (aNative j x) i l
  refine ⟨gV, A₀, hGram, hPos, hMetric, hPhi, hPhiPos, hA₀Smooth, hA₀Value, ?_⟩
  intro Γ
  have hΓ : ContDiffOn ℝ ∞ Γ Uhat := by
    apply contDiffOn_pi.2
    intro j
    apply contDiffOn_pi.2
    intro i
    apply contDiffOn_pi.2
    intro k
    exact (PiLp.proj 2 _ k).contDiff.comp_contDiffOn
      (((original_cover_christoffel_linear_smooth gV).contDiffOn.clm_apply contDiffOn_const).clm_apply
        contDiffOn_const)
  refine ⟨hΓ, ?_⟩
  intro aPhys freeze frozen Aref cov lower

  have hScalarRead (T : T1) (hT : CovariantSobolev.SmoothTensor ad T) (j : Fin 4) (i : Fin 3) :
      ContDiffOn ℝ ∞ (fun x => read1 T j x (colorIdx i)) Uhat := by
    let Pj : F →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin (Module.finrank ℝ ad) => ℝ) (colorIdx i)
    have hs : ContDiffOn ℝ ∞ (read1 T j) Uhat := hReadSmooth T hT j
    exact Pj.contDiff.comp_contDiffOn hs
  have hPrincipal (j : Fin 4) : ContDiffOn ℝ ∞ (Aphys j) Uhat :=
    same_signed_principal_is_smooth_for_the_actual_smooth_metric Uhat gram epsilon hGram hPos j
  let drift (j : Fin 4) (x : V) := fderiv ℝ φ x (d j) / φ x
  refine ⟨hPrincipal, ?_⟩
  intro k T u v
  obtain ⟨r₀,r₂,hR₂,hR₀,hPhysical⟩ := hNativeRows aPhys freeze k T
  refine ⟨r₀,r₂,hR₂,hR₀,?_⟩
  intro x hx
  have hu : CovariantSobolev.SmoothTensor ad u := T.val.property.1
  let uColor (i : Fin 4) := read1 u i x
  let reference (j : Fin 4) : ad :=
    aNative j x + freeze (qMap x) • b.repr.symm (read1 aPhys j x)
  have hReference (j : Fin 4) (i : Fin 3) :
      b.repr (reference j) (colorIdx i) = Aref x i j := by
    simp [reference, Aref, A₀, PiLp.add_apply, PiLp.smul_apply]
  have hFrozen (j : Fin 4) :
      read1 frozen j x = freeze (qMap x) • read1 aPhys j x := by
    simp [frozen, read1, smul_apply, map_smul]
  have hHModel (j i : Fin 4) :
      H x (read1 frozen j x) (uColor i) =
        b.repr (originalModelCommutatorBilinear (b.repr.symm (read1 frozen j x))
          (b.repr.symm (uColor i))) := by
    let q := qMap x
    let σ := frozen q ![dir x j]
    let τ := u q ![dir x i]
    have hp := hHValue x hx σ τ
    have hbracket := actualFixedFrameComm E J a₀ q (hBase x hx) σ τ
    rw [hbracket] at hp
    simpa only [read1, uColor, LinearIsometryEquiv.symm_apply_apply] using hp
  have hBrackets (j i : Fin 4) (t : Fin 3) :
      (B j x (uColor i) + H x (read1 frozen j x) (uColor i)) (colorIdx t) =
        ∑ l : Fin 3, (∑ c : Fin 3, κ t c l * Aref x c j) * (uColor i) (colorIdx l) := by
    let w := b.repr.symm (uColor i)
    let D := originalModelCommutatorBilinear.flip w
    have hForm :
        B j x (uColor i) + H x (read1 frozen j x) (uColor i) =
          b.repr (originalModelCommutatorBilinear (reference j) w) := by
      rw [hBOp x hx j, hHModel, hFrozen, map_smul, ← map_add]
      change b.repr (D (aNative j x) + D (freeze (qMap x) • b.repr.symm (read1 aPhys j x))) =
        b.repr (D (reference j))
      rw [← D.map_add]
    have hComponents := colorBracketComponents hColor b (reference j) w t
    change b.repr (originalModelCommutatorBilinear (reference j) w) (colorIdx t) =
      ∑ l : Fin 3, (∑ c : Fin 3, κ t c l * b.repr (reference j) (colorIdx c)) *
        b.repr w (colorIdx l) at hComponents
    rw [hForm, hComponents]
    simp only [hReference, w, LinearIsometryEquiv.apply_symm_apply]
  have hReadD : DifferentiableAt ℝ (read u) x := by
    apply (differentiableAt_piLp 2).2
    rintro ⟨i,j⟩
    exact ((hScalarRead u hu j i).contDiffAt (hOpen.mem_nhds hx)).differentiableAt (by simp)
  have hDeriv (j i : Fin 4) (t : Fin 3) :
      (fderiv ℝ (read u) x (d j)).ofLp (t,i) =
        (fderiv ℝ (read1 u i) x (d j)) (colorIdx t) := by
    let Fp : F →L[ℝ] ℝ := PiLp.proj 2 _ (colorIdx t)
    let Cp : C →L[ℝ] ℝ := PiLp.proj 2 _ (t,i)
    have hR := (Cp.hasFDerivAt.comp x hReadD.hasFDerivAt).fderiv
    have hF := (Fp.hasFDerivAt.comp x
      (((hReadSmooth u hu i).contDiffAt (hOpen.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt).fderiv
    change fderiv ℝ (fun z => read1 u i z (colorIdx t)) x = _ at hR hF
    exact congrArg (fun M : V →L[ℝ] ℝ => M (d j)) (hR.symm.trans hF)
  let Y (j : Fin 4) : C :=
    fderiv ℝ (read u) x (d j) + cov j x (read u x) + (drift j x) • read u x
  let row (j i : Fin 4) : F :=
    fderiv ℝ (read1 u i) x (d j) + B j x (uColor i) -
      (∑ k : Fin 4, Γ x j i k • uColor k) + H x (read1 frozen j x) (uColor i) +
      (drift j x) • uColor i
  have hYRow (j i : Fin 4) (t : Fin 3) :
      (Y j).ofLp (t,i) = (row j i) (colorIdx t) := by
    have hM := lowerCovariantMatrixRow (fun t l => ∑ c : Fin 3, κ t c l * Aref x c j)
      (Γ x j) (read u x) t i
    change (cov j x (read u x)).ofLp (t,i) = _ at hM
    simp only [Y, row, PiLp.add_apply, PiLp.sub_apply, euclidean_sum_apply, PiLp.smul_apply,
      smul_eq_mul, hDeriv, hM]
    have hBH := hBrackets j i t
    simp only [PiLp.add_apply] at hBH
    change _ + ((_ : ℝ) - _) + _ = _
    simp only [read, uColor, WithLp.ofLp_toLp] at *
    linarith
  have hSumLower :
      (∑ j : Fin 4, Aphys j x (Y j)) =
        (∑ j : Fin 4, Aphys j x (fderiv ℝ (read u) x (d j))) + lower x (read u x) := by
    simp only [Y, lower, drift, map_add, Finset.sum_add_distrib, sum_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply]
    abel
  rw [← hSumLower]
  apply WithLp.ofLp_injective
  funext slot
  obtain ⟨t,r⟩ := slot
  obtain ⟨hTrace, _, hSD⟩ := hPhysical x hx

  have hPrincipalRow := same_signed_principal_has_its_literal_trace_and_self_dual_rows (gram x) epsilon Y t
  have hpa (j : Fin 4) : Aphys j x = signedPrincipal (gram x) epsilon j := rfl
  simp only [hpa]
  let sd (l : Fin 6) : F := b.repr (fiber x ((ASDClosedGraph.selfDualPart E g r₂)
    (qMap x) ![dir x (ASDGeometry.pairFirst l),dir x (ASDGeometry.pairSecond l)]))
  let fullTarget : WithLp 2 (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3 × Fin 6)) :=
    WithLp.toLp 2 ((WithLp.toLp 2 (fun i : Fin 3 => read0 r₀ x (colorIdx i)) : EuclideanSpace ℝ (Fin 3)),
      (WithLp.toLp 2 (fun s : Fin 3 × Fin 6 => sd s.2 (colorIdx s.1)) : EuclideanSpace ℝ (Fin 3 × Fin 6)))
  have hTarget : (target r₀ r₂ x).ofLp (t,r) =
      (bodyEncode fullTarget).ofLp (t,r) := by
    rw [encode_coordinate]
    refine Fin.cases ?_ (fun _ => ?_) r <;> rfl
  change (φ x)⁻¹ * (target r₀ r₂ x).ofLp (t,r) =
    (∑ j : Fin 4, signedPrincipal (gram x) epsilon j (Y j)).ofLp (t,r)
  rw [hTarget, encode_coordinate]
  refine Fin.cases ?_ (fun l => ?_) r
  · change (φ x)⁻¹ * read0 r₀ x (colorIdx t) =
      (∑ j : Fin 4, signedPrincipal (gram x) epsilon j (Y j)).ofLp (t,0)
    have hTraceCoord :
        (φ x)⁻¹ * read0 r₀ x (colorIdx t) =
          ∑ j : Fin 4, ∑ i : Fin 4, ((gram x)⁻¹ j i) * (row j i) (colorIdx t) := by
      have hh := congrArg (fun f : F => f (colorIdx t)) hTrace
      simpa only [PiLp.smul_apply, euclidean_sum_apply, smul_eq_mul] using hh
    calc
      _ = ∑ j : Fin 4, ∑ i : Fin 4, ((gram x)⁻¹ j i) * (row j i) (colorIdx t) := hTraceCoord
      _ = ∑ j : Fin 4, ∑ i : Fin 4, ((gram x)⁻¹ j i) * (Y j).ofLp (t,i) := by
        simp only [hYRow]
      _ = _ := hPrincipalRow.1.symm
  · change (φ x)⁻¹ * (2 * sd (loPair l) (colorIdx t)) =
      (∑ j : Fin 4, signedPrincipal (gram x) epsilon j (Y j)).ofLp (t,l.succ)
    let er (p : Fin 6) : ℝ :=
      (row (ASDGeometry.pairFirst p) (ASDGeometry.pairSecond p)) (colorIdx t) -
      (row (ASDGeometry.pairSecond p) (ASDGeometry.pairFirst p)) (colorIdx t)
    have hSDCoord :
        (2 / φ x) * sd (loPair l) (colorIdx t) =
          er (loPair l) + epsilon * ∑ p : Fin 6, Hodge (gram x) (loPair l) p * er p := by
      let component : F →L[ℝ] ℝ :=
        PiLp.proj 2 (fun _ : Fin (Module.finrank ℝ ad) => ℝ) (colorIdx t)
      have hcomponent (v : F) : component v = v (colorIdx t) := rfl
      have hh := congrArg component (hSD (loPair l))
      change component ((2 / φ x) • sd (loPair l)) =
        component ((row (ASDGeometry.pairFirst (loPair l)) (ASDGeometry.pairSecond (loPair l)) -
          row (ASDGeometry.pairSecond (loPair l)) (ASDGeometry.pairFirst (loPair l))) +
          ∑ p : Fin 6, (epsilon * Hodge (gram x) (loPair l) p) •
            (row (ASDGeometry.pairFirst p) (ASDGeometry.pairSecond p) -
              row (ASDGeometry.pairSecond p) (ASDGeometry.pairFirst p))) at hh
      simp only [map_smul, map_add, map_sub, map_sum, smul_eq_mul] at hh
      simpa only [hcomponent, er, Finset.mul_sum,mul_assoc] using hh
    rw [show (φ x)⁻¹ * (2 * sd (loPair l) (colorIdx t)) = (2 / φ x) * sd (loPair l) (colorIdx t)
      from by ring, hSDCoord, hPrincipalRow.2 l]
    simp only [hYRow]
    rfl


end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002SignedOrdinaryCoreRows

end -- original noncomputable section
end -- isolated fragment
/- END preserved fragment -/

/- BEGIN preserved fragment KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002SignedOrdinaryCompletionAssembly -/
section
-- Preserved first-validation fragment: OriginalASDMeasuredPRO002OrdinaryOrientation

noncomputable section
open Set Filter Function Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDRegularSourcePRO002HigherHodgeFrame
open scoped Topology ContDiff Manifold

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002OrdinaryOrientation

open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis

open private ordinaryAffineLocalDiffeo from
  KnotHolonomy.ProofExecution20261113.OriginalASDRegularEndPatchReadsItsActualPerturbationAndGainsOrder
open private actual_orientation_evaluation_smoothAt physical_volume_coefficient_in_actual_axes
  native_ambient_inclusion_orientation_ne_zero from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalHodgePreservesItsNativeSmoothTwoForms

/-- The exact affine ordinary chart has a smooth nonzero physical
orientation. Its actual derivative is retained as a native frame at every
point; the preferred pointwise frame is never differentiated. -/
theorem same_actual_ordinary_affine_chart_has_its_smooth_nonzero_orientation
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (anchor : ASDGeometry.Complement G) (L : Model 4 ≃L[ℝ] Model 4),
    let c := extChartAt (𝓡 4) anchor
    let coord := fun x : Model 4 => c anchor+L x
    let qMap := fun x : Model 4 => c.symm (coord x)
    let dir := fun (x : Model 4) (i : Fin 4) =>
      mfderiv (𝓘(ℝ,Model 4)) (𝓡 4) qMap x (EuclideanSpace.single i (1 : ℝ))
    let rho := fun x : Model 4 => ASDGeometry.orientationForm G (qMap x) (dir x)
    ∀ (U : Set (Model 4)), IsOpen U → U ⊆ coord ⁻¹' c.target →
      ContDiffOn ℝ ∞ rho U ∧ (∀ x ∈ U, rho x ≠ 0) ∧
      ∀ x ∈ U, ∃ e : Model 4 ≃L[ℝ] TangentSpace (𝓡 4) (qMap x),
        ∀ i : Fin 4, e (EuclideanSpace.single i (1 : ℝ)) = dir x i := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro anchor L c coord qMap dir rho U hU hUT
  let P := ASDGeometry.Complement G
  obtain ⟨raw,hRaw,hRawData⟩ := ordinaryAffineLocalDiffeo G anchor L
  let part := raw.toPartialEquiv.copy qMap hRaw raw.symm rfl raw.source rfl raw.target rfl
  let chart := raw.replacePartialEquiv part (PartialEquiv.copy_eq _ _ _ _ _ _ _ _ _).symm
  have hChartEq : chart = raw := raw.replacePartialEquiv_eq_self _ _
  have hChart (x : Model 4) (hx : x ∈ U) :
      x ∈ chart.source ∧ ContMDiffAt (𝓡 4) (𝓡 4) ∞ chart x ∧
        ContMDiffAt (𝓡 4) (𝓡 4) ∞ chart.symm (chart x) := by
    rw [hChartEq]
    exact hRawData x (hUT hx)
  have hMapAt (x : Model 4) (hx : x ∈ U) : ContMDiffAt (𝓡 4) (𝓡 4) ∞ qMap x :=
    (hChart x hx).2.1
  have hDiff (x : Model 4) (hx : x ∈ U) : (mfderiv (𝓡 4) (𝓡 4) qMap x).IsInvertible :=
    original_smooth_local_coordinate_mfderiv_invertible chart x (hChart x hx).1
      (hChart x hx).2.1 (hChart x hx).2.2
  have hAxes (x : Model 4) (hx : x ∈ U) :
      ∃ e : Model 4 ≃L[ℝ] TangentSpace (𝓡 4) (qMap x),
        ∀ i : Fin 4, e (EuclideanSpace.single i (1 : ℝ)) = dir x i := by
    obtain ⟨Lx,hLx⟩ := hDiff x hx
    refine ⟨(NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm.trans Lx,?_⟩
    intro i
    exact congrArg (fun M : TangentSpace (𝓡 4) x →L[ℝ] TangentSpace (𝓡 4) (qMap x) =>
      M ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (EuclideanSpace.single i (1 : ℝ)))) hLx
  have hNonzero (x : Model 4) (hx : x ∈ U) : rho x ≠ 0 := by
    obtain ⟨e,he⟩ := hAxes x hx
    have h := same_physical_orientation_nonzero_in_any_axes G (qMap x) e
    simpa only [he] using h
  refine ⟨?_,hNonzero,hAxes⟩
  have hMap : ContMDiffOn (𝓡 4) (𝓡 4) ∞ qMap U :=
    fun x hx => (hMapAt x hx).contMDiffWithinAt
  let TU : Set (TangentBundle (𝓡 4) (Model 4)) :=
    (Bundle.TotalSpace.proj : TangentBundle (𝓡 4) (Model 4) → Model 4) ⁻¹' U
  have hTU : IsOpen TU := hU.preimage
    (FiberBundle.continuous_proj (Model 4) (TangentSpace (𝓡 4) : Model 4 → Type))
  have hTangent : ContMDiffOn (𝓡 4).tangent (𝓡 4).tangent ∞
      (tangentMap (𝓡 4) (𝓡 4) qMap) TU := by
    have hWithin := hMap.contMDiffOn_tangentMapWithin (m := ∞) (by simp) hU.uniqueMDiffOn
    apply hWithin.congr
    intro p hp
    exact (tangentMapWithin_eq_tangentMap (hU.uniqueMDiffOn p.proj hp)
      ((hMapAt p.proj hp).mdifferentiableAt (by simp))).symm
  let incl : P → Completion.Ambient disk := Subtype.val
  have hIncl : ContMDiff (𝓡 4) (𝓡 4) ∞ incl := contMDiff_subtype_val
  intro x hx
  have hDir (i : Fin 4) : ContMDiffAt (𝓡 4) (𝓡 4).tangent ∞
      (fun z => (⟨qMap z,dir z i⟩ : TangentBundle (𝓡 4) P)) x := by
    let v : (z : Model 4) → TangentSpace (𝓡 4) z := fun z =>
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (EuclideanSpace.single i (1 : ℝ))
    have hv : ContMDiffAt (𝓡 4) (𝓡 4).tangent ∞
        (fun z => (⟨z,v z⟩ : TangentBundle (𝓡 4) (Model 4))) x := by
      apply contMDiffAt_vectorSpace_iff_contDiffAt.mpr
      exact contDiffAt_const
    let p : TangentBundle (𝓡 4) (Model 4) := ⟨x,v x⟩
    have hp : p ∈ TU := hx
    have hAt := hTangent.contMDiffAt (hTU.mem_nhds hp)
    change ContMDiffAt (𝓡 4) (𝓡 4).tangent ∞
      (fun z => tangentMap (𝓡 4) (𝓡 4) qMap
        (⟨z,v z⟩ : TangentBundle (𝓡 4) (Model 4))) x
    exact hAt.comp x hv
  have hAmbientDir (i : Fin 4) : ContMDiffAt (𝓡 4) (𝓡 4).tangent ∞
      (fun z => (⟨incl (qMap z),mfderiv (𝓡 4) (𝓡 4) incl (qMap z) (dir z i)⟩ :
        TangentBundle (𝓡 4) (Completion.Ambient disk))) x := by
    exact ((hIncl.contMDiff_tangentMap (m := ∞) (by simp)).contMDiffAt).comp x (hDir i)
  have hOrientation := actual_orientation_evaluation_smoothAt G.ambientOrientation
    (fun z => incl (qMap z)) x
    (fun z i => mfderiv (𝓡 4) (𝓡 4) incl (qMap z) (dir z i))
    (hIncl.contMDiffAt.comp x (hMapAt x hx)) hAmbientDir
  change ContMDiffAt (𝓡 4) 𝓘(ℝ,ℝ) ∞ rho x at hOrientation
  exact hOrientation.contDiffAt.contDiffWithinAt

/-- The exact ordinary affine axes have one actual sign on each connected
ball contained in their original chart. No positivity convention is imposed. -/
theorem same_actual_ordinary_affine_ball_has_its_constant_orientation_sign
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (anchor : ASDGeometry.Complement G) (L : Model 4 ≃L[ℝ] Model 4),
    let c := extChartAt (𝓡 4) anchor
    let coord := fun x : Model 4 => c anchor+L x
    let qMap := fun x : Model 4 => c.symm (coord x)
    let dir := fun (x : Model 4) (i : Fin 4) =>
      mfderiv (𝓘(ℝ,Model 4)) (𝓡 4) qMap x (EuclideanSpace.single i (1 : ℝ))
    ∀ (center : Model 4) (radius : ℝ), 0 < radius →
      Metric.ball center radius ⊆ coord ⁻¹' c.target →
    ∃ epsilon : ℝ, (epsilon = 1 ∨ epsilon = -1) ∧ epsilon^2 = 1 ∧
      ∀ x ∈ Metric.ball center radius,
        (if 0 < ASDGeometry.orientationForm G (qMap x) (dir x) then (1 : ℝ) else -1) = epsilon := by
  classical
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro anchor L c coord qMap dir center radius hRadius hBall
  let O := Metric.ball center radius
  let rho := fun x => ASDGeometry.orientationForm G (qMap x) (dir x)
  obtain ⟨hSmooth,hNonzero,_⟩ :=
    same_actual_ordinary_affine_chart_has_its_smooth_nonzero_orientation G anchor L O Metric.isOpen_ball hBall
  have hc : center ∈ O := Metric.mem_ball_self hRadius
  have hConnected : IsPreconnected O := (convex_ball center radius).isPreconnected
  have hSign (x : Model 4) (hx : x ∈ O) : 0 < rho x ↔ 0 < rho center := by
    constructor
    · intro hp
      by_contra hn
      have h0 : rho center < 0 := lt_of_le_of_ne (le_of_not_gt hn) (hNonzero center hc)
      obtain ⟨w,hw,he⟩ := hConnected.intermediate_value hc hx hSmooth.continuousOn
        (show (0 : ℝ) ∈ Icc (rho center) (rho x) from ⟨h0.le,hp.le⟩)
      exact hNonzero w hw he
    · intro hp
      by_contra hn
      have h0 : rho x < 0 := lt_of_le_of_ne (le_of_not_gt hn) (hNonzero x hx)
      obtain ⟨w,hw,he⟩ := hConnected.intermediate_value hx hc hSmooth.continuousOn
        (show (0 : ℝ) ∈ Icc (rho x) (rho center) from ⟨h0.le,hp.le⟩)
      exact hNonzero w hw he
  let epsilon : ℝ := if 0 < rho center then 1 else -1
  refine ⟨epsilon,?_,?_,?_⟩
  · by_cases hp : 0 < rho center <;> simp [epsilon,hp]
  · by_cases hp : 0 < rho center <;> simp [epsilon,hp]
  · intro x hx
    change (if 0 < rho x then (1 : ℝ) else -1) = epsilon
    by_cases hp : 0 < rho center
    · have hxpos := (hSign x hx).mpr hp
      simp only [if_pos hxpos,epsilon,if_pos hp]
    · have hxneg : ¬ 0 < rho x := fun h => hp ((hSign x hx).mp h)
      simp only [if_neg hxneg,epsilon,if_neg hp]

/-- The same actual constant sign supplies exactly the signed-volume
premise consumed by the original ordinary core and completed physical rows. -/
theorem same_actual_ordinary_affine_ball_supplies_its_literal_signed_volume
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk)
    (g : ASDGeometry.Metric G) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (anchor : ASDGeometry.Complement G) (L : Model 4 ≃L[ℝ] Model 4),
    let c := extChartAt (𝓡 4) anchor
    let coord := fun x : Model 4 => c anchor+L x
    let qMap := fun x : Model 4 => c.symm (coord x)
    let dir := fun (x : Model 4) (i : Fin 4) =>
      mfderiv (𝓘(ℝ,Model 4)) (𝓡 4) qMap x (EuclideanSpace.single i (1 : ℝ))
    let gram : Model 4 → Matrix (Fin 4) (Fin 4) ℝ :=
      fun x i j => g.tensor (qMap x) (dir x i) (dir x j)
    let frameMat : Model 4 → Matrix (Fin 4) (Fin 4) ℝ :=
      fun x i j => (ASDGeometry.tangentCoordinates G (qMap x) (dir x j)).ofLp i
    ∀ (center : Model 4) (radius : ℝ), 0 < radius →
      Metric.ball center radius ⊆ coord ⁻¹' c.target →
      (∀ x ∈ Metric.ball center radius, (gram x).PosDef) →
    ∃ epsilon : ℝ, (epsilon = 1 ∨ epsilon = -1) ∧
      ∀ x ∈ Metric.ball center radius,
        ASDGeometry.volumeCoefficient G g (qMap x) * (frameMat x).det =
          epsilon * Real.sqrt (gram x).det := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro anchor L c coord qMap dir gram frameMat center radius hRadius hBall hPos
  obtain ⟨epsilon,hChoice,hSquare,hSign⟩ :=
    same_actual_ordinary_affine_ball_has_its_constant_orientation_sign G anchor L center radius hRadius hBall
  obtain ⟨_hSmooth,_hNonzero,hAxes⟩ :=
    same_actual_ordinary_affine_chart_has_its_smooth_nonzero_orientation G anchor L
      (Metric.ball center radius) Metric.isOpen_ball hBall
  refine ⟨epsilon,hChoice,?_⟩
  intro x hx
  obtain ⟨e,he⟩ := hAxes x hx
  have hGram : (fun i j => g.tensor (qMap x)
      (e (EuclideanSpace.single i (1 : ℝ))) (e (EuclideanSpace.single j (1 : ℝ)))) = gram x := by
    funext i j
    rw [he,he]
  have hEPos : Matrix.PosDef (fun i j : Fin 4 => g.tensor (qMap x)
      (e (EuclideanSpace.single i (1 : ℝ))) (e (EuclideanSpace.single j (1 : ℝ)))) := by
    rw [hGram]
    exact hPos x hx
  have hv := physical_volume_coefficient_in_actual_axes G g (qMap x) e hEPos
    (native_ambient_inclusion_orientation_ne_zero G (qMap x))
  change ASDGeometry.volumeCoefficient G g (qMap x) *
      Matrix.det (fun i j : Fin 4 =>
        (ASDGeometry.tangentCoordinates G (qMap x) (e (EuclideanSpace.single j (1 : ℝ)))).ofLp i) =
    (if 0 < ASDGeometry.orientationForm G (qMap x)
      (fun j : Fin 4 => e (EuclideanSpace.single j (1 : ℝ))) then (1 : ℝ) else -1) *
        Real.sqrt (Matrix.det (fun i j : Fin 4 => g.tensor (qMap x)
          (e (EuclideanSpace.single i (1 : ℝ))) (e (EuclideanSpace.single j (1 : ℝ))))) at hv
  have heDir (i : Fin 4) : e (EuclideanSpace.single i (1 : ℝ)) = dir x i := he i
  simp only [heDir] at hv
  change ASDGeometry.volumeCoefficient G g (qMap x) * (frameMat x).det =
    (if 0 < ASDGeometry.orientationForm G (qMap x) (dir x) then (1 : ℝ) else -1) *
      Real.sqrt (gram x).det at hv
  have hs := hSign x hx
  change (if 0 < ASDGeometry.orientationForm G (qMap x) (dir x) then (1 : ℝ) else -1) = epsilon at hs
  rw [hs] at hv
  exact hv

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002OrdinaryOrientation
end

-- Preserved first-validation fragment: OriginalASDMeasuredPRO002SignedOrdinaryCompletedRows

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDRegularSourcePRO002HigherOrdinaryTwelveCoordinates
open OriginalASDRegularSourcePRO002HigherActualLocalGraphRows
open OriginalASDRegularSourcePRO002HigherPhysicalRowRepresentatives
open OriginalASDRegularSourcePRO002HigherOriginalBracketRows
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open OriginalASDLinearizationToNativeFredholm
open OriginalASDDataToCoulombQuotient
open ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis
open scoped Topology ContDiff Manifold ENNReal BigOperators InnerProductSpace Pointwise Matrix.Norms.Elementwise
open private measurable_chart_piecewise from
  KnotHolonomy.ProofExecution20261113.OriginalASDTranslatedRegularEndHasTheSameFullReadAndOrderedWeakJets
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 120000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002SignedOrdinaryCompletedRows
universe u

/-- The actual ordinary rough-connection coefficient calculation on the original
core extends to the very same realized low Pa and literal twelve coordinates.
The native return/admission problem is not an input or a conclusion here. -/
def SameSignedOrdinaryCompletedRowsExpected : Prop :=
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
  S.GeometryConditions →
  ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ S.weight →
  (∀ q : P, 0 < S.weight q) →
  let V := Model 4;
  let F := EuclideanSpace ℝ (Fin (Module.finrank ℝ ad));
  let b := stdOrthonormalBasis ℝ ad;
  let d := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
  let T0 := ASDAdjoint.CovariantTensor E 0;
  ∀ (hcolor : Module.finrank ℝ ad = 3),
  let colorIdx := fun i : Fin 3 => Fin.cast hcolor.symm i;
  let κ := fun (i j l : Fin 3) =>
    b.repr (originalModelCommutatorBilinear (b (colorIdx j)) (b (colorIdx l))) (colorIdx i);
  ∀ (a₀ : P) (L : V ≃L[ℝ] V) (Uhat : Set V),
    let c := extChartAt (𝓡 4) a₀;
    let coord := fun x : V => c a₀ + L x;
    let qMap := fun x : V => c.symm (coord x);
    let U := coord ⁻¹' (AdjointTensorChartReadout.chartDomain E J a₀);
    let fiber := fun x : V =>
      (trivializationAt ad (ASDAdjoint.Fiber E) a₀).continuousLinearMapAt ℝ (qMap x);
    let read0 := fun (T : T0) (x : V) => b.repr (fiber x (T (qMap x) 0));
    let dir := fun (x : V) (i : Fin 4) =>
      mfderiv (𝓘(ℝ, V)) (𝓡 4) qMap x (d i);
    let gram : V → Matrix (Fin 4) (Fin 4) ℝ := fun x : V =>
      (fun i j : Fin 4 => g.tensor (qMap x) (dir x i) (dir x j) : Matrix (Fin 4) (Fin 4) ℝ);
    IsOpen Uhat → IsCompact (closure Uhat) → closure Uhat ⊆ U →

    let T1 := ASDAdjoint.CovariantTensor E 1;
    let read1 := fun (T : T1) (i : Fin 4) (x : V) =>
      b.repr (fiber x (T (qMap x) ![dir x i]));
    let frameMat : V → Matrix (Fin 4) (Fin 4) ℝ := fun x : V => (fun i j : Fin 4 =>
      ((ASDGeometry.tangentCoordinates G (qMap x)) (dir x j)).ofLp i : Matrix (Fin 4) (Fin 4) ℝ);
    ∀ (epsilon : ℝ),
    (∀ x ∈ Uhat, ASDGeometry.volumeCoefficient G g (qMap x) * Matrix.det (frameMat x) =
      epsilon * Real.sqrt (Matrix.det (gram x))) →
    let I := Fin 3 × Fin 4;
    let C := EuclideanSpace ℝ I;
    let G4 := Matrix (Fin 4) (Fin 4) ℝ;
    let Hodge := FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient
    let loPair := fun r : Fin 3 => (Fin.castLE (by decide : 3 ≤ 6) r : Fin 6)
    let a := fun (g : G4) (j : Fin 4) =>
      OriginalASDRegularSourcePRO002HigherFullAxisSignedPrincipal.signedPrincipal g epsilon j
    let Aphys := fun (j : Fin 4) (x : V) => a (gram x) j;
    let φ := fun x : V => S.weight (qMap x);
    let read := fun (T : T1) (x : V) =>
      (WithLp.toLp 2 (fun r : I => read1 T r.2 x (colorIdx r.1)) : C);
    let target := fun (r₀ : T0) (r₂ : ASDClosedGraph.TwoForm E) (x : V) =>
      (WithLp.toLp 2 (fun r : I =>
        Fin.cases (read0 r₀ x (colorIdx r.1))
          (fun j : Fin 3 => 2 * b.repr (fiber x ((ASDClosedGraph.selfDualPart E g r₂)
            (qMap x) ![dir x (ASDGeometry.pairFirst (loPair j)),dir x (ASDGeometry.pairSecond (loPair j))]))
            (colorIdx r.1)) r.2) : C);
    ∃ (gV : SmoothMetric (n := 4) V) (A₀ : V → Fin 3 → Fin 4 → ℝ),
      ContDiffOn ℝ ∞ gram Uhat ∧ (∀ x ∈ Uhat, Matrix.PosDef (gram x)) ∧
      (∀ x ∈ Uhat, ∀ i j : Fin 4,
        gV.tensor x ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (d i))
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (d j)) = gram x i j) ∧
      ContDiffOn ℝ ∞ φ Uhat ∧ (∀ x ∈ Uhat, 0 < φ x) ∧
      ContDiffOn ℝ ∞ A₀ Uhat ∧
      (∀ x ∈ Uhat, ∀ (j : Fin 4) (i l : Fin 3),
        AdjointConnectionCoordinates.connectionCoefficient E J S.reference.val.val Dref a₀ b
          (colorIdx i) (colorIdx l) (qMap x) (dir x j) =
          ∑ c : Fin 3, κ i c l * A₀ x c j) ∧
      let Γ := fun (x : V) (i j k : Fin 4) =>
        (originalCoverChristoffelLinear gV x (d i) (d j)).ofLp k;
      ContDiffOn ℝ ∞ Γ Uhat ∧
      ∀ (aPhys : T1) (freeze : P → ℝ),
        let frozen : T1 := fun q => freeze q • aPhys q;
        let Aref := fun (x : V) (c : Fin 3) (j : Fin 4) =>
          A₀ x c j + freeze (qMap x) * read1 aPhys j x (colorIdx c);
        let cov := fun (j : Fin 4) (x : V) =>
          Matrix.toEuclideanCLM (n := I) (𝕜 := ℝ) (fun (r s : I) =>
            (if r.2 = s.2 then ∑ c : Fin 3, κ r.1 c s.1 * Aref x c j else 0) -
            (if r.1 = s.1 then Γ x j r.2 s.2 else 0));
        let lower := fun x => ∑ j : Fin 4, (Aphys j x).comp
          (cov j x + (fderiv ℝ φ x (d j) / φ x) • ContinuousLinearMap.id ℝ C);
        (∀ j, ContDiffOn ℝ ∞ (Aphys j) Uhat) ∧
        ∀ (O : Set V), IsOpen O → IsCompact (closure O) → closure O ⊆ Uhat →
        let jac := |LinearMap.det L.toLinearEquiv.toLinearMap|;
        let ρ := fun x : V => jac * AdjointCoordinateDensity.density G g a₀ (coord x);
        let ΩO := c.source ∩ c ⁻¹' (coord '' O);
        let flat := (volume : Measure V).restrict O;
        let phys := flat.withDensity (fun x => ENNReal.ofReal (ρ x));
        ContDiffOn ℝ ∞ ρ Uhat → (∀ x ∈ Uhat, 0 < ρ x) →
        Measure.map qMap phys = μ.restrict ΩO →
        let lit := fun (p : ℕ) (T : ASDAdjoint.CovariantTensor E p) (z : V) =>
          (WithLp.toLp 2 (fun i : TensorHSReadout.Index 4 (Module.finrank ℝ ad) p =>
            b.repr (fiber z (T (qMap z) (fun j => dir z (i.1 j)))) i.2) : FullRead p);
        ∀ (SX : Submodule ℝ (ASDLinearization.SourceSpace μ 1))
          (TY : Submodule ℝ (ASDLinearization.TargetSpace μ 1))
          (hSX : (SX : Set _) = ASDLinearization.SourceSet E J S.atlas g μ S.reference Dref 1)
          (hTY : (TY : Set _) = ASDLinearization.TargetSet E J S.atlas g μ S.reference Dref 1)
          (Pa : SX →L[ℝ] TY),
          ASDLinearization.Realizes E J S.atlas g μ S.reference Dref 1 S.weight frozen SX TY Pa →
          ∃ (J0 : SX →L[ℝ] Lp C 2 flat) (JD : Fin 4 → SX →L[ℝ] Lp C 2 flat)
            (R : TY →L[ℝ] Lp C 2 flat),
            (∀ (b0 : ASDLinearization.InputCore E J S.atlas g μ S.reference Dref 1) (x : SX),
              x.val = ASDDomains.jetMap E J S.atlas g μ S.reference.val.val Dref 1 1 b0 →
              ContDiffOn ℝ ∞ (read b0.val.val) O ∧
              ((fun z => J0 x z) =ᵐ[flat] read b0.val.val) ∧
              ∀ i : Fin 4, (fun z => JD i x z) =ᵐ[flat]
                fun z => fderiv ℝ (read b0.val.val) z (d i)) ∧
            (∀ (x : SX) (i : Fin 4) (v : V → C), ContDiff ℝ ∞ v →
              HasCompactSupport v → tsupport v ⊆ O →
              (∫ z : V, inner ℝ (JD i x z) (v z) ∂flat) =
                -(∫ z : V, inner ℝ (J0 x z) (fderiv ℝ v z (d i)) ∂flat)) ∧
            (∀ (y : TY)
              (u0 : ASDDomains.Sobolev E J S.atlas g μ S.reference.val.val Dref 0 0)
              (u2 : ASDDomains.Sobolev E J S.atlas g μ S.reference.val.val Dref 2 0),
              y.val = WithLp.toLp 2 (u0.val,u2.val) →
              ∀ (T0 : ASDAdjoint.CovariantTensor E 0) (T2 : ASDAdjoint.CovariantTensor E 2),
              ASDDomains.PhysicalRealization E J S.atlas g μ S.reference.val.val Dref 0 0
                (fun _ => 1) u0 T0 →
              ASDDomains.PhysicalRealization E J S.atlas g μ S.reference.val.val Dref 2 0
                (fun _ => 1) u2 T2 →
              (fun z => R y z) =ᵐ[flat] fun z =>
                scalarReadTwelve hcolor (lit 0 T0 z) + twoReadTwelve hcolor (lit 2 T2 z)) ∧
            ∀ x : SX, ∀ᵐ z ∂flat,
              R (Pa x) z = (∑ i : Fin 4, Aphys i z (JD i x z)) + lower z (J0 x z)

set_option maxHeartbeats 6000000 in
theorem same_original_Pa_has_its_actual_completed_signed_ordinary_physical_rows :
    SameSignedOrdinaryCompletedRowsExpected := by
  classical
  intro K disk ν omega S G P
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
  intro E J g Dref μ ad hGeo hWeight hWeightPos V F b d T0 hcolor colorIdx κ
    a₀ L Uhat c coord qMap U fiber read0 dir gram hOpen hCompact hClosure T1 read1
    frameMat epsilon hOriented I C G4 Hodge loPair a Aphys φ read target
  obtain ⟨gV,A0,hGram,hPos,hMetric,hPhi,hPhiPos,hA0,hA0Value,hGamma,hRows⟩ :=
    OriginalASDMeasuredPRO002SignedOrdinaryCoreRows.same_actual_signed_ordinary_matrix_rows_hold_for_the_original_rough_connection
      S hGeo hWeight hWeightPos hcolor a₀ L Uhat hOpen hCompact hClosure epsilon hOriented
  refine ⟨gV,A0,hGram,hPos,hMetric,hPhi,hPhiPos,hA0,hA0Value,hGamma,?_⟩
  intro aPhys freeze frozen Aref cov lower
  obtain ⟨hPrincipal,hCanonical⟩ := hRows aPhys freeze
  refine ⟨hPrincipal,?_⟩
  intro O hO hCO hOUc jac ρ ΩO flat phys hρ hρpos hMeasured lit SX TY hSX hTY Pa hPa
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI : BorelSpace P := ⟨rfl⟩
  have hOU : O ⊆ Uhat := subset_closure.trans hOUc
  have hChart : Uhat ⊆ coord ⁻¹' AdjointTensorChartReadout.chartDomain E J a₀ :=
    subset_closure.trans hClosure
  let X0 := originalNativeSobolevSubmodule S 0 0
  let X2 := originalNativeSobolevSubmodule S 2 0
  have hX0 := originalNativeSobolevSubmodule_has_exactly_the_original_carrier S 0 0
  have hX2 := originalNativeSobolevSubmodule_has_exactly_the_original_carrier S 2 0
  let Y0 : TY →L[ℝ] X0 :=
    ((actualOriginalTargetScalarJetProjection S 1).comp TY.subtypeL).codRestrict X0 (fun y => by
      change (WithLp.ofLp y.val).1 ∈ (X0 : Set _)
      rw [hX0]
      apply actual_original_target_scalar_jet_mem_sobolev_set S 1 y.val
      rw [←hTY]
      exact y.property)
  let Y2 : TY →L[ℝ] X2 :=
    ((actualOriginalTargetTwoFormJetProjection S 1).comp TY.subtypeL).codRestrict X2 (fun y => by
      change (WithLp.ofLp y.val).2 ∈ (X2 : Set _)
      rw [hX2]
      apply actual_original_target_two_form_jet_mem_sobolev_set S 1 y.val
      rw [←hTY]
      exact y.property)
  obtain ⟨C1,ch1,r1,hC1,hch1,hz1,hb1,hc1,hw1,hp1⟩ :=
    OriginalASDRegularSourcePRO002HigherOrdinaryNativeWeakReads.the_same_actual_ordinary_body_chart_reads_every_native_order_and_tensor_rank
      S hGeo hWeight hWeightPos a₀ L Uhat O hOpen hO hCO hOUc hChart hρ hρpos hMeasured
        1 1 SX hSX
  obtain ⟨C0,ch0,r0,hC0,hch0,hz0,hb0,hc0,hw0,hp0⟩ :=
    OriginalASDRegularSourcePRO002HigherOrdinaryNativeWeakReads.the_same_actual_ordinary_body_chart_reads_every_native_order_and_tensor_rank
      S hGeo hWeight hWeightPos a₀ L Uhat O hOpen hO hCO hOUc hChart hρ hρpos hMeasured
        0 0 X0 hX0
  obtain ⟨C2,ch2,r2,hC2,hch2,hz2,hb2,hc2,hw2,hp2⟩ :=
    OriginalASDRegularSourcePRO002HigherOrdinaryNativeWeakReads.the_same_actual_ordinary_body_chart_reads_every_native_order_and_tensor_rank
      S hGeo hWeight hWeightPos a₀ L Uhat O hOpen hO hCO hOUc hChart hρ hρpos hMeasured
        2 0 X2 hX2
  let e := oneReadTwelve hcolor
  let sig := e.toContinuousLinearEquiv.toContinuousLinearMap
  let tau0 := scalarReadTwelve hcolor
  let tau2 := twoReadTwelve hcolor
  let J0 : SX →L[ℝ] Lp C 2 flat := (sig.compLpL 2 flat).comp (r1 [])
  let JD (i : Fin 4) : SX →L[ℝ] Lp C 2 flat := (sig.compLpL 2 flat).comp (r1 [i])
  let R : TY →L[ℝ] Lp C 2 flat :=
    (tau0.compLpL 2 flat).comp ((r0 []).comp Y0) +
      (tau2.compLpL 2 flat).comp ((r2 []).comp Y2)
  have hOne (T : T1) (z : V) : sig (lit 1 T z) = read T z := by
    apply PiLp.ext
    rintro ⟨c,i⟩
    change oneReadTwelve hcolor (lit 1 T z) (c,i) = _
    rw [oneReadTwelve_value]
    have hv : (fun _ : Fin 1 => dir z i) = ![dir z i] := by
      funext j
      fin_cases j
      rfl
    change b.repr (fiber z (T (qMap z) (fun _ : Fin 1 => dir z i))) (colorIdx c) =
      b.repr (fiber z (T (qMap z) ![dir z i])) (colorIdx c)
    rw [hv]
  have hCore (b0 : ASDLinearization.InputCore E J S.atlas g μ S.reference Dref 1)
      (x : SX) (hx : x.val = ASDDomains.jetMap E J S.atlas g μ S.reference.val.val Dref 1 1 b0) :
      ContDiffOn ℝ ∞ (read b0.val.val) O ∧
      ((fun z => J0 x z) =ᵐ[flat] read b0.val.val) ∧
      ∀ i : Fin 4, (fun z => JD i x z) =ᵐ[flat]
        fun z => fderiv ℝ (read b0.val.val) z (d i) := by
    obtain ⟨hSmooth,hCore⟩ := hc1 b0 x hx
    have heq : (fun z => sig (lit 1 b0.val.val z)) = read b0.val.val := funext (hOne b0.val.val)
    have hs : ContDiffOn ℝ ∞ (read b0.val.val) O := by
      rw [←heq]
      exact sig.contDiff.comp_contDiffOn hSmooth
    refine ⟨hs,?_,?_⟩
    · filter_upwards [sig.coeFn_compLpL (r1 [] x),hCore [] (by simp)] with z hz hr
      change sig.compLpL 2 flat (r1 [] x) z = _
      rw [hz,hr]
      exact hOne b0.val.val z
    · intro i
      filter_upwards [sig.coeFn_compLpL (r1 [i] x),hCore [i] (by simp),
        ae_restrict_mem hO.measurableSet] with z hz hr hzo
      change sig.compLpL 2 flat (r1 [i] x) z = _
      rw [hz,hr]
      change sig (fderiv ℝ (lit 1 b0.val.val) z (d i)) = _
      rw [←heq]
      exact (congrArg (fun M => M (d i))
        ((sig.hasFDerivAt.comp z ((hSmooth.contDiffAt (hO.mem_nhds hzo)).differentiableAt
          (by simp)).hasFDerivAt).fderiv)).symm
  have hWeak (x : SX) (i : Fin 4) (v : V → C) (hv : ContDiff ℝ ∞ v)
      (hvC : HasCompactSupport v) (hvO : tsupport v ⊆ O) :
      (∫ z : V, inner ℝ (JD i x z) (v z) ∂flat) =
        -(∫ z : V, inner ℝ (J0 x z) (fderiv ℝ v z (d i)) ∂flat) := by
    exact same_fixed_isometry_preserves_the_actual_four_weak_derivatives e O (r1 [] x)
      (fun i => r1 [i] x) (fun i v hv hc hs => hw1 x [] i (by simp) v hv hc hs)
      i v hv hvC hvO
  have hAEFlat : ∀ᵐ z ∂flat, z ∈ O := ae_restrict_mem hO.measurableSet
  have hPhysAC : phys ≪ flat := withDensity_absolutelyContinuous _ _
  have hAEPhys : ∀ᵐ z ∂phys, z ∈ O := hPhysAC.ae_le hAEFlat
  let rhoLocal := O.piecewise ρ (fun _ => 0)
  have hRhoLocal : Measurable rhoLocal :=
    measurable_chart_piecewise hO (hρ.continuousOn.mono hOU) 0
  have hRhoEq : (fun z => ENNReal.ofReal (rhoLocal z)) =ᵐ[flat]
      fun z => ENNReal.ofReal (ρ z) := hAEFlat.mono fun z hz =>
    congrArg ENNReal.ofReal (Set.piecewise_eq_of_mem _ _ _ hz)
  have hRhoAE : AEMeasurable (fun z => ENNReal.ofReal (ρ z)) flat :=
    (hRhoLocal.ennreal_ofReal.aemeasurable).congr hRhoEq
  have hFlatAC : flat ≪ phys := withDensity_absolutelyContinuous' hRhoAE
    (hAEFlat.mono fun z hz => (ENNReal.ofReal_pos.mpr (hρpos z (hOU hz))).ne')
  have hCoord : ContDiff ℝ ∞ coord := contDiff_const.add L.contDiff
  have hTarget (z : V) (hz : z ∈ Uhat) : coord z ∈ c.target := (hChart hz).1
  have hqCont : ContinuousOn qMap Uhat :=
    (continuousOn_extChartAt_symm (I := 𝓡 4) a₀).comp hCoord.continuous.continuousOn hTarget
  let qLocal := O.piecewise qMap (fun _ => a₀)
  have hqLocal : Measurable qLocal := measurable_chart_piecewise hO (hqCont.mono hOU) a₀
  have hqEq : qLocal =ᵐ[phys] qMap := hAEPhys.mono fun z hz => Set.piecewise_eq_of_mem _ _ _ hz
  have hqMP : MeasurePreserving qLocal phys (μ.restrict ΩO) :=
    ⟨hqLocal,(Measure.map_congr hqEq).trans hMeasured⟩
  have hqQMP : Measure.QuasiMeasurePreserving qLocal phys μ :=
    ⟨hqLocal,hqMP.map_eq ▸ Measure.absolutelyContinuous_of_le Measure.restrict_le_self⟩
  have hOut (y : TY)
      (u0 : ASDDomains.Sobolev E J S.atlas g μ S.reference.val.val Dref 0 0)
      (u2 : ASDDomains.Sobolev E J S.atlas g μ S.reference.val.val Dref 2 0)
      (hy : y.val = WithLp.toLp 2 (u0.val,u2.val))
      (T0 : ASDAdjoint.CovariantTensor E 0) (T2 : ASDAdjoint.CovariantTensor E 2)
      (hP0 : ASDDomains.PhysicalRealization E J S.atlas g μ S.reference.val.val Dref 0 0
        (fun _ => 1) u0 T0)
      (hP2 : ASDDomains.PhysicalRealization E J S.atlas g μ S.reference.val.val Dref 2 0
        (fun _ => 1) u2 T2) :
      (fun z => R y z) =ᵐ[flat] fun z => tau0 (lit 0 T0 z) + tau2 (lit 2 T2 z) := by
    have hn0 : (fun q => (Y0 y).val 0 q) =ᵐ[μ] fun q =>
        CFCMetricReadout.originalTensorReadout ad g q ASDDomains.coefficientBasis (T0 q) := by
      change (fun q => (WithLp.ofLp y.val).1 0 q) =ᵐ[μ] _
      rw [hy]
      exact same_original_unweighted_physical_realization_has_its_actual_zero_read S 0 0 u0 T0 hP0
    have hn2 : (fun q => (Y2 y).val 0 q) =ᵐ[μ] fun q =>
        CFCMetricReadout.originalTensorReadout ad g q ASDDomains.coefficientBasis (T2 q) := by
      change (fun q => (WithLp.ofLp y.val).2 0 q) =ᵐ[μ] _
      rw [hy]
      exact same_original_unweighted_physical_realization_has_its_actual_zero_read S 2 0 u2 T2 hP2
    have hr0 : (fun z => r0 [] (Y0 y) z) =ᵐ[phys] lit 0 T0 := by
      filter_upwards [hz0 (Y0 y),hqQMP.ae hn0,hqEq,hAEPhys] with z hz hn hq ho
      change (Y0 y).val 0 (qLocal z) =
        CFCMetricReadout.originalTensorReadout ad g (qLocal z) ASDDomains.coefficientBasis (T0 (qLocal z)) at hn
      rw [hq] at hn
      exact hz.trans ((congrArg (ch0 z) hn).trans (hch0 z ho T0))
    have hr2 : (fun z => r2 [] (Y2 y) z) =ᵐ[phys] lit 2 T2 := by
      filter_upwards [hz2 (Y2 y),hqQMP.ae hn2,hqEq,hAEPhys] with z hz hn hq ho
      change (Y2 y).val 0 (qLocal z) =
        CFCMetricReadout.originalTensorReadout ad g (qLocal z) ASDDomains.coefficientBasis (T2 (qLocal z)) at hn
      rw [hq] at hn
      exact hz.trans ((congrArg (ch2 z) hn).trans (hch2 z ho T2))
    filter_upwards [Lp.coeFn_add (tau0.compLpL 2 flat (r0 [] (Y0 y)))
      (tau2.compLpL 2 flat (r2 [] (Y2 y))),tau0.coeFn_compLpL (r0 [] (Y0 y)),
      tau2.coeFn_compLpL (r2 [] (Y2 y)),hFlatAC.ae_le hr0,hFlatAC.ae_le hr2]
      with z hadd h0 h2 hr0 hr2
    change (tau0.compLpL 2 flat (r0 [] (Y0 y)) + tau2.compLpL 2 flat (r2 [] (Y2 y))) z = _
    change (tau0.compLpL 2 flat (r0 [] (Y0 y)) + tau2.compLpL 2 flat (r2 [] (Y2 y))) z = _ at hadd
    change (tau0.compLpL 2 flat (r0 [] (Y0 y))) z = tau0 (r0 [] (Y0 y) z) at h0
    change (tau2.compLpL 2 flat (r2 [] (Y2 y))) z = tau2 (r2 [] (Y2 y) z) at h2
    rw [hadd]
    change (tau0.compLpL 2 flat (r0 [] (Y0 y))) z +
      (tau2.compLpL 2 flat (r2 [] (Y2 y))) z = _
    rw [h0,h2,hr0,hr2]
  have hTargetNormalize (T0 : T0) (F2 : ASDClosedGraph.TwoForm E) (z : V) :
      tau0 (lit 0 (fun q => (S.weight q)⁻¹ • T0 q) z) +
        tau2 (lit 2 (fun q => (S.weight q)⁻¹ •
          (ASDClosedGraph.selfDualPart E g F2 q).toContinuousMultilinearMap) z) =
      (φ z)⁻¹ • target T0 F2 z := by
    have hEmpty : (fun j : Fin 0 => dir z (Fin.elim0 j)) =
        (0 : Fin 0 → TangentSpace (𝓡 4) (qMap z)) := Subsingleton.elim _ _
    have hPair (i j : Fin 4) : (fun t : Fin 2 => dir z (![i,j] t)) =
        ![dir z i,dir z j] := by
      funext t
      fin_cases t <;> rfl
    apply PiLp.ext
    rintro ⟨c,i⟩
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [tau0,tau2,scalarReadTwelve,twoReadTwelve,twoReadTwelveValues,lit,target,read0,φ,colorIdx,hEmpty,hPair]
    · simp [tau0,tau2,scalarReadTwelve,twoReadTwelve,twoReadTwelveValues,lit,target,φ,colorIdx,loPair,hEmpty,hPair,
        map_smul,smul_eq_mul,mul_left_comm]
  refine ⟨J0,JD,R,hCore,hWeak,hOut,?_⟩
  apply same_original_realized_graph_retains_its_actual_fixed_local_rows S 1 S.weight frozen
    SX TY hSX hTY Pa hPa flat J0 JD R Aphys lower
  intro z hz x y hx hy
  obtain ⟨b0,u0,u2,hIn,hOut0,hRepresent⟩ :=
    same_original_core_graph_has_its_canonical_normalized_physical_outputs S 1 S.weight
      (fun q => (hWeightPos q).ne') frozen z hz
  obtain ⟨T0,F2,hExt,hDiv,hActual⟩ := hCanonical 1 b0
  have hPhysical := hRepresent T0 F2 hExt (by
    intro q t
    have hEmpty : (0 : Fin 0 → TangentSpace (𝓡 4) q) = Fin.elim0 := Subsingleton.elim _ _
    rw [←hEmpty]
    exact hDiv q t)
  have hReturn := hOut y u0 u2 (hy.trans hOut0)
    (fun q => (S.weight q)⁻¹ • T0 q)
    (fun q => (S.weight q)⁻¹ • (ASDClosedGraph.selfDualPart E g F2 q).toContinuousMultilinearMap)
    hPhysical.1 hPhysical.2
  have hCoreRead := hCore b0 x (hx.trans hIn)
  filter_upwards [hReturn,hCoreRead.2.1,ae_all_iff.2 hCoreRead.2.2,hAEFlat]
    with q hr hj hd hq
  rw [hTargetNormalize,hActual q (hOU hq)] at hr
  rw [hr,hj]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [hd i]

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002SignedOrdinaryCompletedRows
end

end -- isolated fragment
/- END preserved fragment -/

/- BEGIN preserved fragment KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002OrdinaryNativeRoundtrip -/
section
noncomputable section
open Set Function Filter MeasureTheory Manifold Bundle ContinuousLinearMap
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm
open OriginalASDRegularSourcePRO002OrdinaryRankOneTensorReturn
open OriginalASDMeasuredPRO002OrdinaryRankOneTensorReturn
open OriginalASDRegularSourcePRO002OrdinaryHomCoordinates
open OriginalASDRegularSourcePRO002OrdinaryAnchoredHomRead
open OriginalASDMeasuredPRO002OrdinaryCompactHomCores
open OriginalASDMeasuredPRO002OrdinaryNativeZeroReturn
open OriginalASDRegularSourcePRO002NativeBodyFullRankRead
open OriginalASDRegularSourcePRO002NativeBodyPeriodicRead
open OriginalASDRegularSourcePRO002BodyFirstGraphEquivalence
open scoped Topology ContDiff Manifold ENNReal
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 150000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002OrdinaryNativeRoundtrip
universe u

local instance : NormedAddCommGroup BodyHom := ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ BodyHom := ContinuousLinearMap.toNormedSpace


/-- The actual Fourier graph read and the actual inverse affine Hom map
return exactly the prescribed inner cutoff. The same Haar reader and the
original determinant transfer the null sets; the plateau is used only on
the same physical Q. This supplies the literal hypothesis of the native
roundtrip below from the actual periodic source reader. -/
theorem same_actual_affine_periodic_cutoff_returns_its_original_hom_values
    (x0 : Model 4) (L : Model 4 ≃L[ℝ] Model 4)
    (Q O : Set (Model 4)) (hQ : MeasurableSet Q)
    (hQO : (fun z : Model 4 => L.symm (z-x0)) '' Q ⊆ O)
    (inner eta : Model 4 → ℝ) (H : Model 4 → BodyHom)
    (hPlateau : ∀ z ∈ Q, eta z * inner z = inner z)
    (read : PeriodicBodyL2 →L[ℝ]
      Lp BodyValue 2 ((volume : Measure (Model 4)).restrict O))
    (hRead : ∀ f : PeriodicBodyL2,
      (fun z => read f z) =ᵐ[(volume : Measure (Model 4)).restrict O]
        fun z => f (physicalToTorus z))
    (u : actualRieszFirstBodyGraph)
    (forward : Lp BodyValue 2 ((volume : Measure (Model 4)).restrict O))
    (hGraph : read (actualRieszFirstBodyValue u) = forward)
    (hForward : (fun z => forward z) =ᵐ[(volume : Measure (Model 4)).restrict O]
      fun z => inner (x0+L z) • affineBodyHomRead L (H (x0+L z)))
    (returned : Lp BodyHom 2 ((volume : Measure (Model 4)).restrict Q))
    (hReturn : (fun z => returned z) =ᵐ[(volume : Measure (Model 4)).restrict Q]
      fun z => eta z • affineBodyHomReturn L
        (actualRieszFirstBodyValue u (physicalToTorus (L.symm (z-x0))))) :
    (fun z => returned z) =ᵐ[(volume : Measure (Model 4)).restrict Q]
      fun z => inner z • H z := by
  have hLocal : (fun z => actualRieszFirstBodyValue u (physicalToTorus z))
      =ᵐ[(volume : Measure (Model 4)).restrict O]
        fun z => inner (x0+L z) • affineBodyHomRead L (H (x0+L z)) := by
    have hr := hRead (actualRieszFirstBodyValue u)
    rw [hGraph] at hr
    filter_upwards [hr,hForward] with z hz hf
    exact hz.symm.trans hf
  have hPull :=
    (OriginalASDMeasuredPRO002ActualAxisCutoffRoundtrip.same_retained_inverse_affine_coordinate_preserves_restricted_null_sets
      x0 L Q O hQO).ae hLocal
  filter_upwards [hReturn,hPull,ae_restrict_mem hQ] with z hr hp hz
  have hCoord : x0 + L (L.symm (z-x0)) = z := by
    rw [L.apply_symm_apply]
    abel
  rw [hr,hp,hCoord,map_smul,
    (same_affine_twelve_read_and_return_are_mutual_inverses L).1 (H z),
    smul_smul,hPlateau z hz]

/-- The literal forward Hom read and the actual compact Hom return recover
the same original native vector. This compares the actual original CFC zero
slot, transfers null sets through the original chart measure, and invokes
original native zero-jet faithfulness. No other frame or source set is used. -/
theorem same_ordinary_coordinate_roundtrip_returns_the_original_native_cutoff
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    let P := ASDGeometry.Complement S.completion
    letI : MeasurableSpace P := borel P
    let J0 := CovariantSobolev.JetValue (n := 4)
      (r := ASDDomains.coefficientDimension) 1 0
    ∀ (k : ℕ) (anchor : P) (Q : Set (Model 4)), IsCompact Q →
      Q ⊆ AdjointTensorChartReadout.chartDomain S.bundle S.adjoint anchor →
    let e := extChartAt (𝓡 4) anchor
    let V := e.source ∩ e ⁻¹' Q
    let flat := (volume : Measure (Model 4)).restrict Q
    ∀ (outer inner : P → ℝ), tsupport outer ⊆ V →
      (∀ q, outer q * inner q = inner q) →
    ∀ (ret : P → BodyHom →L[ℝ] J0),
      (∀ (q : P) (H : BodyHom), ret q H =
        CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel S.metricData.metric q
          ASDDomains.coefficientBasis
          (tensorOfActualHom S.completion S.bundle
            (fun p => outer p • actualHomChartReturn S.completion S.bundle S.adjoint anchor
              (fun _ => H) p) q)) →
      (∀ q H, outer q = 0 → ret q H = 0) →
    ∀ (T : ASDAdjoint.CovariantTensor S.bundle 1) (J : Lp BodyHom 2 flat),
      ((fun z => J z) =ᵐ[flat] fun z => inner (e.symm z) •
        anchoredHomRead ASDAdjoint.AdjointModel anchor T z) →
    ∀ (returned originalCutoff : ASDDomains.Sobolev S.bundle S.adjoint S.atlas
      S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint 1 k),
      ((fun q => (returned : ASDDomains.JetSpace S.measure 1 k) 0 q) =ᵐ[S.measure]
        fun q => ret q (J (e q))) →
      ((fun q => (originalCutoff : ASDDomains.JetSpace S.measure 1 k) 0 q) =ᵐ[S.measure]
        fun q => inner q • CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
          S.metricData.metric q ASDDomains.coefficientBasis (T q)) →
      returned = originalCutoff := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.ambientT2
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro P
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  intro J0 k anchor Q hQ hQU e V flat outer inner hOuterV hPlateau
    ret hRet hRetZero T J hJ returned originalCutoff hReturned hOriginal
  obtain ⟨hV,eLocal,hLocalEq,hCoord⟩ :=
    same_compact_ordinary_coordinate_is_nonsingular_for_its_original_measure
      S hGeom anchor Q hQ (fun z hz => (hQU hz).1)
  have hJLocal : ∀ᵐ q ∂S.measure.restrict V,
      J (e q) = inner q • anchoredHomRead ASDAdjoint.AdjointModel anchor T (e q) := by
    filter_upwards [hCoord.ae hJ,hLocalEq,ae_restrict_mem hV.measurableSet] with q hj he hq
    change J (eLocal q) = inner (e.symm (eLocal q)) •
      anchoredHomRead ASDAdjoint.AdjointModel anchor T (eLocal q) at hj
    change eLocal q = e q at he
    rw [he] at hj
    simpa only [e.left_inv hq.1] using hj
  apply AdjointZeroJetFaithfulness.zeroJet_injective S.bundle S.adjoint S.atlas
    S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint 1 k hGeom.volume
  apply Lp.ext
  filter_upwards [hReturned,hOriginal,(ae_restrict_iff' hV.measurableSet).mp hJLocal]
    with q hReturnedQ hOriginalQ hJQ
  change (returned : ASDDomains.JetSpace S.measure 1 k) 0 q =
    (originalCutoff : ASDDomains.JetSpace S.measure 1 k) 0 q
  rw [hReturnedQ,hOriginalQ]
  by_cases hq : q ∈ V
  · let TV := actualTangentFamily S.completion
    let AV := ASDAdjoint.Fiber S.bundle
    let H : TV q →L[ℝ] AV q :=
      (ContinuousMultilinearMap.ofSubsingleton ℝ (TV q) (AV q) (0 : Fin 1)).symm (T q)
    have hBack : (extChartAt (𝓡 4) anchor).symm (e q) = q := e.left_inv hq.1
    have hBase : q ∈ (trivializationAt BodyHom (fun p : P => TV p →L[ℝ] AV p) anchor).baseSet := by
      rw [hom_trivializationAt_baseSet]
      constructor
      · simpa only [TangentBundle.trivializationAt_baseSet,e,extChartAt_source] using hq.1
      · simpa only [Set.mem_preimage,hBack] using (hQU hq.2).2
    have hActual : anchoredHomRead ASDAdjoint.AdjointModel anchor T (e q) =
        actualHomChartRead S.completion S.bundle S.adjoint anchor q H := by
      exact (same_original_anchored_hom_read_is_its_actual_hom_bundle_read
        S anchor T (e q) (hQU hq.2)).trans
          (congrArg
            (fun p : P => actualHomChartRead S.completion S.bundle S.adjoint anchor p
              ((ContinuousMultilinearMap.ofSubsingleton ℝ (TV p) (AV p)
                (0 : Fin 1)).symm (T p))) hBack)
    have hPoint := same_cutoff_hom_return_recovers_the_original_pointwise_zero
      S anchor outer ret hRet q hBase H
    have hTensor : ContinuousMultilinearMap.ofSubsingleton ℝ (TV q) (AV q)
        (0 : Fin 1) H = T q :=
      (ContinuousMultilinearMap.ofSubsingleton ℝ (TV q) (AV q)
        (0 : Fin 1)).apply_symm_apply (T q)
    rw [hJQ hq,map_smul,hActual,hPoint,hTensor,smul_smul,
      mul_comm (inner q) (outer q),hPlateau q]
  · have hOuter : outer q = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hq (hOuterV h))
    have hInner : inner q = 0 := by
      have h := hPlateau q
      rw [hOuter,zero_mul] at h
      exact h.symm
    rw [hRetZero q _ hOuter,hInner,zero_smul]


/-- The actual forward and return cutoffs retain their exact product in
all original native slots. In particular, taking outer = inner = chi yields
the original squared-cutoff multiplier used in the finite square partition.
Both vectors already lie in the same original Sobolev closure, and equality
comes from its own zero-jet faithfulness and exact chart-measure pullback. -/
theorem same_ordinary_coordinate_roundtrip_returns_the_original_native_product_cutoff
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    let P := ASDGeometry.Complement S.completion
    letI : MeasurableSpace P := borel P
    let J0 := CovariantSobolev.JetValue (n := 4)
      (r := ASDDomains.coefficientDimension) 1 0
    ∀ (k : ℕ) (anchor : P) (Q : Set (Model 4)), IsCompact Q →
      Q ⊆ AdjointTensorChartReadout.chartDomain S.bundle S.adjoint anchor →
    let e := extChartAt (𝓡 4) anchor
    let V := e.source ∩ e ⁻¹' Q
    let flat := (volume : Measure (Model 4)).restrict Q
    ∀ (outer inner : P → ℝ), tsupport outer ⊆ V →
    ∀ (ret : P → BodyHom →L[ℝ] J0),
      (∀ (q : P) (H : BodyHom), ret q H =
        CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel S.metricData.metric q
          ASDDomains.coefficientBasis
          (tensorOfActualHom S.completion S.bundle
            (fun p => outer p • actualHomChartReturn S.completion S.bundle S.adjoint anchor
              (fun _ => H) p) q)) →
      (∀ q H, outer q = 0 → ret q H = 0) →
    ∀ (T : ASDAdjoint.CovariantTensor S.bundle 1) (J : Lp BodyHom 2 flat),
      ((fun z => J z) =ᵐ[flat] fun z => inner (e.symm z) •
        anchoredHomRead ASDAdjoint.AdjointModel anchor T z) →
    ∀ (returned originalCutoff : ASDDomains.Sobolev S.bundle S.adjoint S.atlas
      S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint 1 k),
      ((fun q => (returned : ASDDomains.JetSpace S.measure 1 k) 0 q) =ᵐ[S.measure]
        fun q => ret q (J (e q))) →
      ((fun q => (originalCutoff : ASDDomains.JetSpace S.measure 1 k) 0 q) =ᵐ[S.measure]
        fun q => (outer q * inner q) • CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
          S.metricData.metric q ASDDomains.coefficientBasis (T q)) →
      returned = originalCutoff := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.ambientT2
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro P
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  intro J0 k anchor Q hQ hQU e V flat outer inner hOuterV
    ret hRet hRetZero T J hJ returned originalCutoff hReturned hOriginal
  obtain ⟨hV,eLocal,hLocalEq,hCoord⟩ :=
    same_compact_ordinary_coordinate_is_nonsingular_for_its_original_measure
      S hGeom anchor Q hQ (fun z hz => (hQU hz).1)
  have hJLocal : ∀ᵐ q ∂S.measure.restrict V,
      J (e q) = inner q • anchoredHomRead ASDAdjoint.AdjointModel anchor T (e q) := by
    filter_upwards [hCoord.ae hJ,hLocalEq,ae_restrict_mem hV.measurableSet] with q hj he hq
    change J (eLocal q) = inner (e.symm (eLocal q)) •
      anchoredHomRead ASDAdjoint.AdjointModel anchor T (eLocal q) at hj
    change eLocal q = e q at he
    rw [he] at hj
    simpa only [e.left_inv hq.1] using hj
  apply AdjointZeroJetFaithfulness.zeroJet_injective S.bundle S.adjoint S.atlas
    S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint 1 k hGeom.volume
  apply Lp.ext
  filter_upwards [hReturned,hOriginal,(ae_restrict_iff' hV.measurableSet).mp hJLocal]
    with q hReturnedQ hOriginalQ hJQ
  change (returned : ASDDomains.JetSpace S.measure 1 k) 0 q =
    (originalCutoff : ASDDomains.JetSpace S.measure 1 k) 0 q
  rw [hReturnedQ,hOriginalQ]
  by_cases hq : q ∈ V
  · let TV := actualTangentFamily S.completion
    let AV := ASDAdjoint.Fiber S.bundle
    let H : TV q →L[ℝ] AV q :=
      (ContinuousMultilinearMap.ofSubsingleton ℝ (TV q) (AV q) (0 : Fin 1)).symm (T q)
    have hBack : (extChartAt (𝓡 4) anchor).symm (e q) = q := e.left_inv hq.1
    have hBase : q ∈ (trivializationAt BodyHom (fun p : P => TV p →L[ℝ] AV p) anchor).baseSet := by
      rw [hom_trivializationAt_baseSet]
      constructor
      · simpa only [TangentBundle.trivializationAt_baseSet,e,extChartAt_source] using hq.1
      · simpa only [Set.mem_preimage,hBack] using (hQU hq.2).2
    have hActual : anchoredHomRead ASDAdjoint.AdjointModel anchor T (e q) =
        actualHomChartRead S.completion S.bundle S.adjoint anchor q H := by
      exact (same_original_anchored_hom_read_is_its_actual_hom_bundle_read
        S anchor T (e q) (hQU hq.2)).trans
          (congrArg
            (fun p : P => actualHomChartRead S.completion S.bundle S.adjoint anchor p
              ((ContinuousMultilinearMap.ofSubsingleton ℝ (TV p) (AV p)
                (0 : Fin 1)).symm (T p))) hBack)
    have hPoint := same_cutoff_hom_return_recovers_the_original_pointwise_zero
      S anchor outer ret hRet q hBase H
    have hTensor : ContinuousMultilinearMap.ofSubsingleton ℝ (TV q) (AV q)
        (0 : Fin 1) H = T q :=
      (ContinuousMultilinearMap.ofSubsingleton ℝ (TV q) (AV q)
        (0 : Fin 1)).apply_symm_apply (T q)
    rw [hJQ hq,map_smul,hActual,hPoint,hTensor,smul_smul,
      mul_comm (inner q) (outer q)]
  · have hOuter : outer q = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hq (hOuterV h))
    rw [hRetZero q _ hOuter,hOuter,zero_mul,zero_smul]

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002OrdinaryNativeRoundtrip

end -- original noncomputable section
end -- isolated fragment
/- END preserved fragment -/


/- BEGIN appended actual dense returned Fourier core specification -/
section
noncomputable section
open Set Function Filter MeasureTheory Manifold Bundle ContinuousLinearMap
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm OriginalASDSelectedSourceUsesItsActualFrames
open OriginalASDRegularSourcePRO002NativeBodyFullRankRead
open OriginalASDRegularSourcePRO002NativeBodyPeriodicRead
open OriginalASDRegularSourcePRO002BodyFirstGraphEquivalence
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open OriginalASDRegularSourcePRO002OrdinaryHomCoordinates
open OriginalASDRegularSourcePRO002OrdinaryRankOneTensorReturn
open OriginalASDMeasuredPRO002OrdinaryRankOneTensorReturn
open OriginalASDMeasuredPRO002OrdinaryCompactHomCores
open OriginalASDMeasuredPRO002OrdinaryNativeZeroReturn
open OriginalASDMeasuredPRO002AffineBodyFirstReads
open OriginalASDMeasuredPRO002AffineBodyLiteralZero
open OriginalASDRegularSourcePRO002BodyNativeReturnCompletion
open scoped Topology ContDiff Manifold ENNReal BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 160000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualOrdinaryReturnedFourierCores
universe u
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : NormedAddCommGroup BodyHom := ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ BodyHom := ContinuousLinearMap.toNormedSpace

/-- The already supplied ordinary return sends each original finite Fourier
vector to its actual compact Hom core, with equality of every native jet.
Its original R and J are retained; a second affine Lp read is used only to
identify the unique literal dense value of that same J. -/
theorem same_given_ordinary_return_keeps_its_literal_original_fourier_cores
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hFrame : ActualSourceFrameReads S)
    (hGeom : S.GeometryConditions) (hν : ν ≠ 0) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    let P := ASDGeometry.Complement S.completion
    letI : MeasurableSpace P := borel P
    ∀ (anchor : P) (x0 : Model 4) (L : Model 4 ≃L[ℝ] Model 4)
      (Q : Set (Model 4)), IsCompact Q →
      Q ⊆ AdjointTensorChartReadout.chartDomain S.bundle S.adjoint anchor →
      Q ⊆ (fun x : Model 4 => x0+L x) ''
        {x : Model 4 | ∀ i : Fin 4, x.ofLp i ∈ Ioc (-Real.pi) Real.pi} →
    let e := extChartAt (𝓡 4) anchor
    let V := e.source ∩ e ⁻¹' Q
    let flat := (volume : Measure (Model 4)).restrict Q
    let Native := originalNativeSobolevSubmodule S 1 1
    let back := fun z : Model 4 => L.symm (z-x0)
    ∀ (χ : P → ℝ), ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ χ → tsupport χ ⊆ V →
    ∀ (eta : Model 4 → ℝ), ContDiff ℝ ∞ eta →
      HasCompactSupport eta → tsupport eta ⊆ Q →
    ∀ (J : actualRieszFirstBodyGraph →L[ℝ] Lp BodyHom 2 flat)
      (R : actualRieszFirstBodyGraph →L[ℝ] Native),
      (∀ u : actualRieszFirstBodyGraph,
        (fun z => J u z) =ᵐ[flat] fun z => eta z • affineBodyHomReturn L
          (actualRieszFirstBodyValue u (physicalToTorus (back z)))) →
      (∀ u : actualRieszFirstBodyGraph,
        (fun q => (R u : ASDDomains.JetSpace S.measure 1 1) 0 q) =ᵐ[S.measure]
          fun q => CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
            S.metricData.metric q ASDDomains.coefficientBasis
            (tensorOfActualHom S.completion S.bundle
              (fun p => χ p • actualHomChartReturn S.completion S.bundle S.adjoint anchor
                (fun _ => J u (e q)) p) q)) →
    ∀ c : BodyDenseCoefficients,
      let theta := fun z : Model 4 => eta z • affineBodyHomReturn L
        (bodyDenseSmooth c (back z))
      ContDiff ℝ ∞ theta ∧ tsupport theta ⊆ Q ∧
      ∃ b : ASDLinearization.InputCore S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference S.nativeAdjoint 1,
        b.val.val = tensorOfActualHom S.completion S.bundle
          (fun q => χ q • actualHomChartReturn S.completion S.bundle S.adjoint anchor
            (fun q => theta (e q)) q) ∧
        (ASDDomains.ofCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference.val.val S.nativeAdjoint 1 1 b : Native) =
            R (actualBodyFourierCoefficients c) := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.ambientT2
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro P
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  intro anchor x0 L Q hQ hQU hBox e V flat Native back χ hχ hχV
    eta hEta hEtaCompact hEtaQ J R hJ hR c theta
  have hJac : 0 < |LinearMap.det L.toLinearEquiv.toLinearMap| :=
    abs_pos.mpr L.toLinearEquiv.isUnit_det'.ne_zero
  have hMap : Measure.map (fun x : Model 4 => x0+L x) (volume : Measure (Model 4)) =
      ENNReal.ofReal |LinearMap.det L.toLinearEquiv.toLinearMap|⁻¹ • volume :=
    OriginalASDRegularSourcePRO002OrdinaryAffineMeasure.same_affine_coordinate_pushes_volume_by_its_original_determinant x0 L
  obtain ⟨Jbase,_Wbase,hSmooth,hSupport,hZero,_hFirst,hLiteral⟩ :=
    same_actual_affine_cutoff_body_reads_its_literal_completed_zero
      x0 L hJac hMap Q hQ hBox eta hEta hEtaCompact hEtaQ (affineBodyHomReturn L)
  have hDense : (fun z => J (actualBodyFourierCoefficients c) z) =ᵐ[flat] theta := by
    have hSame : J (actualBodyFourierCoefficients c) = Jbase (actualBodyFourierCoefficients c) := by
      apply Lp.ext
      exact (hJ (actualBodyFourierCoefficients c)).trans
        ((hLiteral (actualBodyFourierCoefficients c)).symm)
    rw [hSame]
    exact hZero c
  obtain ⟨hV,eLocal,hLocalEq,hCoord⟩ :=
    same_compact_ordinary_coordinate_is_nonsingular_for_its_original_measure
      S hGeom anchor Q hQ (fun z hz => (hQU hz).1)
  let TV := actualTangentFamily S.completion
  let AV := ASDAdjoint.Fiber S.bundle
  let HV := fun q : P => TV q →L[ℝ] AV q
  let UH := e.source ∩ (trivializationAt ASDAdjoint.AdjointModel AV anchor).baseSet
  have hUH : IsOpen UH := (isOpen_extChartAt_source anchor).inter
    (trivializationAt ASDAdjoint.AdjointModel AV anchor).open_baseSet
  have hUHbase : UH ⊆ (trivializationAt BodyHom HV anchor).baseSet := by
    intro q hq
    rw [hom_trivializationAt_baseSet]
    refine ⟨?_,hq.2⟩
    simpa only [TangentBundle.trivializationAt_baseSet,e,extChartAt_source] using hq.1
  have hχUH : tsupport χ ⊆ UH := by
    intro q hq
    have hqV := hχV hq
    refine ⟨hqV.1,?_⟩
    have hAdj := (hQU hqV.2).2
    change e.symm (e q) ∈ (trivializationAt ASDAdjoint.AdjointModel AV anchor).baseSet at hAdj
    simpa only [e.left_inv hqV.1] using hAdj
  have hχCompact : HasCompactSupport χ :=
    hV.of_isClosed_subset (isClosed_tsupport χ) hχV
  have he : ContMDiffOn (𝓡 4) 𝓘(ℝ,Model 4) ∞ e UH := by
    apply (contMDiffOn_extChartAt (I := 𝓡 4) (n := ∞) (x := anchor)).mono
    intro q hq
    simpa only [e,extChartAt_source] using hq.1
  let f : P → BodyHom := fun q => theta (e q)
  have hf : ContMDiffOn (𝓡 4) 𝓘(ℝ,BodyHom) ∞ f UH :=
    (hSmooth c).contMDiff.comp_contMDiffOn he
  obtain ⟨b,hb,_hValues,_hOutside⟩ :=
    actual_source_frames_return_the_same_compact_ordinary_hom_field_to_every_native_core
      S hFrame hGeom hν anchor UH hUH hUHbase χ hχ hχCompact hχUH f hf 1
  refine ⟨hSmooth c,hSupport c,b,hb,?_⟩
  have hLocalDense : ∀ᵐ q ∂S.measure.restrict V,
      J (actualBodyFourierCoefficients c) (e q) = theta (e q) := by
    filter_upwards [hCoord.ae hDense,hLocalEq] with q hj heq
    change J (actualBodyFourierCoefficients c) (eLocal q) = theta (eLocal q) at hj
    change eLocal q = e q at heq
    rw [heq] at hj
    exact hj
  have hCoreZero :
      (fun q => (ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint 1 1 b) (0 : Fin 2) q) =ᵐ[S.measure]
      CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
        S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) b.val.val 0 :=
    (b.val.property.2 (0 : Fin 2)).coeFn_toLp
  apply AdjointZeroJetFaithfulness.zeroJet_injective S.bundle S.adjoint S.atlas
    S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint 1 1 hGeom.volume
  apply Lp.ext
  filter_upwards [hCoreZero,hR (actualBodyFourierCoefficients c),
    (ae_restrict_iff' hV.measurableSet).mp hLocalDense] with q hCore hReturned hDenseQ
  change (ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
    S.measure S.reference.val.val S.nativeAdjoint 1 1 b) (0 : Fin 2) q =
      (R (actualBodyFourierCoefficients c) : ASDDomains.JetSpace S.measure 1 1) 0 q
  rw [hCore,actual_original_native_zero_jet_readout S 1 b.val.val,hb,hReturned]
  apply congrArg (CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
    S.metricData.metric q ASDDomains.coefficientBasis)
  apply ContinuousMultilinearMap.ext
  intro v
  rw [tensorOfActualHom_apply,tensorOfActualHom_apply]
  change χ q • (actualHomChartReturn S.completion S.bundle S.adjoint anchor f q (v 0)) =
    χ q • (actualHomChartReturn S.completion S.bundle S.adjoint anchor
      (fun _ => J (actualBodyFourierCoefficients c) (e q)) q (v 0))
  by_cases hq : q ∈ V
  · rw [hDenseQ hq]
    unfold actualHomChartReturn
    rfl
  · have hχq : χ q = 0 := image_eq_zero_of_notMem_tsupport (fun h => hq (hχV h))
    rw [hχq,zero_smul,zero_smul]

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualOrdinaryReturnedFourierCores

end -- original noncomputable section
end -- isolated actual dense returned core fragment
