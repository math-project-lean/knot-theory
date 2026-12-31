import KnotHolonomy.ProofExecution20261113.OriginalASDActualBodySuppliesItsPeriodicMatrixCoefficients
import KnotHolonomy.ProofExecution20261113.OriginalASDNormalizedOrdinaryChartHasItsActualMetricAndFirstConnectionCoefficients
import KnotHolonomy.ProofExecution20261113.OriginalASDFrozenOrdinaryBodyShowsItsNativeCoordinateRows
import KnotHolonomy.ProofExecution20261113.OriginalASDBodyHasItsExactTwelveSelfDualCoordinates
import KnotHolonomy.ProofExecution20261113.OriginalASDActualPeriodicBodyHighGraphHasBothCompactCutoffCommutators
import KnotHolonomy.ProofExecution20261113.NativeAdjointConnectionConstruction
import KnotHolonomy.ProofExecution20261113.AdjointModelIdentification
import KnotHolonomy.ProofExecution20261113.AdjointUnitaryFrame
import KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertBracket

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient KnotHolonomy.ProofExecution20261113 KnotHolonomy.Dots.Development.SingularAnalysis
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix.Norms.Elementwise InnerProductSpace
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 14000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholmPRO002LocalOrdinaryRows

universe u


/-- Exact ordinary-chart reference coefficients and physical rows for an
arbitrary actual connection perturbation and freeze function. Only the reference
coefficient and principal symbol are asserted smooth. -/
def expectedType : Prop :=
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
    (∀ x ∈ Uhat, ASDGeometry.volumeCoefficient G g (qMap x) * Matrix.det (frameMat x) =
      Real.sqrt (Matrix.det (gram x))) →
    let I := Fin 3 × Fin 4;
    let C := EuclideanSpace ℝ I;
    let G4 := Matrix (Fin 4) (Fin 4) ℝ;
    let Hodge := FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient
    let loPair := fun r : Fin 3 => (Fin.castLE (by decide : 3 ≤ 6) r : Fin 6)
    let raw := fun (g : G4) (r j i : Fin 4) =>
      Fin.cases (-(g⁻¹ j i)) (fun q : Fin 3 =>
        ∑ k : Fin 6, ((if k = loPair q then 1 else 0) + Hodge g (loPair q) k) *
          ((if j = ASDGeometry.pairFirst k ∧ i = ASDGeometry.pairSecond k then 1 else 0) -
           (if j = ASDGeometry.pairSecond k ∧ i = ASDGeometry.pairFirst k then 1 else 0))) r
    let a := fun (g : G4) (j : Fin 4) =>
      Matrix.toEuclideanCLM (n := I) (𝕜 := ℝ)
        (fun (r s : I) => if r.1 = s.1 then
          Fin.cases (-1 : ℝ) (fun _ : Fin 3 => 1) r.2 * raw g r.2 j s.2 else 0)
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

open private M4 metricFromAxes hodgeInAxes sectionFrameDerivative removeWeightFromSlot from
  KnotHolonomy.ProofExecution20261113.OriginalASDFrozenOrdinaryBodyShowsItsNativeCoordinateRows


private def bodyRowsExpected : Prop :=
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
    (∀ x ∈ Uhat, ASDGeometry.volumeCoefficient G g (qMap x) * Matrix.det (frameMat x) =
      Real.sqrt (Matrix.det (gram x))) →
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
                  ∑ t : Fin 6, FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient (gram x) l t •
                    ext u (ASDGeometry.pairFirst t) (ASDGeometry.pairSecond t) x)


/-- The original audited B1548 row proof with the physical B1539 witnesses still
identified by their literal coefficients. -/
private theorem bodyRowsWithLiteralCoefficients : bodyRowsExpected := by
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
    _read0 dir gram hUhat hCompact hClosure T1 read1 frameMat hOriented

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
      have hor : ASDGeometry.volumeCoefficient G g q * Matrix.det me = Real.sqrt (Matrix.det ge) := by
        rw [hme, hge]
        exact hOriented x hx
      have hh := hodgeInAxes G g q e (r₂ q) hgePos hor l
      change ASDGeometry.hodgeAt G g q (r₂ q)
          ![e (axis (ASDGeometry.pairFirst l)),e (axis (ASDGeometry.pairSecond l))] =
        ∑ k : Fin 6, FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient ge l k •
          r₂ q ![e (axis (ASDGeometry.pairFirst k)), e (axis (ASDGeometry.pairSecond k))] at hh
      simp only [hge, heDir] at hh
      have hC :
          (φ x)⁻¹ • Rf x (ASDGeometry.hodgeAt G g q (r₂ q) (pair l)) =
            ∑ k : Fin 6, FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient (gram x) l k •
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
open private pair3 rawCoefficient principalCoefficient matrixRead matrixRead_apply smooth_principal from
  KnotHolonomy.ProofExecution20261113.OriginalASDBodyChartParametrix
open private euclidean_sum_apply preferredFrameDerivation recoverActualCoefficient
  colorBracketAxis colorBracketComponents lowerCovariantMatrixRow physicalPrincipalRows from
  KnotHolonomy.ProofExecution20261113.OriginalASDActualBodySuppliesItsPeriodicMatrixCoefficients
open private bodyEncode encode_coordinate from
  KnotHolonomy.ProofExecution20261113.OriginalASDBodyHasItsExactTwelveSelfDualCoordinates

/-- The original B1565 physical row proof uses no regularity of the connection
perturbation itself. Here that fact is exposed while retaining the same actual
connection, weight, tangent/fiber frame, twelve coordinates and pointwise rows. -/
theorem the_same_actual_ordinary_body_rows_hold_for_the_original_rough_connection :
    expectedType := by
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
    frameMat hOriented I C G4 Hodge loPair raw a Aphys φ read target
  obtain ⟨gV, B, H, hPos, hMetric, hB, _, hGram, hBase, hMap,
    hBValue, hHValue, hReadSmooth, _, hNativeRows⟩ :=
    bodyRowsWithLiteralCoefficients S hGeo hWeight hWeightPos a₀ L Uhat hOpen hCompact hClosure hOriented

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
    smooth_principal hGram hPos j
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

  have hPrincipalRow := physicalPrincipalRows (gram x) Y t
  have hpa (j : Fin 4) : Aphys j x = principalCoefficient (gram x) j := rfl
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
    (∑ j : Fin 4, principalCoefficient (gram x) j (Y j)).ofLp (t,r)
  rw [hTarget, encode_coordinate]
  refine Fin.cases ?_ (fun l => ?_) r
  · change (φ x)⁻¹ * read0 r₀ x (colorIdx t) =
      (∑ j : Fin 4, principalCoefficient (gram x) j (Y j)).ofLp (t,0)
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
      (∑ j : Fin 4, principalCoefficient (gram x) j (Y j)).ofLp (t,l.succ)
    let er (p : Fin 6) : ℝ :=
      (row (ASDGeometry.pairFirst p) (ASDGeometry.pairSecond p)) (colorIdx t) -
      (row (ASDGeometry.pairSecond p) (ASDGeometry.pairFirst p)) (colorIdx t)
    have hSDCoord :
        (2 / φ x) * sd (loPair l) (colorIdx t) =
          er (loPair l) + ∑ p : Fin 6, Hodge (gram x) (loPair l) p * er p := by
      let component : F →L[ℝ] ℝ :=
        PiLp.proj 2 (fun _ : Fin (Module.finrank ℝ ad) => ℝ) (colorIdx t)
      have hh := congrArg component (hSD (loPair l))
      change component ((2 / φ x) • sd (loPair l)) =
        component ((row (ASDGeometry.pairFirst (loPair l)) (ASDGeometry.pairSecond (loPair l)) -
          row (ASDGeometry.pairSecond (loPair l)) (ASDGeometry.pairFirst (loPair l))) +
          ∑ p : Fin 6, Hodge (gram x) (loPair l) p •
            (row (ASDGeometry.pairFirst p) (ASDGeometry.pairSecond p) -
              row (ASDGeometry.pairSecond p) (ASDGeometry.pairFirst p))) at hh
      simp only [map_smul, map_add, map_sub, map_sum, smul_eq_mul] at hh
      exact hh
    rw [show (φ x)⁻¹ * (2 * sd (loPair l) (colorIdx t)) = (2 / φ x) * sd (loPair l) (colorIdx t)
      from by ring, hSDCoord, hPrincipalRow.2 l]
    simp only [hYRow]
    rfl


end KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholmPRO002LocalOrdinaryRows
