import KnotHolonomy.ProofExecution20261113.OriginalTwoPhysicalWeakCurvaturesHaveExactlyTheSameExteriorIncrement
import KnotHolonomy.ProofExecution20261113.OriginalTheSameActualConnectionAlsoSeparatesTheExteriorBracket

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1510000000
set_option maxRecDepth 183000
set_option synthInstance.maxHeartbeats 6700000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false

open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Dots.Development.ImmersedCobordism
open OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal NNReal Pointwise
open OriginalASDLinearizationToNativeFredholm
open OriginalASDRegularSourcePRO002RealizationDifferentialRows
open OriginalASDRegularSourcePRO002RealizationIntrinsicPairings

open OriginalTwoPhysicalWeakCurvaturesHaveExactlyTheSameExteriorIncrement
open private preferredOrientationSign from
  KnotHolonomy.ProofExecution20261113.OriginalASDFrozenConnectionHasTheSameCompactNativeGraphDifference
open private antisymmetricPart from
  KnotHolonomy.ProofExecution20261113.OriginalASDFrozenNativeCutoffHasItsActualTwoCompactCommutatorRows

namespace KnotHolonomy.ProofExecution20261113.OriginalBothActualWeakSolutionsKillTheFirstIncrementAndBothBracketRows

universe u

theorem both_actual_weak_solutions_kill_the_first_increment_and_both_bracket_rows :
    ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion;
    let P := ASDGeometry.Complement G;
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    letI := G.ambientT2;
    letI := S.adjoint.fiberBundle;
    letI := S.adjoint.vectorBundle;
    letI := S.adjoint.smoothBundle;
    letI : MeasurableSpace P := borel P;
    let E := S.bundle;
    let g := S.metricData.metric;
    let μ := S.measure;
    let Aref := S.reference.val.val;
    let φ := S.weight;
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
    let Tensor := ASDAdjoint.CovariantTensor E;
    let Form := ASDClosedGraph.TwoForm E;
    ∀ (u₀ u₁ a b : Tensor 1) (du₀ du₁ c d : Tensor 2) (H₀ H₁ F₀ F₁ : Form),
      ASDClosedGraph.CurvatureRepresents E Aref H₀ →
      ASDClosedGraph.CurvatureRepresents E Aref H₁ →
      ASDClosedGraph.WeakCurvatureIdentity E μ u₀ du₀ H₀ F₀ →
      ASDClosedGraph.WeakCurvatureIdentity E μ u₁ du₁ H₁ F₁ →
      (∀ᵐ q ∂μ, u₀ q = a q ∧ u₁ q = a q + φ q • b q) →
      (∀ (q : P) (v w : TangentSpace (𝓡 4) q),
        c q ![v,w] = originalAdjointCommutator (E.Fiber q)
          (a q ![v]) (b q ![w])) →
      (∀ (q : P) (v w : TangentSpace (𝓡 4) q),
        d q ![v,w] - d q ![w,v] = (2 * φ q) •
          originalAdjointCommutator (E.Fiber q) (b q ![v]) (b q ![w])) →
      (∀ᵐ q ∂μ, ASDClosedGraph.selfDualPart E g F₀ q = 0) →
      (∀ᵐ q ∂μ, ASDClosedGraph.selfDualPart E g F₁ q = 0) →
      let val (p : ℕ) (T : Tensor p) (q : P) : NativeCoordinate p :=
        CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
          g q ASDDomains.coefficientBasis (T q);
      let L := fun (q : P) (t : NativeCoordinate 2) =>
        (WithLp.ofLp (nativeFirstRows (preferredOrientationSign G q) t)).2;
      ∀ᵐ q ∂μ, L q (val 2 du₁ q - val 2 du₀ q +
        φ q • val 2 c q + (φ q / 2) • val 2 d q) = 0 := by
  intro K disk ν omega S G P
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := G.ambientT2
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : MeasurableSpace P := borel P
  intro E g μ Aref φ
  let _ : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  let _ : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  let _ : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  let _ : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  let _ : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  let _ : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  let _ : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  intro Tensor Form u₀ u₁ a b du₀ du₁ c d H₀ H₁ F₀ F₁ hH₀ hH₁ h₀ h₁ hu hc hd hz₀ hz₁ val L
  let U : Tensor 2 := fun q =>
    du₁ q - du₀ q + φ q • c q + (φ q / 2) • d q
  let A : Form := fun q => antisymmetricPart (U q)
  have hinc : ∀ᵐ q ∂μ, F₁ q - F₀ q = A q :=
    two_physical_weak_curvatures_have_exactly_the_same_exterior_increment S
      u₀ u₁ a b du₀ du₁ c d H₀ H₁ F₀ F₁ hH₀ hH₁ h₀ h₁ hu hc hd
  filter_upwards [hinc, hz₀, hz₁] with q hq hzero hfinal
  have hreconstruct : A q + F₀ q = F₁ q := by
    rw [← hq, sub_add_cancel]
  have hodge :
      ASDGeometry.hodgeAt G g q (A q + F₀ q) =
        ASDGeometry.hodgeAt G g q (A q) + ASDGeometry.hodgeAt G g q (F₀ q) := by
    apply ContinuousAlternatingMap.ext
    intro v
    simp only [ASDGeometry.hodgeAt, ASDGeometry.raisedCoefficient,
      ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smulRight_apply,
      ContinuousAlternatingMap.add_apply, smul_add, Finset.sum_add_distrib]
  have hplus : ASDClosedGraph.selfDualPart E g A q +
      ASDClosedGraph.selfDualPart E g F₀ q = ASDClosedGraph.selfDualPart E g F₁ q := by
    change (1 / 2 : ℝ) • (A q + ASDGeometry.hodgeAt G g q (A q)) +
      (1 / 2 : ℝ) • (F₀ q + ASDGeometry.hodgeAt G g q (F₀ q)) =
      (1 / 2 : ℝ) • (F₁ q + ASDGeometry.hodgeAt G g q (F₁ q))
    rw [← hreconstruct, hodge]
    apply ContinuousAlternatingMap.ext
    intro ξ
    simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply, smul_add]
    abel
  rw [hzero, add_zero, hfinal] at hplus
  let readout := CFCMetricReadout.originalTensorReadout
    (V := ASDAdjoint.Fiber E) (p := 2) ASDAdjoint.AdjointModel g q ASDDomains.coefficientBasis
  have hcoord : val 2 U q = val 2 du₁ q - val 2 du₀ q +
      φ q • val 2 c q + (φ q / 2) • val 2 d q := by
    change readout (du₁ q - du₀ q + φ q • c q + (φ q / 2) • d q) =
      readout (du₁ q) - readout (du₀ q) + φ q • readout (c q) + (φ q / 2) • readout (d q)
    rw [map_add, map_add, map_sub, map_smul, map_smul]
  have hrow : L q (val 2 U q) =
      readout (ASDClosedGraph.selfDualPart E g A q).toContinuousMultilinearMap :=
    congrArg (fun z : NativePointRows => (WithLp.ofLp z).2)
      (same_native_first_rows_are_the_actual_trace_and_selfdual_exterior S U q)
  rw [← hcoord, hrow, hplus]
  exact map_zero readout

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion;
    let P := ASDGeometry.Complement G;
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    letI := G.ambientT2;
    letI := S.adjoint.fiberBundle;
    letI := S.adjoint.vectorBundle;
    letI := S.adjoint.smoothBundle;
    letI : MeasurableSpace P := borel P;
    let E := S.bundle;
    let g := S.metricData.metric;
    let μ := S.measure;
    let Aref := S.reference.val.val;
    let φ := S.weight;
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
    let Tensor := ASDAdjoint.CovariantTensor E;
    let Form := ASDClosedGraph.TwoForm E;
    ∀ (u₀ u₁ a b : Tensor 1) (du₀ du₁ c d : Tensor 2) (H₀ H₁ F₀ F₁ : Form),
      ASDClosedGraph.CurvatureRepresents E Aref H₀ →
      ASDClosedGraph.CurvatureRepresents E Aref H₁ →
      ASDClosedGraph.WeakCurvatureIdentity E μ u₀ du₀ H₀ F₀ →
      ASDClosedGraph.WeakCurvatureIdentity E μ u₁ du₁ H₁ F₁ →
      (∀ᵐ q ∂μ, u₀ q = a q ∧ u₁ q = a q + φ q • b q) →
      (∀ (q : P) (v w : TangentSpace (𝓡 4) q),
        c q ![v,w] = originalAdjointCommutator (E.Fiber q)
          (a q ![v]) (b q ![w])) →
      (∀ (q : P) (v w : TangentSpace (𝓡 4) q),
        d q ![v,w] - d q ![w,v] = (2 * φ q) •
          originalAdjointCommutator (E.Fiber q) (b q ![v]) (b q ![w])) →
      (∀ᵐ q ∂μ, ASDClosedGraph.selfDualPart E g F₀ q = 0) →
      (∀ᵐ q ∂μ, ASDClosedGraph.selfDualPart E g F₁ q = 0) →
      let val (p : ℕ) (T : Tensor p) (q : P) : NativeCoordinate p :=
        CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
          g q ASDDomains.coefficientBasis (T q);
      let L := fun (q : P) (t : NativeCoordinate 2) =>
        (WithLp.ofLp (nativeFirstRows (preferredOrientationSign G q) t)).2;
      ∀ᵐ q ∂μ, L q (val 2 du₁ q - val 2 du₀ q +
        φ q • val 2 c q + (φ q / 2) • val 2 d q) = 0 := both_actual_weak_solutions_kill_the_first_increment_and_both_bracket_rows.{u}

end KnotHolonomy.ProofExecution20261113.OriginalBothActualWeakSolutionsKillTheFirstIncrementAndBothBracketRows
