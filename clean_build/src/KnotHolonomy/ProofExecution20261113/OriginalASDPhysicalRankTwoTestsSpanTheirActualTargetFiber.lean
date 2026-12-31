import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationNativeTargetDimension
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherNativeTargetCore
import KnotHolonomy.ProofExecution20261113.CFCMetricReadout

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDRegularSourcePRO002HigherNativeTarget
open OriginalASDRegularSourcePRO002RealizationNativeTargetDimension
open scoped _root_.Topology ContDiff Manifold ENNReal InnerProductSpace
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 15000000

open private tracePart antisymmetricPart from
  KnotHolonomy.ProofExecution20261113.OriginalASDFrozenNativeCutoffHasItsActualTwoCompactCommutatorRows
open private nativeHodgeLinear from
  KnotHolonomy.ProofExecution20261113.OriginalASDFrozenConnectionHasTheSameCompactNativeGraphDifference

namespace KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalRankTwoTestsSpanTheirActualTargetFiber
universe u

def ExpectedOriginalASDPhysicalRankTwoTestsSpanTheirActualTargetFiber : Prop :=
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (_hGeom : S.GeometryConditions),
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace P := borel P
    ∀ q : P,
      let D := ContinuousMultilinearMap ℝ (fun _ : Fin 2 => TangentSpace (𝓡 4) q)
        (ASDAdjoint.Fiber S.bundle q)
      let metric := S.metricData.metric
      let H := nativeHodgeLinear G metric q (ASDAdjoint.Fiber S.bundle q)
      let tr := fun A : D => tracePart (CovariantSobolev.tangentFrame q)
        (CovariantSobolev.metricGram metric q)⁻¹ A
      let sd := fun A : D =>
        (1 / 2 : ℝ) • (antisymmetricPart A + H (antisymmetricPart A))
      ∃ Φ : D →ₗ[ℝ] NativeTargetValue,
        (∀ A, Φ A = WithLp.toLp 2
          (CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel metric q
            ASDDomains.coefficientBasis (tr A), nativeTwoRead S q (sd A))) ∧
        LinearMap.range Φ = nativeTargetValues S q ∧
        ∀ T : ASDAdjoint.CovariantTensor S.bundle 2,
          let tr' : ASDAdjoint.CovariantTensor S.bundle 0 := fun x =>
            tracePart (CovariantSobolev.tangentFrame x)
              (CovariantSobolev.metricGram metric x)⁻¹ (T x)
          let F : ASDClosedGraph.TwoForm S.bundle := fun x => antisymmetricPart (T x)
          let sd' : ASDAdjoint.CovariantTensor S.bundle 2 := fun x =>
            (ASDClosedGraph.selfDualPart S.bundle metric F x).toContinuousMultilinearMap
          Φ (T q) = WithLp.toLp 2
            (CovariantSobolev.weightedJet ASDAdjoint.AdjointModel metric
              S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) tr' 0 q,
             CovariantSobolev.weightedJet ASDAdjoint.AdjointModel metric
              S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) sd' 0 q)


open scoped BigOperators
open OriginalASDLinearizationToNativeFredholm OriginalASDDataToCoulombQuotient
open OriginalASDRegularSourcePRO002HigherNativeOrientation
open OriginalASDRegularSourcePRO002RealizationRegularCoefficientBound

open private antisymmetricPart_read from
  KnotHolonomy.ProofExecution20261113.OriginalASDFrozenNativeCutoffHasItsActualTwoCompactCommutatorRows
open private native_trace_on_metricFrame from
  KnotHolonomy.ProofExecution20261113.OriginalASDFrozenConnectionHasTheSameCompactNativeGraphDifference

set_option Elab.async false
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 90000

section PhysicalFiber

variable {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} disk ν omega)

/-- The exact positive native trace equals the diagonal sum on the original
unit metric frame. -/
private theorem actual_test_trace_value (q : ASDGeometry.Complement S.completion)
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => TangentSpace (𝓡 4) q)
      (ASDAdjoint.Fiber S.bundle q))
    (w : Fin 0 → TangentSpace (𝓡 4) q) :
    tracePart (CovariantSobolev.tangentFrame q)
        (CovariantSobolev.metricGram S.metricData.metric q)⁻¹ A w =
      ∑ i : Fin 4, A ![CovariantSobolev.metricFrame S.metricData.metric q i,
        CovariantSobolev.metricFrame S.metricData.metric q i] := by
  change (∑ i : Fin 4, ∑ j : Fin 4,
    (CovariantSobolev.metricGram S.metricData.metric q)⁻¹ i j •
      A ![CovariantSobolev.tangentFrame q i, CovariantSobolev.tangentFrame q j]) = _
  exact native_trace_on_metricFrame S.completion S.metricData.metric q A

/-- The ordinary real bilinear metric, regarded as a two-slot multilinear
map on the same native tangent space. -/
private def metric_test_tensor (q : ASDGeometry.Complement S.completion) :
    ContinuousMultilinearMap ℝ (fun _ : Fin 2 => TangentSpace (𝓡 4) q) ℝ := by
  let c := (continuousMultilinearCurryFin1 ℝ (Model 4) ℝ).symm.toContinuousLinearEquiv
  let g : Model 4 →L[ℝ] Model 4 →L[ℝ] ℝ := S.metricData.metric.tensor q
  exact ContinuousLinearMap.uncurryLeft (Ei := fun _ : Fin 2 => Model 4)
    (c.toContinuousLinearMap.comp g)

private theorem metric_test_tensor_value (q : ASDGeometry.Complement S.completion)
    (w : Fin 2 → TangentSpace (𝓡 4) q) :
    metric_test_tensor S q w = S.metricData.metric.tensor q (w 0) (w 1) := rfl

/-- The desired scalar coefficient is attained by a genuine constant
multilinear map on zero slots in the actual adjoint fiber. -/
private theorem actual_scalar_readout_preimage (q : ASDGeometry.Complement S.completion)
    (z : NativeZeroValue) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ∃ v : ASDAdjoint.Fiber S.bundle q,
      CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber S.bundle)
        ASDAdjoint.AdjointModel S.metricData.metric q ASDDomains.coefficientBasis
        (ContinuousMultilinearMap.constOfIsEmpty ℝ
          (fun _ : Fin 0 => TangentSpace (𝓡 4) q) v) = z := by
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let b := ASDDomains.coefficientBasis.map
    (CovariantSobolev.fiberCoordinates ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber S.bundle)
      q).symm.toLinearEquiv
  let _ : FiniteDimensional ℝ (ASDAdjoint.Fiber S.bundle q) := b.finiteDimensional_of_finite
  let read := CFCMetricReadout.originalFiberIsometry (V := ASDAdjoint.Fiber S.bundle)
    ASDAdjoint.AdjointModel q ASDDomains.coefficientBasis
  have hdim : Module.finrank ℝ (ASDAdjoint.Fiber S.bundle q) =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin ASDDomains.coefficientDimension)) :=
    (Module.finrank_eq_card_basis b).trans finrank_euclideanSpace.symm
  have hsurj : Surjective read :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim
      (f := read.toLinearMap)).mp read.injective
  let emptyWord : Fin 0 → Fin 4 := fun t => Fin.elim0 t
  let z0 : EuclideanSpace ℝ (Fin ASDDomains.coefficientDimension) :=
    WithLp.toLp 2 (fun i => z.ofLp (emptyWord, i))
  obtain ⟨v, hv⟩ := hsurj z0
  refine ⟨v, ?_⟩
  apply PiLp.ext
  intro i
  have hCoord := congrArg
    (fun x : EuclideanSpace ℝ (Fin ASDDomains.coefficientDimension) => x.ofLp i.2) hv
  have hIdx : (emptyWord, i.2) = i := Prod.ext (Subsingleton.elim _ _) rfl
  change CovariantSobolev.metricFiberCoefficient ASDAdjoint.AdjointModel
    ASDDomains.coefficientBasis q v i.2 = z.ofLp (emptyWord, i.2) at hCoord
  change CovariantSobolev.metricFiberCoefficient ASDAdjoint.AdjointModel
    ASDDomains.coefficientBasis q v i.2 = z.ofLp i
  exact hCoord.trans (congrArg (fun j => z.ofLp j) hIdx)

end PhysicalFiber

private theorem half_alternation {F : Type*} [AddCommGroup F] [Module ℝ F] (x y : F) :
    (x + (1 / 2 : ℝ) • y) - (x + (1 / 2 : ℝ) • (-y)) = y := by
  rw [smul_neg]
  calc
    _ = (1 / 2 : ℝ) • y + (1 / 2 : ℝ) • y := by abel
    _ = y := by rw [← add_smul]; norm_num

/-- The actual trace and self-dual exterior of pointwise rank-two tests
fill the original target, with the same two order-zero jet rows. -/
theorem the_original_asd_physical_rank_two_tests_span_their_actual_target_fiber :
    ExpectedOriginalASDPhysicalRankTwoTestsSpanTheirActualTargetFiber.{u} := by
  classical
  intro K disk ν omega S _hGeom
  let G := S.completion
  let P := ASDGeometry.Complement G
  let E := S.bundle
  let J := S.adjoint
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  let _ : MeasurableSpace P := borel P
  dsimp only
  intro q
  let V := TangentSpace (𝓡 4) q
  let W := ASDAdjoint.Fiber E q
  let D := ContinuousMultilinearMap ℝ (fun _ : Fin 2 => V) W
  let g := S.metricData.metric
  let H := nativeHodgeLinear G g q W
  let ra := CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) (p := 0)
    ASDAdjoint.AdjointModel g q ASDDomains.coefficientBasis
  let trace : D →ₗ[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin 0 => V) W :=
    { toFun := fun A => tracePart (CovariantSobolev.tangentFrame q)
        (CovariantSobolev.metricGram g q)⁻¹ A
      map_add' := by
        intro A B
        apply ContinuousMultilinearMap.ext
        intro w
        rw [add_apply, actual_test_trace_value S,
          actual_test_trace_value S, actual_test_trace_value S]
        simp only [add_apply, Finset.sum_add_distrib]
      map_smul' := by
        intro c A
        apply ContinuousMultilinearMap.ext
        intro w
        rw [RingHom.id_apply, smul_apply,
          actual_test_trace_value S, actual_test_trace_value S]
        simp only [smul_apply, Finset.smul_sum] }
  let alt : D →ₗ[ℝ] NativeTwoForm S q :=
    { toFun := antisymmetricPart
      map_add' := by
        intro A B
        apply ContinuousAlternatingMap.ext
        intro w
        have hw : ![w 0, w 1] = w := by
          funext i
          fin_cases i <;> rfl
        rw [← hw]
        simp only [ContinuousAlternatingMap.add_apply, antisymmetricPart_read,
          add_apply]
        abel
      map_smul' := by
        intro c A
        apply ContinuousAlternatingMap.ext
        intro w
        have hw : ![w 0, w 1] = w := by
          funext i
          fin_cases i <;> rfl
        rw [← hw]
        simp only [RingHom.id_apply, ContinuousAlternatingMap.smul_apply,
          antisymmetricPart_read, smul_apply, smul_sub] }
  let sd : D →ₗ[ℝ] NativeTwoForm S q := (1 / 2 : ℝ) • ((LinearMap.id + H).comp alt)
  let Φ : D →ₗ[ℝ] NativeTargetValue :=
    (WithLp.linearEquiv 2 ℝ (NativeZeroValue × NativeTwoValue)).symm.toLinearMap.comp
      ((ra.comp trace).prod ((nativeTwoRead S q).comp sd))
  have hRange : LinearMap.range Φ = nativeTargetValues S q := by
    ext y
    constructor
    · rintro ⟨A, rfl⟩
      change nativeTwoRead S q (sd A) ∈ nativeSelfDualValues S q
      exact original_selfdual_projection_value_mem_native_fiber S q (antisymmetricPart A)
    · intro hy
      change (WithLp.ofLp y).2 ∈ nativeSelfDualValues S q at hy
      obtain ⟨F, hF, hRead⟩ := hy
      change H F - F = 0 at hF
      have hFixed : H F = F := sub_eq_zero.mp hF
      obtain ⟨v, hv⟩ := actual_scalar_readout_preimage S q (WithLp.ofLp y).1
      let e := CovariantSobolev.metricFrame g q
      let A₀ : D := (metric_test_tensor S q).smulRight ((1 / 4 : ℝ) • v)
      let A : D := A₀ + (1 / 2 : ℝ) • F.toContinuousMultilinearMap
      have hTr : trace A =
          ContinuousMultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 => V) v := by
        have he (i : Fin 4) : A ![e i, e i] = (1 / 4 : ℝ) • v := by
          have hz : F ![e i, e i] = 0 :=
            F.map_eq_zero_of_eq (i := 0) (j := 1) ![e i, e i] rfl (by decide)
          change metric_test_tensor S q ![e i, e i] • ((1 / 4 : ℝ) • v) +
            (1 / 2 : ℝ) • F ![e i, e i] = _
          have hUnit : S.metricData.metric.tensor q (e i) (e i) = 1 :=
            same_actual_metric_frame_has_unit_metric_length G g q i
          simp only [hz, metric_test_tensor_value, Matrix.cons_val_zero, Matrix.cons_val_one,
            hUnit, one_smul, smul_zero, add_zero]
        apply ContinuousMultilinearMap.ext
        intro w
        change tracePart (CovariantSobolev.tangentFrame q)
          (CovariantSobolev.metricGram g q)⁻¹ A w = v
        rw [actual_test_trace_value S]
        change (∑ i : Fin 4, A ![e i, e i]) = v
        simp only [he, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
        rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
        norm_num
      have hAlt : antisymmetricPart A = F := by
        apply ContinuousAlternatingMap.ext
        intro w
        have hw : ![w 0, w 1] = w := by
          funext j
          fin_cases j <;> rfl
        have hswap : (![w 0, w 1] ∘ Equiv.swap (0 : Fin 2) 1) = ![w 1, w 0] := by
          funext j
          fin_cases j <;> simp
        have hneg : F ![w 1, w 0] = -F ![w 0, w 1] :=
          hswap ▸ F.toAlternatingMap.map_swap ![w 0, w 1] (by decide : (0 : Fin 2) ≠ 1)
        rw [← hw, antisymmetricPart_read]
        change (metric_test_tensor S q ![w 0, w 1] • ((1 / 4 : ℝ) • v) +
            (1 / 2 : ℝ) • F ![w 0, w 1]) -
          (metric_test_tensor S q ![w 1, w 0] • ((1 / 4 : ℝ) • v) +
            (1 / 2 : ℝ) • F ![w 1, w 0]) = _
        simp only [metric_test_tensor_value, Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [g.symmetric q (w 1) (w 0), hneg]
        exact half_alternation _ _
      have hSd : sd A = F := by
        change (1 / 2 : ℝ) • (antisymmetricPart A + H (antisymmetricPart A)) = F
        rw [hAlt, hFixed, ← two_smul ℝ F, smul_smul]
        norm_num
      refine ⟨A, ?_⟩
      apply WithLp.ofLp_injective 2
      apply Prod.ext
      · change ra (trace A) = (WithLp.ofLp y).1
        rw [hTr]
        exact hv
      · change nativeTwoRead S q (sd A) = (WithLp.ofLp y).2
        rw [hSd]
        exact hRead
  refine ⟨Φ, fun A => rfl, hRange, ?_⟩
  intro T
  let tr' : ASDAdjoint.CovariantTensor E 0 := fun x =>
    tracePart (CovariantSobolev.tangentFrame x)
      (CovariantSobolev.metricGram g x)⁻¹ (T x)
  let F : ASDClosedGraph.TwoForm E := fun x => antisymmetricPart (T x)
  let sd' : ASDAdjoint.CovariantTensor E 2 := fun x =>
    (ASDClosedGraph.selfDualPart E g F x).toContinuousMultilinearMap
  have h0 := actual_original_native_zero_jet_readout S 0 tr' q
  have h2 := actual_original_native_zero_jet_readout S 2 sd' q
  change Φ (T q) = WithLp.toLp 2
    (CovariantSobolev.weightedJet ASDAdjoint.AdjointModel g
      S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) tr' 0 q,
     CovariantSobolev.weightedJet ASDAdjoint.AdjointModel g
      S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) sd' 0 q)
  rw [h0, h2]
  rfl

end KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalRankTwoTestsSpanTheirActualTargetFiber
