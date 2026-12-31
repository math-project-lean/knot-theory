import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002LowRealizations
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationDifferentialRows
import KnotHolonomy.ProofExecution20261113.OriginalCompatibleParallelReferenceHasItsActualScalarSelfDualForcing

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis
open OriginalASDLinearizationToNativeFredholm
open OriginalASDRegularSourcePRO002RealizationDifferentialRows
open OriginalASDRegularSourcePRO002RealizationNormalizedRowNorm
open scoped Topology ContDiff Manifold BigOperators Classical
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 30000
set_option maxHeartbeats 30000000
set_option synthInstance.maxHeartbeats 900000

open private preferredOrientationSign from
  KnotHolonomy.ProofExecution20261113.OriginalASDFrozenConnectionHasTheSameCompactNativeGraphDifference
open private modelRows from
  KnotHolonomy.ProofExecution20261113.OriginalASDFrozenNativeCutoffHasItsActualTwoCompactCommutatorRows
open private native_trace_on_metricFrame from
  KnotHolonomy.ProofExecution20261113.OriginalASDFrozenConnectionHasTheSameCompactNativeGraphDifference
open private antisymmetricPart antisymmetricPart_read tracePart native_scalar_product_first
  cutoffTensor cutoffTensor_read from
  KnotHolonomy.ProofExecution20261113.OriginalASDFrozenNativeCutoffHasItsActualTwoCompactCommutatorRows
open private actualHodgeAt_smulRight from
  KnotHolonomy.ProofExecution20261113.OriginalCompatibleParallelReferenceHasItsActualScalarSelfDualForcing

namespace KnotHolonomy.ProofExecution20261113.OriginalTheActualDiagonalAndCurlGiveTheSignedNativePairForEveryCutoff

universe u

/-- Additivity in the physical fiber, with the original inverse metric in both slots. -/
private theorem physicalHodgeAdd
    {K : Representative} {disk : ImmersedDisk K}
    (G : Completion.Geometry disk) (g : ASDGeometry.Metric G)
    (q : ASDGeometry.Complement G)
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    letI := G.ambientCharts
    ∀ A B : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] E,
      ASDGeometry.hodgeAt G g q (A + B) =
        ASDGeometry.hodgeAt G g q A + ASDGeometry.hodgeAt G g q B := by
  let _ := G.ambientCharts
  intro A B
  have raised (i j : Fin 4) :
      ASDGeometry.raisedCoefficient G g q (A + B) i j =
        ASDGeometry.raisedCoefficient G g q A i j +
        ASDGeometry.raisedCoefficient G g q B i j := by
    simp only [ASDGeometry.raisedCoefficient, ContinuousAlternatingMap.add_apply,
      smul_add, Finset.sum_add_distrib]
  apply ContinuousAlternatingMap.ext
  intro v
  simp only [ASDGeometry.hodgeAt, ContinuousAlternatingMap.sum_apply,
    ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smulRight_apply,
    raised, smul_add, Finset.sum_add_distrib]

/-- The sum of the two projected rows vanishes before taking coordinates. -/
private theorem signedPhysicalProjection
    {K : Representative} {disk : ImmersedDisk K}
    (G : Completion.Geometry disk) (g : ASDGeometry.Metric G)
    (q : ASDGeometry.Complement G)
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    letI := G.ambientCharts
    ∀ (A F : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] E)
      (a : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ) (x : E),
      a + ASDGeometry.hodgeAt G g q a = 0 →
      A + F = a.smulRight x →
      (1 / 2 : ℝ) • (A + ASDGeometry.hodgeAt G g q A) =
        -((1 / 2 : ℝ) • (F + ASDGeometry.hodgeAt G g q F)) := by
  let _ := G.ambientCharts
  intro A F a x ha hAF
  have hsum : A + F + ASDGeometry.hodgeAt G g q (A + F) = 0 := by
    rw [hAF, actualHodgeAt_smulRight G g q a x]
    apply ContinuousAlternatingMap.ext
    intro v
    have hval : a v + ASDGeometry.hodgeAt G g q a v = 0 :=
      congrArg (fun c : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ => c v) ha
    change (a.smulRight x + (ASDGeometry.hodgeAt G g q a).smulRight x) v = 0
    simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smulRight_apply,
      ← add_smul, hval, zero_smul]
  rw [physicalHodgeAdd G g q A F] at hsum
  apply eq_neg_of_add_eq_zero_left
  rw [← smul_add, add_add_add_comm A, hsum, smul_zero]

/-- Realize the first jet by its smooth tensor on the given adjoint bundle. -/
private theorem firstTensor
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ∀ T : ASDAdjoint.CovariantTensor S.bundle 1,
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
      ∃ U : ASDAdjoint.CovariantTensor S.bundle 2,
        CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel U ∧
        ∀ q v, U q v = CovariantSobolev.jetAt ASDAdjoint.AdjointModel
          S.metricData.metric S.nativeAdjoint.val T 1 q v := by
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  intro T hT
  refine ⟨AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint S.metricData.metric
    S.reference.val.val S.nativeAdjoint T hT 1, ?_, ?_⟩
  · exact AdjointHigherCovariantJets.smoothJetTensor_smooth S.bundle S.adjoint
      S.metricData.metric S.reference.val.val S.nativeAdjoint T hT 1
  · intro q v
    exact congrFun (AdjointHigherCovariantJets.smoothJetTensor_full_value S.bundle S.adjoint
      S.metricData.metric S.reference.val.val S.nativeAdjoint T hT 1 q) v

theorem the_actual_diagonal_and_curl_give_the_signed_native_pair_for_every_cutoff :
    ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega),
      let G := S.completion
      letI := G.ambientT2
      letI := G.ambientCharts
      letI := G.ambientManifold
      let P := ASDGeometry.Complement G
      letI := S.adjoint.fiberBundle
      letI := S.adjoint.vectorBundle
      letI := S.adjoint.smoothBundle
      let g := S.metricData.metric
      let ad := ASDAdjoint.AdjointModel
      S.GeometryConditions →
      ∀ T : ASDAdjoint.CovariantTensor S.bundle 1,
        CovariantSobolev.SmoothTensor ad T →
        ∀ (j : ASDAdjoint.CovariantTensor S.bundle 0)
          (γ : ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ),
          (∀ q : P,
            let J := CovariantSobolev.jetAt ad g S.nativeAdjoint.val T 1 q;
            -(∑ i : Fin 4, J ![CovariantSobolev.metricFrame g q i,
              CovariantSobolev.metricFrame g q i]) = 0) →
          (∀ q : P,
            let J := CovariantSobolev.jetAt ad g S.nativeAdjoint.val T 1 q
            ∃ a : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ,
              a + ASDGeometry.hodgeAt G g q a = 0 ∧
              ∀ u v, J ![u,v] - J ![v,u] + γ q ![u,v] • j q 0 = a ![u,v] • j q 0) →
          let F : ASDClosedGraph.TwoForm S.bundle := fun q => (γ q).smulRight (j q 0)
          let W : ASDAdjoint.CovariantTensor S.bundle 2 := fun q =>
            -(ASDClosedGraph.selfDualPart S.bundle g F q).toContinuousMultilinearMap
          let val := fun (q : P) (p : ℕ) (X : ASDAdjoint.CovariantTensor S.bundle p) =>
            CFCMetricReadout.originalTensorReadout ad g q ASDDomains.coefficientBasis (X q)
          let sign := preferredOrientationSign G
          let N := fun q => nativeFirstRows (sign q)
          let target := fun q => (WithLp.toLp 2 (0, val q 2 W) : NativePointRows)
          ∃ U : ASDAdjoint.CovariantTensor S.bundle 2,
            CovariantSobolev.SmoothTensor ad U ∧
            (∀ q v, U q v = CovariantSobolev.jetAt ad g S.nativeAdjoint.val T 1 q v) ∧
            (∀ q, N q (val q 2 U) = target q) ∧
            ∀ κ : P → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ κ →
              let B : ASDAdjoint.CovariantTensor S.bundle 1 := fun q => κ q • T q
              let d := mfderiv (𝓡 4) 𝓘(ℝ,ℝ) κ
              let e := CovariantSobolev.metricFrame g
              ∃ V : ASDAdjoint.CovariantTensor S.bundle 2,
                CovariantSobolev.SmoothTensor ad V ∧
                (∀ q v, V q v = CovariantSobolev.jetAt ad g S.nativeAdjoint.val B 1 q v) ∧
                ∀ q, N q (val q 2 V) =
                  κ q • target q + modelRows (sign q) (fun i => d q (e q i)) (val q 1 T) := by
  intro Knot disk ν omega S G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro P
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  intro g ad hG T hT j γ hdiag hcurl F W val sign N target
  obtain ⟨U, hU, hUval⟩ := firstTensor S T hT
  let tr : ASDAdjoint.CovariantTensor S.bundle 0 := fun q =>
    tracePart (CovariantSobolev.tangentFrame q)
      (CovariantSobolev.metricGram g q)⁻¹ (U q)
  let A : ASDClosedGraph.TwoForm S.bundle := fun q => antisymmetricPart (U q)
  let C : ASDAdjoint.CovariantTensor S.bundle 2 := fun q =>
    (ASDClosedGraph.selfDualPart S.bundle g A q).toContinuousMultilinearMap
  have htrace (q : P) : tr q = 0 := by
    apply ContinuousMultilinearMap.ext
    intro w
    have ht : tr q w = ∑ i : Fin 4,
        U q ![CovariantSobolev.metricFrame g q i, CovariantSobolev.metricFrame g q i] :=
      native_trace_on_metricFrame G g q (U q)
    change tr q w = 0
    rw [ht]
    simp only [hUval]
    exact neg_eq_zero.mp (hdiag q)
  have hcurlSum (q : P) :
      ∃ a : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ,
        a + ASDGeometry.hodgeAt G g q a = 0 ∧
        A q + F q = a.smulRight (j q 0) := by
    obtain ⟨a, ha, hread⟩ := hcurl q
    refine ⟨a, ha, ?_⟩
    apply ContinuousAlternatingMap.ext
    intro v
    have hv : v = ![v 0,v 1] := by
      funext i
      fin_cases i <;> rfl
    rw [hv]
    change antisymmetricPart (U q) ![v 0,v 1] +
      γ q ![v 0,v 1] • j q 0 = a ![v 0,v 1] • j q 0
    rw [antisymmetricPart_read, hUval, hUval]
    exact hread (v 0) (v 1)
  have hC (q : P) : C q = W q := by
    obtain ⟨a, ha, hsum⟩ := hcurlSum q
    have hproj : ASDClosedGraph.selfDualPart S.bundle g A q =
        -(ASDClosedGraph.selfDualPart S.bundle g F q) :=
      signedPhysicalProjection G g q (A q) (F q) a (j q 0) ha hsum
    apply ContinuousMultilinearMap.ext
    intro v
    change (ASDClosedGraph.selfDualPart S.bundle g A q) v =
      -((ASDClosedGraph.selfDualPart S.bundle g F q) v)
    exact congrArg (fun c : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber S.bundle q => c v) hproj
  have hrows (q : P) : N q (val q 2 U) = target q := by
    have hzero : val q 0 tr = 0 := by
      change CFCMetricReadout.originalTensorReadout ad g q ASDDomains.coefficientBasis
        (tr q) = 0
      rw [htrace, map_zero]
    have hsecond : val q 2 C = val q 2 W := by
      change CFCMetricReadout.originalTensorReadout ad g q ASDDomains.coefficientBasis
        (C q) = _
      exact congrArg (CFCMetricReadout.originalTensorReadout ad g q ASDDomains.coefficientBasis) (hC q)
    calc
      N q (val q 2 U) = WithLp.toLp 2 (val q 0 tr, val q 2 C) :=
        same_native_first_rows_are_the_actual_trace_and_selfdual_exterior S U q
      _ = target q := by simp only [target, hzero, hsecond]
  refine ⟨U, hU, hUval, hrows, ?_⟩
  intro κ hκ B d e
  have hB : CovariantSobolev.SmoothTensor ad B :=
    actual_original_native_smooth_tensor_scalar_mul S 1 κ T hκ hT
  obtain ⟨V, hV, hVval⟩ := firstTensor S B hB
  let D : ASDAdjoint.CovariantTensor S.bundle 2 := fun q => cutoffTensor (d q) (T q)
  have hproduct (q : P) : V q = κ q • U q + D q := by
    apply ContinuousMultilinearMap.ext
    intro w
    have hw : w = ![w 0,w 1] := by
      funext i
      fin_cases i <;> rfl
    rw [hw]
    change V q ![w 0,w 1] = κ q • U q ![w 0,w 1] +
      cutoffTensor (d q) (T q) ![w 0,w 1]
    rw [hVval, hUval, cutoffTensor_read, add_comm]
    exact native_scalar_product_first S hG κ T hκ hT q (w 0) (w 1)
  refine ⟨V, hV, hVval, ?_⟩
  intro q
  have hread : val q 2 V = κ q • val q 2 U + val q 2 D := by
    change CFCMetricReadout.originalTensorReadout ad g q ASDDomains.coefficientBasis
      (V q) = _
    simp only [val, hproduct, map_add, map_smul]
  have hcut : N q (val q 2 D) =
      modelRows (sign q) (fun i => d q (e q i)) (val q 1 T) :=
    same_first_rows_of_the_actual_product_tensor S d T q
  rw [hread, map_add, map_smul, hrows, hcut]

private theorem checkedExpected :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega),
      let G := S.completion
      letI := G.ambientT2
      letI := G.ambientCharts
      letI := G.ambientManifold
      let P := ASDGeometry.Complement G
      letI := S.adjoint.fiberBundle
      letI := S.adjoint.vectorBundle
      letI := S.adjoint.smoothBundle
      let g := S.metricData.metric
      let ad := ASDAdjoint.AdjointModel
      S.GeometryConditions →
      ∀ T : ASDAdjoint.CovariantTensor S.bundle 1,
        CovariantSobolev.SmoothTensor ad T →
        ∀ (j : ASDAdjoint.CovariantTensor S.bundle 0)
          (γ : ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ),
          (∀ q : P,
            let J := CovariantSobolev.jetAt ad g S.nativeAdjoint.val T 1 q;
            -(∑ i : Fin 4, J ![CovariantSobolev.metricFrame g q i,
              CovariantSobolev.metricFrame g q i]) = 0) →
          (∀ q : P,
            let J := CovariantSobolev.jetAt ad g S.nativeAdjoint.val T 1 q
            ∃ a : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ,
              a + ASDGeometry.hodgeAt G g q a = 0 ∧
              ∀ u v, J ![u,v] - J ![v,u] + γ q ![u,v] • j q 0 = a ![u,v] • j q 0) →
          let F : ASDClosedGraph.TwoForm S.bundle := fun q => (γ q).smulRight (j q 0)
          let W : ASDAdjoint.CovariantTensor S.bundle 2 := fun q =>
            -(ASDClosedGraph.selfDualPart S.bundle g F q).toContinuousMultilinearMap
          let val := fun (q : P) (p : ℕ) (X : ASDAdjoint.CovariantTensor S.bundle p) =>
            CFCMetricReadout.originalTensorReadout ad g q ASDDomains.coefficientBasis (X q)
          let sign := preferredOrientationSign G
          let N := fun q => nativeFirstRows (sign q)
          let target := fun q => (WithLp.toLp 2 (0, val q 2 W) : NativePointRows)
          ∃ U : ASDAdjoint.CovariantTensor S.bundle 2,
            CovariantSobolev.SmoothTensor ad U ∧
            (∀ q v, U q v = CovariantSobolev.jetAt ad g S.nativeAdjoint.val T 1 q v) ∧
            (∀ q, N q (val q 2 U) = target q) ∧
            ∀ κ : P → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ κ →
              let B : ASDAdjoint.CovariantTensor S.bundle 1 := fun q => κ q • T q
              let d := mfderiv (𝓡 4) 𝓘(ℝ,ℝ) κ
              let e := CovariantSobolev.metricFrame g
              ∃ V : ASDAdjoint.CovariantTensor S.bundle 2,
                CovariantSobolev.SmoothTensor ad V ∧
                (∀ q v, V q v = CovariantSobolev.jetAt ad g S.nativeAdjoint.val B 1 q v) ∧
                ∀ q, N q (val q 2 V) =
                  κ q • target q + modelRows (sign q) (fun i => d q (e q i)) (val q 1 T) := the_actual_diagonal_and_curl_give_the_signed_native_pair_for_every_cutoff.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheActualDiagonalAndCurlGiveTheSignedNativePairForEveryCutoff
