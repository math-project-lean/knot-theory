import KnotHolonomy.ProofExecution20261113.OriginalOrientedPhysicalFrameContractsTheRelativeCurrentWithItsFirstVector
import KnotHolonomy.ProofExecution20261113.OriginalReferenceChargeVanishesOnEveryPhysicalEndTail

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle Module
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open KnotHolonomy.ProofExecution20261113.OriginalSameReferenceWeakPairHasItsStrongRelativeTransgression
open KnotHolonomy.ProofExecution20261113.OriginalCoreUniformizerSuppliesItsActualRelativeAxisRate
open KnotHolonomy.ProofExecution20261113.OriginalSameNativeRelativeThreeFormGluesOnTheRawComplement
open KnotHolonomy.ProofExecution20261113.OriginalNativePuncturedAnnulusHasItsActualRelativeAxisTrace
open KnotHolonomy.ProofExecution20261113.OriginalNativeRelativeCurvatureHasItsActualAdaptedRadialShell
open KnotHolonomy.ProofExecution20261113.OriginalNativePositiveAdaptedAnnulusHasItsSharpRelativeStokes
open KnotHolonomy.ProofExecution20261113.OriginalNativeRelativeCurvatureHasItsGlobalCompactTestStokes
open KnotHolonomy.ProofExecution20261113.OriginalPhysicalCoarseAnnuliKeepTheirActualNativeChernBulk
open KnotHolonomy.ProofExecution20261113.OriginalAdaptedAnnuliKeepTheirActualAmbientOrientationSign
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open KnotHolonomy.ProofExecution20261113.OriginalCoarseAdaptedTubeHasItsActualRelativeBoundaryDecay
open scoped _root_.Topology ContDiff ENNReal Manifold BigOperators Pointwise Matrix MatrixOrder InnerProductSpace
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 600000
set_option maxRecDepth 8192
open private metricOrientationSign from
  KnotHolonomy.ProofExecution20261113.OriginalASDAllCovariantJetsHaveTheirActualSelfDualReadout
open OriginalOrientedPhysicalFrameContractsTheRelativeCurrentWithItsFirstVector
open OriginalReferenceChargeVanishesOnEveryPhysicalEndTail
open OriginalASDLinearizationToNativeFredholm
open OriginalNativeCurvaturePairHasItsActualSignedPhysicalBoxTransgression
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ProofExecution20261113.OriginalSmoothEndCurrentContractsInTheActualWeakTripleCoordinates

universe u

open private originalInverseChart from
  KnotHolonomy.ProofExecution20261113.OriginalNativeCurvaturePairHasItsActualSignedPhysicalBoxTransgression
open private readIntrinsicRelativePolynomial native_full_chart_relative_form_has_its_intrinsic_polynomial
  actual_unweighted_core_connection_is_native_addition from
  KnotHolonomy.ProofExecution20261113.OriginalCoreUniformizerSuppliesItsActualRelativeAxisRate
open private original_intrinsic_native_polynomial_is_the_three_signed_inner_pairs from
  KnotHolonomy.ProofExecution20261113.OriginalSameReferenceWeakPairHasItsStrongRelativeTransgression

private theorem reference_relative_form
    {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega) (a : ActualCore S)
    (A : ASDConfiguration.SmoothSU2Connection S.bundle)
    (Fa Fb : ASDClosedGraph.TwoForm S.bundle)
    (hA : sameNativeSmoothPrototype S a A Fa)
    (href : ASDClosedGraph.CurvatureRepresents S.bundle S.reference.val.val Fb)
    (q : ASDGeometry.Complement S.completion) (w : Fin 3 → TangentSpace (𝓡 4) q) :
    originalGlobalNativeRelativeThreeForm S.bundle A S.reference q w =
      originalWeakNativeRankTransgression S a.val.val 0 Fa Fb q w := by
  classical
  let G := S.completion
  let := G.ambientCharts
  let := G.ambientManifold
  let := S.adjoint.fiberBundle
  let := S.adjoint.vectorBundle
  let := S.adjoint.smoothBundle
  let E := S.bundle
  let := E.bundle.normedFiber
  let := E.bundle.hermitianFiber
  let := E.bundle.realNormedFiber
  let := E.bundle.scalarTower
  let := ASDAdjoint.fiberFiniteDimensional E
  let := ASDAdjoint.fiberCompleteSpace E
  let P := ASDGeometry.Complement G
  let B := S.reference
  let b : ASDAdjoint.CovariantTensor E 1 := 0
  have hAffine : A.val.val = ASDAdjoint.addToConnection E S.reference.val.val a.val.val :=
    hA.1.trans (actual_unweighted_core_connection_is_native_addition S a)
  have hRef : B.val.val = ASDAdjoint.addToConnection E S.reference.val.val b := by
    symm
    apply CovariantDerivative.ext
    funext σ p
    apply ContinuousLinearMap.ext
    intro u
    rw [ASDAdjoint.addToConnection_apply]
    change S.reference.val.val σ p u + (0 : E.Fiber p) = S.reference.val.val σ p u
    exact add_zero _
  let z := originalRelativeNativeChartCenter q
  let L := originalRelativeActualCenterTangentEquiv E q
  let v : Fin 3 → Model 4 := fun i => L.symm (w i)
  have hz : z ∈ originalNativeFrameOpen E q := original_relative_native_actual_center_lies_in_its_own_frame E q
  have hq : originalInverseChart q z = q := original_relative_native_actual_center_chart_reads_its_own_point q
  have hL (x : Model 4) : originalRelativeNativeChartTangent q z (L.symm x) = x := by
    rw [← original_relative_actual_center_tangent_equiv_reads_the_true_mfderiv E q]
    exact L.apply_symm_apply x
  have hh := native_full_chart_relative_form_has_its_intrinsic_polynomial S A B a.val.val b
    hAffine hRef Fa Fb hA.2.1 href q z hz v
  let vv (i : Fin 4) := w (if i = 0 then 0 else if i = 1 then 1 else 2)
  have hs (x : Model 4) : (fun _ : Fin 1 => x) = ![x] := by
    funext i
    fin_cases i
    rfl
  let Dp (i : Fin 4) : Model 4 := originalRelativeNativeChartTangent q z
    (v (if i = 0 then 0 else if i = 1 then 1 else 2))
  have hDp : Dp = vv := funext fun i => hL (vv i)
  let value (r : P) (d : Fin 4 → Model 4) : ℝ :=
    nativeRelativeRealNormalization
      (readIntrinsicRelativePolynomial
        (fun i => a.val.val r (fun _ : Fin 1 => d i) - b r (fun _ : Fin 1 => d i))
        (fun i j => Fa r ![d i,d j]) (fun i j => Fb r ![d i,d j]) 0 1 2)
  change originalRelativeNativeChartForm (originalNativeMatrixColumn E A q)
    (originalNativeMatrixColumn E B q) z v = value (originalInverseChart q z) Dp at hh
  rw [hq,hDp] at hh
  change originalRelativeNativeChartForm (originalNativeMatrixColumn E A q)
    (originalNativeMatrixColumn E B q) z v = _
  rw [hh]
  dsimp only [value]
  simp_rw [hs]
  rw [original_intrinsic_native_polynomial_is_the_three_signed_inner_pairs]
  simp only [vv, originalWeakNativeRankTransgression]
  norm_num [b]

theorem the_signed_contraction_has_the_same_actual_core_and_the_same_reference_at_each_end_point :
  ∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega),
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : MeasurableSpace P := borel _
    0 < ν → S.GeometryConditions → ActualFlatNormalConvention S → S.BoundaryIsFlat →
    OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
    let h := fun p : P => actualCompletedHeight d p.val
    ∀ (a : ActualCore S) (A : ASDConfiguration.SmoothSU2Connection S.bundle)
      (H : ASDClosedGraph.TwoForm S.bundle), sameNativeSmoothPrototype S a A H →
      ∀ (q : P), 1 < h q → ∀ (e : Model 4 ≃L[ℝ] TangentSpace (𝓡 4) q) (s : ℝ),
      let v := fun i : Fin 4 => e (EuclideanSpace.single i (1 : ℝ))
      (∀ i j, S.metricData.metric.tensor q (v i) (v j) = if i = j then 1 else 0) →
      0 < ASDGeometry.orientationForm G q v →
      mvfderiv (𝓡 4) h q (v 0) = s →
      (∀ i : Fin 3, mvfderiv (𝓡 4) h q (v i.succ) = 0) →
      metricOrientationSign G q * ∑ i : Fin 4,
          ((-1 : ℝ)^i.val * mvfderiv (𝓡 4) h q
            (CovariantSobolev.metricFrame S.metricData.metric q i)) *
              originalWeakNativeMetricTripleRead S a.val.val 0 H 0 (i.succAbove 0)
                (i.succAbove 1) (i.succAbove 2) q =
        s * originalWeakNativeRankTransgression S a.val.val 0 H 0 q (fun i : Fin 3 => v i.succ) := by
  classical
  intro K d ν omega S G P
  let := G.ambientCharts
  let := G.ambientManifold
  let : MeasurableSpace P := borel _
  intro hν hS hflat hbound hframes h a A H hA q hq e s v hgram hor hfirst htail
  obtain ⟨_x₀, F₀, _hx, _hpair, href, _hweak, _hlp, _hint, hzero, _rest⟩ :=
    the_original_reference_is_the_actual_zero_read_and_has_zero_charge_on_every_end_tail
      S hν hS hflat hbound hframes
  have hform (w : Fin 3 → TangentSpace (𝓡 4) q) :
      originalGlobalNativeRelativeThreeForm S.bundle A S.reference q w =
        originalWeakNativeRankTransgression S a.val.val 0 H 0 q w := by
    rw [reference_relative_form S a A H F₀ hA href q w]
    unfold originalWeakNativeRankTransgression
    rw [(hzero q hq).1]
    rfl
  have hmetric (i j k : Fin 4) :
      originalSmoothNativeMetricTripleRead S A S.reference i j k q =
        originalWeakNativeMetricTripleRead S a.val.val 0 H 0 i j k q :=
    hform ![CovariantSobolev.metricFrame S.metricData.metric q i,
      CovariantSobolev.metricFrame S.metricData.metric q j,
      CovariantSobolev.metricFrame S.metricData.metric q k]
  obtain ⟨hleft, hright⟩ :=
    the_same_oriented_orthonormal_frame_contracts_the_actual_relative_three_form_in_its_true_order
      S A S.reference h q e s hgram hor hfirst htail
  simp_rw [hmetric] at hleft
  rw [hform] at hright
  exact hleft.symm.trans hright

end KnotHolonomy.ProofExecution20261113.OriginalSmoothEndCurrentContractsInTheActualWeakTripleCoordinates
