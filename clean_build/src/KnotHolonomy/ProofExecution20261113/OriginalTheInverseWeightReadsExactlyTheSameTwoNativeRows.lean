import KnotHolonomy.ProofExecution20261113.OriginalTheActualDiagonalAndCurlGiveTheSignedNativePairForEveryCutoff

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
open OriginalASDRegularSourcePRO002RealizationNormalizedFirstTensor
open OriginalTheActualDiagonalAndCurlGiveTheSignedNativePairForEveryCutoff

namespace KnotHolonomy.ProofExecution20261113.OriginalTheInverseWeightReadsExactlyTheSameTwoNativeRows

universe u

theorem the_inverse_weight_reads_exactly_the_same_two_native_rows :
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
          ∀ φ : P → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ φ →
            (∀ q, 0 < φ q) →
            ∀ κ : P → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ κ →
              let d := mfderiv (𝓡 4) 𝓘(ℝ,ℝ) κ
              let e := CovariantSobolev.metricFrame g
              let b : ASDAdjoint.CovariantTensor S.bundle 1 := fun q =>
                (φ q)⁻¹ • (κ q • T q)
              let z := fun q => (φ q)⁻¹ • val q 1 T
              let Dφ := fun (q : P) (i : Fin 4) =>
                let t : ℝ := mfderiv (𝓡 4) 𝓘(ℝ,ℝ) φ q (e q i)
                (φ q)⁻¹ * t
              let J := fun (n : ℕ) (q : P) =>
                CovariantSobolev.weightedJet ad g S.nativeAdjoint.val
                  ASDDomains.coefficientBasis (fun _ => 1) b n q
              CovariantSobolev.SmoothTensor ad b ∧
                ∀ q, N q (J 1 q) + modelRows (sign q) (Dφ q) (J 0 q) =
                  κ q • ((φ q)⁻¹ • target q) +
                    modelRows (sign q) (fun i => d q (e q i)) (z q) := by
  intro Knot disk ν omega S G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro P
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  intro g ad hG T hT j γ hdiag hcurl F W val sign N target
    φ hφ hpos κ hκ d e b z Dφ J
  let B : ASDAdjoint.CovariantTensor S.bundle 1 := fun q => κ q • T q
  have hiφ : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun q => (φ q)⁻¹) :=
    hφ.inv₀ (fun q => (hpos q).ne')
  have hB : CovariantSobolev.SmoothTensor ad B :=
    actual_original_native_smooth_tensor_scalar_mul S 1 κ T hκ hT
  have hb : CovariantSobolev.SmoothTensor ad b :=
    actual_original_native_smooth_tensor_scalar_mul S 1 (fun q => (φ q)⁻¹) B hiφ hB
  have hcancel : (fun q => φ q • b q) = B := by
    funext q
    change φ q • ((φ q)⁻¹ • B q) = B q
    apply ContinuousMultilinearMap.ext
    intro w
    exact smul_inv_smul₀ (hpos q).ne' (B q w)
  obtain ⟨_, _, _, _, hcut⟩ :=
    the_actual_diagonal_and_curl_give_the_signed_native_pair_for_every_cutoff S hG T hT j γ hdiag hcurl
  obtain ⟨V, _, hVval, hVrows⟩ := hcut κ hκ
  obtain ⟨Tb, Tn, _, _, hTbval, hTnval, hproduct⟩ :=
    same_weight_has_the_actual_smooth_normalized_first_tensor S hG φ hφ hiφ hpos b hb
  have heq (q : P) : Tn q = (φ q)⁻¹ • V q := by
    apply ContinuousMultilinearMap.ext
    intro w
    change Tn q w = (φ q)⁻¹ • V q w
    rw [hTnval, hcancel, hVval]
  let D := fun q : P => (φ q)⁻¹ • mfderiv (𝓡 4) 𝓘(ℝ,ℝ) φ q
  refine ⟨hb, ?_⟩
  intro q
  have hnormalized : N q (val q 2 Tn) =
      N q (J 1 q) + modelRows (sign q) (Dφ q) (J 0 q) :=
    same_normalized_first_rows_are_the_actual_two_jet_formula S D b Tb Tn
      hTbval hproduct q
  have hread : val q 2 Tn = (φ q)⁻¹ • val q 2 V := by
    simp only [val, heq, map_smul]
  have hrows : N q (val q 2 V) =
      κ q • target q + modelRows (sign q) (fun i => d q (e q i)) (val q 1 T) :=
    hVrows q
  rw [← hnormalized, hread, map_smul, hrows, smul_add, smul_comm (φ q)⁻¹ (κ q)]
  exact congrArg (fun t : NativePointRows => κ q • ((φ q)⁻¹ • target q) + t)
    (map_smul (modelRows (sign q) (fun i => d q (e q i))) (φ q)⁻¹ (val q 1 T)).symm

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
          ∀ φ : P → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ φ →
            (∀ q, 0 < φ q) →
            ∀ κ : P → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ κ →
              let d := mfderiv (𝓡 4) 𝓘(ℝ,ℝ) κ
              let e := CovariantSobolev.metricFrame g
              let b : ASDAdjoint.CovariantTensor S.bundle 1 := fun q =>
                (φ q)⁻¹ • (κ q • T q)
              let z := fun q => (φ q)⁻¹ • val q 1 T
              let Dφ := fun (q : P) (i : Fin 4) =>
                let t : ℝ := mfderiv (𝓡 4) 𝓘(ℝ,ℝ) φ q (e q i)
                (φ q)⁻¹ * t
              let J := fun (n : ℕ) (q : P) =>
                CovariantSobolev.weightedJet ad g S.nativeAdjoint.val
                  ASDDomains.coefficientBasis (fun _ => 1) b n q
              CovariantSobolev.SmoothTensor ad b ∧
                ∀ q, N q (J 1 q) + modelRows (sign q) (Dφ q) (J 0 q) =
                  κ q • ((φ q)⁻¹ • target q) +
                    modelRows (sign q) (fun i => d q (e q i)) (z q) := the_inverse_weight_reads_exactly_the_same_two_native_rows.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheInverseWeightReadsExactlyTheSameTwoNativeRows
