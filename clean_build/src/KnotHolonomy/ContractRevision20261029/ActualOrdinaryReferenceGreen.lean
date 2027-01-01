import KnotHolonomy.ContractRevision20261029.ActualOrdinaryNativeCovariant

set_option synthInstance.maxHeartbeats 1000000

/-! Compact Green for the SAME original ordinary reference connection.
Its smoothness and metric compatibility are supplied internally from S.
The scalar sign and doubled ordered two-form pairing are preserved. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold BigOperators InnerProductSpace

namespace KnotHolonomy.ContractRevision20261029.ActualOrdinaryReferenceGreen
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261029
open ActualOrdinaryChartCoefficients ActualOrdinaryReferenceCoefficients ActualOrdinaryNativeCovariant
open ActualOrdinaryRankTwoGreen ActualOrdinaryRankTwoIntegration ActualOrdinaryScalarGreen

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega)
local instance : FiberBundle AdjointModel (Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ AdjointModel (Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ AdjointModel (Fiber S.bundle) (𝓡 4) := S.adjoint.smoothBundle

theorem actualOrdinaryNativeZero_coefficient
    (q : ASDGeometry.Complement S.completion) (T : CovariantTensor S.bundle 0)
    (hT : letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
      SmoothTensor AdjointModel T)
    (a : Fin 4) (z : Model 4)
    (hz : letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
      z ∈ chartDomain AdjointModel (V := Fiber S.bundle) q) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    ordinaryTensorCoefficient S q
        (nativeCovariantTensor AdjointModel S.metricData.metric S.nativeAdjoint.val T hT)
        (fun _ => a) z =
      ordinaryScalarDerivative (actualOrdinaryReferenceCoefficients S q)
        (ordinaryTensorCoefficient S q T Fin.elim0) a z := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  have hidx : (Fin.cases a Fin.elim0 : Fin 1 → Fin 4) = (fun _ => a) := by
    funext j
    fin_cases j
    rfl
  simpa only [hidx,Finset.univ_eq_empty,Finset.sum_empty,sub_zero,ordinaryScalarDerivative] using
    actualOrdinaryNativeCovariant_coefficient S q T hT a Fin.elim0 z hz

def actualOrdinaryWeightedPrimal
    (q : ASDGeometry.Complement S.completion)
    (u : Fin 4 → Model 4 → AdjointModel) (f : Model 4 → AdjointModel)
    (F : Fin 4 → Fin 4 → Model 4 → AdjointModel) (z : Model 4) : ℝ := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  exact ordinaryScalarFirstPairing S.metricData.metric q (actualOrdinaryReferenceCoefficients S q) u f z +
    2 * ordinaryRankTwoFirstPairing S.metricData.metric q (actualOrdinaryReferenceCoefficients S q) u F z

def actualOrdinaryWeightedTranspose
    (q : ASDGeometry.Complement S.completion)
    (u : Fin 4 → Model 4 → AdjointModel) (f : Model 4 → AdjointModel)
    (F : Fin 4 → Fin 4 → Model 4 → AdjointModel) (z : Model 4) : ℝ := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  exact -(ordinaryScalarSecondPairing S.metricData.metric q (actualOrdinaryReferenceCoefficients S q) u f z +
    2 * ordinaryRankTwoSecondPairing S.metricData.metric q (actualOrdinaryReferenceCoefficients S q) u F z)

theorem actualOrdinaryReferenceGreen_compact_integral
    (q : ASDGeometry.Complement S.completion) (P : Set (Model 4)) (hP : IsCompact P)
    (hPQ : letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
      P ⊆ chartDomain AdjointModel (V := Fiber S.bundle) q)
    (u : Fin 4 → Model 4 → AdjointModel) (f : Model 4 → AdjointModel)
    (F : Fin 4 → Fin 4 → Model 4 → AdjointModel)
    (hu : ∀ b, ContDiff ℝ ∞ (u b)) (hf : ContDiff ℝ ∞ f)
    (hF : ∀ c d, ContDiff ℝ ∞ (F c d))
    (hfs : tsupport f ⊆ P) (hFs : ∀ c d, tsupport (F c d) ⊆ P) :
    IntegrableOn (actualOrdinaryWeightedTranspose S q u f F) P ∧
      IntegrableOn (actualOrdinaryWeightedPrimal S q u f F) P ∧
      (∫ z in P, actualOrdinaryWeightedTranspose S q u f F z) =
        ∫ z in P, actualOrdinaryWeightedPrimal S q u f F z := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  have hB := (actualOrdinaryReferenceCoefficients_contDiffOn S q).continuousOn.mono hPQ
  have hskew (z : Model 4) (hz : z ∈ P) (x y : AdjointModel) (w : Model 4) :=
    actualOrdinaryReferenceCoefficients_skew S q z (hPQ hz) w x y
  have htarget : P ⊆ (extChartAt (𝓡 4) q).target := fun z hz => (hPQ hz).1
  have hs := ordinaryScalarGreen_compact_integral S.metricData.metric q
    (actualOrdinaryReferenceCoefficients S q) P hP htarget hB hskew u f hu hf hfs
  have ht := ordinaryRankTwoGreen_compact_integral S.metricData.metric q
    (actualOrdinaryReferenceCoefficients S q) P hP htarget hB hskew u F hu hF hFs
  dsimp only [actualOrdinaryWeightedTranspose,actualOrdinaryWeightedPrimal]
  refine ⟨(hs.2.1.add (ht.2.1.const_mul 2)).neg,hs.1.add (ht.1.const_mul 2),?_⟩
  rw [integral_neg,integral_add hs.2.1 (ht.2.1.const_mul 2),integral_const_mul,
    integral_add hs.1 (ht.1.const_mul 2),integral_const_mul,hs.2.2,ht.2.2]
  ring

#print axioms actualOrdinaryNativeZero_coefficient
#print axioms actualOrdinaryReferenceGreen_compact_integral
end KnotHolonomy.ContractRevision20261029.ActualOrdinaryReferenceGreen
end

