import KnotHolonomy.ContractRevision20261029.ActualOrdinaryReferenceGreen
import KnotHolonomy.ContractRevision20261029.ActualOrdinaryDualRowTests
import KnotHolonomy.ContractRevision20261029.ActualOrdinaryRowTestModels

/-! The original metric jet pairing is the positive-density ordinary
pairing and the density-normalized physical row tests read precisely the
SAME ordinary Coulomb row. This is pointwise tensor algebra; it imposes
no smoothness or equation on the tested tensor. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators Matrix InnerProductSpace

namespace KnotHolonomy.ContractRevision20261029.ActualOrdinaryMetricPrimal
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeMetricCoordinates NativeFixedChartTensorAssembly NativeModelTensorCoefficients
open NativeAdjointChartIsometry NativeTensorTraceLast
open KnotHolonomy.ContractRevision20261029
open ActualOrdinaryChartCoefficients ActualOrdinaryIntrinsicPairing ActualOrdinaryPhysicalFourRows
open ActualOrdinaryFourRowReadout ActualOrdinaryDualRowTests ActualOrdinaryRowTestModels
open ActualOrdinaryRankTwoGreen ActualOrdinaryRankTwoIntegration ActualOrdinaryScalarGreen ActualOrdinaryReferenceGreen
open ActualScalarTestCovariantReadout ActualNormalIntrinsicReadout ActualFrozenTwoTensorTrace

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega)
local instance : FiberBundle AdjointModel (Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ AdjointModel (Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ AdjointModel (Fiber S.bundle) (𝓡 4) := S.adjoint.smoothBundle

theorem actualMetricTensor_pairing_ordinary {p : ℕ}
    (q : ASDGeometry.Complement S.completion) (z : Model 4)
    (hz : z ∈ chartDomain AdjointModel (V := Fiber S.bundle) q)
    (T U : CovariantTensor S.bundle p) :
    let x := (extChartAt (𝓡 4) q).symm z
    (∑ index : Fin p → Fin 4,
      inner ℝ (T x (fun j => metricFrame S.metricData.metric x (index j)))
        (U x (fun j => metricFrame S.metricData.metric x (index j)))) =
      ∑ i : Fin p → Fin 4, ∑ k : Fin p → Fin 4,
        (∏ j : Fin p, ordinaryInverseMetric S.metricData.metric q z (i j) (k j)) *
          inner ℝ (ordinaryTensorCoefficient S q T i z) (ordinaryTensorCoefficient S q U k z) := by
  dsimp only
  rw [actualMetricFrame_tensor_pairing_in_basis S.metricData.metric _
    (actualFixedChartTangentBasis q z hz.1)]
  simp only [actualFixedChartTangentBasis_gram,actualFixedChartTangentBasis_apply]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro k _
  congr 1
  rw [ordinaryTensorCoefficient_isometry S q T i z hz,
    ordinaryTensorCoefficient_isometry S q U k z hz,LinearIsometryEquiv.inner_map_map]

theorem actualMetricTwo_pairing_ordinary
    (q : ASDGeometry.Complement S.completion) (z : Model 4)
    (hz : z ∈ chartDomain AdjointModel (V := Fiber S.bundle) q)
    (T U : CovariantTensor S.bundle 2) :
    let x := (extChartAt (𝓡 4) q).symm z
    let e := metricFrame S.metricData.metric x
    let H := ordinaryInverseMetric S.metricData.metric q z
    (∑ i : Fin 4, ∑ j : Fin 4, inner ℝ (T x ![e i,e j]) (U x ![e i,e j])) =
      ∑ a : Fin 4, ∑ c : Fin 4, ∑ b : Fin 4, ∑ d : Fin 4,
        (H a c * H b d) * inner ℝ (ordinaryTensorCoefficient S q T ![a,b] z)
          (ordinaryTensorCoefficient S q U ![c,d] z) := by
  have he (i j : Fin 4) :
      (fun k : Fin 2 => metricFrame S.metricData.metric ((extChartAt (𝓡 4) q).symm z) (![i,j] k)) =
      ![metricFrame S.metricData.metric ((extChartAt (𝓡 4) q).symm z) i,
        metricFrame S.metricData.metric ((extChartAt (𝓡 4) q).symm z) j] := by
    funext k
    fin_cases k <;> rfl
  have hp := actualMetricTensor_pairing_ordinary S q z hz T U
  simp only [actualSum_finTwo,Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,he] at hp
  dsimp only
  rw [hp]
  apply Finset.sum_congr rfl
  intro a _
  exact Finset.sum_comm

def actualOrdinaryWeightedJetPairing (q : ASDGeometry.Complement S.completion)
    (z : Model 4) (D : Fin 4 → Fin 4 → AdjointModel) (f : AdjointModel)
    (F : Fin 4 → Fin 4 → AdjointModel) : ℝ :=
  ordinaryVolumeDensity S.metricData.metric q z *
    ((∑ a : Fin 4, ∑ b : Fin 4, ordinaryInverseMetric S.metricData.metric q z a b * inner ℝ (D a b) f) +
      2 * ∑ a : Fin 4, ∑ c : Fin 4, ∑ b : Fin 4, ∑ d : Fin 4,
        (ordinaryInverseMetric S.metricData.metric q z a c * ordinaryInverseMetric S.metricData.metric q z b d) *
          inner ℝ (D a b) (F c d))

theorem actualPhysicalJet_pairing_ordinary
    (q : ASDGeometry.Complement S.completion) (z : Model 4)
    (hz : z ∈ chartDomain AdjointModel (V := Fiber S.bundle) q)
    (T : CovariantTensor S.bundle 2) (f : Section S.bundle) (F : ASDClosedGraph.TwoForm S.bundle) :
    let x := (extChartAt (𝓡 4) q).symm z
    let e := metricFrame S.metricData.metric x
    ordinaryVolumeDensity S.metricData.metric q z *
      (inner ℝ (∑ i : Fin 4, T x ![e i,e i]) (f x) +
        2 * ∑ i : Fin 4, ∑ j : Fin 4, inner ℝ (T x ![e i,e j]) (F x ![e i,e j])) =
      actualOrdinaryWeightedJetPairing S q z
        (fun a b => ordinaryTensorCoefficient S q T ![a,b] z)
        (ordinaryTensorCoefficient S q (actualSectionZeroTensor S.bundle f) Fin.elim0 z)
        (fun c d => ordinaryTensorCoefficient S q (fun x => (F x).toContinuousMultilinearMap) ![c,d] z) := by
  let x := (extChartAt (𝓡 4) q).symm z
  let I := chartIsometry S.bundle S.adjoint q x hz.2
  have hs : inner ℝ (∑ i : Fin 4, T x ![metricFrame S.metricData.metric x i,metricFrame S.metricData.metric x i]) (f x) =
      ∑ a : Fin 4, ∑ b : Fin 4, ordinaryInverseMetric S.metricData.metric q z a b *
        inner ℝ (ordinaryTensorCoefficient S q T ![a,b] z)
          (ordinaryTensorCoefficient S q (actualSectionZeroTensor S.bundle f) Fin.elim0 z) := by
    rw [← I.inner_map_map]
    rw [actualPhysicalTrace_ordinary S q z hz T]
    rw [ordinaryTensorCoefficient_isometry S q (actualSectionZeroTensor S.bundle f) Fin.elim0 z hz]
    simp only [actualSectionZeroTensor_apply,sum_inner,real_inner_smul_left]
    rfl
  have ht := actualMetricTwo_pairing_ordinary S q z hz T (fun x => (F x).toContinuousMultilinearMap)
  dsimp only at ht
  simp only [ContinuousAlternatingMap.coe_toContinuousMultilinearMap] at ht
  dsimp only
  rw [hs,ht]
  rfl

theorem actualOrdinaryWeightedJet_normalized_row
    (q : ASDGeometry.Complement S.completion) (z0 z : Model 4)
    (hz : z ∈ chartDomain AdjointModel (V := Fiber S.bundle) q)
    (T : CovariantTensor S.bundle 2) (f : Section S.bundle) (F : ASDClosedGraph.TwoForm S.bundle)
    (r : Fin 4) (psi : Model 4 → AdjointModel)
    (hf : f ((extChartAt (𝓡 4) q).symm z) =
      actualOrdinaryRowScalarTest S q z hz r (actualOrdinaryDensityNormalizedTest S q psi z))
    (hF : F ((extChartAt (𝓡 4) q).symm z) =
      actualOrdinaryRowTwoTest S q z0 z hz r (actualOrdinaryDensityNormalizedTest S q psi z)) :
    actualOrdinaryWeightedJetPairing S q z
      (fun a b => ordinaryTensorCoefficient S q T ![a,b] z)
      (ordinaryTensorCoefficient S q (actualSectionZeroTensor S.bundle f) Fin.elim0 z)
      (fun c d => ordinaryTensorCoefficient S q (fun x => (F x).toContinuousMultilinearMap) ![c,d] z) =
      inner ℝ (ordinaryFourJetReadout S.completion S.metricData.metric q z0 z
        (fun a b => ordinaryTensorCoefficient S q T ![a,b] z) r) (psi z) := by
  rw [← actualPhysicalJet_pairing_ordinary S q z hz T f F]
  rw [hf,hF,actualOrdinaryRowTest_jet_pairing S q z0 z hz T r]
  unfold actualOrdinaryDensityNormalizedTest
  rw [real_inner_smul_right,← mul_assoc,mul_inv_cancel₀,one_mul]
  exact (Real.sqrt_pos.mpr (actualChartMetric_det_pos S.metricData.metric q z hz.1)).ne'

theorem exists_ordinaryTwoTensor_coefficients
    (q : ASDGeometry.Complement S.completion) (z : Model 4)
    (hz : z ∈ chartDomain AdjointModel (V := Fiber S.bundle) q) (D : Fin 4 → Fin 4 → AdjointModel) :
    ∃ T : CovariantTensor S.bundle 2, ∀ a b, ordinaryTensorCoefficient S q T ![a,b] z = D a b := by
  let M := actualModelTensorFromCoefficients (fun index : Fin 2 → Fin 4 => D (index 0) (index 1))
  let T := nativeFixedChartTensorAssembly AdjointModel (V := Fiber S.bundle) q (fun _ => M)
  refine ⟨T,?_⟩
  intro a b
  change nativeFixedChartModelTensor AdjointModel q T ((extChartAt (𝓡 4) q).symm z)
    (fun j => EuclideanSpace.basisFun (Fin 4) ℝ (![a,b] j)) = D a b
  rw [nativeFixedChartTensorAssembly_model AdjointModel q (fun _ => M) _
    (nativeTensorChartBase_inverse_mem AdjointModel q z hz)]
  exact actualModelTensorFromCoefficients_basis _ ![a,b]

theorem actualOrdinaryWeightedJet_normalized_any_array
    (q : ASDGeometry.Complement S.completion) (z0 z : Model 4)
    (hz : z ∈ chartDomain AdjointModel (V := Fiber S.bundle) q)
    (D : Fin 4 → Fin 4 → AdjointModel) (f : Section S.bundle) (F : ASDClosedGraph.TwoForm S.bundle)
    (r : Fin 4) (psi : Model 4 → AdjointModel)
    (hf : f ((extChartAt (𝓡 4) q).symm z) =
      actualOrdinaryRowScalarTest S q z hz r (actualOrdinaryDensityNormalizedTest S q psi z))
    (hF : F ((extChartAt (𝓡 4) q).symm z) =
      actualOrdinaryRowTwoTest S q z0 z hz r (actualOrdinaryDensityNormalizedTest S q psi z)) :
    actualOrdinaryWeightedJetPairing S q z D
      (ordinaryTensorCoefficient S q (actualSectionZeroTensor S.bundle f) Fin.elim0 z)
      (fun c d => ordinaryTensorCoefficient S q (fun x => (F x).toContinuousMultilinearMap) ![c,d] z) =
      inner ℝ (ordinaryFourJetReadout S.completion S.metricData.metric q z0 z D r) (psi z) := by
  obtain ⟨T,hT⟩ := exists_ordinaryTwoTensor_coefficients S q z hz D
  simpa only [hT] using actualOrdinaryWeightedJet_normalized_row S q z0 z hz T f F r psi hf hF

theorem actualOrdinaryWeightedPrimal_eq_jet
    (q : ASDGeometry.Complement S.completion) (u : Fin 4 → Model 4 → AdjointModel)
    (f : Model 4 → AdjointModel) (F : Fin 4 → Fin 4 → Model 4 → AdjointModel) (z : Model 4) :
    actualOrdinaryWeightedPrimal S q u f F z = actualOrdinaryWeightedJetPairing S q z
      (fun a b => ordinaryOneDerivative S.metricData.metric q
        (ActualOrdinaryReferenceCoefficients.actualOrdinaryReferenceCoefficients S q) u a b z)
      (f z) (fun c d => F c d z) := by
  unfold actualOrdinaryWeightedPrimal actualOrdinaryWeightedJetPairing
    ordinaryScalarFirstPairing ordinaryRankTwoFirstPairing
  ring

#print axioms actualPhysicalJet_pairing_ordinary
#print axioms actualOrdinaryWeightedJet_normalized_any_array
#print axioms actualOrdinaryWeightedPrimal_eq_jet
end KnotHolonomy.ContractRevision20261029.ActualOrdinaryMetricPrimal
end
