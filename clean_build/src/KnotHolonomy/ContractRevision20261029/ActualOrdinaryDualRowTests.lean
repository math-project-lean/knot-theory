import KnotHolonomy.ContractRevision20261029.ActualOrdinaryPhysicalFourRows
import KnotHolonomy.ContractRevision20261029.ActualSelfDualMetricDualJet

/-! Exact dual tests for the original ordinary-chart Coulomb rows.
The original metric dual, half-Hodge projection, negative scalar row
and doubled selfdual rows are retained. No smoothness of the tested
tensor and no orthogonality of the frozen frame at z is assumed. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators Matrix InnerProductSpace

namespace KnotHolonomy.ContractRevision20261029.ActualOrdinaryDualRowTests
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeMetricCoordinates NativeWeakCurvatureConstruction
open NativeAdjointChartIsometry
open KnotHolonomy.ContractRevision20261021.ActualNormalPrincipalReadout
open KnotHolonomy.ContractRevision20261029
open ActualOrdinaryChartCoefficients ActualOrdinaryFourRowReadout ActualOrdinaryPhysicalFourRows
open ActualSelfDualMetricDualPairing ActualSelfDualMetricDualJet

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega)
local instance : FiberBundle AdjointModel (Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ AdjointModel (Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ AdjointModel (Fiber S.bundle) (𝓡 4) := S.adjoint.smoothBundle

def actualOrdinaryRowScalarTest (q : ASDGeometry.Complement S.completion)
    (z : Model 4) (hz : z ∈ chartDomain AdjointModel (V := Fiber S.bundle) q)
    (r : Fin 4) (psi : AdjointModel) : Fiber S.bundle ((extChartAt (𝓡 4) q).symm z) :=
  Fin.cases (-((chartIsometry S.bundle S.adjoint q _ hz.2).symm psi)) (fun _ => 0) r

def actualOrdinaryRowTwoTest (q : ASDGeometry.Complement S.completion)
    (z0 z : Model 4) (hz : z ∈ chartDomain AdjointModel (V := Fiber S.bundle) q)
    (r : Fin 4) (psi : AdjointModel) :
    TangentSpace (𝓡 4) ((extChartAt (𝓡 4) q).symm z) [⋀^Fin 2]→L[ℝ]
      Fiber S.bundle ((extChartAt (𝓡 4) q).symm z) :=
  Fin.cases 0 (fun k => actualSelfDualMetricDualWedge S.completion S.metricData.metric
    ((extChartAt (𝓡 4) q).symm z)
    (ordinaryFrozenPhysicalFrame S q z0 z (ASDGeometry.pairFirst (fourRowLowIndex k)))
    (ordinaryFrozenPhysicalFrame S q z0 z (ASDGeometry.pairSecond (fourRowLowIndex k)))
    ((chartIsometry S.bundle S.adjoint q _ hz.2).symm psi)) r

theorem actualOrdinaryRowTwoTest_isSelfDual (q : ASDGeometry.Complement S.completion)
    (z0 z : Model 4) (hz : z ∈ chartDomain AdjointModel (V := Fiber S.bundle) q)
    (r : Fin 4) (psi : AdjointModel) :
    ASDGeometry.hodgeAt S.completion S.metricData.metric ((extChartAt (𝓡 4) q).symm z)
      (actualOrdinaryRowTwoTest S q z0 z hz r psi) = actualOrdinaryRowTwoTest S q z0 z hz r psi := by
  refine Fin.cases ?_ (fun k => ?_) r
  · simp only [actualOrdinaryRowTwoTest,Fin.cases_zero,nativeHodgeAt_zero]
  · exact actualSelfDualMetricDualWedge_isSelfDual _ _ _ _ _ _

theorem actualOrdinaryRowTest_jet_pairing
    (q : ASDGeometry.Complement S.completion) (z0 z : Model 4)
    (hz : z ∈ chartDomain AdjointModel (V := Fiber S.bundle) q)
    (T : CovariantTensor S.bundle 2) (r : Fin 4) (psi : AdjointModel) :
    let x := (extChartAt (𝓡 4) q).symm z
    let e := metricFrame S.metricData.metric x
    inner ℝ (∑ i : Fin 4, T x ![e i,e i]) (actualOrdinaryRowScalarTest S q z hz r psi) +
      2 * (∑ i : Fin 4, ∑ j : Fin 4, inner ℝ (T x ![e i,e j])
        (actualOrdinaryRowTwoTest S q z0 z hz r psi ![e i,e j])) =
      inner ℝ (ordinaryFourJetReadout S.completion S.metricData.metric q z0 z
        (fun a b => ordinaryTensorCoefficient S q T ![a,b] z) r) psi := by
  let x := (extChartAt (𝓡 4) q).symm z
  let I := chartIsometry S.bundle S.adjoint q x hz.2
  have hI (a : Fiber S.bundle x) : inner ℝ a (I.symm psi) = inner ℝ (I a) psi := by
    simpa only [LinearIsometryEquiv.apply_symm_apply] using (I.inner_map_map a (I.symm psi)).symm
  dsimp only
  refine Fin.cases ?_ (fun k => ?_) r
  · simp only [actualOrdinaryRowScalarTest,actualOrdinaryRowTwoTest,Fin.cases_zero,
      ContinuousAlternatingMap.coe_zero,Pi.zero_apply,inner_zero_right,Finset.sum_const_zero,
      mul_zero,add_zero,inner_neg_right,ordinaryFourJetReadout,inner_neg_left]
    congr 1
    rw [hI]
    exact congrArg (fun v => inner ℝ v psi) (actualPhysicalTrace_ordinary S q z hz T)
  · simp only [actualOrdinaryRowScalarTest,actualOrdinaryRowTwoTest,Fin.cases_succ,
      inner_zero_right,zero_add]
    rw [actualPhysicalJet_metricDualWedge_pairing S T,hI]
    have he := actualPhysicalSelfDual_ordinary_frozen S q z0 z hz
      (fun y => antisymmetricDerivative (S.bundle.Fiber y) (T y)) (fourRowLowIndex k)
    rw [actualPhysicalAlternatingCoefficients_ordinary S q z hz T] at he
    have hk : fourRowLowIndex k = Fin.castLE (by decide : 3 ≤ 6) k := by
      fin_cases k <;> rfl
    simpa only [I,x,ordinaryFourJetReadout,Fin.cases_succ,hk,ContinuousAlternatingMap.smul_apply] using
      congrArg (fun v => inner ℝ v psi) he

def actualOrdinarySourceFourRows (q : ASDGeometry.Complement S.completion)
    (z0 z : Model 4) (hz : z ∈ chartDomain AdjointModel (V := Fiber S.bundle) q)
    (b : Fiber S.bundle ((extChartAt (𝓡 4) q).symm z))
    (B : TangentSpace (𝓡 4) ((extChartAt (𝓡 4) q).symm z) [⋀^Fin 2]→L[ℝ]
      Fiber S.bundle ((extChartAt (𝓡 4) q).symm z)) : Fin 4 → AdjointModel :=
  Fin.cases (-(chartIsometry S.bundle S.adjoint q _ hz.2 b)) (fun k =>
    chartIsometry S.bundle S.adjoint q _ hz.2
      ((2 : ℝ) • B ![ordinaryFrozenPhysicalFrame S q z0 z (ASDGeometry.pairFirst (fourRowLowIndex k)),
        ordinaryFrozenPhysicalFrame S q z0 z (ASDGeometry.pairSecond (fourRowLowIndex k))]))

theorem actualOrdinaryRowTest_source_pairing
    (q : ASDGeometry.Complement S.completion) (z0 z : Model 4)
    (hz : z ∈ chartDomain AdjointModel (V := Fiber S.bundle) q)
    (b : Fiber S.bundle ((extChartAt (𝓡 4) q).symm z))
    (B : TangentSpace (𝓡 4) ((extChartAt (𝓡 4) q).symm z) [⋀^Fin 2]→L[ℝ]
      Fiber S.bundle ((extChartAt (𝓡 4) q).symm z))
    (hB : ASDGeometry.hodgeAt S.completion S.metricData.metric ((extChartAt (𝓡 4) q).symm z) B = B)
    (r : Fin 4) (psi : AdjointModel) :
    inner ℝ b (actualOrdinaryRowScalarTest S q z hz r psi) +
      orderedTwoPairing B (actualOrdinaryRowTwoTest S q z0 z hz r psi)
        (metricFrame S.metricData.metric ((extChartAt (𝓡 4) q).symm z)) =
      inner ℝ (actualOrdinarySourceFourRows S q z0 z hz b B r) psi := by
  let I := chartIsometry S.bundle S.adjoint q ((extChartAt (𝓡 4) q).symm z) hz.2
  have hI (a : Fiber S.bundle ((extChartAt (𝓡 4) q).symm z)) :
      inner ℝ a (I.symm psi) = inner ℝ (I a) psi := by
    simpa only [LinearIsometryEquiv.apply_symm_apply] using (I.inner_map_map a (I.symm psi)).symm
  refine Fin.cases ?_ (fun k => ?_) r
  · simp only [actualOrdinaryRowScalarTest,actualOrdinaryRowTwoTest,actualOrdinarySourceFourRows,
      Fin.cases_zero,orderedTwoPairing,ContinuousAlternatingMap.coe_zero,Pi.zero_apply,inner_zero_right,
      Finset.sum_const_zero,add_zero,inner_neg_right,inner_neg_left]
    exact congrArg Neg.neg (hI b)
  · simp only [actualOrdinaryRowScalarTest,actualOrdinaryRowTwoTest,actualOrdinarySourceFourRows,
      Fin.cases_succ,inner_zero_right,zero_add]
    rw [actualSelfDualMetricDualWedge_pairing S.completion S.metricData.metric _ B hB]
    rw [← real_inner_smul_left]
    exact hI _

#print axioms actualOrdinaryRowTwoTest_isSelfDual
#print axioms actualOrdinaryRowTest_jet_pairing
#print axioms actualOrdinaryRowTest_source_pairing
end KnotHolonomy.ContractRevision20261029.ActualOrdinaryDualRowTests
end
