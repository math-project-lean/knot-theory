import KnotHolonomy.ContractRevision20261030.ActualSelfDualGramRows
import KnotHolonomy.ContractRevision20261029.ActualOrdinaryDualRowTests
import KnotHolonomy.ContractRevision20261029.ActualOrdinaryPhysicalTensorInverse

/-!
SOURCE_ONLY: not elaborated or kernel checked.

The ordinary counterpart needed for the actual compact-middle
annihilator. The same physical scalar/SD target is reconstructed in
the existing fixed ordinary dual row tests. The frozen frame need not
be orthonormal away from its center: its actual inverse Gram is kept.
This is pointwise algebra only; it assumes no rough weak equation.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators Matrix InnerProductSpace

namespace KnotHolonomy.ContractRevision20261030.ActualOrdinaryTargetDualRows
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020 NativeCovariantCalculus NativeAdjointChartIsometry
open KnotHolonomy.ContractRevision20261021.ActualNormalPrincipalReadout
open KnotHolonomy.ContractRevision20261029
open ActualOrdinaryPhysicalFourRows ActualOrdinaryDualRowTests ActualOrdinaryPhysicalTensorInverse
open ActualOrdinaryFourRowReadout ActualSelfDualMetricDualPairing
open ActualOrdinaryChartCoefficients
open KnotHolonomy.ContractRevision20261030.ActualSelfDualGramRows

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega)
local instance : FiberBundle AdjointModel (Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ AdjointModel (Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ AdjointModel (Fiber S.bundle) (𝓡 4) := S.adjoint.smoothBundle

def actualOrdinaryTargetDualCoordinates
    (q : ASDGeometry.Complement S.completion) (z0 : Model 4)
    (hz0 : z0 ∈ (extChartAt (𝓡 4) q).target) (z : Model 4)
    (hz : z ∈ chartDomain AdjointModel (V := Fiber S.bundle) q)
    (p0 : Fiber S.bundle ((extChartAt (𝓡 4) q).symm z))
    (F : TangentSpace (𝓡 4) ((extChartAt (𝓡 4) q).symm z) [⋀^Fin 2]→L[ℝ]
      Fiber S.bundle ((extChartAt (𝓡 4) q).symm z)) : Fin 4 → AdjointModel :=
  Fin.cases (-(chartIsometry S.bundle S.adjoint q _ hz.2 p0)) (fun i =>
    chartIsometry S.bundle S.adjoint q _ hz.2
      (actualSelfDualGramRowCoefficient S.completion S.metricData.metric
        ((extChartAt (𝓡 4) q).symm z)
        (actualOrdinaryFrozenPhysicalBasis S q z0 hz0 z hz.1) F i))

theorem actualOrdinaryTargetDualCoordinates_scalar
    (q : ASDGeometry.Complement S.completion) (z0 : Model 4)
    (hz0 : z0 ∈ (extChartAt (𝓡 4) q).target) (z : Model 4)
    (hz : z ∈ chartDomain AdjointModel (V := Fiber S.bundle) q)
    (p0 : Fiber S.bundle ((extChartAt (𝓡 4) q).symm z))
    (F : TangentSpace (𝓡 4) ((extChartAt (𝓡 4) q).symm z) [⋀^Fin 2]→L[ℝ]
      Fiber S.bundle ((extChartAt (𝓡 4) q).symm z)) :
    (∑ r : Fin 4, actualOrdinaryRowScalarTest S q z hz r
      (actualOrdinaryTargetDualCoordinates S q z0 hz0 z hz p0 F r)) = p0 := by
  rw [Fin.sum_univ_succ]
  simp only [actualOrdinaryRowScalarTest,actualOrdinaryTargetDualCoordinates,
    Fin.cases_zero,Fin.cases_succ,Finset.sum_const_zero,add_zero,
    map_neg,neg_neg,LinearIsometryEquiv.symm_apply_apply]

theorem actualOrdinaryTargetDualCoordinates_two
    (q : ASDGeometry.Complement S.completion) (z0 : Model 4)
    (hz0 : z0 ∈ (extChartAt (𝓡 4) q).target) (z : Model 4)
    (hz : z ∈ chartDomain AdjointModel (V := Fiber S.bundle) q)
    (p0 : Fiber S.bundle ((extChartAt (𝓡 4) q).symm z))
    (F : TangentSpace (𝓡 4) ((extChartAt (𝓡 4) q).symm z) [⋀^Fin 2]→L[ℝ]
      Fiber S.bundle ((extChartAt (𝓡 4) q).symm z))
    (hF : ASDGeometry.hodgeAt S.completion S.metricData.metric
      ((extChartAt (𝓡 4) q).symm z) F = F) :
    (∑ r : Fin 4, actualOrdinaryRowTwoTest S q z0 z hz r
      (actualOrdinaryTargetDualCoordinates S q z0 hz0 z hz p0 F r)) = F := by
  let x := (extChartAt (𝓡 4) q).symm z
  let b := actualOrdinaryFrozenPhysicalBasis S q z0 hz0 z hz.1
  have he (i : Fin 3) : actualOrdinaryRowTwoTest S q z0 z hz i.succ
      (actualOrdinaryTargetDualCoordinates S q z0 hz0 z hz p0 F i.succ) =
      actualSelfDualMetricDualWedge S.completion S.metricData.metric x (b 0) (b i.succ)
        (actualSelfDualGramRowCoefficient S.completion S.metricData.metric x b F i) := by
    simp only [actualOrdinaryRowTwoTest,actualOrdinaryTargetDualCoordinates,Fin.cases_succ,
      LinearIsometryEquiv.symm_apply_apply]
    fin_cases i <;>
      simp only [b,actualOrdinaryFrozenPhysicalBasis_apply,fourRowLowIndex,
        ASDGeometry.pairFirst,ASDGeometry.pairSecond] <;> rfl
  rw [Fin.sum_univ_succ]
  simp only [actualOrdinaryRowTwoTest,Fin.cases_zero,zero_add]
  change (∑ i : Fin 3, actualOrdinaryRowTwoTest S q z0 z hz i.succ
    (actualOrdinaryTargetDualCoordinates S q z0 hz0 z hz p0 F i.succ)) = F
  simp_rw [he]
  exact actualSelfDual_gramRow_reconstruct S.completion S.metricData.metric x b F hF

/-- Same physical ordered pair, including its exact factor two and
negative trace row, is now in the original ordinary four coordinates. -/
theorem actualOrdinaryTargetDualCoordinates_jet_pairing
    (q : ASDGeometry.Complement S.completion) (z0 : Model 4)
    (hz0 : z0 ∈ (extChartAt (𝓡 4) q).target) (z : Model 4)
    (hz : z ∈ chartDomain AdjointModel (V := Fiber S.bundle) q)
    (T : CovariantTensor S.bundle 2)
    (p0 : Fiber S.bundle ((extChartAt (𝓡 4) q).symm z))
    (F : TangentSpace (𝓡 4) ((extChartAt (𝓡 4) q).symm z) [⋀^Fin 2]→L[ℝ]
      Fiber S.bundle ((extChartAt (𝓡 4) q).symm z))
    (hF : ASDGeometry.hodgeAt S.completion S.metricData.metric
      ((extChartAt (𝓡 4) q).symm z) F = F) :
    let x := (extChartAt (𝓡 4) q).symm z
    let e := metricFrame S.metricData.metric x
    inner ℝ (∑ i : Fin 4, T x ![e i,e i]) p0 +
      2 * (∑ i : Fin 4, ∑ j : Fin 4, inner ℝ (T x ![e i,e j]) (F ![e i,e j])) =
      ∑ r : Fin 4, inner ℝ
        (ordinaryFourJetReadout S.completion S.metricData.metric q z0 z
          (fun a b => ordinaryTensorCoefficient S q T ![a,b] z) r)
        (actualOrdinaryTargetDualCoordinates S q z0 hz0 z hz p0 F r) := by
  let x := (extChartAt (𝓡 4) q).symm z
  let e := metricFrame S.metricData.metric x
  let v := actualOrdinaryTargetDualCoordinates S q z0 hz0 z hz p0 F
  let Z0 := fun r => actualOrdinaryRowScalarTest S q z hz r (v r)
  let Z2 := fun r => actualOrdinaryRowTwoTest S q z0 z hz r (v r)
  have h0 : (∑ r : Fin 4, Z0 r) = p0 :=
    actualOrdinaryTargetDualCoordinates_scalar S q z0 hz0 z hz p0 F
  have h2 : (∑ r : Fin 4, Z2 r) = F :=
    actualOrdinaryTargetDualCoordinates_two S q z0 hz0 z hz p0 F hF
  have hs : inner ℝ (∑ i : Fin 4, T x ![e i,e i]) p0 =
      ∑ r : Fin 4, inner ℝ (∑ i : Fin 4, T x ![e i,e i]) (Z0 r) := by
    rw [←h0,inner_sum]
  have ht : (∑ i : Fin 4, ∑ j : Fin 4, inner ℝ (T x ![e i,e j]) (F ![e i,e j])) =
      ∑ r : Fin 4, ∑ i : Fin 4, ∑ j : Fin 4,
        inner ℝ (T x ![e i,e j]) (Z2 r ![e i,e j]) := by
    rw [←h2]
    simp only [ContinuousAlternatingMap.sum_apply,inner_sum]
    calc
      _ = ∑ i : Fin 4, ∑ r : Fin 4, ∑ j : Fin 4,
          inner ℝ (T x ![e i,e j]) (Z2 r ![e i,e j]) := by
        apply Finset.sum_congr rfl
        intro i _
        exact Finset.sum_comm
      _ = _ := Finset.sum_comm
  dsimp only
  rw [hs,ht,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro r _
  exact actualOrdinaryRowTest_jet_pairing S q z0 z hz T r (v r)

#print axioms actualOrdinaryTargetDualCoordinates_scalar
#print axioms actualOrdinaryTargetDualCoordinates_two
#print axioms actualOrdinaryTargetDualCoordinates_jet_pairing
end KnotHolonomy.ContractRevision20261030.ActualOrdinaryTargetDualRows
end
