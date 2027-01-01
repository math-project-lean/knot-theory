import KnotHolonomy.ContractRevision20261030.ActualSelfDualGramRows
import KnotHolonomy.ContractRevision20261029.ActualNormalDualRowTests
import KnotHolonomy.ContractRevision20261029.ActualNormalPhysicalTensorInverse

/-!
SOURCE_ONLY: not elaborated or kernel checked.

The actual genuine scalar/self-dual target is expanded in the original
four normal dual row tests. The explicit inverse Gram coefficients keep
the fixed frozen frame valid away from its freezing point. Their pairing
with the original arbitrary rank-two tensor is exactly the original
Coulomb four-row pairing, including the negative scalar sign and doubled
self-dual output. No physical frame is silently made orthonormal.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators Matrix InnerProductSpace

namespace KnotHolonomy.ContractRevision20261030.ActualNormalTargetDualRows
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261020.NativeCanonicalNormalTensor
open KnotHolonomy.ContractRevision20261021.ActualNormalPrincipalReadout
open KnotHolonomy.ContractRevision20261029.ActualNormalPhysicalFourRowDictionary
open KnotHolonomy.ContractRevision20261029.ActualNormalPhysicalTensorInverse
open KnotHolonomy.ContractRevision20261029.ActualNormalDualRowTests
open KnotHolonomy.ContractRevision20261029.ActualNormalCoulombCoefficients
open KnotHolonomy.ContractRevision20261029.ActualSelfDualMetricDualPairing
open KnotHolonomy.ContractRevision20261030.ActualSelfDualGramRows

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)

def actualNormalTargetDualCoordinates
    (s : Completion.Surface disk) (z0 : Model 4)
    (hz0 : z0 ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    (p0 : Fiber S.bundle (coverPoint nu (S.atlas.charts s).chart z))
    (F : TangentSpace (𝓡 4) (coverPoint nu (S.atlas.charts s).chart z) [⋀^Fin 2]→L[ℝ]
      Fiber S.bundle (coverPoint nu (S.atlas.charts s).chart z)) : Fin 4 → AdjointModel :=
  Fin.cases (-((S.atlas.charts s).fiberIsometry z p0)) (fun i =>
    (S.atlas.charts s).fiberIsometry z
      (actualSelfDualGramRowCoefficient S.completion S.metricData.metric
        (coverPoint nu (S.atlas.charts s).chart z)
        (actualNormalFrozenPhysicalBasis S hS s z0 hz0 z) F i))

theorem actualNormalTargetDualCoordinates_scalar
    (s : Completion.Surface disk) (z0 : Model 4)
    (hz0 : z0 ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    (p0 : Fiber S.bundle (coverPoint nu (S.atlas.charts s).chart z))
    (F : TangentSpace (𝓡 4) (coverPoint nu (S.atlas.charts s).chart z) [⋀^Fin 2]→L[ℝ]
      Fiber S.bundle (coverPoint nu (S.atlas.charts s).chart z)) :
    (∑ r : Fin 4, actualNormalRowScalarTest S s z r
      (actualNormalTargetDualCoordinates S hS s z0 hz0 z p0 F r)) = p0 := by
  simp [actualNormalRowScalarTest,actualNormalTargetDualCoordinates,Fin.sum_univ_succ]

theorem actualNormalTargetDualCoordinates_two
    (s : Completion.Surface disk) (z0 : Model 4)
    (hz0 : z0 ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    (p0 : Fiber S.bundle (coverPoint nu (S.atlas.charts s).chart z))
    (F : TangentSpace (𝓡 4) (coverPoint nu (S.atlas.charts s).chart z) [⋀^Fin 2]→L[ℝ]
      Fiber S.bundle (coverPoint nu (S.atlas.charts s).chart z))
    (hF : ASDGeometry.hodgeAt S.completion S.metricData.metric
      (coverPoint nu (S.atlas.charts s).chart z) F = F) :
    (∑ r : Fin 4, actualNormalRowTwoTest S s z0 z r
      (actualNormalTargetDualCoordinates S hS s z0 hz0 z p0 F r)) = F := by
  let q := coverPoint nu (S.atlas.charts s).chart z
  let b := actualNormalFrozenPhysicalBasis S hS s z0 hz0 z
  have he (i : Fin 3) : actualNormalRowTwoTest S s z0 z i.succ
      (actualNormalTargetDualCoordinates S hS s z0 hz0 z p0 F i.succ) =
      actualSelfDualMetricDualWedge S.completion S.metricData.metric q (b 0) (b i.succ)
        (actualSelfDualGramRowCoefficient S.completion S.metricData.metric q b F i) := by
    simp only [actualNormalRowTwoTest,actualNormalTargetDualCoordinates,Fin.cases_succ,
      LinearIsometryEquiv.symm_apply_apply]
    fin_cases i <;>
      simp only [b,actualNormalFrozenPhysicalBasis_apply,fourRowLowIndex,
        ASDGeometry.pairFirst,ASDGeometry.pairSecond] <;> rfl
  rw [Fin.sum_univ_succ]
  simp only [actualNormalRowTwoTest,Fin.cases_zero,zero_add]
  change (∑ i : Fin 3, actualNormalRowTwoTest S s z0 z i.succ
    (actualNormalTargetDualCoordinates S hS s z0 hz0 z p0 F i.succ)) = F
  simp_rw [he]
  exact actualSelfDual_gramRow_reconstruct S.completion S.metricData.metric q b F hF

/-- Literal physical target pairing equals the actual normal row pairing.
This is the algebraic input to the transpose weak flux, for the same T. -/
theorem actualNormalTargetDualCoordinates_jet_pairing
    (s : Completion.Surface disk) (z0 : Model 4)
    (hz0 : z0 ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (T : CovariantTensor S.bundle 2)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    (p0 : Fiber S.bundle (coverPoint nu (S.atlas.charts s).chart z))
    (F : TangentSpace (𝓡 4) (coverPoint nu (S.atlas.charts s).chart z) [⋀^Fin 2]→L[ℝ]
      Fiber S.bundle (coverPoint nu (S.atlas.charts s).chart z))
    (hF : ASDGeometry.hodgeAt S.completion S.metricData.metric
      (coverPoint nu (S.atlas.charts s).chart z) F = F) :
    let q := coverPoint nu (S.atlas.charts s).chart z
    let e := metricFrame S.metricData.metric q
    inner ℝ (∑ i : Fin 4, T q ![e i,e i]) p0 +
      2 * (∑ i : Fin 4, ∑ j : Fin 4, inner ℝ (T q ![e i,e j]) (F ![e i,e j])) =
      ∑ r : Fin 4, inner ℝ
        (actualCoulombTargetSign r •
          normalFourJetReadout S s z0 z.val (normalFrozenTensorArray S s z0 T z.val) r)
        (actualNormalTargetDualCoordinates S hS s z0 hz0 z p0 F r) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  let q := coverPoint nu (S.atlas.charts s).chart z
  let e := metricFrame S.metricData.metric q
  let v := actualNormalTargetDualCoordinates S hS s z0 hz0 z p0 F
  let Z0 := fun r => actualNormalRowScalarTest S s z r (v r)
  let Z2 := fun r => actualNormalRowTwoTest S s z0 z r (v r)
  have h0 : (∑ r : Fin 4, Z0 r) = p0 :=
    actualNormalTargetDualCoordinates_scalar S hS s z0 hz0 z p0 F
  have h2 : (∑ r : Fin 4, Z2 r) = F :=
    actualNormalTargetDualCoordinates_two S hS s z0 hz0 z p0 F hF
  have hs : inner ℝ (∑ i : Fin 4, T q ![e i,e i]) p0 =
      ∑ r : Fin 4, inner ℝ (∑ i : Fin 4, T q ![e i,e i]) (Z0 r) := by
    rw [←h0,inner_sum]
  have ht : (∑ i : Fin 4, ∑ j : Fin 4, inner ℝ (T q ![e i,e j]) (F ![e i,e j])) =
      ∑ r : Fin 4, ∑ i : Fin 4, ∑ j : Fin 4,
        inner ℝ (T q ![e i,e j]) (Z2 r ![e i,e j]) := by
    rw [←h2]
    simp only [ContinuousAlternatingMap.sum_apply,inner_sum]
    calc
      _ = ∑ i : Fin 4, ∑ r : Fin 4, ∑ j : Fin 4,
          inner ℝ (T q ![e i,e j]) (Z2 r ![e i,e j]) := by
        apply Finset.sum_congr rfl
        intro i _
        exact Finset.sum_comm
      _ = _ := Finset.sum_comm
  dsimp only
  rw [hs,ht,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro r _
  exact actualNormalRowTest_jet_pairing S hS s z0 hz0 T z r (v r)

#print axioms actualNormalTargetDualCoordinates_scalar
#print axioms actualNormalTargetDualCoordinates_two
#print axioms actualNormalTargetDualCoordinates_jet_pairing
end KnotHolonomy.ContractRevision20261030.ActualNormalTargetDualRows
end
