import I07OriginalPhysicalNativePairing

/-! Direct use of the ORIGINAL weighted native tensor.  The scalar weight is
S.weight, the connection is S.nativeAdjoint and the original reference
background is zero.  These are exactly the reference core conventions.
The formal-adjoint conjugation is tied to this original primal below. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option synthInstance.maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter MeasureTheory
open scoped Topology ContDiff Manifold BigOperators Matrix InnerProductSpace

namespace I07OriginalWeightedPrimal
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeMetricCoordinates NativeFixedChartTensorAssembly
open NativeAdjointChartIsometry NativeTensorTraceLast NativeWeakCurvatureConstruction
open KnotHolonomy.ContractRevision20261021.CoreGraphSequence
open KnotHolonomy.ContractRevision20261029
open ActualOrdinaryChartCoefficients ActualOrdinaryIntrinsicPairing ActualOrdinaryPhysicalFourRows
open ActualOrdinaryRankTwoGreen ActualOrdinaryRankTwoIntegration ActualOrdinaryScalarGreen
open ActualOrdinaryReferenceCoefficients ActualOrdinaryNativeCovariant
open ActualScalarTestCovariantReadout ActualOrdinaryMetricPrimal
open I07OriginalPhysicalAdjoint I07OriginalPhysicalNativePairing

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega)
local instance : FiberBundle AdjointModel (Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ AdjointModel (Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ AdjointModel (Fiber S.bundle) (𝓡 4) := S.adjoint.smoothBundle

/-- Literal original conjugated native tensor, proved using its original
`nativeConjugatedFirstTensor_represents`, not an assumed matrix identity. -/
theorem originalWeightedTensor_value
    {reducible : Bool → Prop} {delta : Bool → ℝ}
    (hphi : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
      S.bundle S.atlas reducible delta S.weight)
    (u : CovariantTensor S.bundle 1)
    (hu : let _ := S.completion.ambientCharts; let _ := S.completion.ambientManifold
      SmoothTensor AdjointModel u)
    (hwu : let _ := S.completion.ambientCharts; let _ := S.completion.ambientManifold
      SmoothTensor AdjointModel (fun y => S.weight y • u y))
    (x : ASDGeometry.Complement S.completion) (X Y : TangentSpace (𝓡 4) x) :
    let _ := S.completion.ambientCharts; let _ := S.completion.ambientManifold
    nativeConjugatedFirstTensor S.bundle S.adjoint S.metricData.metric S.reference S.nativeAdjoint
      (fun _ => 0) u hu S.weight x ![X,Y] =
      (S.weight x)⁻¹ • nativeCovariantTensor AdjointModel S.metricData.metric S.nativeAdjoint.val
        (fun y => S.weight y • u y) hwu x ![X,Y] := by
  let _ := S.completion.ambientCharts; let _ := S.completion.ambientManifold
  have hEnd (r : ℝ) (A : AdjointFiber (S.bundle.Fiber x)) :
      AdjointFiber.toEnd _ (r • A) = r • AdjointFiber.toEnd _ A := by
    exact ((FrobeniusEnd.operatorLinearEquiv (S.bundle.Fiber x)).restrictScalars ℝ).map_smul r A.val
  apply Subtype.ext
  apply (FrobeniusEnd.operatorLinearEquiv (S.bundle.Fiber x)).injective
  change AdjointFiber.toEnd _ (nativeConjugatedFirstTensor S.bundle S.adjoint S.metricData.metric
    S.reference S.nativeAdjoint (fun _ => 0) u hu S.weight x ![X,Y]) =
    AdjointFiber.toEnd _ ((S.weight x)⁻¹ • nativeCovariantTensor AdjointModel S.metricData.metric
      S.nativeAdjoint.val (fun y => S.weight y • u y) hwu x ![X,Y])
  rw [hEnd]
  ext s
  simp only [smul_apply]
  rw [nativeConjugatedFirstTensor_represents S.bundle S.adjoint S.metricData.metric
    S.reference S.nativeAdjoint S.atlas (fun _ => 0) u hu hphi x X Y s]
  congr 1
  simp [ASDLinearization.covariantAction,AdjointFiber.toEnd,nativeCovariantTensor_eq_jetAt_one]

/-- An arbitrary scalar function is passed through the original chart's
actual adjoint-fibre isometry without any alteration of frame or chart. -/
theorem originalCoefficient_smul {p : ℕ}
    (q : ASDGeometry.Complement S.completion)
    (a : ASDGeometry.Complement S.completion → ℝ) (T : CovariantTensor S.bundle p)
    (index : Fin p → Fin 4) (z : Model 4)
    (hz : let _ := S.completion.ambientCharts; let _ := S.completion.ambientManifold
      z ∈ chartDomain AdjointModel (V := Fiber S.bundle) q) :
    let _ := S.completion.ambientCharts; let _ := S.completion.ambientManifold
    ordinaryTensorCoefficient S q (fun x => a x • T x) index z =
      a ((extChartAt (𝓡 4) q).symm z) • ordinaryTensorCoefficient S q T index z := by
  let _ := S.completion.ambientCharts; let _ := S.completion.ambientManifold
  rw [ordinaryTensorCoefficient_isometry S q (fun x => a x • T x) index z hz,
    ordinaryTensorCoefficient_isometry S q T index z hz]
  simp only [smul_apply,map_smul]


/-- The actual scalar plus genuine half-ordered SD target pairing. -/
def genuineNativeTargetPairing (T : CovariantTensor S.bundle 2)
    (f : Section S.bundle) (F : ASDClosedGraph.TwoForm S.bundle)
    (x : ASDGeometry.Complement S.completion) : ℝ :=
  inner ℝ (nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric
    (nativeTensorTraceLast S.metricData.metric T) x)
    (nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric
      (actualSectionZeroTensor S.bundle f) x) +
  (1/2:ℝ) * inner ℝ (nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric
    (nativeTensorSelfDualOutput S.bundle S.metricData.metric T) x)
    (nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric
      (fun y => (F y).toContinuousMultilinearMap) x)

/-- Direct original weighted native output readback.  Its weight is moved to
actual target tests by the physical real pairing, preserving the half-SD norm. -/
theorem originalWeightedNativePairing_inverseTests
    {reducible : Bool → Prop} {delta : Bool → ℝ}
    (hphi : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
      S.bundle S.atlas reducible delta S.weight)
    (u : CovariantTensor S.bundle 1)
    (hu : let _ := S.completion.ambientCharts; let _ := S.completion.ambientManifold
      SmoothTensor AdjointModel u)
    (hwu : let _ := S.completion.ambientCharts; let _ := S.completion.ambientManifold
      SmoothTensor AdjointModel (fun y => S.weight y • u y))
    (f : Section S.bundle) (F : ASDClosedGraph.TwoForm S.bundle)
    (x : ASDGeometry.Complement S.completion)
    (hF : ASDGeometry.hodgeAt S.completion S.metricData.metric x (F x) = F x) :
    genuineNativeTargetPairing S
      (nativeConjugatedFirstTensor S.bundle S.adjoint S.metricData.metric S.reference S.nativeAdjoint
        (fun _ => 0) u hu S.weight) f F x =
      genuineNativeTargetPairing S
        (nativeCovariantTensor AdjointModel S.metricData.metric S.nativeAdjoint.val
          (fun y => S.weight y • u y) hwu)
        (fun y => (S.weight y)⁻¹ • f y) (fun y => (S.weight y)⁻¹ • F y) x := by
  let _ := S.completion.ambientCharts; let _ := S.completion.ambientManifold
  have hFs : ASDGeometry.hodgeAt S.completion S.metricData.metric x
      ((S.weight x)⁻¹ • F x) = (S.weight x)⁻¹ • F x := by
    rw [nativeHodgeAt_smul,hF]
  unfold genuineNativeTargetPairing
  rw [genuineTargetPairing_eq_metric S _ _ F x hF,
    genuineTargetPairing_eq_metric S _ _ (fun y => (S.weight y)⁻¹ • F y) x hFs]
  simp_rw [originalWeightedTensor_value S hphi u hu hwu]
  simp only [←Finset.smul_sum,real_inner_smul_left,actualSectionZeroTensor_apply,
    real_inner_smul_right,ContinuousAlternatingMap.smul_apply]

/-- Primal locality uses exactly the first derivative of the original
source coefficient field.  Target test values need no derivative here. -/
theorem genuinePrimalPairing_local_congr
    (q : ASDGeometry.Complement S.completion)
    (u v : Fin 4 → Model 4 → AdjointModel)
    (f g : Model 4 → AdjointModel)
    (F G : Fin 4 → Fin 4 → Model 4 → AdjointModel) (z : Model 4)
    (hu : ∀ b, u b =ᶠ[𝓝 z] v b) (hf : f z = g z)
    (hF : ∀ c d, F c d z = G c d z) :
    genuinePrimalPairing S q u f F z = genuinePrimalPairing S q v g G z := by
  let _ := S.completion.ambientCharts; let _ := S.completion.ambientManifold
  have hd (a b : Fin 4) : ordinaryOneDerivative S.metricData.metric q
      (actualOrdinaryReferenceCoefficients S q) u a b z =
      ordinaryOneDerivative S.metricData.metric q (actualOrdinaryReferenceCoefficients S q) v a b z := by
    simp only [ordinaryOneDerivative,(hu b).fderiv_eq,(hu b).eq_of_nhds]
    congr 1
    apply Finset.sum_congr rfl
    intro e _
    rw [(hu e).eq_of_nhds]
  simp only [genuinePrimalPairing,ordinaryScalarFirstPairing,ordinaryRankTwoFirstPairing,hd,hf,hF]


/-- The ORIGINAL weighted native scalar/SD operator, with the SAME physical
weight and original chart, supplies the primal side of the verified weighted
formal-adjoint identity.  This invokes originalWeightedTensor_value, hence
the original nativeConjugatedFirstTensor_represents, rather than defining a
second primal by an assumed equation. -/
theorem originalWeightedPairing_eq_weightedPrimal
    {reducible : Bool → Prop} {delta : Bool → ℝ}
    (hphi : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
      S.bundle S.atlas reducible delta S.weight)
    (q : ASDGeometry.Complement S.completion) (U : Set (Model 4)) (hU : IsOpen U)
    (hUchart : let _ := S.completion.ambientCharts; let _ := S.completion.ambientManifold
      U ⊆ chartDomain AdjointModel (V := Fiber S.bundle) q)
    (u : CovariantTensor S.bundle 1)
    (hu : let _ := S.completion.ambientCharts; let _ := S.completion.ambientManifold
      SmoothTensor AdjointModel u)
    (hwu : let _ := S.completion.ambientCharts; let _ := S.completion.ambientManifold
      SmoothTensor AdjointModel (fun y => S.weight y • u y))
    (f : Section S.bundle) (F : ASDClosedGraph.TwoForm S.bundle)
    (z : Model 4) (hz : z ∈ U)
    (hF : let _ := S.completion.ambientCharts; let _ := S.completion.ambientManifold
      ASDGeometry.hodgeAt S.completion S.metricData.metric ((extChartAt (𝓡 4) q).symm z)
        (F ((extChartAt (𝓡 4) q).symm z)) = F ((extChartAt (𝓡 4) q).symm z)) :
    let _ := S.completion.ambientCharts; let _ := S.completion.ambientManifold
    ordinaryVolumeDensity S.metricData.metric q z *
      genuineNativeTargetPairing S
        (nativeConjugatedFirstTensor S.bundle S.adjoint S.metricData.metric S.reference S.nativeAdjoint
          (fun _ => 0) u hu S.weight) f F ((extChartAt (𝓡 4) q).symm z) =
      weightedPrimalPairing S q
        (fun b => ordinaryTensorCoefficient S q u (fun _ => b))
        (ordinaryTensorCoefficient S q (actualSectionZeroTensor S.bundle f) Fin.elim0)
        (fun c d => ordinaryTensorCoefficient S q (fun y => (F y).toContinuousMultilinearMap) ![c,d]) z := by
  let _ := S.completion.ambientCharts; let _ := S.completion.ambientManifold
  let x := (extChartAt (𝓡 4) q).symm z
  have hFs : ASDGeometry.hodgeAt S.completion S.metricData.metric x
      ((S.weight x)⁻¹ • F x) = (S.weight x)⁻¹ • F x := by
    rw [nativeHodgeAt_smul,hF]
  have hp := genuinePrimal_actualNative S q (fun y => S.weight y • u y) hwu
    (fun y => (S.weight y)⁻¹ • f y) (fun y => (S.weight y)⁻¹ • F y) z (hUchart hz) hFs
  have hc (b : Fin 4) :
      ordinaryTensorCoefficient S q (fun y => S.weight y • u y) (fun _ => b) =ᶠ[𝓝 z]
        (fun y => physicalWeight S q y • ordinaryTensorCoefficient S q u (fun _ => b) y) := by
    apply Set.EqOn.eventuallyEq_of_mem (s := U) _ (hU.mem_nhds hz)
    intro y hy
    exact originalCoefficient_smul S q S.weight u (fun _ => b) y (hUchart hy)
  have hf : ordinaryTensorCoefficient S q
      (actualSectionZeroTensor S.bundle (fun y => (S.weight y)⁻¹ • f y)) Fin.elim0 z =
      (physicalWeight S q z)⁻¹ •
        ordinaryTensorCoefficient S q (actualSectionZeroTensor S.bundle f) Fin.elim0 z := by
    change ordinaryTensorCoefficient S q
      (fun y => (S.weight y)⁻¹ • actualSectionZeroTensor S.bundle f y) Fin.elim0 z = _
    exact originalCoefficient_smul S q (fun y => (S.weight y)⁻¹)
      (actualSectionZeroTensor S.bundle f) Fin.elim0 z (hUchart hz)
  have htwo (c d : Fin 4) : ordinaryTensorCoefficient S q
      (fun y => ((S.weight y)⁻¹ • F y).toContinuousMultilinearMap) ![c,d] z =
      (physicalWeight S q z)⁻¹ • ordinaryTensorCoefficient S q
        (fun y => (F y).toContinuousMultilinearMap) ![c,d] z := by
    change ordinaryTensorCoefficient S q
      (fun y => (S.weight y)⁻¹ • (F y).toContinuousMultilinearMap) ![c,d] z = _
    exact originalCoefficient_smul S q (fun y => (S.weight y)⁻¹)
      (fun y => (F y).toContinuousMultilinearMap) ![c,d] z (hUchart hz)
  calc
    _ = ordinaryVolumeDensity S.metricData.metric q z *
        genuineNativeTargetPairing S
          (nativeCovariantTensor AdjointModel S.metricData.metric S.nativeAdjoint.val
            (fun y => S.weight y • u y) hwu)
          (fun y => (S.weight y)⁻¹ • f y) (fun y => (S.weight y)⁻¹ • F y) x :=
      congrArg (fun t => ordinaryVolumeDensity S.metricData.metric q z * t)
        (originalWeightedNativePairing_inverseTests S hphi u hu hwu f F x hF)
    _ = genuinePrimalPairing S q
        (fun b => ordinaryTensorCoefficient S q (fun y => S.weight y • u y) (fun _ => b))
        (ordinaryTensorCoefficient S q (actualSectionZeroTensor S.bundle (fun y => (S.weight y)⁻¹ • f y)) Fin.elim0)
        (fun c d => ordinaryTensorCoefficient S q
          (fun y => ((S.weight y)⁻¹ • F y).toContinuousMultilinearMap) ![c,d]) z := hp
    _ = _ := genuinePrimalPairing_local_congr S q _ _ _ _ _ _ z hc hf htwo


/-- Narrow actual-test formal-adjoint identity for the ORIGINAL weighted
native reference operator itself.  Every test field is read directly from
actual sections f,F,u; no coefficient equality is supplied as a premise. -/
theorem originalWeightedNative_compactGreen
    {reducible : Bool → Prop} {delta : Bool → ℝ}
    (hphi : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
      S.bundle S.atlas reducible delta S.weight)
    (q : ASDGeometry.Complement S.completion) (U : Set (Model 4)) (hU : IsOpen U)
    (hUchart : let _ := S.completion.ambientCharts; let _ := S.completion.ambientManifold
      U ⊆ chartDomain AdjointModel (V := Fiber S.bundle) q)
    (P : Set (Model 4)) (hP : IsCompact P) (hPU : P ⊆ U)
    (u : CovariantTensor S.bundle 1)
    (hu : let _ := S.completion.ambientCharts; let _ := S.completion.ambientManifold
      SmoothTensor AdjointModel u)
    (hwu : let _ := S.completion.ambientCharts; let _ := S.completion.ambientManifold
      SmoothTensor AdjointModel (fun y => S.weight y • u y))
    (f : Section S.bundle) (F : ASDClosedGraph.TwoForm S.bundle)
    (hFself : ∀ x, ASDGeometry.hodgeAt S.completion S.metricData.metric x (F x) = F x)
    (huC : ∀ b, ContDiff ℝ ∞ (fun z => physicalWeight S q z •
      ordinaryTensorCoefficient S q u (fun _ => b) z))
    (hfC : ContDiff ℝ ∞ (fun z => (physicalWeight S q z)⁻¹ •
      ordinaryTensorCoefficient S q (actualSectionZeroTensor S.bundle f) Fin.elim0 z))
    (hFC : ∀ c d, ContDiff ℝ ∞ (fun z => (physicalWeight S q z)⁻¹ •
      ordinaryTensorCoefficient S q (fun y => (F y).toContinuousMultilinearMap) ![c,d] z))
    (hfs : tsupport (fun z => (physicalWeight S q z)⁻¹ •
      ordinaryTensorCoefficient S q (actualSectionZeroTensor S.bundle f) Fin.elim0 z) ⊆ P)
    (hFs : ∀ c d, tsupport (fun z => (physicalWeight S q z)⁻¹ •
      ordinaryTensorCoefficient S q (fun y => (F y).toContinuousMultilinearMap) ![c,d] z) ⊆ P) :
    let _ := S.completion.ambientCharts; let _ := S.completion.ambientManifold
    (∫ z in P, physicalOnePairing S q
      (fun b => ordinaryTensorCoefficient S q u (fun _ => b))
      (weightedReferenceAdjoint S q
        (ordinaryTensorCoefficient S q (actualSectionZeroTensor S.bundle f) Fin.elim0)
        (fun c d => ordinaryTensorCoefficient S q (fun y => (F y).toContinuousMultilinearMap) ![c,d]) z) z) =
      ∫ z in P, ordinaryVolumeDensity S.metricData.metric q z *
        genuineNativeTargetPairing S
          (nativeConjugatedFirstTensor S.bundle S.adjoint S.metricData.metric S.reference S.nativeAdjoint
            (fun _ => 0) u hu S.weight) f F ((extChartAt (𝓡 4) q).symm z) := by
  let _ := S.completion.ambientCharts; let _ := S.completion.ambientManifold
  have hgreen := weightedReferenceAdjoint_compactGreen S q P hP (hPU.trans hUchart)
    (fun b => ordinaryTensorCoefficient S q u (fun _ => b))
    (ordinaryTensorCoefficient S q (actualSectionZeroTensor S.bundle f) Fin.elim0)
    (fun c d => ordinaryTensorCoefficient S q (fun y => (F y).toContinuousMultilinearMap) ![c,d])
    huC hfC hFC hfs hFs
  refine hgreen.2.2.trans ?_
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem hP.measurableSet] with z hz
  exact (originalWeightedPairing_eq_weightedPrimal S hphi q U hU hUchart u hu hwu f F
    z (hPU hz) (hFself _)).symm

end I07OriginalWeightedPrimal
end
