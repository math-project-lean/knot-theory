import KnotHolonomy.ContractRevision20261030.ActualOrdinaryOriginalCorePatch
import KnotHolonomy.ContractRevision20261030.ActualOrdinaryAdjointScalarData
import KnotHolonomy.ContractRevision20261030.ActualReferencePairingSupport

set_option maxHeartbeats 8000000

/-!
SOURCE_ONLY: not elaborated or kernel checked.

The original m-core annihilator supplies the ordinary compact-test
integral identity. The test and its first jet are the same native
physical one-form and covariant derivative. The original chart measure
theorem retains sqrt(det g), and the derived W0-adjoint source retains
the original weight. The local patch is chosen before D0 and y.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators Matrix InnerProductSpace

namespace KnotHolonomy.ContractRevision20261030.ActualOrdinaryAnnihilatorIntegral
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeFixedChartTensorAssembly NativeMetricCoordinates
open KnotHolonomy.ContractRevision20261029
open ActualOrdinaryChartCoefficients ActualOrdinaryNativeCovariant ActualOrdinaryReferenceCoefficients
open ActualOrdinaryRankTwoGreen ActualOrdinaryFourRowReadout ActualOrdinaryCompactIntegral
open ActualCanonicalChartLinear
open KnotHolonomy.ContractRevision20261030
open ActualOriginalLowerClosure ActualRegularBackgroundDifference ActualReferenceCorePhysicalPairing
open ActualReferenceLogAdjointSource ActualReferenceUnweightedCorePairing ActualReferencePairingSupport
open ActualOrdinaryOriginalCorePatch ActualOrdinaryAdjointPairingReadout
open ActualOrdinaryAdjointCoordinateTests ActualOrdinaryAdjointScalarData

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩
local instance : FiberBundle AdjointModel (Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ AdjointModel (Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ AdjointModel (Fiber S.bundle) (𝓡 4) :=
  S.adjoint.smoothBundle
local instance modelTensorNormedGroup (p : ℕ) :
    NormedAddCommGroup (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedAddCommGroup
local instance modelTensorNormedSpace (p : ℕ) :
    NormedSpace ℝ (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedSpace

/-- A literal equality of the original value on an open patch identifies
its actual covariant derivative there, including all lower terms. -/
theorem actualOrdinaryOriginalCore_model_rows
    (q : ASDGeometry.Complement S.completion) (z0 : Model 4)
    (b : CovariantTensor S.bundle 1)
    (hb : letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
      SmoothTensor AdjointModel b)
    (U : Set (Model 4)) (hU : IsOpen U)
    (hUc : U ⊆ chartDomain AdjointModel (V := Fiber S.bundle) q)
    (T : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel)
    (hvalue : ∀ z ∈ U, nativeFixedChartModelTensor AdjointModel q b
      ((extChartAt (𝓡 4) q).symm z) = T z)
    (z : Model 4) (hz : z ∈ U) (r : Fin 4) :
    ordinaryFourJetReadout S.completion S.metricData.metric q z0 z
      (fun a c => ordinaryTensorCoefficient S q
        (nativeCovariantTensor AdjointModel S.metricData.metric S.nativeAdjoint.val b hb)
        ![a,c] z) r = actualOrdinaryModelRows S q z0 T z r := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  have he (j : Fin 4) : ordinaryTensorCoefficient S q b (fun _ => j) =ᶠ[𝓝 z]
      (fun w => T w (fun _ => EuclideanSpace.basisFun (Fin 4) ℝ j)) := by
    filter_upwards [hU.mem_nhds hz] with w hw
    change nativeFixedChartModelTensor AdjointModel q b ((extChartAt (𝓡 4) q).symm w)
      (fun _ => EuclideanSpace.basisFun (Fin 4) ℝ j) = _
    rw [hvalue w hw]
  unfold actualOrdinaryModelRows
  congr 1
  funext a c
  rw [actualOrdinaryNativeOne_coefficient S q b hb a c z (hUc hz)]
  unfold ordinaryOneDerivative
  dsimp only
  rw [(he c).fderiv_eq,(he c).eq_of_nhds]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [(he j).eq_of_nhds]

def actualOrdinaryAdjointTestPairing
    (q : ASDGeometry.Complement S.completion) (z0 : Model 4)
    (y : actualAuxiliaryTarget S)
    (T : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel)
    (z : Model 4) : ℝ :=
  ordinaryVolumeDensity S.metricData.metric q z *
    ∑ r : Fin 4, inner ℝ (actualOrdinaryModelRows S q z0 T z r)
      (actualOrdinaryTargetDualField S hS q z0 y r z)

variable {reducible : Bool → Prop} {delta : Bool → ℝ}
  (hphi : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
    S.bundle S.atlas reducible delta S.weight)

def actualOrdinaryAdjointLogTestPairing
    (q : ASDGeometry.Complement S.completion) (y : actualAuxiliaryTarget S)
    (T : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel)
    (z : Model 4) : ℝ :=
  ordinaryVolumeDensity S.metricData.metric q z * actualOrdinaryOneModelPairing S q
    (fun i => T z (fun _ => EuclideanSpace.basisFun (Fin 4) ℝ i))
    (fun j => actualOrdinaryH0OneComponent S hS q
      (actualReferenceLogAdjointSourceMap S hS hphi y) j z) z

theorem actualOrdinaryAdjointTestPairings_zero_off_support
    (q : ASDGeometry.Complement S.completion) (z0 : Model 4)
    (y : actualAuxiliaryTarget S)
    (T : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel)
    (z : Model 4) (hz : z ∉ tsupport T) :
    actualOrdinaryAdjointTestPairing S hS q z0 y T z = 0 ∧
      actualOrdinaryAdjointLogTestPairing S hS hphi q y T z = 0 := by
  constructor
  · simp only [actualOrdinaryAdjointTestPairing,
      actualOrdinaryModelRows_zero_off_support S q z0 T z hz,
      inner_zero_left,Finset.sum_const_zero,mul_zero]
  · simp only [actualOrdinaryAdjointLogTestPairing,actualOrdinaryOneModelPairing,
      image_eq_zero_of_notMem_tsupport hz,ContinuousMultilinearMap.zero_apply,
      inner_zero_left,mul_zero,Finset.sum_const_zero]

include hS hphi in
theorem exists_actualOrdinaryAnnihilatorPatch_integral
    (q : ASDGeometry.Complement S.completion) (z0 : Model 4)
    (hz0 : z0 ∈ (extChartAt (𝓡 4) q).target)
    (zstar : Model 4) (hzstar : zstar ∈ chartDomain AdjointModel (V := Fiber S.bundle) q) :
    ∃ U : Set (Model 4), IsOpen U ∧ zstar ∈ U ∧
      U ⊆ chartDomain AdjointModel (V := Fiber S.bundle) q ∧
      ∀ (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S),
        actualGraphRealizes S (fun _ => 0) D0 →
        ∀ (y : actualAuxiliaryTarget S), actualReferenceCoreOutputAnnihilator S D0 y →
        ∀ T : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel,
          ContDiff ℝ ∞ T → HasCompactSupport T → tsupport T ⊆ U →
          Integrable (actualOrdinaryAdjointTestPairing S hS q z0 y T) ∧
          Integrable (actualOrdinaryAdjointLogTestPairing S hS hphi q y T) ∧
          (∫ z, actualOrdinaryAdjointTestPairing S hS q z0 y T z) =
            -(∫ z, actualOrdinaryAdjointLogTestPairing S hS hphi q y T z) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  obtain ⟨U,hU,hzU,hUc,hcore⟩ := exists_actualOrdinaryOriginalCorePatch S hS q zstar hzstar
  refine ⟨U,hU,hzU,hUc,?_⟩
  intro D0 hD0 y hy T hT hTc hTU
  let P := tsupport T
  have hP : IsCompact P := hTc.isCompact
  have hPc : P ⊆ chartDomain AdjointModel (V := Fiber S.bundle) q := hTU.trans hUc
  have hPt : P ⊆ (extChartAt (𝓡 4) q).target := fun z hz => (hPc hz).1
  obtain ⟨b,hC,hzero,hread⟩ := hcore T hT hTc hTU
  let C := (extChartAt (𝓡 4) q).symm '' P
  let B := nativeCovariantTensor AdjointModel S.metricData.metric S.nativeAdjoint.val
    b.val.val b.val.property.1
  let f := actualReferenceUnweightedPhysicalPairing S b.val.val b.val.property.1 y
  let g := actualReferenceLogSourcePhysicalPairing S hS hphi b.val.val y
  have hphys := actualReferenceCore_annihilator_unweighted_integral S hS hphi D0 hD0 y hy b
  have houtside (x : ASDGeometry.Complement S.completion) (hx : x ∉ C) :
      f x = 0 ∧ g x = 0 :=
    actualReferencePairings_zero_off_closed S hS hphi b.val.val b.val.property.1
      C hC.isClosed hzero y x hx
  have hfC : (∫ x in C, f x ∂S.measure) = ∫ x, f x ∂S.measure :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => (houtside x hx).1)
  have hgC : (∫ x in C, g x ∂S.measure) = ∫ x, g x ∂S.measure :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => (houtside x hx).2)
  have hfread : (fun z => ordinaryVolumeDensity S.metricData.metric q z *
      f ((extChartAt (𝓡 4) q).symm z)) =ᵐ[volume.restrict P]
        actualOrdinaryAdjointTestPairing S hS q z0 y T := by
    have hp := actualTensorTargetPhysicalPairing_ordinary_ae S hS q z0 hz0 B y
    filter_upwards [ae_restrict_of_ae hp,ae_restrict_mem hP.measurableSet] with z hzpair hzP
    change ordinaryVolumeDensity S.metricData.metric q z *
      actualOrdinaryTensorTargetPhysicalPairing S B y ((extChartAt (𝓡 4) q).symm z) = _
    rw [hzpair (hPc hzP)]
    unfold actualOrdinaryAdjointTestPairing
    apply congrArg (fun t : ℝ => ordinaryVolumeDensity S.metricData.metric q z * t)
    apply Finset.sum_congr rfl
    intro r _
    exact congrArg (fun w : AdjointModel =>
      inner ℝ w (actualOrdinaryTargetDualField S hS q z0 y r z))
      (actualOrdinaryOriginalCore_model_rows S q z0 b.val.val b.val.property.1
        U hU hUc T hread z (hTU hzP) r)
  have hgread : (fun z => ordinaryVolumeDensity S.metricData.metric q z *
      g ((extChartAt (𝓡 4) q).symm z)) =ᵐ[volume.restrict P]
        actualOrdinaryAdjointLogTestPairing S hS hphi q y T := by
    filter_upwards [ae_restrict_mem hP.measurableSet] with z hzP
    unfold g actualReferenceLogSourcePhysicalPairing
    rw [actualNativeOneTensorCoefficient_inner_ordinary S q _ _ z (hPc hzP)]
    unfold actualOrdinaryAdjointLogTestPairing actualOrdinaryOneModelPairing
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    congr 2
    change nativeFixedChartModelTensor AdjointModel q b.val.val
      ((extChartAt (𝓡 4) q).symm z)
        (fun _ => EuclideanSpace.basisFun (Fin 4) ℝ i) = _
    rw [hread z (hTU hzP)]
  have hfP : IntegrableOn (actualOrdinaryAdjointTestPairing S hS q z0 y T) P := by
    have hh := (actualOrdinaryChart_compact_integrable_iff S.completion S.metricData.metric
      S.measure hS.volume q P hP hPt f).mp hphys.1.integrableOn
    exact hh.congr hfread
  have hgP : IntegrableOn (actualOrdinaryAdjointLogTestPairing S hS hphi q y T) P := by
    have hh := (actualOrdinaryChart_compact_integrable_iff S.completion S.metricData.metric
      S.measure hS.volume q P hP hPt g).mp hphys.2.1.integrableOn
    exact hh.congr hgread
  have hlocal : (∫ z in P, actualOrdinaryAdjointTestPairing S hS q z0 y T z) =
      -(∫ z in P, actualOrdinaryAdjointLogTestPairing S hS hphi q y T z) := by
    rw [←integral_congr_ae hfread,←integral_congr_ae hgread]
    change (∫ z in P, Real.sqrt (ASDGeometry.chartMetricGram S.completion
      S.metricData.metric q z).det * f ((extChartAt (𝓡 4) q).symm z)) =
      -(∫ z in P, Real.sqrt (ASDGeometry.chartMetricGram S.completion
        S.metricData.metric q z).det * g ((extChartAt (𝓡 4) q).symm z))
    rw [←actualOrdinaryChart_compact_integral S.completion S.metricData.metric
      S.measure hS.volume q P hP hPt f,
      ←actualOrdinaryChart_compact_integral S.completion S.metricData.metric
        S.measure hS.volume q P hP hPt g,hfC,hgC]
    exact hphys.2.2
  have hfzero (z : Model 4) (hz : z ∉ P) :=
    (actualOrdinaryAdjointTestPairings_zero_off_support S hS hphi q z0 y T z hz).1
  have hgzero (z : Model 4) (hz : z ∉ P) :=
    (actualOrdinaryAdjointTestPairings_zero_off_support S hS hphi q z0 y T z hz).2
  refine ⟨hfP.integrable_of_forall_notMem_eq_zero hfzero,
    hgP.integrable_of_forall_notMem_eq_zero hgzero,?_⟩
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hfzero,
    setIntegral_eq_integral_of_forall_compl_eq_zero hgzero] at hlocal
  exact hlocal

#print axioms actualOrdinaryOriginalCore_model_rows
#print axioms actualOrdinaryAdjointTestPairings_zero_off_support
#print axioms exists_actualOrdinaryAnnihilatorPatch_integral
end KnotHolonomy.ContractRevision20261030.ActualOrdinaryAnnihilatorIntegral
end
