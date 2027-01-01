import KnotHolonomy.ContractRevision20261030.ActualOrdinaryPhysicalTransposeModel
import KnotHolonomy.ContractRevision20261029.ActualOrdinaryVolumeMaximalWeak

set_option synthInstance.maxHeartbeats 1000000

/-! The original maximal oneform weak equation, with literal ordinary
model tests and full ordinary covariant jets. The actual compact carrier
indicator removes all auxiliary inverse-chart values outside its target. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter MeasureTheory
open scoped Topology ContDiff Manifold BigOperators Matrix InnerProductSpace LinearPMap

namespace KnotHolonomy.ContractRevision20261029.ActualOrdinaryCovariantMaximalWeak
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.SingularAnalysis SU2OneForm FixedCone SU2HilbertTrace
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeEndParameterGeometry NativeFirstJetCurvature NativeFredholm
open ActualSupportedEndSuspension ActualNormalFullSourcePairing ActualPhysicalMaximalWeakPairing
open ActualOrdinaryEndFrame ActualOrdinaryCovariantModel
open KnotHolonomy.ContractRevision20261030.ActualOrdinaryPhysicalTransposeModel
open ActualOrdinaryTransposePairings ActualOrdinaryVolumeMaximalWeak ActualOrdinaryRankTwoGreen
open ActualNormalTransposeScalarFlux ActualNormalTransposePairingOperators

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega)
local instance : FiberBundle AdjointModel (Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ AdjointModel (Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ AdjointModel (Fiber S.bundle) (𝓡 4) := S.adjoint.smoothBundle
local instance tensorNormedAddCommGroup (p : ℕ) :
    NormedAddCommGroup (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedAddCommGroup
local instance tensorNormedSpace (p : ℕ) :
    NormedSpace ℝ (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedSpace

def actualOrdinaryModelJet (q : ASDGeometry.Complement S.completion)
    (T : Model 4 → NormalOneTensor) (z : Model 4) : NormalTwoTensor :=
  (fderiv ℝ T z).uncurryLeft+actualOrdinaryLowerTensorOperator S q z (T z)

theorem actualOrdinaryModelJet_zero_off_support (q : ASDGeometry.Complement S.completion)
    (T : Model 4 → NormalOneTensor) (z : Model 4) (hz : z ∉ tsupport T) :
    actualOrdinaryModelJet S q T z=0 := by
  simp only [actualOrdinaryModelJet,fderiv_of_notMem_tsupport ℝ hz,
    image_eq_zero_of_notMem_tsupport hz,map_zero,add_zero]
  apply ContinuousMultilinearMap.ext
  intro v
  rfl

theorem exists_actualOrdinaryCovariantMaximalWeak_integral (hS : S.GeometryConditions)
    (circle0 : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)
    (q : ASDGeometry.Complement S.completion) (hqtail : q ∈ actualPhysicalTailSet S side) :
    ∃ U : Set (Model 4), IsOpen U ∧ extChartAt (𝓡 4) q q ∈ U ∧
      U ⊆ chartDomain AdjointModel (V := Fiber S.bundle) q ∧
      (∀ z ∈ U, (extChartAt (𝓡 4) q).symm z ∈ actualPhysicalTailSet S side) ∧
      ∀ (T : Model 4 → NormalOneTensor), ContDiff ℝ ∞ T → HasCompactSupport T → tsupport T ⊆ U →
      ∀ (u w : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) (chi chiTime : ℝ → ℝ),
        (∀ t, HasDerivAt chi (chiTime t) t) → Continuous chiTime → HasCompactSupport chi →
        (u,w) ∈ (nativeClosedConeHessian _ (Nat.cast_pos.mpr hS.metric.1) circle0
          (S.boundary side).val (S.boundary side).property.1 (S.boundary side).property.2)†.graph →
        tsupport chi ⊆ Ioi (1 : ℝ) →
        let A := actualOrdinaryModelTensor S q
          (actualSignedBoundarySuspension S (if side then 1 else -1) circle0 side anchor u chi)
        let G := actualOrdinaryModelTensor S q (actualPhysicalFullSourceEncoding S circle0 side anchor u w chi chiTime)
        Integrable (fun z => -actualOrdinaryJetPairingOperator S circle0 side anchor q A z
          (actualOrdinaryModelJet S q T z)) ∧
        Integrable (fun z => actualOrdinaryValuePairingOperator S circle0 side anchor q G z (T z)) ∧
        (∫ z, -actualOrdinaryJetPairingOperator S circle0 side anchor q A z (actualOrdinaryModelJet S q T z)) =
          (∫ z, actualOrdinaryValuePairingOperator S circle0 side anchor q G z (T z)) := by
  obtain ⟨U,hU,hqU,hUc,hUtail,hreal⟩ := exists_actualOrdinaryVolumeMaximalWeak S hS circle0 side anchor q hqtail
  refine ⟨U,hU,hqU,hUc,hUtail,?_⟩
  intro T hT hTc hTs u w chi chiTime hchi hchiTime hcchi huw hs
  dsimp only
  obtain ⟨a,ha,C,hC,hCend,hsupp,hCtail,himage,hmodel,hweak⟩ := hreal T hT hTc hTs
  have hw := hweak u w chi chiTime hchi hchiTime hcchi huw hs
  let A := actualOrdinaryModelTensor S q
    (actualSignedBoundarySuspension S (if side then 1 else -1) circle0 side anchor u chi)
  let G := actualOrdinaryModelTensor S q (actualPhysicalFullSourceEncoding S circle0 side anchor u w chi chiTime)
  let Fp := actualOrdinaryPhysicalPairing S q
    (actualPhysicalTransposePairing S hS circle0 side anchor a ha C hC hCend hsupp u chi)
  let Gp := actualOrdinaryPhysicalPairing S q (actualPhysicalSourcePairing S circle0 side anchor a u w chi chiTime)
  have hF (z : Model 4) (hz : z ∈ U) :
      Fp z = -actualOrdinaryJetPairingOperator S circle0 side anchor q A z (actualOrdinaryModelJet S q T z) := by
    change ordinaryVolumeDensity S.metricData.metric q z *
      actualPhysicalTransposePairing S hS circle0 side anchor a ha C hC hCend hsupp u chi
        ((extChartAt (𝓡 4) q).symm z) = _
    rw [actualPhysicalTransposePairing_ordinary S circle0 side anchor q hS a ha C hC hCend hsupp u chi
      z (hUc hz) (hUtail z hz),actualOrdinaryFirstJet_model_of_eqOn S q a ha T U hU hUc hmodel z hz]
    rfl
  have hG (z : Model 4) (hz : z ∈ U) :
      Gp z = actualOrdinaryValuePairingOperator S circle0 side anchor q G z (T z) := by
    change ordinaryVolumeDensity S.metricData.metric q z *
      actualPhysicalSourcePairing S circle0 side anchor a u w chi chiTime ((extChartAt (𝓡 4) q).symm z) = _
    rw [actualPhysicalSourcePairing_ordinary S circle0 side anchor q hS a u w chi chiTime z (hUc hz) (hUtail z hz)]
    change actualOrdinaryValuePairingOperator S circle0 side anchor q G z
      (actualOrdinaryModelTensor S q a z) = _
    exact congrArg (actualOrdinaryValuePairingOperator S circle0 side anchor q G z) (hmodel z hz)
  have hFI : (tsupport T).indicator Fp = fun z =>
      -actualOrdinaryJetPairingOperator S circle0 side anchor q A z (actualOrdinaryModelJet S q T z) := by
    funext z
    by_cases hz : z ∈ tsupport T
    · rw [Set.indicator_of_mem hz]
      exact hF z (hTs hz)
    · rw [Set.indicator_of_notMem hz,actualOrdinaryModelJet_zero_off_support S q T z hz,map_zero,neg_zero]
  have hGI : (tsupport T).indicator Gp = fun z =>
      actualOrdinaryValuePairingOperator S circle0 side anchor q G z (T z) := by
    funext z
    by_cases hz : z ∈ tsupport T
    · rw [Set.indicator_of_mem hz]
      exact hG z (hTs hz)
    · rw [Set.indicator_of_notMem hz,image_eq_zero_of_notMem_tsupport hz,map_zero]
  have hIF : Integrable ((tsupport T).indicator Fp) := hw.2.2.2.1
  have hIG : Integrable ((tsupport T).indicator Gp) := hw.2.2.2.2.1
  have he : (∫ z, (tsupport T).indicator Fp z) = ∫ z, (tsupport T).indicator Gp z := hw.2.2.2.2.2
  rw [hFI] at hIF
  rw [hGI] at hIG
  rw [hFI,hGI] at he
  exact ⟨hIF,hIG,he⟩

#print axioms actualOrdinaryModelJet_zero_off_support
#print axioms exists_actualOrdinaryCovariantMaximalWeak_integral
end KnotHolonomy.ContractRevision20261029.ActualOrdinaryCovariantMaximalWeak
end
