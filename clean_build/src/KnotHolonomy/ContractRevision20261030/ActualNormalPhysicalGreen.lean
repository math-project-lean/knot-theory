import KnotHolonomy.ContractRevision20261030.ActualNormalPhysicalGreenReadout
import KnotHolonomy.ContractRevision20261030.ActualNormalFullCoverIntegral
import KnotHolonomy.ContractRevision20261030.ActualBoundaryPhysicalGreenMeasurable

set_option synthInstance.maxHeartbeats 1000000

/-! The actual full-normal maximal/maximal identity in S.measure.
Only the sum of the already integrable value and localized jet is
transported.  The original global same-cutoff physical L1 pairings then
give the derivative-current L1 by subtraction. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter MeasureTheory
open scoped Topology ContDiff Manifold BigOperators Matrix InnerProductSpace LinearPMap

namespace KnotHolonomy.ContractRevision20261030.ActualNormalPhysicalGreen
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.SingularAnalysis SU2OneForm FixedCone SU2HilbertTrace
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint ASDGeometry CovariantSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeEndParameterGeometry NativeCanonicalNormalTensor NativeNormalChartVolume
open NativeFredholm NativeAxisCurvatureUniqueness NativeNormalCoverAlmostEverywhere NativeNormalComplementChart
open PositiveWeightSupply
open KnotHolonomy.ContractRevision20261021.OrbifoldScalarPartition
open KnotHolonomy.ContractRevision20261029
open ActualSupportedEndSuspension ActualNormalFullSourcePairing ActualPhysicalTransposeJetMatrix
open ActualNormalCovariantMaximalWeak ActualNormalTransposePairingOperators ActualNormalTransposeH1Tests
open ActualMaximalNormalH1Transpose ActualBoundarySuspensionPhysicalTime ActualBoundarySuspensionPhysicalPairing
open ActualNormalPhysicalTests
open KnotHolonomy.ContractRevision20261030
open ActualNormalOrbifoldScalarTest ActualNormalPhysicalGreenReadout ActualNormalFullCoverIntegral
open ActualBoundaryPhysicalGreenCurrent ActualBoundaryPhysicalGreenMeasurable

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)
  (circle0 : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)

local instance : MeasurableSpace (Complement S.completion) := borel (Complement S.completion)
local instance : BorelSpace (Complement S.completion) := ⟨rfl⟩
local instance tensorNormedAddCommGroup (p : ℕ) :
    NormedAddCommGroup (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedAddCommGroup
local instance tensorNormedSpace (p : ℕ) :
    NormedSpace ℝ (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedSpace

theorem exists_actualNormalTwoMaximal_physicalGreen
    (s : Completion.Surface disk) (z0 : Model 4)
    (U : Set (Model 4)) (hU : IsOpen U)
    (hUc : U ⊆ uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (hUtail : ∀ z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
      z.val ∈ U → coverPoint nu (S.atlas.charts s).chart z ∈ actualPhysicalTailSet S side)
    (hz0 : z0 ∈ U) :
    ∃ V : Set (Model 4), IsOpen V ∧ z0 ∈ V ∧ V ⊆ U ∧
      ∀ (u w v y : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) (chi chiTime : ℝ → ℝ),
        (∀ t, HasDerivAt chi (chiTime t) t) → Continuous chiTime → HasCompactSupport chi →
        (u,w) ∈ (nativeClosedConeHessian _ (Nat.cast_pos.mpr hS.metric.1) circle0
          (S.boundary side).val (S.boundary side).property.1 (S.boundary side).property.2)†.graph →
        (v,y) ∈ (nativeClosedConeHessian _ (Nat.cast_pos.mpr hS.metric.1) circle0
          (S.boundary side).val (S.boundary side).property.1 (S.boundary side).property.2)†.graph →
        tsupport chi ⊆ Ioi (1 : ℝ) →
        ∀ f : Completion.Ambient disk → ℝ,
          AmbientOrbifoldSmooth S.bundle S.atlas f → HasCompactSupport f →
          tsupport f ⊆ (S.atlas.charts s).chart.chart.target →
          tsupport (actualNormalOrbifoldScalarTest S s f) ⊆ V →
          Integrable (fun q => f q.val *
            actualBoundaryPhysicalGreenDifference S circle0 side anchor u w v y chi chiTime chi chiTime q)
            S.measure ∧
          Integrable (actualBoundaryPhysicalGreenCurrent S circle0 side anchor u v chi chi
            (fun q => f q.val)) S.measure ∧
          (∫ q, f q.val *
            actualBoundaryPhysicalGreenDifference S circle0 side anchor u w v y chi chiTime chi chiTime q
              ∂S.measure) =
            -(∫ q, actualBoundaryPhysicalGreenCurrent S circle0 side anchor u v chi chi
              (fun q => f q.val) q ∂S.measure) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  obtain ⟨V,hV,hzV,hVU,hall⟩ := actualMaximalNormalFullCover_H1_transpose S hS circle0 side anchor
    s z0 U hU hUc hUtail hz0
  refine ⟨V,hV,hzV,hVU,?_⟩
  intro u w v y chi chiTime hchi hchiTime hcchi huw hvy hschi f hf hcf hsf hseta
  obtain ⟨D,hD,hdata,hrows,htest⟩ := hall u w v y chi chiTime chi chiTime
    hchi hchiTime hcchi hchi hchiTime hcchi huw hvy hschi hschi
  let eta := actualNormalOrbifoldScalarTest S s f
  obtain ⟨heta,hceta,hetaSource⟩ := actualNormalOrbifoldScalarTest_properties S s f hf hcf hsf
  have hh := htest eta heta hceta hseta
  let A := nativeNormalTensorPullback S s
    (actualSignedBoundarySuspension S (if side then 1 else -1) circle0 side anchor u chi)
  let T := nativeNormalTensorPullback S s
    (actualSignedBoundarySuspension S (if side then 1 else -1) circle0 side anchor v chi)
  let G := nativeNormalTensorPullback S s
    (actualPhysicalFullSourceEncoding S circle0 side anchor u w chi chiTime)
  let HV := fun z => actualNormalValuePairingOperator S hS s circle0 side anchor G z (eta z • T z)
  let HJ := fun z => actualNormalJetPairingOperator S hS s circle0 side anchor A z
    (actualNormalCovariantCutoffTensor eta T D z)
  let F := fun z => HV z + HJ z
  have hFi : Integrable F := hh.1.add hh.2.1
  have hFint : (∫ z, F z) = 0 := by
    rw [show F = fun z => HV z+HJ z from rfl, integral_add hh.1 hh.2.1]
    have he : (∫ z, HJ z) = -(∫ z, HV z) := hh.2.2
    rw [he, add_neg_cancel]
  let Delta := actualBoundaryPhysicalGreenDifference S circle0 side anchor u w v y chi chiTime chi chiTime
  let P := fun q : Complement S.completion => f q.val * Delta q
  let J := actualBoundaryPhysicalGreenCurrent S circle0 side anchor u v chi chi (fun q => f q.val)
  let B := fun q => P q + J q
  have hchiC : Continuous chi := continuous_iff_continuousAt.mpr (fun t => (hchi t).continuousAt)
  have hpairs := actualBoundarySuspension_physical_pairings S hS circle0 side anchor
    u w v y chi chiTime hchi hchiTime hcchi hschi
  have hDelta : Integrable Delta S.measure := hpairs.1.sub hpairs.2.1
  obtain ⟨M,hM⟩ := hcf.exists_bound_of_continuousOn hf.1.continuous.continuousOn
  have hbound : ∀ q : Complement S.completion, ‖f q.val‖ ≤ max M 0 := by
    intro q
    by_cases hq : q.val ∈ tsupport f
    · exact (hM q.val hq).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hq, norm_zero]
      exact le_max_right _ _
  have hfphys : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞
      (fun q : Complement S.completion => f q.val) :=
    hf.1.comp (actualComplement_inclusion_contMDiff S.completion)
  have hPi : Integrable P S.measure := hDelta.bdd_mul
    hfphys.continuous.aestronglyMeasurable (ae_of_all _ hbound)
  have hJm : AEStronglyMeasurable J S.measure :=
    actualBoundaryPhysicalGreenCurrent_aestronglyMeasurable S hS circle0 side anchor
      u v chi hchiC hcchi (fun q => f q.val)
      hfphys
  let e := actualNormalComplementChart S.completion (S.metricData.normalCharts s) anchor.val
  have hB0 (q : Complement S.completion) (hq : q ∉ e.target) : B q = 0 := by
    have hqf : q.val ∉ tsupport f := by
      intro ht
      apply hq
      apply (mem_actualNormalComplementChart_target S.completion (S.metricData.normalCharts s) anchor.val q).mpr
      simpa only [hS.atlasReduction.1 s] using hsf ht
    have hj := actualBoundaryPhysicalGreenCurrent_zero_off_support S circle0 side anchor u v chi chi
      (fun q => f q.val) q (fun ht => hqf (tsupport_comp_subset_preimage f continuous_subtype_val ht))
    dsimp only [B,P,J]
    rw [image_eq_zero_of_notMem_tsupport hqf,zero_mul,hj,zero_add]
  have hFzero (z : Model 4) (hz : z ∉ tsupport eta) : F z = 0 := by
    have hzv := image_eq_zero_of_notMem_tsupport hz
    have hzd := fderiv_of_notMem_tsupport ℝ hz
    dsimp only [F,HV,HJ]
    rw [hzv,zero_smul,map_zero,zero_add,actualNormalCovariantCutoffTensor,hzv,
      zero_smul,zero_add,actualNormalJetPairingOperator_apply]
    simp only [actualCoordinateDerivativeTensor_apply,hzd,ContinuousLinearMap.zero_apply,
      mul_zero,Finset.sum_const_zero,zero_smul,inner_zero_right]
  have hdict : F =ᵐ[volume] actualFullNormalScalarDensity S.completion nu S.metricData anchor.val s B := by
    filter_upwards [hrows,actualNormalProjection_ne_zero_ae] with z hr hzn
    by_cases hzU : z ∈ uniformizingSource S.completion nu (S.atlas.charts s).chart
    · have hzOff : z ∈ OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart := by
        rw [actualOffAxisSource_eq]
        exact ⟨hzU,hzn⟩
      let zz : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart := ⟨z,hzOff⟩
      have hzMetric : z ∈ OffAxisSource (G := S.completion) nu (S.metricData.normalCharts s) := by
        simpa only [hS.atlasReduction.1 s] using hzOff
      have hdensity : actualFullNormalScalarDensity S.completion nu S.metricData anchor.val s B z =
          (nu : ℝ) * actualNormalSurfaceDensity nu (S.metricData.surfaceMetrics s) z *
            B (coverPoint nu (S.atlas.charts s).chart zz) := by
        have hpoint : coverPoint nu (S.metricData.normalCharts s) ⟨z,hzMetric⟩ =
            coverPoint nu (S.atlas.charts s).chart zz := by
          apply Subtype.ext
          change (S.metricData.normalCharts s).chart (normalUniformizingCoordinates nu z) =
            (S.atlas.charts s).chart.chart (normalUniformizingCoordinates nu z)
          rw [hS.atlasReduction.1 s]
        rw [actualFullNormalScalarDensity_offAxis S.completion nu S.metricData anchor.val s B
          ⟨z,hzMetric⟩,hpoint]
      have hetaPoint : eta z = f (coverPoint nu (S.atlas.charts s).chart zz).val :=
        actualNormalOrbifoldScalarTest_offAxis_eq S s f zz
      have hcur := actualNormalJetPairing_derivative_physical S hS s circle0 side anchor zz
        u v chi chi f hf
      by_cases hzV' : z ∈ V
      · have htail := hUtail zz (hVU hzV')
        have hv : HV z = eta z * ((nu : ℝ) * actualNormalSurfaceDensity nu
            (S.metricData.surfaceMetrics s) z *
            actualBoundarySuspensionMetricPairing S circle0 side anchor v chi
              (actualPhysicalFullSourceEncoding S circle0 side anchor u w chi chiTime)
              (coverPoint nu (S.atlas.charts s).chart zz)) := by
          dsimp only [HV,G,T]
          rw [map_smul,smul_eq_mul,actualNormalValuePairing_physical S hS s circle0 side anchor zz htail]
        have hj : HJ z = eta z * -((nu : ℝ) * actualNormalSurfaceDensity nu
            (S.metricData.surfaceMetrics s) z *
            actualBoundarySuspensionMetricPairing S circle0 side anchor u chi
              (actualPhysicalTransposeSourceEncoding S circle0 side anchor v y chi chiTime)
              (coverPoint nu (S.atlas.charts s).chart zz)) +
            (nu : ℝ) * actualNormalSurfaceDensity nu (S.metricData.surfaceMetrics s) z *
              J (coverPoint nu (S.atlas.charts s).chart zz) := by
          dsimp only [HJ,actualNormalCovariantCutoffTensor]
          rw [map_add,map_smul,smul_eq_mul]
          rw [actualNormalJetPairing_transpose_physical S hS s circle0 side anchor zz htail
            u v y chi chi chiTime (D z) (hr hzV')]
          rw [hcur]
        rw [hdensity]
        dsimp only [F]
        rw [hv,hj,hetaPoint]
        dsimp only [B,P,Delta,actualBoundaryPhysicalGreenDifference]
        ring
      · have hzeta : z ∉ tsupport eta := fun hz => hzV' (hseta hz)
        have hz0 := image_eq_zero_of_notMem_tsupport hzeta
        have hfd0 := fderiv_of_notMem_tsupport ℝ hzeta
        have hf0 : f (coverPoint nu (S.atlas.charts s).chart zz).val = 0 := hetaPoint.symm.trans hz0
        have hj0 : (nu : ℝ) * actualNormalSurfaceDensity nu (S.metricData.surfaceMetrics s) z *
            J (coverPoint nu (S.atlas.charts s).chart zz) = 0 := by
          rw [← hcur]
          change actualNormalJetPairingOperator S hS s circle0 side anchor A z
            (actualCoordinateDerivativeTensor
              (fun a => fderiv ℝ eta z (EuclideanSpace.basisFun (Fin 4) ℝ a)) (T z)) = 0
          rw [hfd0,actualNormalJetPairingOperator_apply]
          simp only [actualCoordinateDerivativeTensor_apply,zero_apply,mul_zero,
            Finset.sum_const_zero,zero_smul,inner_zero_right]
        rw [hFzero z hzeta,hdensity]
        dsimp only [B,P]
        rw [hf0,zero_mul,zero_add,hj0]
    · have hzeta : z ∉ tsupport eta := fun hz => hzU (hetaSource hz)
      rw [hFzero z hzeta,actualFullNormalScalarDensity_zero]
      intro hzOff
      apply hzU
      have hzsource := hzOff.1
      simpa only [← hS.atlasReduction.1 s] using hzsource
  obtain ⟨hBi,hBint⟩ := actualFullNormalScalarDensity_transport S.completion nu hS.metric.1
    S.metricData hS.metric.2.1 S.measure hS.volume anchor.val s B F
    (hPi.aestronglyMeasurable.add hJm) hB0 hdict hFi
  have hJi : Integrable J S.measure := (hBi.sub hPi).congr
    (ae_of_all _ (fun q => by change (P q + J q) - P q = J q; ring))
  have hBi0 : (∫ q, B q ∂S.measure) = 0 := by
    rw [hFint] at hBint
    exact (mul_eq_zero.mp hBint).resolve_left (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hS.metric.1))
  refine ⟨hPi,hJi,?_⟩
  change (∫ q, P q ∂S.measure) = -(∫ q, J q ∂S.measure)
  rw [show B = fun q => P q+J q from rfl,integral_add hPi hJi] at hBi0
  linarith only [hBi0]

#print axioms exists_actualNormalTwoMaximal_physicalGreen
end KnotHolonomy.ContractRevision20261030.ActualNormalPhysicalGreen
end
