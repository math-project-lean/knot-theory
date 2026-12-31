import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualRefinedNativeCutoffAssembly
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002GivenReferenceCoreCoverRows
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualReferenceReverseNaturalityAssembly
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualReferenceReverseCoreAssembly
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualTargetReturnAssembly
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualReferenceTargetAssembly
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherActualCoverZeroIdentification
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002AxisBodyNativeAssembly
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualCompactLocalCorrectionAssembly
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualRetainedAxisPacket
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualRetainedAxisSourceMaps
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualAffineTargetRead
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualReferenceForwardAssembly
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002OrdinaryTargetAssembly
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002OrdinaryNativePacketRowsAssembly
import KnotHolonomy.ProofExecution20261113.OriginalASDScalarSameAffineHaarChartReadsAndReturnsItsPhysicalL2
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryAffineMeasure
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002OrdinaryActualRowsAssembly
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002OrdinaryNativeSolutionAssembly
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002SameReferenceBodyCommutators
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002SignedBodyAssembly
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryActualCutoffPhysicalSupport
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryActualReadIdentification
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisSignedCoefficientExtension
import Pro002V004.OriginalActualCutoffLocalSlot
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualRetainedAxisWindowMonotonicity
import Pro002V004.OriginalGivenNativeBodyAndHigherTools
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002GivenEndNonempty
import Pro002V004.OriginalRetainedBodyCompactReferenceEstimate
import Pro002V004.OriginalActualBodyLowAssemblyUnit03

-- Resolve original declarations across the separately scoped source units.
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholmPRO002ActualPartition

/- Preserved exact proof unit: KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002OrdinaryFullPacketAssembly -/
section ActualBodyLowUnit5
/- Original retained ordinary maps, exact signed rows and both corrected compact defects. -/

section ActualRetainedOrdinaryOuterCutoffProvider

noncomputable section
open Set Function Filter Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDRegularSourcePRO002OrdinaryAffineMeasure
open OriginalASDMeasuredPRO002OrdinaryNativeScalarExtension
open scoped Topology ContDiff Manifold
open private actual_compact_cutoff from
  KnotHolonomy.ProofExecution20261113.OriginalASDBodyChartParametrix
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualRetainedOrdinaryOuterCutoff
universe u

/-- A prescribed retained ordinary atom supplies the compact outer cutoff
used by its actual source and target returns. The affine frame, inner native
cutoff and all its support points are unchanged. -/
theorem same_retained_ordinary_atom_supplies_its_actual_native_and_coordinate_outer_cutoff
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) :
    letI := S.completion.ambientT2
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    let P := ASDGeometry.Complement S.completion
    ∀ (anchor : P) (L : Model 4 ≃L[ℝ] Model 4),
    let e := extChartAt (𝓡 4) anchor
    let coord := fun z : Model 4 => e anchor+L z
    let qMap := fun z : Model 4 => e.symm (coord z)
    ∀ (O Kc : Set (Model 4)), IsOpen O → IsCompact Kc → Kc ⊆ O →
      coord '' O ⊆ AdjointTensorChartReadout.chartDomain S.bundle S.adjoint anchor →
    ∀ (chi : P → ℝ), tsupport chi ⊆ qMap '' Kc →
    ∃ (Q : Set (Model 4)) (eta : Model 4 → ℝ) (outer : P → ℝ),
      IsCompact Q ∧ Q ⊆ O ∧ Kc ⊆ Q ∧
      ContDiff ℝ ∞ eta ∧ HasCompactSupport eta ∧ tsupport eta ⊆ coord '' Q ∧
      ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ outer ∧
      tsupport outer ⊆ e.source ∩ e ⁻¹' (coord '' Q) ∧
      (∀ q,outer q = (e.source ∩ e ⁻¹' (coord '' Q)).indicator (fun q => eta (e q)) q) ∧
      (∀ z ∈ coord '' Q,outer (e.symm z) = eta z) ∧
      (∀ z ∈ O,outer (qMap z) = eta (coord z)) ∧
      (∀ z ∈ Kc,∀ᶠ w in 𝓝 z,eta (coord w) = 1) ∧
      (∀ q,outer q * chi q = chi q) := by
  classical
  letI := S.completion.ambientT2
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro P anchor L e coord qMap O Kc hO hKc hKO hOU chi hChi
  obtain ⟨theta,hTheta,hThetaCompact,hThetaSupport,_hTheta01,hThetaOne⟩ :=
    actual_compact_cutoff hO hKc hKO
  let Q := tsupport theta
  have hQ : IsCompact Q := hThetaCompact
  have hQO : Q ⊆ O := hThetaSupport
  have hKQ : Kc ⊆ Q := by
    intro z hz
    apply subset_tsupport theta
    have hOne : theta z = 1 :=
      show z ∈ {w : Model 4 | theta w = 1} from interior_subset (hThetaOne hz)
    change theta z ≠ 0
    rw [hOne]
    exact one_ne_zero
  let back := fun z : Model 4 => L.symm (z-e anchor)
  have hBackSmooth : ContDiff ℝ ∞ back := L.symm.contDiff.comp (contDiff_id.sub contDiff_const)
  have hBackCoord (z : Model 4) : back (coord z) = z := by
    change L.symm (e anchor+L z-e anchor) = z
    rw [add_sub_cancel_left,L.symm_apply_apply]
  have hCoordBack (z : Model 4) : coord (back z) = z := by
    change e anchor+L (L.symm (z-e anchor)) = z
    rw [L.apply_symm_apply]
    abel
  let eta := theta ∘ back
  have hEta : ContDiff ℝ ∞ eta := hTheta.comp hBackSmooth
  have hRawQ : IsCompact (coord '' Q) := hQ.image (continuous_const.add L.continuous)
  have hRawQU : coord '' Q ⊆ AdjointTensorChartReadout.chartDomain S.bundle S.adjoint anchor :=
    (Set.image_mono hQO).trans hOU
  have hEtaSupport : tsupport eta ⊆ coord '' Q := by
    apply closure_minimal _ hRawQ.isClosed
    intro z hz
    exact ⟨back z,subset_tsupport theta hz,hCoordBack z⟩
  have hEtaCompact : HasCompactSupport eta :=
    hRawQ.of_isClosed_subset (isClosed_tsupport eta) hEtaSupport
  have hEtaCoord (z : Model 4) : eta (coord z) = theta z := by
    change theta (back (coord z)) = theta z
    rw [hBackCoord]
  have hEtaOne (z : Model 4) (hz : z ∈ Kc) :
      ∀ᶠ w in 𝓝 z,eta (coord w) = 1 := by
    filter_upwards [isOpen_interior.mem_nhds (hThetaOne hz)] with w hw
    rw [hEtaCoord]
    exact (show w ∈ {v : Model 4 | theta v = 1} from interior_subset hw)
  have hRawOne (z : Model 4) (hz : z ∈ Kc) :
      coord z ∈ interior {w : Model 4 | eta w = 1} := by
    apply mem_interior_iff_mem_nhds.mpr
    have hBackAt : Tendsto back (𝓝 (coord z)) (𝓝 z) := by
      have hTendsto := hBackSmooth.continuous.tendsto (coord z)
      rw [hBackCoord] at hTendsto
      exact hTendsto
    have hNear : ∀ᶠ w in 𝓝 z,theta w = 1 := by
      filter_upwards [isOpen_interior.mem_nhds (hThetaOne hz)] with w hw
      exact (show w ∈ {v : Model 4 | theta v = 1} from interior_subset hw)
    exact hBackAt.eventually hNear
  obtain ⟨outer,hOuter,_hOuterCompact,hOuterSupport,hOuterValue,hOuterReturn,hPlateau⟩ :=
    same_original_ordinary_chart_scalar_has_its_smooth_native_zero_extension
      S.completion anchor (coord '' Q) hRawQ (fun z hz => (hRawQU hz).1) eta hEta hEtaSupport
  have hChiPlateau : ∀ q ∈ tsupport chi,q ∈ e.source ∧ e q ∈ interior {z | eta z = 1} := by
    intro q hq
    obtain ⟨z,hz,rfl⟩ := hChi hq
    have hTarget := (hOU ⟨z,hKO hz,rfl⟩).1
    refine ⟨e.map_target hTarget,?_⟩
    change e (qMap z) ∈ interior {w | eta w = 1}
    rw [e.right_inv hTarget]
    exact hRawOne z hz
  have hOuterCoord (z : Model 4) (hz : z ∈ O) : outer (qMap z) = eta (coord z) := by
    have hTarget := (hOU ⟨z,hz,rfl⟩).1
    have hEq : e (qMap z) = coord z := e.right_inv hTarget
    rw [hOuterValue]
    by_cases hV : qMap z ∈ e.source ∩ e ⁻¹' (coord '' Q)
    · rw [Set.indicator_of_mem hV,hEq]
    · rw [Set.indicator_of_notMem hV]
      symm
      apply image_eq_zero_of_notMem_tsupport
      intro hs
      apply hV
      refine ⟨e.map_target hTarget,?_⟩
      change e (qMap z) ∈ coord '' Q
      rw [hEq]
      exact hEtaSupport hs
  exact ⟨Q,eta,outer,hQ,hQO,hKQ,hEta,hEtaCompact,hEtaSupport,hOuter,hOuterSupport,
    hOuterValue,hOuterReturn,hOuterCoord,hEtaOne,(hPlateau chi hChiPlateau).1⟩

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualRetainedOrdinaryOuterCutoff
end

end ActualRetainedOrdinaryOuterCutoffProvider

section OrdinaryTargetReverseIdentificationProvider

noncomputable section
open Set Function Filter MeasureTheory Manifold Bundle ContinuousLinearMap
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open OriginalASDRegularSourcePRO002HigherNativeTarget
open OriginalASDRegularSourcePRO002OrdinaryAffineMeasure
open OriginalASDRegularSourcePRO002HigherFullAxisAffineOrderedRead
open OriginalASDRegularSourcePRO002NativeBodyFullRankRead
open OriginalASDRegularSourcePRO002NativeBodyPeriodicRead
open OriginalASDRegularSourcePRO002OrdinaryRestrictedPeriodicRead
open OriginalASDMeasuredPRO002SignedTargetCoordinates
open OriginalASDMeasuredPRO002ActualSignedTargetTensors
open OriginalASDMeasuredPRO002ActualAffineTargetRead
open OriginalASDMeasuredPRO002OrdinaryTensorChartReturn
open OriginalASDMeasuredPRO002OrdinaryTargetPhysicalRead
open OriginalASDMeasuredPRO002OrdinaryTargetCompositions
open OriginalASDMeasuredPRO002SameNativePhysicalRepresentative
open OriginalASDMeasuredPRO002OrdinaryNativeZeroReturn
open scoped Topology ContDiff Manifold ENNReal
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 150000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002OrdinaryTargetReverseIdentification
universe u
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

/-- The actual encoded ordinary target equation on the support of the
original inner cutoff determines its native localized return. The proof
uses the original self-dual zero row, both original coordinate null-set
transfers and the same published target frame in both directions. -/
theorem same_literal_ordinary_target_equation_identifies_the_given_localized_return
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hGeom : S.GeometryConditions) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    let P := ASDGeometry.Complement S.completion
    letI : MeasurableSpace P := borel P
    let H := Lp (EuclideanSpace ℝ (Fin 12)) 2 S.measure
    let YT := ASDLinearization.TargetSpace S.measure 1
    let V0 := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 0
    let V2 := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 2 0
    let NV := WithLp 2 (V0 × V2)
    let nativeRead := fun (y : YT) (q : P) => WithLp.toLp 2
      ((WithLp.ofLp y).1 0 q,(WithLp.ofLp y).2 0 q)
    ∀ (TY : Submodule ℝ YT),
      (TY : Set YT) = ASDLinearization.TargetSet S.bundle S.adjoint S.atlas
        S.metricData.metric S.measure S.reference S.nativeAdjoint 1 →
    ∀ (IY : H ≃L[ℝ] TY) (targetFrame : P → EuclideanSpace ℝ (Fin 12) →ₗᵢ[ℝ] NV),
      (∀ y : H,nativeRead (IY y) =ᵐ[S.measure] fun q => targetFrame q (y q)) →
    ∀ (anchor : P) (L : Model 4 ≃L[ℝ] Model 4),
    let e := extChartAt (𝓡 4) anchor
    let x0 := e anchor
    let coord := fun z : Model 4 => x0+L z
    let qMap := fun z : Model 4 => e.symm (coord z)
    let tT := trivializationAt (Model 4) (TangentSpace (𝓡 4) (M := P)) anchor
    let dir := fun (z : Model 4) (i : Fin 4) =>
      tT.symmL ℝ (e.symm z) (L (EuclideanSpace.single i (1 : ℝ)))
    let gram : Model 4 → Matrix (Fin 4) (Fin 4) ℝ := fun z i j =>
      S.metricData.metric.tensor (e.symm z) (dir z i) (dir z j)
    let frameMat : Model 4 → Matrix (Fin 4) (Fin 4) ℝ := fun z i j =>
      (ASDGeometry.tangentCoordinates S.completion (e.symm z) (dir z j)).ofLp i
    ∀ (O Q : Set (Model 4)), IsCompact Q → Q ⊆ O →
      coord '' O ⊆ AdjointTensorChartReadout.chartDomain S.bundle S.adjoint anchor →
    ∀ (epsilon : ℝ),
      (∀ z ∈ coord '' Q,(gram z).PosDef) →
      (∀ z ∈ coord '' Q,(actualSignedTargetCrossBlock (gram z) epsilon).det ≠ 0) →
      (∀ z ∈ coord '' Q,ASDGeometry.volumeCoefficient S.completion S.metricData.metric (e.symm z) *
        (frameMat z).det = epsilon * Real.sqrt (gram z).det) →
    ∀ (R : TY →L[ℝ] OrdinaryWindowL2 O),
      (∀ (y : TY)
        (u0 : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference.val.val S.nativeAdjoint 0 0)
        (u2 : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference.val.val S.nativeAdjoint 2 0),
        y.val = WithLp.toLp 2 (u0.val,u2.val) →
        ∀ (T0 : ASDAdjoint.CovariantTensor S.bundle 0) (T2 : ASDAdjoint.CovariantTensor S.bundle 2),
          ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric S.measure
            S.reference.val.val S.nativeAdjoint 0 0 (fun _ => 1) u0 T0 →
          ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric S.measure
            S.reference.val.val S.nativeAdjoint 2 0 (fun _ => 1) u2 T2 →
          (fun z => R y z) =ᵐ[(volume : Measure (Model 4)).restrict O] fun z =>
            actualScalarTargetEncode (actualOrdinaryTensorRead S 0 anchor T0 (qMap z)) +
              actualAffineTwoTargetEncode L (actualOrdinaryTensorRead S 2 anchor T2 (qMap z))) →
    let V := e.source ∩ e ⁻¹' (coord '' Q)
    ∀ (eta : Model 4 → ℝ),
    let outer := V.indicator (fun q => eta (e q))
    let full := fun (u : PeriodicBodyL2) (q : P) => eta (e q) •
      actualSignedTargetRestore (gram (e q)) epsilon
        (u (physicalToTorus (L.symm (e q-x0))))
    ∀ (N : PeriodicBodyL2 →L[ℝ] H),
      (∀ u,nativeRead (IY (N u)) =ᵐ[S.measure]
        V.indicator (fun q => WithLp.toLp 2
          (actualOrdinaryNativeReturn S 0 anchor q (actualTargetAffineScalar L (full u q)),
           actualOrdinaryNativeReturn S 2 anchor q (actualTargetAffineTwo L (full u q))))) →
    ∀ (chi : P → ℝ), tsupport chi ⊆ V →
      (∀ q,outer q * chi q = chi q) →
    ∀ (MY : H →L[ℝ] H),
      (∀ y : H,nativeRead (IY (MY y)) =ᵐ[S.measure] fun q => chi q • nativeRead (IY y) q) →
    ∀ (y : H) (u : PeriodicBodyL2),
      (∀ᵐ z ∂(volume : Measure (Model 4)).restrict O,chi (qMap z) ≠ 0 →
        R (IY y) z = u (physicalToTorus z)) →
      MY y = MY (N u) := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro P
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  intro H YT V0 V2 NV nativeRead TY hTY IY targetFrame hFrame anchor L e x0 coord qMap
    tT dir gram frameMat O Q hQ hQO hOU epsilon hPos hDet hVolume R hR V eta outer full
    N hN chi hChiV hPlateau MY hMY y u hEncoded
  have hRawQ : IsCompact (coord '' Q) := hQ.image (continuous_const.add L.continuous)
  have hRawQU : coord '' Q ⊆ AdjointTensorChartReadout.chartDomain S.bundle S.adjoint anchor :=
    (Set.image_mono hQO).trans hOU
  obtain ⟨hV,eLocal,hLocalEq,hELocal⟩ :=
    same_compact_ordinary_coordinate_is_nonsingular_for_its_original_measure
      S hGeom anchor (coord '' Q) hRawQ (fun z hz => (hRawQU hz).1)
  let back := actualAffineCoordinateEquiv (-L.symm x0) L.symm
  have hBack (z : Model 4) : back z = L.symm (z-x0) := by
    change -L.symm x0+L.symm z = _
    rw [map_sub]
    abel
  have hCoordBack (z : Model 4) : coord (back z) = z := by
    change x0+L (back z) = z
    rw [hBack,L.apply_symm_apply]
    abel
  have hBackCoord (z : Model 4) : back (coord z) = z := by
    rw [hBack]
    change L.symm (x0+L z-x0) = z
    rw [add_sub_cancel_left,L.symm_apply_apply]
  have hPre : back ⁻¹' Q = coord '' Q := by
    ext z
    constructor
    · intro hz
      exact ⟨back z,hz,hCoordBack z⟩
    · rintro ⟨x,hx,rfl⟩
      change back (coord x) ∈ Q
      rw [hBackCoord]
      exact hx
  have hBackMeasure : Measure.QuasiMeasurePreserving back
      ((volume : Measure (Model 4)).restrict (coord '' Q))
      ((volume : Measure (Model 4)).restrict Q) := by
    have h := same_original_affine_coordinate_is_nonsingular_on_its_actual_restrictions
      (-L.symm x0) L.symm Q
    change Measure.QuasiMeasurePreserving back
      ((volume : Measure (Model 4)).restrict (back ⁻¹' Q))
      ((volume : Measure (Model 4)).restrict Q) at h
    rw [hPre] at h
    exact h
  have hQOmeas : (volume : Measure (Model 4)).restrict Q ≤ volume.restrict O :=
    Measure.restrict_mono hQO le_rfl
  have hyNative : (IY y).val ∈ ASDLinearization.TargetSet S.bundle S.adjoint S.atlas
      S.metricData.metric S.measure S.reference S.nativeAdjoint 1 := by
    rw [←hTY]
    exact (IY y).property
  let u0 : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 0 0 :=
    ⟨(WithLp.ofLp (IY y).val).1,actual_original_target_scalar_jet_mem_sobolev_set S 1 _ hyNative⟩
  let u2 : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 2 0 :=
    ⟨(WithLp.ofLp (IY y).val).2,actual_original_target_two_form_jet_mem_sobolev_set S 1 _ hyNative⟩
  obtain ⟨T0,hPhysical0,hZero0⟩ := same_original_native_vector_has_its_literal_physical_tensor
    S 0 0 (fun _ => 1) u0
  obtain ⟨T2,hPhysical2,hZero2⟩ := same_original_native_vector_has_its_literal_physical_tensor
    S 2 0 (fun _ => 1) u2
  have hLiteral := hR (IY y) u0 u2 rfl T0 T2 hPhysical0 hPhysical2
  have hEquationLocal := hELocal.ae (hBackMeasure.ae (ae_mono hQOmeas hEncoded))
  have hRLocal := hELocal.ae (hBackMeasure.ae (ae_mono hQOmeas hLiteral))
  have hSelf := original_low_target_has_same_selfdual_zero_row S (IY y).val hyNative
  have hLocal : ∀ᵐ q ∂S.measure.restrict V,chi q ≠ 0 →
      nativeRead (IY (N u)) q = eta (e q) • nativeRead (IY y) q := by
    filter_upwards [ae_restrict_of_ae (hN u),hEquationLocal,hRLocal,hLocalEq,
      ae_restrict_of_ae hSelf,ae_restrict_mem hV.measurableSet] with q hn heq hr he hs hq
    intro hc
    have hqT : q ∈ tT.baseSet := by
      change q ∈ (chartAt (Model 4) anchor).source
      rw [← extChartAt_source (𝓡 4) anchor]
      exact hq.1
    have hqF : q ∈ (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) anchor).baseSet := by
      have hF := (hRawQU hq.2).2
      change e.symm (e q) ∈
        (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) anchor).baseSet at hF
      rw [e.left_inv hq.1] at hF
      exact hF
    have hQMap : qMap (back (e q)) = q := by
      change e.symm (coord (back (e q))) = q
      rw [hCoordBack,e.left_inv hq.1]
    change eLocal q = e q at he
    change chi (qMap (back (eLocal q))) ≠ 0 →
      R (IY y) (back (eLocal q)) = u (physicalToTorus (back (eLocal q))) at heq
    change R (IY y) (back (eLocal q)) =
      actualScalarTargetEncode (actualOrdinaryTensorRead S 0 anchor T0 (qMap (back (eLocal q)))) +
        actualAffineTwoTargetEncode L (actualOrdinaryTensorRead S 2 anchor T2 (qMap (back (eLocal q)))) at hr
    rw [he,hQMap] at hr heq
    have hu : u (physicalToTorus (L.symm (e q-x0))) =
        actualScalarTargetEncode (actualOrdinaryTensorRead S 0 anchor T0 q) +
          actualAffineTwoTargetEncode L (actualOrdinaryTensorRead S 2 anchor T2 q) := by
      rw [←hBack]
      exact (heq hc).symm.trans hr
    have hNative2 : CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel S.metricData.metric q
        ASDDomains.coefficientBasis (T2 q) ∈ nativeSelfDualValues S q := by
      rw [hZero2,one_smul]
      exact hs
    have hReturn :
        actualOrdinaryTensorReturn S 0 anchor
          (actualTargetAffineScalar L (actualSignedTargetRestore (gram (e q)) epsilon
            (actualScalarTargetEncode (actualOrdinaryTensorRead S 0 anchor T0 q) +
              actualAffineTwoTargetEncode L (actualOrdinaryTensorRead S 2 anchor T2 q)))) q = T0 q ∧
        actualOrdinaryTensorReturn S 2 anchor
          (actualTargetAffineTwo L (actualSignedTargetRestore (gram (e q)) epsilon
            (actualScalarTargetEncode (actualOrdinaryTensorRead S 0 anchor T0 q) +
              actualAffineTwoTargetEncode L (actualOrdinaryTensorRead S 2 anchor T2 q)))) q = T2 q := by
      have h := same_original_ordinary_target_survives_its_signed_read_and_return
        S anchor q L hqT hqF epsilon
      have hPosQ := hPos (e q) hq.2
      dsimp only [gram,dir] at hPosQ
      rw [e.left_inv hq.1] at hPosQ
      have hDetQ := hDet (e q) hq.2
      dsimp only [gram,dir] at hDetQ
      rw [e.left_inv hq.1] at hDetQ
      have hVolumeQ := hVolume (e q) hq.2
      dsimp only [gram,dir,frameMat] at hVolumeQ
      rw [e.left_inv hq.1] at hVolumeQ
      have hRestore := h hPosQ hDetQ hVolumeQ T0 T2 hNative2
      dsimp only [gram,dir]
      rw [e.left_inv hq.1]
      exact hRestore
    rw [hn,Set.indicator_of_mem hq]
    change WithLp.toLp 2 (_,_) = _
    simp only [full,hu,map_smul]
    change WithLp.toLp 2
      (eta (e q) • CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
        S.metricData.metric q ASDDomains.coefficientBasis
          (actualOrdinaryTensorReturn S 0 anchor _ q),
       eta (e q) • CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
        S.metricData.metric q ASDDomains.coefficientBasis
          (actualOrdinaryTensorReturn S 2 anchor _ q)) = _
    rw [hReturn.1,hReturn.2,hZero0,hZero2]
    simp only [one_smul]
    rfl
  apply same_published_native_target_read_is_faithful S.measure targetFrame
    (fun y => nativeRead (IY y)) hFrame
  filter_upwards [hMY y,hMY (N u),(ae_restrict_iff' hV.measurableSet).mp hLocal]
    with q hy hn hl
  rw [hy,hn]
  by_cases hc : chi q = 0
  · rw [hc,zero_smul,zero_smul]
  · have hq : q ∈ V := hChiV (subset_tsupport chi hc)
    rw [hl hq hc,smul_smul]
    have hProduct : chi q * eta (e q) = chi q := by
      have h := hPlateau q
      change V.indicator (fun q => eta (e q)) q * chi q = chi q at h
      rw [Set.indicator_of_mem hq] at h
      exact (mul_comm _ _).trans h
    rw [hProduct]

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002OrdinaryTargetReverseIdentification
end

end OrdinaryTargetReverseIdentificationProvider

section OrdinaryActualReferenceReverseProvider

noncomputable section
open Set Function Filter MeasureTheory Manifold Bundle ContinuousLinearMap
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm
open OriginalASDSelectedSourceUsesItsActualFrames
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open OriginalASDRegularSourcePRO002OrdinaryRankOneTensorReturn
open OriginalASDMeasuredPRO002OrdinaryRankOneTensorReturn
open OriginalASDRegularSourcePRO002OrdinaryHomCoordinates
open OriginalASDRegularSourcePRO002OrdinaryAnchoredHomRead
open OriginalASDRegularSourcePRO002OrdinaryAffineHomRead
open OriginalASDMeasuredPRO002OrdinaryCompactHomCores
open OriginalASDMeasuredPRO002ActualOrdinaryReturnedFourierCores
open OriginalASDMeasuredPRO002OrdinaryReturnedFourierGerms
open OriginalASDRegularSourcePRO002BodyNativeReturnCompletion
open OriginalASDRegularSourcePRO002NativeBodyFullRankRead
open OriginalASDRegularSourcePRO002NativeBodyPeriodicRead
open OriginalASDRegularSourcePRO002BodyFirstGraphEquivalence
open OriginalASDRegularSourcePRO002ActualPeriodicFirstCommutator
open scoped Topology ContDiff Manifold ENNReal BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 180000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002OrdinaryActualReferenceReverse
universe u v
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : NormedAddCommGroup BodyHom := ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ BodyHom := ContinuousLinearMap.toNormedSpace

open OriginalASDMeasuredPRO002AffineBodyFirstReads
open private periodicDifferential_value graphDerivative read0 from
  KnotHolonomy.ProofExecution20261113.OriginalASDBodyChartParametrix
open private affine_chart_transfers_ae from
  KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002AxisBodyNativeAssembly

/-- Literal value of the same finite Fourier graph under its given periodic
operator. This ordinary-only proof uses the existing original zero and
first Fourier reads directly. -/
private theorem ordinaryFourierPeriodicValue
    (A : Fin 4 → Model 4 → BodyValue →L[ℝ] BodyValue) (hA : ∀ j,Continuous (A j))
    (B : Model 4 → BodyValue →L[ℝ] BodyValue) (hB : Continuous B)
    (c : BodyDenseCoefficients) :
    (fun z => actualPeriodicFirstBodyOperator A hA B hB
      (actualBodyFourierCoefficients c) z) =ᵐ[(volume : Measure PeriodicBodyTorus)]
    fun z => (∑ j : Fin 4,A j (physicalBoxRead z)
      (fderiv ℝ (bodyDenseSmooth c) (physicalBoxRead z) (EuclideanSpace.single j (1 : ℝ)))) +
        B (physicalBoxRead z) (bodyDenseSmooth c (physicalBoxRead z)) := by
  filter_upwards [periodicDifferential_value A hA B hB (actualBodyFourierCoefficients c),
    bodyDenseSmooth_zero_read c,ae_all_iff.mpr (bodyDenseSmooth_first_read c)] with z hp hz hd
  refine hp.trans ?_
  change (∑ j : Fin 4,A j (physicalBoxRead z)
      (graphDerivative j (actualBodyFourierCoefficients c) z)) +
    B (physicalBoxRead z) (read0 (actualBodyFourierCoefficients c) z) = _
  change ∀ j : Fin 4,graphDerivative j (actualBodyFourierCoefficients c) z =
    fderiv ℝ (bodyDenseSmooth c) (physicalBoxRead z) (EuclideanSpace.single j (1 : ℝ)) at hd
  change read0 (actualBodyFourierCoefficients c) z = bodyDenseSmooth c (physicalBoxRead z) at hz
  simp_rw [hd]
  rw [hz]

/-- The literal ordinary Fourier output is read on the same physical window.
Only the identity physical Haar chart is used here; the retained ordinary
native affine frame is not selected or modified by this calculation. -/
private theorem ordinaryFourierWindowValue
    (O : Set (Model 4)) (hCompactO : IsCompact (closure O))
    (hBoxO : closure O ⊆ physicalOpenBox)
    (A : Fin 4 → Model 4 → BodyValue →L[ℝ] BodyValue) (hA : ∀ j,Continuous (A j))
    (B : Model 4 → BodyValue →L[ℝ] BodyValue) (hB : Continuous B)
    (c : BodyDenseCoefficients) :
    (fun z => actualPeriodicFirstBodyOperator A hA B hB (actualBodyFourierCoefficients c)
      (physicalToTorus z)) =ᵐ[(volume : Measure (Model 4)).restrict O] fun z =>
      (∑ j : Fin 4,A j z (fderiv ℝ (bodyDenseSmooth c) z (EuclideanSpace.single j (1 : ℝ)))) +
        B z (bodyDenseSmooth c z) := by
  let idL : Model 4 ≃L[ℝ] Model 4 := ContinuousLinearEquiv.refl ℝ (Model 4)
  have hJac : 0 < |LinearMap.det idL.toLinearEquiv.toLinearMap| :=
    abs_pos.mpr idL.toLinearEquiv.isUnit_det'.ne_zero
  have hMap :=
    OriginalASDRegularSourcePRO002OrdinaryAffineMeasure.same_affine_coordinate_pushes_volume_by_its_original_determinant
      (0 : Model 4) idL
  have hClosureBox : closure O ⊆ (fun z : Model 4 => 0+idL z) ''
      {z : Model 4 | ∀ i : Fin 4,z.ofLp i ∈ Ioc (-Real.pi) Real.pi} := by
    intro z hz
    refine ⟨z,(fun i => ⟨(hBoxO hz i).1,(hBoxO hz i).2.le⟩),?_⟩
    simp only [idL,ContinuousLinearEquiv.refl_apply,zero_add]
  let back := fun z : Model 4 => idL.symm (z-0)
  let coord := fun z : Model 4 => (0 : Model 4)+idL z
  let chart := coord ∘ physicalBoxRead
  let chartInv := fun z : Model 4 => physicalToTorus (back z)
  let mass : ℝ := ((2*Real.pi)^4)⁻¹ * |LinearMap.det idL.toLinearEquiv.toLinearMap|⁻¹
  obtain ⟨hEmb,hMP,hLeft,hRight,_read,_ret,_hRead,_hRet,_hRetNorm,_hReadNorm,
      _hReadRet,_hRetRead⟩ :=
    OriginalASDScalarSameAffineHaarChartReadsAndReturnsItsPhysicalL2.the_same_affine_physical_Haar_chart_has_its_exact_measured_read_and_return
      BodyValue (0 : Model 4) idL hJac hMap (closure O) hCompactO hClosureBox
  have hMass : 0 < mass := mul_pos
    (inv_pos.mpr (pow_pos (mul_pos (by norm_num) Real.pi_pos) _)) (inv_pos.mpr hJac)
  have hBoxRead (z : Model 4) (hz : z ∈ closure O) :
      physicalBoxRead (chartInv z) = back z := by
    have h := congrArg (fun y : Model 4 => idL.symm (y-0)) (hRight z hz)
    change idL.symm (0+idL (physicalBoxRead (chartInv z))-0) = back z at h
    simpa only [add_sub_cancel_left,ContinuousLinearEquiv.symm_apply_apply] using h
  have hOperator := ordinaryFourierPeriodicValue A hA B hB c
  have hPull := affine_chart_transfers_ae volume (closure O) chart chartInv hEmb
    (ENNReal.ofReal mass) (ne_of_gt (ENNReal.ofReal_pos.mpr hMass)) hMP hLeft _ hOperator
  have hLiteral : (fun z => actualPeriodicFirstBodyOperator A hA B hB
      (actualBodyFourierCoefficients c) (chartInv z)) =ᵐ[(volume : Measure (Model 4)).restrict (closure O)]
      fun z => (∑ j : Fin 4,A j (back z)
        (fderiv ℝ (bodyDenseSmooth c) (back z) (EuclideanSpace.single j (1 : ℝ)))) +
          B (back z) (bodyDenseSmooth c (back z)) := by
    filter_upwards [hPull,ae_restrict_mem hCompactO.measurableSet] with z hz hzO
    change actualPeriodicFirstBodyOperator A hA B hB (actualBodyFourierCoefficients c)
        (chartInv z) =
      (∑ j : Fin 4,A j (physicalBoxRead (chartInv z))
        (fderiv ℝ (bodyDenseSmooth c) (physicalBoxRead (chartInv z))
          (EuclideanSpace.single j (1 : ℝ)))) +
        B (physicalBoxRead (chartInv z)) (bodyDenseSmooth c (physicalBoxRead (chartInv z))) at hz
    rw [hBoxRead z hzO] at hz
    exact hz
  have h := ae_mono (Measure.restrict_mono (show O ⊆ closure O from subset_closure) le_rfl) hLiteral
  filter_upwards [h] with z hz
  simpa only [chartInv,back,idL,ContinuousLinearEquiv.refl_symm,
    ContinuousLinearEquiv.refl_apply,sub_zero] using hz

/-- The same returned original Fourier cores identify the actual localized
reverse reference square. Native source admission is provided by the given
actual return; the actual signed target inverse is used through its local
encoded-row identification. Both maps are fixed before this proof. -/
theorem same_actual_ordinary_fourier_returns_intertwine_the_given_original_reference
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hFrame : ActualSourceFrameReads S)
    (hGeom : S.GeometryConditions) (hν : ν ≠ 0) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    let P := ASDGeometry.Complement S.completion
    letI : MeasurableSpace P := borel P
    let XT := ASDLinearization.SourceSpace S.measure 1
    let YT := ASDLinearization.TargetSpace S.measure 1
    let Native := originalNativeSobolevSubmodule S 1 1
    ∀ (SX : Submodule ℝ XT) (TY : Submodule ℝ YT)
      (H : Type v) [NormedAddCommGroup H] [NormedSpace ℝ H]
      (IY : H ≃L[ℝ] TY) (Pref : SX →L[ℝ] TY)
      (anchor : P) (L : Model 4 ≃L[ℝ] Model 4),
    let e := extChartAt (𝓡 4) anchor
    let center := e anchor
    let coord := fun z : Model 4 => center+L z
    let qMap := fun z : Model 4 => e.symm (coord z)
    ∀ (O Q Kc : Set (Model 4)), IsOpen O → IsCompact (closure O) →
      closure O ⊆ physicalOpenBox → IsCompact Q → Q ⊆ O → Kc ⊆ O →
      coord '' O ⊆ AdjointTensorChartReadout.chartDomain S.bundle S.adjoint anchor →
    let rawQ := coord '' Q
    let V := e.source ∩ e ⁻¹' rawQ
    let flatO := (volume : Measure (Model 4)).restrict O
    let flatQ := (volume : Measure (Model 4)).restrict rawQ
    ∀ (outer chi : P → ℝ), ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ outer → tsupport outer ⊆ V →
    ∀ (eta : Model 4 → ℝ), ContDiff ℝ ∞ eta → HasCompactSupport eta → tsupport eta ⊆ rawQ →
      (∀ z ∈ O,outer (qMap z) = eta (coord z)) →
      (∀ z ∈ Kc,∀ᶠ w in 𝓝 z,eta (coord w) = 1) →
      (∀ z ∈ O,chi (qMap z) ≠ 0 → z ∈ Kc) →
    ∀ (Aphys Aper : Fin 4 → Model 4 → BodyValue →L[ℝ] BodyValue)
      (Bphys Bper : Model 4 → BodyValue →L[ℝ] BodyValue)
      (hAper : ∀ j,Continuous (Aper j)) (hBper : Continuous Bper),
      (∀ z ∈ Kc,∀ i,Aphys i z = Aper i z) →
      (∀ z ∈ Kc,Bphys z = Bper z) →
    let Pper := actualPeriodicFirstBodyOperator Aper hAper Bper hBper
    ∀ (J0 : SX →L[ℝ] Lp BodyValue 2 flatO)
      (JD : Fin 4 → SX →L[ℝ] Lp BodyValue 2 flatO)
      (Rlow : TY →L[ℝ] Lp BodyValue 2 flatO),
      (∀ (b : ASDLinearization.InputCore S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference S.nativeAdjoint 1) (x : SX),
        x.val = ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference.val.val S.nativeAdjoint 1 1 b →
        let F := fun z => affineBodyHomRead L
          (anchoredHomRead ASDAdjoint.AdjointModel anchor b.val.val (coord z))
        ((fun z => J0 x z) =ᵐ[flatO] F) ∧
        ∀ i : Fin 4,(fun z => JD i x z) =ᵐ[flatO]
          fun z => fderiv ℝ F z (EuclideanSpace.single i (1 : ℝ))) →
      (∀ x : SX,∀ᵐ z ∂flatO,
        Rlow (Pref x) z = (∑ i : Fin 4,Aphys i z (JD i x z)) + Bphys z (J0 x z)) →
    ∀ (J : actualRieszFirstBodyGraph →L[ℝ] Lp BodyHom 2 flatQ)
      (Rnative : actualRieszFirstBodyGraph →L[ℝ] Native)
      (R : actualRieszFirstBodyGraph →L[ℝ] SX),
      (∀ u : actualRieszFirstBodyGraph,(fun z => J u z) =ᵐ[flatQ]
        fun z => eta z • affineBodyHomReturn L
          (actualRieszFirstBodyValue u (physicalToTorus (L.symm (z-center))))) →
      (∀ u : actualRieszFirstBodyGraph,
        (fun q => (Rnative u : ASDDomains.JetSpace S.measure 1 1) 0 q) =ᵐ[S.measure]
          fun q => CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
            S.metricData.metric q ASDDomains.coefficientBasis
            (tensorOfActualHom S.completion S.bundle
              (fun p => outer p • actualHomChartReturn S.completion S.bundle S.adjoint anchor
                (fun _ => J u (e q)) p) q)) →
      (∀ u,(R u : XT) = (Rnative u : ASDDomains.JetSpace S.measure 1 1)) →
    ∀ (N : PeriodicBodyL2 →L[ℝ] H) (MY : H →L[ℝ] H),
      (∀ (y : TY) (u : PeriodicBodyL2),
        (∀ᵐ z ∂flatO,chi (qMap z) ≠ 0 → Rlow y z = u (physicalToTorus z)) →
        MY (IY.symm y) = MY (N u)) →
      MY.comp (IY.symm.toContinuousLinearMap.comp (Pref.comp R)) =
        (MY.comp N).comp Pper := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro P
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  intro XT YT Native SX TY H _ _ IY Pref anchor L e center coord qMap O Q Kc hO hCompactO
    hBoxO hQ hQO hKO hOU rawQ V flatO flatQ outer chi hOuter hOuterV eta hEta hEtaCompact
    hEtaQ hOuterCoord hEtaOne hChiK Aphys Aper Bphys Bper hAper hBper hA hB Pper
    J0 JD Rlow hCore hRow J Rnative R hJ hR hTransfer N MY hIdentify
  have hRawQ : IsCompact rawQ := hQ.image (continuous_const.add L.continuous)
  have hRawQU : rawQ ⊆ AdjointTensorChartReadout.chartDomain S.bundle S.adjoint anchor :=
    (Set.image_mono hQO).trans hOU
  have hRawBox : rawQ ⊆ coord ''
      {z : Model 4 | ∀ i : Fin 4,z.ofLp i ∈ Ioc (-Real.pi) Real.pi} := by
    rintro _ ⟨z,hz,rfl⟩
    refine ⟨z,?_,rfl⟩
    intro i
    exact ⟨(hBoxO (subset_closure (hQO hz)) i).1,
      (hBoxO (subset_closure (hQO hz)) i).2.le⟩
  let left := MY.comp (IY.symm.toContinuousLinearMap.comp (Pref.comp R))
  let right := (MY.comp N).comp Pper
  have hFourier (c : BodyDenseCoefficients) :
      left (actualBodyFourierCoefficients c) = right (actualBodyFourierCoefficients c) := by
    obtain ⟨_hThetaSmooth,_hThetaSupport,b,hTensor,hNative⟩ :=
      same_given_ordinary_return_keeps_its_literal_original_fourier_cores
        S hFrame hGeom hν anchor center L rawQ hRawQ hRawQU hRawBox
          outer hOuter hOuterV eta hEta hEtaCompact hEtaQ J Rnative hJ hR c
    have hCoreValue : (R (actualBodyFourierCoefficients c)).val =
        ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference.val.val S.nativeAdjoint 1 1 b := by
      rw [hTransfer]
      exact congrArg (fun x : Native => x.val) hNative.symm
    obtain ⟨hZero,hFirst⟩ := hCore b (R (actualBodyFourierCoefficients c)) hCoreValue
    let F := fun z => affineBodyHomRead L
      (anchoredHomRead ASDAdjoint.AdjointModel anchor b.val.val (coord z))
    have hGerm (z : Model 4) (hz : z ∈ Kc) :
        F z = bodyDenseSmooth c z ∧ fderiv ℝ F z = fderiv ℝ (bodyDenseSmooth c) z := by
      have h := same_actual_ordinary_return_keeps_the_literal_inner_first_germ
        S anchor center L O hO hOU outer eta hOuterCoord (bodyDenseSmooth c)
          z (hKO hz) (hEtaOne z hz)
      simpa only [F,hTensor] using h
    have hOutput := same_completed_ordinary_row_has_the_literal_plateau_value
      O Kc Aphys Aper Bphys Bper hA hB (J0 (R (actualBodyFourierCoefficients c)))
        (fun i => JD i (R (actualBodyFourierCoefficients c)))
        (Rlow (Pref (R (actualBodyFourierCoefficients c)))) F (bodyDenseSmooth c)
        hZero hFirst hGerm (hRow (R (actualBodyFourierCoefficients c)))
    have hPerO := ordinaryFourierWindowValue O hCompactO hBoxO Aper hAper Bper hBper c
    apply hIdentify (Pref (R (actualBodyFourierCoefficients c)))
      (Pper (actualBodyFourierCoefficients c))
    filter_upwards [hOutput,hPerO,ae_restrict_mem hO.measurableSet] with z ho hp hz
    intro hc
    exact (ho (hChiK z hz hc)).trans hp.symm
  have hDense : DenseRange actualBodyFourierCoefficients :=
    fun u => same_actual_body_fourier_coefficients_are_dense u
  apply ContinuousLinearMap.ext
  exact congrFun (hDense.equalizer left.continuous right.continuous (funext hFourier))

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002OrdinaryActualReferenceReverse
end

end OrdinaryActualReferenceReverseProvider

section ActualRetainedOrdinaryFullPacketProvider

noncomputable section
open Set Function Filter MeasureTheory Manifold Bundle ContinuousLinearMap
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm OriginalASDDataToCoulombQuotient
open OriginalASDSelectedSourceUsesItsActualFrames
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open OriginalASDRegularSourcePRO002RealizationNativeTargetDimension
open OriginalASDRegularSourcePRO002NativeBodyFullRankRead
open OriginalASDRegularSourcePRO002NativeBodyPeriodicRead
open OriginalASDRegularSourcePRO002BodyFirstGraphEquivalence
open OriginalASDRegularSourcePRO002ActualPeriodicFirstCommutator
open OriginalASDRegularSourcePRO002HigherOrdinaryTwelveCoordinates
open OriginalASDRegularSourcePRO002HigherFullAxisSignedPrincipal
open OriginalASDRegularSourcePRO002HigherFullAxisSignedCoefficientExtension
open OriginalASDRegularSourcePRO002HigherOrdinarySmoothReferenceGain (referenceCovariantMatrix)
open OriginalASDRegularSourcePRO002OrdinaryAnchoredHomRead
open OriginalASDRegularSourcePRO002OrdinaryHomCoordinates
open OriginalASDRegularSourcePRO002OrdinaryAffineHomRead
open OriginalASDRegularSourcePRO002OrdinaryAffineTangentReturn
open OriginalASDRegularSourcePRO002OrdinaryAffineMeasure
open OriginalASDRegularSourcePRO002OrdinaryRestrictedPeriodicRead
open OriginalASDRegularSourcePRO002OrdinaryActualCutoffPhysicalSupport
open OriginalASDRegularSourcePRO002OrdinaryActualReadIdentification
open OriginalASDRegularSourcePRO002OrdinaryActualPartitionLeftEstimates
open OriginalASDRegularSourcePRO002OrdinaryCompactHilbertRemainder
open OriginalASDMeasuredPRO002SignedOrdinaryCompletedRows
open OriginalASDMeasuredPRO002SignedTargetCoordinates
open OriginalASDMeasuredPRO002ActualSignedTargetTensors
open OriginalASDMeasuredPRO002ActualAffineTargetRead
open OriginalASDMeasuredPRO002OrdinaryTensorChartReturn
open OriginalASDMeasuredPRO002ActualOrdinarySignedTargetReturn
open OriginalASDMeasuredPRO002OrdinaryTargetPhysicalRead
open OriginalASDMeasuredPRO002OrdinaryTargetSquareProduct
open OriginalASDMeasuredPRO002OrdinaryTargetCompositions
open OriginalASDMeasuredPRO002OrdinaryTargetReverseIdentification
open OriginalASDMeasuredPRO002OrdinaryActualReferenceForward
open OriginalASDMeasuredPRO002OrdinaryActualReferenceReverse
open OriginalASDMeasuredPRO002OrdinaryActualSourceRoundtrip
open OriginalASDMeasuredPRO002OrdinaryPhysicalSourceRead
open OriginalASDMeasuredPRO002OrdinaryBodyNativeMaps
open OriginalASDMeasuredPRO002ActualRetainedOrdinaryOuterCutoff
open OriginalASDMeasuredPRO002SameReferenceBodyCommutators
open OriginalASDMeasuredPRO002SignedBodyParametrices
open Pro002V004.OriginalSignedNativeCompactLeftBound
open scoped Topology ContDiff Manifold ENNReal BigOperators InnerProductSpace Matrix.Norms.Elementwise
open private color_dimension from
  KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeBodyFullRankRead
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 18000000
set_option synthInstance.maxHeartbeats 400000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualRetainedOrdinaryFullPacket
universe u v
open OriginalASDRegularSourcePRO002RealizationDifferentialRows
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : NormedAddCommGroup BodyHom := ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ BodyHom := ContinuousLinearMap.toNormedSpace

/-- Every atom of the supplied original normalized ordinary family has its
actual native source and target maps, both exact original commutators, and
both compact defects. The retained affine frame, native cutoff operators,
reference operator and compact connection difference are supplied once.
No local row, native admission, inverse identity or target return is an
additional hypothesis. -/
theorem same_retained_ordinary_atoms_supply_the_actual_compact_gluing_packet :
    ∃ delta > (0 : ℝ), delta < 1/16 ∧
    ∀ {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk nu omega) (hFrame : ActualSourceFrameReads S)
      (hGeom : S.GeometryConditions) (hNu : nu ≠ 0),
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace P := borel P
    let mu := S.measure
    let H := Lp (EuclideanSpace ℝ (Fin 12)) 2 mu
    let XT := ASDLinearization.SourceSpace mu 1
    let YT := ASDLinearization.TargetSpace mu 1
    let Core := ASDLinearization.InputCore S.bundle S.adjoint S.atlas S.metricData.metric
      mu S.reference S.nativeAdjoint 1
    let jet := ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric mu
      S.reference.val.val S.nativeAdjoint 1 1
    let nativeRead := fun (y : YT) (q : P) => WithLp.toLp 2
      ((WithLp.ofLp y).1 0 q,(WithLp.ofLp y).2 0 q)
    ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ S.weight → (∀ q,0 < S.weight q) →
    ∀ (anchor : P) (L : Model 4 ≃L[ℝ] Model 4),
    let e := extChartAt (𝓡 4) anchor
    let coord := fun z : Model 4 => e anchor+L z
    let qMap := fun z : Model 4 => e.symm (coord z)
    let dir := fun (z : Model 4) (i : Fin 4) =>
      mfderiv (𝓡 4) (𝓡 4) qMap z (EuclideanSpace.single i (1 : ℝ))
    let gram : Model 4 → Matrix (Fin 4) (Fin 4) ℝ := fun z i j =>
      S.metricData.metric.tensor (qMap z) (dir z i) (dir z j)
    let frameMat : Model 4 → Matrix (Fin 4) (Fin 4) ℝ := fun z i j =>
      (ASDGeometry.tangentCoordinates G (qMap z) (dir z j)).ofLp i
    ∀ (Uhat : Set (Model 4)), IsOpen Uhat → IsCompact (closure Uhat) →
      closure Uhat ⊆ coord ⁻¹' AdjointTensorChartReadout.chartDomain S.bundle S.adjoint anchor →
      closure Uhat ⊆ physicalOpenBox →
      (∀ z ∈ closure Uhat,(gram z).PosDef ∧
        (∀ i j : Fin 4, |(1 : Matrix (Fin 4) (Fin 4) ℝ) i j-(gram z)⁻¹ i j| ≤ delta) ∧
        ASDGeometry.volumeCoefficient G S.metricData.metric (qMap z) * (frameMat z).det =
          Real.sqrt (gram z).det) →
    ∀ (O Kc : Set (Model 4)), IsOpen O → IsCompact (closure O) → closure O ⊆ Uhat →
      IsCompact Kc → Kc ⊆ O →
    ∀ (chi : P → ℝ), ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ chi → tsupport chi ⊆ qMap '' Kc →
    ∀ (SX : Submodule ℝ XT)
      (hSX : (SX : Set XT) = ASDLinearization.SourceSet S.bundle S.adjoint S.atlas
        S.metricData.metric mu S.reference S.nativeAdjoint 1)
      (TY : Submodule ℝ YT)
      (hTY : (TY : Set YT) = ASDLinearization.TargetSet S.bundle S.adjoint S.atlas
        S.metricData.metric mu S.reference S.nativeAdjoint 1)
      (X : Type v) [NormedAddCommGroup X] [NormedSpace ℝ X]
      (IX : X ≃L[ℝ] SX) (IY : H ≃L[ℝ] TY)
      (targetFrame : P → EuclideanSpace ℝ (Fin 12) →ₗᵢ[ℝ] NativePointRows),
      (∀ y : H,nativeRead (IY y) =ᵐ[mu] fun q => targetFrame q (y q)) →
    ∀ (Pref : X →L[ℝ] H),
      ASDLinearization.Realizes S.bundle S.adjoint S.atlas S.metricData.metric
        mu S.reference S.nativeAdjoint 1 S.weight 0 SX TY
        (IY.toContinuousLinearMap.comp (Pref.comp IX.symm.toContinuousLinearMap)) →
    ∀ (M : X →L[ℝ] X) (MY Dcut : H →L[ℝ] H) (Jsharp : X →L[ℝ] H),
      (∀ x : X,(fun q => (IX (M x) : XT) 0 q) =ᵐ[mu]
        fun q => chi q • (IX x : XT) 0 q) →
      (∀ (b : Core) (x : X),(IX x : XT) = jet b →
        ∃ bchi : Core,bchi.val.val = (fun q => chi q • b.val.val q) ∧
          (IX (M x) : XT) = jet bchi) →
      IsCompactOperator Jsharp →
      Pref.comp M = MY.comp Pref+Dcut.comp Jsharp →
      (∀ y : H,nativeRead (IY (MY y)) =ᵐ[mu]
        fun q => chi q • nativeRead (IY y) q) →
    ∀ (Kref : X →L[ℝ] H),IsCompactOperator Kref → Kref.comp M = MY.comp Kref →
    ∃ (BS : X →L[ℝ] actualRieszFirstBodyGraph)
      (Rnative : actualRieszFirstBodyGraph →L[ℝ] originalNativeSobolevSubmodule S 1 1)
      (R : actualRieszFirstBodyGraph →L[ℝ] X)
      (T : H →L[ℝ] PeriodicBodyL2) (N : PeriodicBodyL2 →L[ℝ] H)
      (Pper : actualRieszFirstBodyGraph →L[ℝ] PeriodicBodyL2)
      (Ai Bi : PeriodicBodyL2 →L[ℝ] actualRieszFirstBodyGraph),
      let correction := T.comp (Kref.comp R)
      let Pi := Pper+correction
      (∀ u,(IX (R u) : XT) = (Rnative u : ASDDomains.JetSpace S.measure 1 1)) ∧
      (∀ u,(IX (R u) : XT) ∈ ASDLinearization.SourceSet S.bundle S.adjoint S.atlas
        S.metricData.metric mu S.reference S.nativeAdjoint 1) ∧
      R.comp BS = M ∧ (MY.comp N).comp T = MY ∧ N.comp (T.comp MY) = MY ∧
      SameOrdinaryCutoffHilbertLeftBounds Pref Pref M ∧
      (M.comp R).comp BS = M.comp M ∧
      (MY.comp N).comp (T.comp MY) = MY.comp MY ∧
      (T.comp MY).comp (Pref+Kref) = Pi.comp BS-(T.comp Dcut).comp Jsharp ∧
      (Pref+Kref).comp (M.comp R) = (MY.comp N).comp Pi+Dcut.comp (Jsharp.comp R) ∧
      IsCompactOperator Jsharp ∧ IsCompactOperator (Jsharp.comp R) ∧ IsCompactOperator correction ∧
      ContinuousLinearMap.id ℝ actualRieszFirstBodyGraph-Ai.comp Pi =
        (ContinuousLinearMap.id ℝ actualRieszFirstBodyGraph-Ai.comp Pper)-Ai.comp correction ∧
      ContinuousLinearMap.id ℝ PeriodicBodyL2-Pi.comp Bi =
        (ContinuousLinearMap.id ℝ PeriodicBodyL2-Pper.comp Bi)-correction.comp Bi ∧
      IsCompactOperator (ContinuousLinearMap.id ℝ actualRieszFirstBodyGraph-Ai.comp Pi) ∧
      IsCompactOperator (ContinuousLinearMap.id ℝ PeriodicBodyL2-Pi.comp Bi) := by
  classical
  obtain ⟨deltaP,hDeltaP,hDeltaP16,hPeriodic⟩ :=
    same_retained_inverse_gram_smallness_gives_its_signed_periodic_coefficients
  obtain ⟨deltaT,hDeltaT,_hDeltaT16,hTargetSmall⟩ :=
    same_retained_inverse_gram_bound_controls_both_signed_target_cross_blocks
  let delta := min deltaP deltaT
  refine ⟨delta,lt_min hDeltaP hDeltaT,(min_le_left _ _).trans_lt hDeltaP16,?_⟩
  intro K disk nu omega S hFrame hGeom hNu G P
  letI := G.ambientT2
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientSecondCountable
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  letI : ∀ q : P,NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  letI : ∀ q : P,InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  letI : ∀ q : P,NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  letI : ∀ q : P,IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  letI : ∀ q : P,FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  letI : ∀ q : P,CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  letI : ∀ q : P,NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P,InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P,NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  intro mu H XT YT Core jet nativeRead hWeight hWeightPos anchor L e coord qMap dir gram
    frameMat Uhat hUhat hCompactUhat hChartUhat hBoxUhat hCell O Kc hO hCompactO hOUhat
    hKc hKO chi hChi hChiSupport SX hSX TY hTY X _ _ IX IY targetFrame hTargetFrame
    Pref hPref M MY Dcut Jsharp hMZero hMCore hJsharp hCommutator hMY Kref hKref hKLocal
  let basis := stdOrthonormalBasis ℝ ASDAdjoint.AdjointModel
  let colorIdx := fun i : Fin 3 => Fin.cast color_dimension.symm i
  let kappa := fun (i j l : Fin 3) =>
    basis.repr (originalModelCommutatorBilinear (basis (colorIdx j)) (basis (colorIdx l))) (colorIdx i)
  have hVolume (z : Model 4) (hz : z ∈ Uhat) :
      ASDGeometry.volumeCoefficient G S.metricData.metric (qMap z) * (frameMat z).det =
        (1 : ℝ)*Real.sqrt (gram z).det := by
    simpa only [one_mul] using (hCell z (subset_closure hz)).2.2
  obtain ⟨gV,A0,hGram,hPos,hMetric,hPhi,hPhiPos,hA0,hA0Value,hGamma,hRows⟩ :=
    same_original_Pa_has_its_actual_completed_signed_ordinary_physical_rows
      S hGeom hWeight hWeightPos color_dimension anchor L Uhat hUhat hCompactUhat hChartUhat
        1 hVolume
  let Gamma := fun (z : Model 4) (i j l : Fin 4) =>
    (originalCoverChristoffelLinear gV z (EuclideanSpace.single i 1)
      (EuclideanSpace.single j 1)).ofLp l
  let phi := fun z : Model 4 => S.weight (qMap z)
  let Aphys := fun (i : Fin 4) (z : Model 4) => signedPrincipal (gram z) 1 i
  let Bphys := signedLowerCoefficient kappa gram 1 Gamma A0 phi
  have hOU : O ⊆ Uhat := subset_closure.trans hOUhat
  have hTarget (z : Model 4) (hz : z ∈ Uhat) : coord z ∈ e.target :=
    (hChartUhat (subset_closure hz)).1
  have hTargetO (z : Model 4) (hz : z ∈ O) : coord z ∈ e.target := hTarget z (hOU hz)
  have hChartO : coord '' O ⊆ AdjointTensorChartReadout.chartDomain S.bundle S.adjoint anchor := by
    rintro _ ⟨z,hz,rfl⟩
    exact hChartUhat (subset_closure (hOU hz))
  have hOBox : O ⊆ physicalOpenBox := hOU.trans (subset_closure.trans hBoxUhat)
  have hClosureOBox : closure O ⊆ physicalOpenBox :=
    hOUhat.trans (subset_closure.trans hBoxUhat)
  let jac := |LinearMap.det L.toLinearEquiv.toLinearMap|
  let rho := fun z : Model 4 => jac*AdjointCoordinateDensity.density
    G S.metricData.metric anchor (coord z)
  let Omega := e.source ∩ e ⁻¹' (coord '' O)
  let flatO := (volume : Measure (Model 4)).restrict O
  let phys := flatO.withDensity (fun z => ENNReal.ofReal (rho z))
  obtain ⟨hJac,hRho,hRhoPos,_⟩ :=
    OriginalASDRegularSourcePRO002OrdinaryOriginalAffineVolume.same_original_metric_volume_supplies_its_actual_affine_physical_measure
      G S.metricData.metric mu hGeom.volume anchor L Uhat hUhat hTarget
  have hMeasured : Measure.map qMap phys = mu.restrict Omega :=
    (OriginalASDRegularSourcePRO002OrdinaryOriginalAffineVolume.same_original_metric_volume_supplies_its_actual_affine_physical_measure
      G S.metricData.metric mu hGeom.volume anchor L O hO hTargetO).2.2.2
  let PrefNative := IY.toContinuousLinearMap.comp (Pref.comp IX.symm.toContinuousLinearMap)
  let Mnative := IX.toContinuousLinearMap.comp (M.comp IX.symm.toContinuousLinearMap)
  have hFrozenZero : (fun q : P => (0 : ℝ) • (0 : ASDAdjoint.CovariantTensor S.bundle 1) q) =
      (0 : ASDAdjoint.CovariantTensor S.bundle 1) := by
    funext q
    exact zero_smul ℝ ((0 : ASDAdjoint.CovariantTensor S.bundle 1) q)
  have hPrefFrozen : ASDLinearization.Realizes S.bundle S.adjoint S.atlas S.metricData.metric
      mu S.reference S.nativeAdjoint 1 S.weight
        (fun q : P => (0 : ℝ) • (0 : ASDAdjoint.CovariantTensor S.bundle 1) q)
        SX TY PrefNative := by
    rw [hFrozenZero]
    exact hPref
  obtain ⟨_hPrincipal,hCompleted⟩ := hRows (fun _ => 0) (fun _ => 0)
  obtain ⟨J0,JD,Rlow,hCore,hWeak,hTargetPhysical,hPhysicalRow⟩ :=
    hCompleted O hO hCompactO hOUhat hRho hRhoPos hMeasured SX TY hSX hTY PrefNative hPrefFrozen
  have hCoreHom (b : Core) (x : SX) (hx : x.val = jet b) :
      let F := fun z => affineBodyHomRead L
        (anchoredHomRead ASDAdjoint.AdjointModel anchor b.val.val (coord z))
      ((fun z => J0 x z) =ᵐ[flatO] F) ∧
        ∀ i : Fin 4,(fun z => JD i x z) =ᵐ[flatO]
          fun z => fderiv ℝ F z (EuclideanSpace.single i (1 : ℝ)) := by
    intro F
    obtain ⟨_hSmooth,hZero,hFirst⟩ := hCore b x hx
    have hSame := same_actual_ordinary_twelve_read_and_hom_field_have_the_same_first_derivative
      G S.bundle S.adjoint color_dimension anchor L O hO hTargetO b.val.val
    constructor
    · filter_upwards [ae_restrict_mem hO.measurableSet,hZero] with z hz hh
      exact hh.trans (hSame z hz).1
    · intro i
      filter_upwards [ae_restrict_mem hO.measurableSet,hFirst i] with z hz hh
      rw [hh,(hSame z hz).2]
  have hMCoreNative (b : Core) :
      ∃ bchi : Core,bchi.val.val = (fun q => chi q • b.val.val q) ∧
        Mnative (actualOriginalCoreInSourceSubmodule S 1 SX hSX b) =
          actualOriginalCoreInSourceSubmodule S 1 SX hSX bchi := by
    let xb := actualOriginalCoreInSourceSubmodule S 1 SX hSX b
    obtain ⟨bchi,hField,hJet⟩ := hMCore b (IX.symm xb) (by
      simp only [IX.apply_symm_apply]
      rfl)
    refine ⟨bchi,hField,Subtype.ext ?_⟩
    exact hJet
  have hSupportNative := same_original_native_cutoff_has_its_actual_five_physical_slot_supports
    S anchor L O Kc hO hKc hKO hTargetO SX hSX J0 JD
      (fun b => hCoreHom b (actualOriginalCoreInSourceSubmodule S 1 SX hSX b) rfl)
      chi hChiSupport Mnative hMCoreNative
  let JX := J0.comp IX.toContinuousLinearMap
  let DX := fun i => (JD i).comp IX.toContinuousLinearMap
  let Jcut := JX.comp M
  let Dslot := fun i => (DX i).comp M
  have hSupport (x : X) : ∀ᵐ z ∂flatO,z ∉ Kc →
      Jcut x z = 0 ∧ ∀ i : Fin 4,Dslot i x z = 0 := by
    have h := hSupportNative (IX x)
    change ∀ᵐ z ∂flatO,z ∉ Kc →
      J0 (IX (M (IX.symm (IX x)))) z = 0 ∧
        ∀ i : Fin 4,JD i (IX (M (IX.symm (IX x)))) z = 0 at h
    rw [IX.symm_apply_apply] at h
    exact h
  obtain ⟨periodize,restrictBody,BS,hPeriodize,hRestrict,hPeriodInverse,hBSZero,hBSSlots,
      hBSBack,_hBSCompact⟩ :=
    same_restricted_ordinary_read_enters_the_original_riesz_first_graph O Kc hO hOBox hKc hKO
      Jcut Dslot (fun x => hWeak (IX (M x))) hSupport
  obtain ⟨Q,eta,outer,hQ,hQO,hKQ,hEta,hEtaCompact,hEtaQ,hOuter,hOuterV,hOuterValue,
      hOuterReturn,hOuterCoord,hPlateau,hOuterChi⟩ :=
    same_retained_ordinary_atom_supplies_its_actual_native_and_coordinate_outer_cutoff
      S anchor L O Kc hO hKc hKO hChartO chi hChiSupport
  let rawQ := coord '' Q
  let V := e.source ∩ e ⁻¹' rawQ
  let flatQ := (volume : Measure (Model 4)).restrict rawQ
  have hRawQ : IsCompact rawQ := hQ.image (continuous_const.add L.continuous)
  have hRawChart : rawQ ⊆ AdjointTensorChartReadout.chartDomain S.bundle S.adjoint anchor :=
    (Set.image_mono hQO).trans hChartO
  have hRawBox : rawQ ⊆ coord ''
      {z : Model 4 | ∀ i : Fin 4,z.ofLp i ∈ Ioc (-Real.pi) Real.pi} := by
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨z,(fun i => ⟨(hOBox (hQO hz) i).1,(hOBox (hQO hz) i).2.le⟩),rfl⟩
  obtain ⟨theta,hTheta,hThetaCompact,hThetaU,hTheta01,hThetaOne,Aper,Bper,hAper,hBper,
      hPerCoeffs,hCoeffs,hSmall⟩ :=
    hPeriodic Uhat Q gram 1 kappa Gamma A0 phi hUhat hQ (hQO.trans hOU)
      (subset_closure.trans hBoxUhat) (Or.inl rfl) hGram hGamma hA0 hPhi
      (fun z hz => ⟨hPos z hz,
        (fun i j => ((hCell z (subset_closure hz)).2.1 i j).trans (min_le_left _ _)),
        hPhiPos z hz⟩)
  have hMatchA (z : Model 4) (hz : z ∈ Q) (i : Fin 4) : Aper i z = Aphys i z := by
    have hzBox : z ∈ {x : Model 4 | ∀ i : Fin 4,x.ofLp i ∈ Icc (-Real.pi) Real.pi} :=
      fun j => ⟨(hOBox (hQO hz) j).1.le,(hOBox (hQO hz) j).2.le⟩
    have ht : theta z = 1 :=
      interior_subset (s := {w : Model 4 | theta w = 1}) (hThetaOne hz)
    rw [(hCoeffs z hzBox).1 i,ht,one_smul]
    dsimp only [Aphys]
    abel
  have hMatchB (z : Model 4) (hz : z ∈ Q) : Bper z = Bphys z := by
    have hzBox : z ∈ {x : Model 4 | ∀ i : Fin 4,x.ofLp i ∈ Icc (-Real.pi) Real.pi} :=
      fun j => ⟨(hOBox (hQO hz) j).1.le,(hOBox (hQO hz) j).2.le⟩
    have ht : theta z = 1 :=
      interior_subset (s := {w : Model 4 | theta w = 1}) (hThetaOne hz)
    rw [(hCoeffs z hzBox).2,ht,one_smul]
  let Pper := actualPeriodicFirstBodyOperator Aper (fun i => (hAper i).continuous)
    Bper hBper.continuous
  obtain ⟨J,Rnative,hJ,hNative,_hNativeSupport,hTransfer⟩ :=
    actual_source_frames_return_the_same_ordinary_periodic_graph.{u,v}
      S hFrame hGeom hNu anchor (e anchor) L rawQ hRawQ hRawChart hRawBox
        outer hOuter hOuterV eta hEta hEtaCompact hEtaQ
  obtain ⟨R,hWhole⟩ := hTransfer X SX hSX IX
  have hAdmission (u : actualRieszFirstBodyGraph) : (IX (R u) : XT) ∈
      ASDLinearization.SourceSet S.bundle S.adjoint S.atlas S.metricData.metric mu
        S.reference S.nativeAdjoint 1 := by
    rw [←hSX]
    exact (IX (R u)).property
  let fiber := fun z : Model 4 =>
    (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) anchor).continuousLinearMapAt ℝ (qMap z)
  let lit := fun (p : ℕ) (T : ASDAdjoint.CovariantTensor S.bundle p) (z : Model 4) =>
    (WithLp.toLp 2 (fun i : TensorHSReadout.Index 4 (Module.finrank ℝ ASDAdjoint.AdjointModel) p =>
      basis.repr (fiber z (T (qMap z) (fun j => dir z (i.1 j)))) i.2) : FullRead p)
  have hCoreZero (b : Core) (x : SX) (hx : x.val = jet b) :
      (fun z => J0 x z) =ᵐ[flatO] fun z => oneReadTwelve color_dimension (lit 1 b.val.val z) := by
    filter_upwards [(hCore b x hx).2.1] with z hz
    rw [hz]
    apply PiLp.ext
    intro i
    rw [oneReadTwelve_value]
    change basis.repr (fiber z (b.val.val (qMap z) ![dir z i.2])) (colorIdx i.1) =
      basis.repr (fiber z (b.val.val (qMap z) (fun _ : Fin 1 => dir z i.2))) (colorIdx i.1)
    have hVec : (fun _ : Fin 1 => dir z i.2) = ![dir z i.2] := by
      funext j
      fin_cases j
      rfl
    rw [hVec]
  have hRestriction (x : SX) :
      (ContinuousLinearMap.id ℝ SX x).val = actualOriginalJetRestriction S 1 1 1 (by omega) x.val := by
    apply PiLp.ext
    intro j
    rfl
  have hForwardSource (x : X) (Tfield : ASDAdjoint.CovariantTensor S.bundle 1)
      (hTfield : ∀ q : P,CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
        S.metricData.metric q ASDDomains.coefficientBasis (Tfield q) = (IX (M x) : XT) 0 q) :
      (fun z => JX (M x) z) =ᵐ[flatO] fun z => affineBodyHomRead L
        (anchoredHomRead ASDAdjoint.AdjointModel anchor Tfield (coord z)) := by
    obtain ⟨jets,_hJets,hZero,_hFirst,hLiteral⟩ :=
      same_original_higher_source_has_its_actual_physical_hom_zero_and_first_reads
        S hGeom hWeight hWeightPos anchor L Uhat O hUhat hO hCompactO hOUhat
          (subset_closure.trans hChartUhat) hRho hRhoPos hMeasured
          color_dimension 1 (by omega) SX SX hSX (ContinuousLinearMap.id ℝ SX) hRestriction
          J0 JD hCoreZero hWeak (IX (M x)) Tfield hTfield
    rw [hZero] at hLiteral
    exact hLiteral
  have hBackQO : (fun z : Model 4 => L.symm (z-e anchor)) '' rawQ ⊆ O := by
    rintro _ ⟨z,⟨w,hw,rfl⟩,rfl⟩
    change L.symm (e anchor+L w-e anchor) ∈ O
    rw [add_sub_cancel_left,L.symm_apply_apply]
    exact hQO hw
  have hRoundtrip : R.comp BS = M :=
    same_actual_ordinary_read_and_return_recover_the_given_native_cutoff
      S hGeom anchor (e anchor) L rawQ O hRawQ hRawChart hBackQO eta outer chi
        hOuterV hOuterReturn hOuterChi SX hSX X IX M hMZero JX BS restrictBody hRestrict
        hBSBack hForwardSource J Rnative R hJ hNative hWhole
  let tT := trivializationAt (Model 4) (TangentSpace (𝓡 4) (M := P)) anchor
  let rawDir := fun (z : Model 4) (i : Fin 4) =>
    tT.symmL ℝ (e.symm z) (L (EuclideanSpace.single i (1 : ℝ)))
  let rawGram : Model 4 → Matrix (Fin 4) (Fin 4) ℝ := fun z i j =>
    S.metricData.metric.tensor (e.symm z) (rawDir z i) (rawDir z j)
  let rawFrame : Model 4 → Matrix (Fin 4) (Fin 4) ℝ := fun z i j =>
    (ASDGeometry.tangentCoordinates G (e.symm z) (rawDir z j)).ofLp i
  have hDir (z : Model 4) (hz : z ∈ Uhat) (i : Fin 4) : rawDir (coord z) i = dir z i := by
    have hBase : qMap z ∈ tT.baseSet := by
      change qMap z ∈ (chartAt (Model 4) anchor).source
      rw [← extChartAt_source (𝓡 4) anchor]
      exact e.map_target (hTarget z hz)
    have hRead := actual_affine_chart_tangent_has_its_same_anchored_read
      anchor L z (hTarget z hz) (EuclideanSpace.single i (1 : ℝ))
    exact (congrArg (tT.symmL ℝ (qMap z)) hRead).symm.trans
      (tT.symmL_continuousLinearMapAt (R := ℝ) hBase _)
  have hRawGram (z : Model 4) (hz : z ∈ Uhat) : rawGram (coord z) = gram z := by
    funext i j
    change S.metricData.metric.tensor (qMap z) (rawDir (coord z) i) (rawDir (coord z) j) = _
    rw [hDir z hz i,hDir z hz j]
  have hRawFrame (z : Model 4) (hz : z ∈ Uhat) : rawFrame (coord z) = frameMat z := by
    funext i j
    change (ASDGeometry.tangentCoordinates G (qMap z) (rawDir (coord z) j)).ofLp i = _
    rw [hDir z hz j]
  let back := fun z : Model 4 => L.symm (z-e anchor)
  have hBackCoord (z : Model 4) : back (coord z) = z := by
    change L.symm (e anchor+L z-e anchor) = z
    rw [add_sub_cancel_left,L.symm_apply_apply]
  have hCoordBack (z : Model 4) : coord (back z) = z := by
    change e anchor+L (L.symm (z-e anchor)) = z
    rw [L.apply_symm_apply]
    abel
  let W := back ⁻¹' Uhat
  have hBackSmooth : ContDiff ℝ ∞ back := L.symm.contDiff.comp (contDiff_id.sub contDiff_const)
  have hW : IsOpen W := hUhat.preimage hBackSmooth.continuous
  have hRawQW : rawQ ⊆ W := by
    rintro _ ⟨z,hz,rfl⟩
    change back (coord z) ∈ Uhat
    rw [hBackCoord]
    exact hOU (hQO hz)
  have hRawGBack (z : Model 4) (hz : z ∈ W) : rawGram z = gram (back z) := by
    have h := hRawGram (back z) hz
    rw [hCoordBack] at h
    exact h
  have hRawSmooth : ContDiffOn ℝ ∞ rawGram W :=
    (hGram.comp hBackSmooth.contDiffOn (fun z hz => hz)).congr hRawGBack
  have hRawPos (z : Model 4) (hz : z ∈ W) : (rawGram z).PosDef := by
    rw [hRawGBack z hz]
    exact hPos (back z) hz
  have hRawDet (z : Model 4) (hz : z ∈ W) :
      (actualSignedTargetCrossBlock (rawGram z) 1).det ≠ 0 := by
    rw [hRawGBack z hz]
    exact hTargetSmall (gram (back z)) (hPos (back z) hz)
      (fun i j => ((hCell (back z) (subset_closure hz)).2.1 i j).trans (min_le_right _ _))
      1 (Or.inl rfl)
  have hRawVolume (z : Model 4) (hz : z ∈ rawQ) :
      ASDGeometry.volumeCoefficient G S.metricData.metric (e.symm z) * (rawFrame z).det =
        (1 : ℝ)*Real.sqrt (rawGram z).det := by
    obtain ⟨w,hw,rfl⟩ := hz
    rw [hRawGram w (hOU (hQO hw)),hRawFrame w (hOU (hQO hw))]
    exact hVolume w (hOU (hQO hw))
  obtain ⟨N,hN⟩ := actual_measured_signed_ordinary_targets_return_through_the_same_original_IY
    S hFrame hGeom TY hTY IY targetFrame hTargetFrame anchor L W rawQ hW hRawQ hRawQW
      hRawChart hRawBox 1 hRawSmooth hRawPos hRawDet hRawVolume eta hEta hEtaQ
  have hTargetRead (y : TY)
      (u0 : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric mu
        S.reference.val.val S.nativeAdjoint 0 0)
      (u2 : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric mu
        S.reference.val.val S.nativeAdjoint 2 0)
      (hy : y.val = WithLp.toLp 2 (u0.val,u2.val))
      (T0 : ASDAdjoint.CovariantTensor S.bundle 0) (T2 : ASDAdjoint.CovariantTensor S.bundle 2)
      (hT0 : ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric
        mu S.reference.val.val S.nativeAdjoint 0 0 (fun _ => 1) u0 T0)
      (hT2 : ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric
        mu S.reference.val.val S.nativeAdjoint 2 0 (fun _ => 1) u2 T2) :
      (fun z => Rlow y z) =ᵐ[flatO] fun z =>
        actualScalarTargetEncode (actualOrdinaryTensorRead S 0 anchor T0 (qMap z)) +
          actualAffineTwoTargetEncode L (actualOrdinaryTensorRead S 2 anchor T2 (qMap z)) := by
    filter_upwards [hTargetPhysical y u0 u2 hy T0 T2 hT0 hT2,
      ae_restrict_mem hO.measurableSet] with z hz hzo
    exact hz.trans (same_original_ordinary_target_has_its_literal_anchored_affine_encode
      S anchor L T0 T2 z color_dimension (hTargetO z hzo))
  obtain ⟨T,Reta,hTDefinition,hReta,_hTargetPeriodic,hSquare⟩ :=
    same_actual_ordinary_target_read_and_return_have_their_outer_cutoff_square
      S hGeom TY hTY IY anchor L O Q hQ hQO hChartO 1
        (fun z hz => hRawPos z (hRawQW hz)) (fun z hz => hRawDet z (hRawQW hz)) hRawVolume
        eta hEta.continuous hEtaQ periodize restrictBody hRestrict hPeriodInverse Rlow hTargetRead
        N hN
  have hSquare' (y : H) : nativeRead (IY (N (T y))) =ᵐ[mu]
      fun q => (outer q)^2 • nativeRead (IY y) q := by
    simpa only [←funext hOuterValue] using hSquare y
  obtain ⟨hTargetLeft,hTargetRight⟩ :=
    same_actual_ordinary_plateau_square_gives_both_target_cutoff_compositions mu
      targetFrame (fun y => nativeRead (IY y)) hTargetFrame chi outer hOuterChi T N MY hSquare' hMY
  have hReferenceNative (x : SX) : ∀ᵐ z ∂flatO,
      Rlow (PrefNative x) z = (∑ i : Fin 4,Aphys i z (JD i x z))+Bphys z (J0 x z) := by
    simpa only [Aphys,Bphys,signedLowerCoefficient,referenceCovariantMatrix,
      kappa,basis,colorIdx,Gamma,phi,zero_mul,add_zero] using hPhysicalRow x
  have hReferenceCut (x : X) : ∀ᵐ z ∂flatO,
      (Rlow.comp IY.toContinuousLinearMap) (Pref (M x)) z =
        (∑ i : Fin 4,Aphys i z (Dslot i x z))+Bphys z (Jcut x z) := by
    have h := hReferenceNative (IX (M x))
    change ∀ᵐ z ∂flatO,
      Rlow (IY (Pref (IX.symm (IX (M x))))) z =
        (∑ i : Fin 4,Aphys i z (JD i (IX (M x)) z))+Bphys z (J0 (IX (M x)) z) at h
    rw [IX.symm_apply_apply] at h
    exact h
  have hEtaOne (z : Model 4) (hz : z ∈ Kc) : eta (coord z) = 1 :=
    mem_of_mem_nhds (s := {w : Model 4 | eta (coord w) = 1}) (hPlateau z hz)
  have hForward : Pper.comp BS = T.comp (Pref.comp M) :=
    same_original_ordinary_completed_rows_intertwine_the_given_target_periodizer
      O Kc hO.measurableSet periodize hPeriodize Pref M Jcut Dslot BS hBSZero hBSSlots hSupport
        Aphys Aper Bphys Bper (fun i => (hAper i).continuous) hBper.continuous
        (fun z hz i => hMatchA z (hKQ hz) i) (fun z hz => hMatchB z (hKQ hz))
        (Rlow.comp IY.toContinuousLinearMap) Reta (fun z => eta (coord z)) hEtaOne hReta
        hReferenceCut T hTDefinition
  have hChiV : tsupport chi ⊆ V := by
    intro q hq
    obtain ⟨z,hz,rfl⟩ := hChiSupport hq
    refine ⟨e.map_target (hTargetO z (hKO hz)),?_⟩
    change e (qMap z) ∈ rawQ
    rw [e.right_inv (hTargetO z (hKO hz))]
    exact ⟨z,hKQ hz,rfl⟩
  have hIdentify (y : TY) (u : PeriodicBodyL2)
      (hEncoded : ∀ᵐ z ∂flatO,chi (qMap z) ≠ 0 → Rlow y z = u (physicalToTorus z)) :
      MY (IY.symm y) = MY (N u) := by
    apply same_literal_ordinary_target_equation_identifies_the_given_localized_return
      S hGeom TY hTY IY targetFrame hTargetFrame anchor L O Q hQ hQO hChartO 1
        (fun z hz => hRawPos z (hRawQW hz)) (fun z hz => hRawDet z (hRawQW hz)) hRawVolume
        Rlow hTargetRead eta N hN chi hChiV
        (fun q => by rw [←hOuterValue q]; exact hOuterChi q) MY hMY
        (IY.symm y) u
    change ∀ᵐ z ∂flatO,chi (qMap z) ≠ 0 →
      Rlow (IY (IY.symm y)) z = u (physicalToTorus z)
    rw [IY.apply_symm_apply]
    exact hEncoded
  have hChiK (z : Model 4) (hz : z ∈ O) (hc : chi (qMap z) ≠ 0) : z ∈ Kc := by
    obtain ⟨w,hw,heq⟩ := hChiSupport (subset_tsupport chi hc)
    have hcEq := congrArg e heq
    rw [e.right_inv (hTargetO w (hKO hw)),e.right_inv (hTargetO z hz)] at hcEq
    have hwz : w = z := L.injective (add_left_cancel hcEq)
    exact hwz ▸ hw
  let Rsx := IX.toContinuousLinearMap.comp R
  have hReverseNative :=
    same_actual_ordinary_fourier_returns_intertwine_the_given_original_reference
      S hFrame hGeom hNu SX TY H IY PrefNative anchor L O Q Kc hO hCompactO hClosureOBox
        hQ hQO hKO hChartO outer chi hOuter hOuterV eta hEta hEtaCompact hEtaQ
        hOuterCoord hPlateau hChiK Aphys Aper Bphys Bper
        (fun i => (hAper i).continuous) hBper.continuous
        (fun z hz i => (hMatchA z (hKQ hz) i).symm) (fun z hz => (hMatchB z (hKQ hz)).symm)
        J0 JD Rlow hCoreHom hReferenceNative J Rnative Rsx hJ hNative hWhole N MY hIdentify
  have hReverse : MY.comp (Pref.comp R) = (MY.comp N).comp Pper := by
    apply ContinuousLinearMap.ext
    intro u
    have h := DFunLike.congr_fun hReverseNative u
    change MY (IY.symm (IY (Pref (IX.symm (IX (R u)))))) = MY (N (Pper u)) at h
    rw [IY.symm_apply_apply,IX.symm_apply_apply] at h
    exact h
  have hCommon := same_signed_native_maps_supply_the_original_compact_left_bound
    Pref M BS R T MY Dcut Jsharp hJsharp 1 (Or.inl rfl)
      Aper hAper Bper hBper.continuous hSmall hRoundtrip hForward hCommutator
  obtain ⟨hSS,hTT,_hReferenceLeft,_hReferenceRight,_hSharp,_hSharpReturn⟩ :=
    the_same_actual_reference_maps_keep_both_sharp_commutators_and_square_cutoffs
      Pref Pper BS R M MY T N Jsharp Dcut hJsharp hRoundtrip hTargetLeft hForward hReverse hCommutator
  obtain ⟨hGlobal,hLocal,hCorrection,hJG,hJH⟩ :=
    the_same_actual_reference_packet_supplies_both_rough_sharp_rows
      Pref Kref Pper BS R M MY T N Jsharp Dcut hJsharp hKref
        hRoundtrip hTargetLeft hForward hReverse hCommutator hKLocal
  obtain ⟨_GS,_GT,Ai,Bi,_hGS,_hGT,_hAi,_hBi,_hLeftValue,_hRightValue,
      hLeftBase,hRightBase⟩ :=
    same_retained_signed_body_operator_has_two_riesz_parametrices
      1 (Or.inl rfl) Aper hAper (fun i n x => (hPerCoeffs n x).1 i)
        Bper hBper (fun n x => (hPerCoeffs n x).2) hSmall
  let correction := T.comp (Kref.comp R)
  let Pi := Pper+correction
  have hLeft : ContinuousLinearMap.id ℝ actualRieszFirstBodyGraph-Ai.comp Pi =
      (ContinuousLinearMap.id ℝ actualRieszFirstBodyGraph-Ai.comp Pper)-Ai.comp correction := by
    change ContinuousLinearMap.id ℝ actualRieszFirstBodyGraph-Ai.comp (Pper+correction) = _
    rw [ContinuousLinearMap.comp_add]
    abel
  have hRight : ContinuousLinearMap.id ℝ PeriodicBodyL2-Pi.comp Bi =
      (ContinuousLinearMap.id ℝ PeriodicBodyL2-Pper.comp Bi)-correction.comp Bi := by
    change ContinuousLinearMap.id ℝ PeriodicBodyL2-(Pper+correction).comp Bi = _
    rw [ContinuousLinearMap.add_comp]
    abel
  have hLeftCompact : IsCompactOperator (ContinuousLinearMap.id ℝ actualRieszFirstBodyGraph-Ai.comp Pi) := by
    rw [hLeft]
    exact hLeftBase.sub (hCorrection.clm_comp Ai)
  have hRightCompact : IsCompactOperator (ContinuousLinearMap.id ℝ PeriodicBodyL2-Pi.comp Bi) := by
    rw [hRight]
    exact hRightBase.sub (hCorrection.comp_clm Bi)
  exact ⟨BS,Rnative,R,T,N,Pper,Ai,Bi,hWhole,hAdmission,hRoundtrip,hTargetLeft,hTargetRight,hCommon,
    hSS,hTT,hGlobal,hLocal,hJG,hJH,hCorrection,hLeft,hRight,hLeftCompact,hRightCompact⟩

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualRetainedOrdinaryFullPacket
end

end ActualRetainedOrdinaryFullPacketProvider
end ActualBodyLowUnit5

