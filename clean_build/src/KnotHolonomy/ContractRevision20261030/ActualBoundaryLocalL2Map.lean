import KnotHolonomy.ContractRevision20261030.ActualBoundarySuspensionL2Map
import KnotHolonomy.ContractRevision20261029.ActualCanonicalChartLinear

set_option maxHeartbeats 8000000

set_option synthInstance.maxHeartbeats 1000000

/-!
Bounded scalar cutoff readouts of the SAME original boundary suspension.
The ordinary chart and FULL normal cover use their existing actual
metric-volume bounds and AE transport.  No H1 assumption or new PDE
estimate is supplied to the boundary graph by this value-side module.
SOURCE ONLY until a matching kernel-on verification receipt is available.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold ENNReal BigOperators

namespace KnotHolonomy.ContractRevision20261030.ActualBoundaryLocalL2Map
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.SingularAnalysis SU2OneForm FixedCone
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeMetricVolume NativeCanonicalNormalTensor NativeEndParameterGeometry
open KnotHolonomy.ContractRevision20261021
open CovariantSobolev CovariantWeakSobolev TensorReconstruction OriginalCanonicalCoverLp MetricNormalCoverLp
open KnotHolonomy.ContractRevision20261029
open ActualSupportedEndSuspension ActualEndSignedL2Readback ActualRoughEndNormalL2
open KnotHolonomy.ContractRevision20261030.ActualBoundarySuspensionL2Map

/-- Only the scalar cutoff construction used by the two actual callers
below. Its AE input is on the cutoff support, including normal axes. -/
theorem exists_scalarCutoffL2Map
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (F : X → Model 4 → ℝ) (psi : Model 4 → ℝ)
    (hpsi : Continuous psi) (hc : HasCompactSupport psi)
    (hm : ∀ x, MemLp (F x) 2 (volume.restrict (tsupport psi)))
    (ha : ∀ x y, F (x + y) =ᵐ[volume.restrict (tsupport psi)] F x + F y)
    (hs : ∀ (c : ℝ) x, F (c • x) =ᵐ[volume.restrict (tsupport psi)] c • F x)
    (C : ℝ≥0∞) (hC : C ≠ ⊤)
    (hb : ∀ x, eLpNorm (F x) 2 (volume.restrict (tsupport psi)) ≤ C * ‖x‖ₑ) :
    ∃ L : X →L[ℝ] Lp ℂ 2 (volume : Measure (Model 4)),
      ∀ x, (L x : Model 4 → ℂ) =ᵐ[volume] (fun z => ((psi z * F x z : ℝ) : ℂ)) := by
  classical
  let f := fun x z => psi z * F x z
  have hfm (x : X) : MemLp (f x) 2 volume := by
    have hi : MemLp ((tsupport psi).indicator (F x)) 2 volume :=
      (memLp_indicator_iff_restrict hc.measurableSet).mpr (hm x)
    have hp : MemLp psi ∞ (volume : Measure (Model 4)) :=
      hpsi.memLp_of_hasCompactSupport hc
    have he : f x = fun z => psi z * (tsupport psi).indicator (F x) z := by
      funext z
      by_cases hz : z ∈ tsupport psi
      · simp only [f, Set.indicator_of_mem hz]
      · simp only [f, image_eq_zero_of_notMem_tsupport hz, zero_mul]
    rw [he]
    exact hp.mul hi
  let V := fun x => (hfm x).ofReal.toLp (fun z => (f x z : ℂ))
  have hV (x : X) : (V x : Model 4 → ℂ) =ᵐ[volume] (fun z => (f x z : ℂ)) :=
    (hfm x).ofReal.coeFn_toLp
  have hadd (x y : X) : f (x + y) =ᵐ[volume] f x + f y := by
    filter_upwards [(ae_restrict_iff' hc.measurableSet).mp (ha x y)] with z hz
    by_cases hzin : z ∈ tsupport psi
    · simp only [f, Pi.add_apply, hz hzin, mul_add]
    · simp only [f, image_eq_zero_of_notMem_tsupport hzin, zero_mul, Pi.add_apply, add_zero]
  have hsmul (c : ℝ) (x : X) : f (c • x) =ᵐ[volume] c • f x := by
    filter_upwards [(ae_restrict_iff' hc.measurableSet).mp (hs c x)] with z hz
    by_cases hzin : z ∈ tsupport psi
    · simp only [f, Pi.smul_apply, hz hzin, smul_eq_mul]
      ring
    · simp only [f, image_eq_zero_of_notMem_tsupport hzin, zero_mul, Pi.smul_apply, smul_zero]
  let A : X →ₗ[ℝ] Lp ℂ 2 (volume : Measure (Model 4)) :=
    { toFun := V
      map_add' := by
        intro x y
        apply Lp.ext
        filter_upwards [hV (x+y), hV x, hV y, hadd x y, Lp.coeFn_add (V x) (V y)]
          with z hxy hx hy ha hlp
        simp only [Pi.add_apply] at ha hlp
        rw [hxy, hlp, hx, hy, ha, Complex.ofReal_add]
      map_smul' := by
        intro c x
        apply Lp.ext
        filter_upwards [hV (c • x), hV x, hsmul c x, Lp.coeFn_smul c (V x)]
          with z hcx hx hs hlp
        simp only [Pi.smul_apply] at hs hlp
        simp only [RingHom.id_apply]
        rw [hcx, hlp, hx, hs]
        simp only [smul_eq_mul, Complex.ofReal_mul, Complex.real_smul] }
  obtain ⟨B, hB⟩ := hpsi.bounded_above_of_compact_support hc
  let D : ℝ := max B 0
  have hD : 0 ≤ D := le_max_right _ _
  have hpsiB (z : Model 4) : ‖psi z‖ ≤ D := (hB z).trans (le_max_left _ _)
  have hbound (x : X) : ‖A x‖ ≤ (D * C.toReal) * ‖x‖ := by
    have he : eLpNorm (fun z => (f x z : ℂ)) 2 volume ≤
        ‖D‖ₑ * eLpNorm (F x) 2 (volume.restrict (tsupport psi)) := by
      calc
        _ ≤ eLpNorm (D • (tsupport psi).indicator (F x)) 2 volume := by
          apply eLpNorm_mono (hfm x).ofReal.aestronglyMeasurable
          intro z
          by_cases hz : z ∈ tsupport psi
          · rw [Pi.smul_apply, norm_smul, Set.indicator_of_mem hz, Real.norm_of_nonneg hD]
            change ‖((psi z * F x z : ℝ) : ℂ)‖ ≤ D * ‖F x z‖
            rw [Complex.norm_real, norm_mul]
            exact mul_le_mul_of_nonneg_right (hpsiB z) (norm_nonneg _)
          · simp only [f, image_eq_zero_of_notMem_tsupport hz, zero_mul, Complex.ofReal_zero,
              norm_zero, Set.indicator_of_notMem hz, Pi.smul_apply, smul_zero]
            exact le_rfl
        _ = _ := by
          rw [eLpNorm_const_smul, eLpNorm_indicator_eq_eLpNorm_restrict hc.measurableSet]
    have hg := he.trans (_root_.mul_le_mul_right (hb x) ‖D‖ₑ)
    have hr := ENNReal.toReal_mono
      (ENNReal.mul_ne_top enorm_ne_top (ENNReal.mul_ne_top hC enorm_ne_top)) hg
    change ‖(hfm x).ofReal.toLp (fun z => (f x z : ℂ))‖ ≤ _
    rw [Lp.norm_toLp]
    simpa only [ENNReal.toReal_mul, toReal_enorm, Real.norm_of_nonneg hD, mul_assoc] using hr
  exact ⟨A.mkContinuous (D * C.toReal) hbound, hV⟩

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)
  (circle0 : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)
  (chi : ℝ → ℝ) (hchi : Continuous chi) (hcchi : HasCompactSupport chi)
  (hschi : tsupport chi ⊆ Ioi (1 : ℝ))

local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩
local instance : FiberBundle AdjointModel (Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ AdjointModel (Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ AdjointModel (Fiber S.bundle) (𝓡 4) := S.adjoint.smoothBundle
local instance coverTensorNormedGroup : NormedAddCommGroup
    (ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedAddCommGroup
local instance coverTensorNormedSpace : NormedSpace ℝ
    (ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedSpace

include hS hchi hcchi hschi in
theorem actualBoundarySuspension_tensor_add_ae
    (u v : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) :
    ∀ᵐ q ∂S.measure,
      actualSignedBoundarySuspension S (if side then 1 else -1) circle0 side anchor (u+v) chi q =
        actualSignedBoundarySuspension S (if side then 1 else -1) circle0 side anchor u chi q +
          actualSignedBoundarySuspension S (if side then 1 else -1) circle0 side anchor v chi q := by
  filter_upwards [actualBoundarySuspensionL2Coefficient_add_ae S hS circle0 side anchor
    chi hchi hcchi hschi u v] with q hq
  apply weightedTensor_pointwise_injective AdjointModel S.metricData.metric
    ASDDomains.coefficientBasis (fun _ => 1) q one_ne_zero
    (actualSignedBoundarySuspension S (if side then 1 else -1) circle0 side anchor (u+v) chi)
    (actualSignedBoundarySuspension S (if side then 1 else -1) circle0 side anchor u chi +
      actualSignedBoundarySuspension S (if side then 1 else -1) circle0 side anchor v chi)
  rw [weightedTensor_add]
  exact hq

include hS hchi hcchi hschi in
theorem actualBoundarySuspension_tensor_smul_ae
    (c : ℝ) (u : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) :
    ∀ᵐ q ∂S.measure,
      actualSignedBoundarySuspension S (if side then 1 else -1) circle0 side anchor (c • u) chi q =
        c • actualSignedBoundarySuspension S (if side then 1 else -1) circle0 side anchor u chi q := by
  filter_upwards [actualBoundarySuspensionL2Coefficient_smul_ae S hS circle0 side anchor
    chi hchi hcchi hschi c u] with q hq
  apply weightedTensor_pointwise_injective AdjointModel S.metricData.metric
    ASDDomains.coefficientBasis (fun _ => 1) q one_ne_zero
    (actualSignedBoundarySuspension S (if side then 1 else -1) circle0 side anchor (c • u) chi)
    (c • actualSignedBoundarySuspension S (if side then 1 else -1) circle0 side anchor u chi)
  rw [weightedTensor_smul]
  exact hq

include hS hchi hcchi hschi in
theorem exists_actualBoundaryOrdinaryCutoffL2Map
    (q : ASDGeometry.Complement S.completion)
    (index : Fin 1 → Fin 4) (out : Fin ASDDomains.coefficientDimension)
    (psi : Model 4 → ℝ) (hpsi : ContDiff ℝ ∞ psi) (hc : HasCompactSupport psi)
    (hsub : tsupport psi ⊆ chartDomain AdjointModel (V := Fiber S.bundle) q) :
    ∃ L : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ) →L[ℝ]
        Lp ℂ 2 (volume : Measure (Model 4)),
      ∀ u, (L u : Model 4 → ℂ) =ᵐ[volume] (fun z => ((psi z *
        tensorCoefficient AdjointModel ASDDomains.coefficientBasis
          (actualSignedBoundarySuspension S (if side then 1 else -1) circle0 side anchor u chi)
          q index out z : ℝ) : ℂ)) := by
  let T := fun u : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ) =>
    actualSignedBoundarySuspension S (if side then 1 else -1) circle0 side anchor u chi
  let F := fun u => tensorCoefficient AdjointModel ASDDomains.coefficientBasis (T u) q index out
  have hsign : (if side then (1 : ℝ) else -1) * (if side then 1 else -1) = 1 := by
    cases side <;> norm_num
  have hm (u) : MemLp (F u) 2 (volume.restrict (tsupport psi)) := by
    obtain ⟨hu, hL2⟩ := actualSignedBoundaryInput_measurable_memLp S hS
      (if side then 1 else -1) hsign side u chi hchi hcchi
    exact actualRoughEnd_chartCoefficient_locallyL2 S hS circle0 side anchor _ hu hL2
      q index out (tsupport psi) hc hsub
  have ha (u v) : F (u+v) =ᵐ[volume.restrict (tsupport psi)] F u + F v := by
    have he := (actual_ae_iff_nativeWeakChart_ae S.completion S.metricData.metric S.measure
      AdjointModel (V := Fiber S.bundle) hS.volume _).mp
      (actualBoundarySuspension_tensor_add_ae S hS circle0 side anchor chi hchi hcchi hschi u v) q
    filter_upwards [ae_restrict_of_ae he, ae_restrict_mem hc.measurableSet] with z hz hzin
    have hbase := hsub hzin
    let e := trivializationAt AdjointModel (Fiber S.bundle) q
    simp only [F, T, tensorCoefficient, Pi.add_apply]
    rw [←e.continuousLinearMapAt_apply_of_mem ℝ hbase.2,
      ←e.continuousLinearMapAt_apply_of_mem ℝ hbase.2,
      ←e.continuousLinearMapAt_apply_of_mem ℝ hbase.2, hz hbase]
    simp only [ContinuousMultilinearMap.add_apply, map_add, Finsupp.add_apply]
  have hs (c : ℝ) (u) : F (c • u) =ᵐ[volume.restrict (tsupport psi)] c • F u := by
    have he := (actual_ae_iff_nativeWeakChart_ae S.completion S.metricData.metric S.measure
      AdjointModel (V := Fiber S.bundle) hS.volume _).mp
      (actualBoundarySuspension_tensor_smul_ae S hS circle0 side anchor chi hchi hcchi hschi c u) q
    filter_upwards [ae_restrict_of_ae he, ae_restrict_mem hc.measurableSet] with z hz hzin
    have hbase := hsub hzin
    let e := trivializationAt AdjointModel (Fiber S.bundle) q
    simp only [F, T, tensorCoefficient, Pi.smul_apply]
    rw [←e.continuousLinearMapAt_apply_of_mem ℝ hbase.2,
      ←e.continuousLinearMapAt_apply_of_mem ℝ hbase.2, hz hbase]
    simp only [ContinuousMultilinearMap.smul_apply, map_smul, Finsupp.smul_apply, smul_eq_mul]
  obtain ⟨C, hC, hbound⟩ :=
    KnotHolonomy.ContractRevision20261021.LocalizedChartSobolev.nativeAdjointTensorCoefficient_eLpNorm_compact_local_bound
    S.completion S.metricData.metric S.measure S.bundle S.adjoint hS.volume
    ASDDomains.coefficientBasis q 1 (tsupport psi) hc hsub
  have hb (u) : eLpNorm (F u) 2 (volume.restrict (tsupport psi)) ≤
      (C * ENNReal.ofReal (Real.sqrt (∫ t, chi t ^ 2))) * ‖u‖ₑ := by
    have h0 := hbound (T u) index out
      (actualBoundarySuspensionL2Coefficient_memLp S hS circle0 side anchor u chi hchi hcchi).aestronglyMeasurable
      (hm u).aestronglyMeasurable
    have h := h0.trans (_root_.mul_le_mul_right
      (eLpNorm_mono_measure _ Measure.restrict_le_self) C)
    change eLpNorm (F u) 2 (volume.restrict (tsupport psi)) ≤
      C * eLpNorm (actualBoundarySuspensionL2Coefficient S circle0 side anchor u chi) 2 S.measure at h
    rw [actualBoundarySuspensionL2Coefficient_eLpNorm S hS circle0 side anchor chi hchi hcchi hschi u] at h
    simpa only [mul_assoc] using h
  exact exists_scalarCutoffL2Map F psi hpsi.continuous hc hm ha hs
    (C * ENNReal.ofReal (Real.sqrt (∫ t, chi t ^ 2)))
    (ENNReal.mul_ne_top hC ENNReal.ofReal_ne_top) hb

/- The FULL normal-cover cutoff readout, with its original zero values
on the null axis.  The chart and cutoff precede every boundary value. -/
include hS hchi hcchi hschi in
theorem exists_actualBoundaryNormalCutoffL2Map
    (s : Completion.Surface disk)
    (R : (ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel) →L[ℝ] ℝ)
    (psi : Model 4 → ℝ) (hpsi : ContDiff ℝ ∞ psi) (hc : HasCompactSupport psi)
    (hsub : tsupport psi ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart) :
    ∃ L : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ) →L[ℝ]
        Lp ℂ 2 (volume : Measure (Model 4)),
      ∀ u, (L u : Model 4 → ℂ) =ᵐ[volume] (fun z => ((psi z * R
        (nativeNormalTensorPullback S s
          (actualSignedBoundarySuspension S (if side then 1 else -1) circle0 side anchor u chi) z)
            : ℝ) : ℂ)) := by
  let T := fun u : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ) =>
    actualSignedBoundarySuspension S (if side then 1 else -1) circle0 side anchor u chi
  let B := fun u => nativeNormalTensorPullback S s (T u)
  let F := fun u z => R (B u z)
  have hsign : (if side then (1 : ℝ) else -1) * (if side then 1 else -1) = 1 := by
    cases side <;> norm_num
  have hBm (u) : MemLp (B u) 2 (volume.restrict (tsupport psi)) :=
    actualSignedBoundarySuspension_normal_compact_memLp S hS s
      (if side then 1 else -1) hsign circle0 side anchor u chi hchi hcchi
      (tsupport psi) hc hsub
  have hm (u) : MemLp (F u) 2 (volume.restrict (tsupport psi)) := R.comp_memLp' (hBm u)
  have hBa (u v) : B (u+v) =ᵐ[volume.restrict (tsupport psi)] B u + B v := by
    have he := actualBoundarySuspension_tensor_add_ae S hS circle0 side anchor
      chi hchi hcchi hschi u v
    filter_upwards [nativeNormalCover_ae_compact S hS anchor.val s (tsupport psi) hc hsub _ he]
      with z hz
    obtain ⟨hz, he⟩ := hz
    apply ContinuousMultilinearMap.ext
    intro b
    change nativeNormalTensorPullback S s (T (u+v)) z b =
      nativeNormalTensorPullback S s (T u) z b + nativeNormalTensorPullback S s (T v) z b
    rw [nativeNormalTensorPullback_offAxis S s _ ⟨z, hz⟩,
      nativeNormalTensorPullback_offAxis S s _ ⟨z, hz⟩,
      nativeNormalTensorPullback_offAxis S s _ ⟨z, hz⟩]
    dsimp only [T]
    rw [he]
    simp only [ContinuousMultilinearMap.add_apply, map_add]
  have hBs (c : ℝ) (u) : B (c • u) =ᵐ[volume.restrict (tsupport psi)] c • B u := by
    have he := actualBoundarySuspension_tensor_smul_ae S hS circle0 side anchor
      chi hchi hcchi hschi c u
    filter_upwards [nativeNormalCover_ae_compact S hS anchor.val s (tsupport psi) hc hsub _ he]
      with z hz
    obtain ⟨hz, he⟩ := hz
    apply ContinuousMultilinearMap.ext
    intro b
    change nativeNormalTensorPullback S s (T (c • u)) z b =
      c • nativeNormalTensorPullback S s (T u) z b
    rw [nativeNormalTensorPullback_offAxis S s _ ⟨z, hz⟩,
      nativeNormalTensorPullback_offAxis S s _ ⟨z, hz⟩]
    dsimp only [T]
    rw [he]
    simp only [ContinuousMultilinearMap.smul_apply, map_smul]
  have ha (u v) : F (u+v) =ᵐ[volume.restrict (tsupport psi)] F u + F v := by
    filter_upwards [hBa u v] with z hz
    change R (B (u+v) z) = R (B u z) + R (B v z)
    rw [hz, Pi.add_apply, map_add]
  have hs (c : ℝ) (u) : F (c • u) =ᵐ[volume.restrict (tsupport psi)] c • F u := by
    filter_upwards [hBs c u] with z hz
    change R (B (c • u) z) = c • R (B u z)
    rw [hz, Pi.smul_apply, map_smul]
  obtain ⟨C, hC, hbound⟩ := actualNormalCoverTensor_compact_L2_bound
    S hS anchor.val s (tsupport psi) hc hsub 1
  have hb (u) : eLpNorm (F u) 2 (volume.restrict (tsupport psi)) ≤
      (‖R‖ₑ * C * ENNReal.ofReal (Real.sqrt (∫ t, chi t ^ 2))) * ‖u‖ₑ := by
    have hT := actualBoundarySuspensionL2Coefficient_memLp S hS circle0 side anchor u chi hchi hcchi
    have h0 := hbound (T u) (B u) (hBm u).aestronglyMeasurable
      (nativeNormalTensorPullback_offAxis S s (T u)) hT.aestronglyMeasurable.restrict
    have h1 := h0.trans (_root_.mul_le_mul_right
      (eLpNorm_mono_measure _ Measure.restrict_le_self) C)
    change eLpNorm (B u) 2 (volume.restrict (tsupport psi)) ≤
      C * eLpNorm (actualBoundarySuspensionL2Coefficient S circle0 side anchor u chi) 2 S.measure at h1
    rw [actualBoundarySuspensionL2Coefficient_eLpNorm S hS circle0 side anchor
      chi hchi hcchi hschi u] at h1
    have hR : eLpNorm (F u) 2 (volume.restrict (tsupport psi)) ≤
        ‖R‖ₑ * eLpNorm (B u) 2 (volume.restrict (tsupport psi)) := by
      simpa only [ofReal_norm] using eLpNorm_le_mul_eLpNorm_of_ae_le_mul
        (hm u).aestronglyMeasurable (ae_of_all _ (fun z => R.le_opNorm (B u z))) 2
    have h := hR.trans (_root_.mul_le_mul_right h1 ‖R‖ₑ)
    simpa only [mul_assoc] using h
  exact exists_scalarCutoffL2Map F psi hpsi.continuous hc hm ha hs
    (‖R‖ₑ * C * ENNReal.ofReal (Real.sqrt (∫ t, chi t ^ 2)))
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top enorm_ne_top (ne_of_lt hC)) ENNReal.ofReal_ne_top) hb

#print axioms exists_scalarCutoffL2Map
#print axioms actualBoundarySuspension_tensor_add_ae
#print axioms actualBoundarySuspension_tensor_smul_ae
#print axioms exists_actualBoundaryOrdinaryCutoffL2Map
#print axioms exists_actualBoundaryNormalCutoffL2Map
end KnotHolonomy.ContractRevision20261030.ActualBoundaryLocalL2Map
end
