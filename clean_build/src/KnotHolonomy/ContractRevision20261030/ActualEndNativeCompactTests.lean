import KnotHolonomy.ContractRevision20261030.ActualEndSmoothReconstruction
import KnotHolonomy.ContractRevision20261030.ActualCompactOffAxisCore

/-! SOURCE_ONLY.  Separated compact native core tests are admitted into
the literal original four-dimensional core at its original order.  The
actual signed end readout is the prescribed theta(t) times native core
coordinates.  This is a test construction, not a regularity assumption
on an adjoint unknown or a full maximal-domain theorem. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261030.ActualEndNativeCompactTests
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.SingularAnalysis SU2OneForm SU2HilbertTrace FixedCone
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.ContractRevision20261020
open NativeFredholm NativeProductEndSmoothOneForm NativeEndParameterGeometry
open KnotHolonomy.ContractRevision20261021.ActualProductEndCoordinateChart
open KnotHolonomy.ContractRevision20261021.ActualProductEndMeasure
open KnotHolonomy.ContractRevision20261029
open ActualSupportedEndSuspension ActualEndSmoothTestReadout ActualEndSignedL2Readback
open KnotHolonomy.ContractRevision20261030
open ActualEndSmoothReconstruction ActualCompactOffAxisCore

private theorem actualScalarSignCoordinates_zero (c : ℝ) :
    actualScalarSignCoordinates c 0 = 0 := by
  apply PiLp.ext
  intro i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [actualScalarSignCoordinates]

/-- Smoothness is derived from the original smooth scalar section and
one-form evaluated on the actual smooth patched-cone frame. -/
theorem actualNativeSmoothCoordinates_contMDiff
    (K : Representative) {nu : ℝ} (hnu : nu ≠ 0) (z0 : Circle)
    (v : SmoothExtended K) :
    ContMDiff (𝓡 3) 𝓘(ℝ,RealForm) ∞
      (fieldCoordinates K nu z0 (smoothNativeField K v)) := by
  have h0 : ContMDiff (𝓡 3) 𝓘(ℝ,HilbertSU2) ∞ (fun x => v.1 x) :=
    (contMDiff_trivial_section_iff (𝓡 3) HilbertSU2 _).mp v.1.contMDiff
  have hsp (i : Fin 3) : ContMDiff (𝓡 3) 𝓘(ℝ,HilbertSU2) ∞
      (fun x => v.2 x (patchedConeFrame K nu z0 x i)) := by
    apply (contMDiff_trivial_section_iff (𝓡 3) HilbertSU2 _).mp
    exact v.2.contMDiff.clm_bundle_apply (patchedConeFrame_contMDiff K hnu z0 i)
  apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => HilbertSU2)).symm.toContinuousLinearMap.contMDiff.comp
  apply contMDiff_pi_space.mpr
  intro i
  fin_cases i
  · exact h0
  · exact hsp 0
  · exact hsp 1
  · exact hsp 2

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)

def actualNativeCompactProductCoordinates (S : ASDSetup.Raw.{u} d nu omega)
    (c : ℝ) (z0 : Circle) (side : Bool)
    (v : nativeCompactSmoothCore (ASDGeometry.endKnot (K := K) side) (nu : ℝ) z0)
    (theta : ℝ → ℝ) (p : NativeEndProduct K side) : RealForm :=
  actualScalarSignCoordinates c
    (theta p.2.val • nativeCompactCoreCoordinateMap (ASDGeometry.endKnot (K := K) side) z0 v p.1)

include hS in
theorem actualNativeCompactProductCoordinates_contMDiff
    (c : ℝ) (z0 : Circle) (side : Bool)
    (v : nativeCompactSmoothCore (ASDGeometry.endKnot (K := K) side) (nu : ℝ) z0)
    (theta : ℝ → ℝ) (htheta : ContDiff ℝ ∞ theta) :
    ContMDiff Completion.ambientEndModel 𝓘(ℝ,RealForm) ∞
      (actualNativeCompactProductCoordinates S c z0 side v theta) := by
  have hv := actualNativeSmoothCoordinates_contMDiff (ASDGeometry.endKnot (K := K) side)
    (Nat.cast_ne_zero.mpr hS.metric.1.ne') z0 v.val
  have htime : ContMDiff Completion.ambientEndModel 𝓘(ℝ,ℝ) ∞
      (fun p : NativeEndProduct K side => theta p.2.val) :=
    htheta.contMDiff.comp ((contMDiff_subtype_val (U := Completion.positiveTimeOpen)).comp contMDiff_snd)
  have hprod : ContMDiff Completion.ambientEndModel 𝓘(ℝ,RealForm) ∞
      (fun p : NativeEndProduct K side =>
        theta p.2.val • nativeCompactCoreCoordinateMap (ASDGeometry.endKnot (K := K) side) z0 v p.1) :=
    htime.smul (hv.comp contMDiff_fst)
  apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => HilbertSU2)).symm.toContinuousLinearMap.contMDiff.comp
  apply contMDiff_pi_space.mpr
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · have hconst : ContMDiff Completion.ambientEndModel 𝓘(ℝ,ℝ) ∞
        (fun _ : NativeEndProduct K side => c) := contMDiff_const
    exact hconst.smul ((PiLp.proj 2 (fun _ : Fin 4 => HilbertSU2) 0).contMDiff.comp hprod)
  · exact (PiLp.proj 2 (fun _ : Fin 4 => HilbertSU2) j.succ).contMDiff.comp hprod

theorem actualNativeCompactProductCoordinates_support
    (c : ℝ) (z0 : Circle) (side : Bool)
    (v : nativeCompactSmoothCore (ASDGeometry.endKnot (K := K) side) (nu : ℝ) z0)
    (theta : ℝ → ℝ) (hc : HasCompactSupport theta) (hs : tsupport theta ⊆ Ioi (1 : ℝ)) :
    HasCompactSupport (actualNativeCompactProductCoordinates S c z0 side v theta) ∧
      tsupport (actualNativeCompactProductCoordinates S c z0 side v theta) ⊆
        nativeProductEndTail K side := by
  let g := nativeCompactCoreCoordinateMap (ASDGeometry.endKnot (K := K) side) z0 v
  let T := (Subtype.val : Completion.PositiveTime → ℝ) ⁻¹' tsupport theta
  have hT : IsCompact T := Topology.IsEmbedding.subtypeVal.isInducing.isCompact_preimage' hc
    (fun t ht => ⟨⟨t,lt_trans (by norm_num : (0 : ℝ) < 1) (hs ht)⟩,rfl⟩)
  have hg : HasCompactSupport g := nativeCompactSmoothCore_mem
    (ASDGeometry.endKnot (K := K) side) (nu : ℝ) z0 v
  have hsupport : support (actualNativeCompactProductCoordinates S c z0 side v theta) ⊆
      tsupport g ×ˢ T := by
    intro p hp
    constructor
    · by_contra hnot
      apply hp
      change actualScalarSignCoordinates c (theta p.2.val • g p.1) = 0
      rw [show g p.1 = 0 from image_eq_zero_of_notMem_tsupport hnot,
        smul_zero,actualScalarSignCoordinates_zero]
    · by_contra hnot
      have hz : theta p.2.val = 0 := image_eq_zero_of_notMem_tsupport hnot
      apply hp
      rw [actualNativeCompactProductCoordinates,hz,zero_smul,actualScalarSignCoordinates_zero]
  have hts : tsupport (actualNativeCompactProductCoordinates S c z0 side v theta) ⊆
      tsupport g ×ˢ T := closure_minimal hsupport
        ((isClosed_tsupport g).prod ((isClosed_tsupport theta).preimage continuous_subtype_val))
  refine ⟨(hg.prod hT).of_isClosed_subset (isClosed_tsupport _) hts,?_⟩
  intro p hp
  exact hs (hts hp).2

include hS in
def actualNativeCompactEndOriginalCore
    (c : ℝ) (z0 : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)
    (v : nativeCompactSmoothCore (ASDGeometry.endKnot (K := K) side) (nu : ℝ) z0)
    (theta : ℝ → ℝ) (htheta : ContDiff ℝ ∞ theta)
    (hc : HasCompactSupport theta) (hs : tsupport theta ⊆ Ioi (1 : ℝ)) :
    KnotHolonomy.ContractRevision20261021.ASDDomains.OrbifoldCore
      S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 1 S.order := by
  let w := actualNativeCompactProductCoordinates S c z0 side v theta
  have hw := actualNativeCompactProductCoordinates_contMDiff S hS c z0 side v theta htheta
  have hcws := actualNativeCompactProductCoordinates_support S c z0 side v theta hc hs
  exact actualCompactOffAxisOriginalCore S hS
    (actualCompactSmoothEndTensor S z0 side anchor w)
    (actualCompactSmoothEndTensor_smooth S hS z0 side anchor w hw hcws.1 hcws.2)
    (nativeProductEndPoint S.completion side '' tsupport w)
    (hcws.1.image (nativeProductEndPoint_contMDiff S.completion side).continuous)
    (actualCompactSmoothEndTensor_zero_off_support S hS z0 side anchor w) S.order

include hS in
theorem actualNativeCompactEndOriginalCore_readback
    (c : ℝ) (hcSign : c*c=1) (z0 : Circle) (side : Bool)
    (anchor : physicalEndOpen S.completion side)
    (v : nativeCompactSmoothCore (ASDGeometry.endKnot (K := K) side) (nu : ℝ) z0)
    (theta : ℝ → ℝ) (htheta : ContDiff ℝ ∞ theta)
    (hc : HasCompactSupport theta) (hs : tsupport theta ⊆ Ioi (1 : ℝ))
    (p : NativeEndProduct K side) (ht : 1 < p.2.val) :
    actualEndSignedTestReadout S.bundle nu z0 c side
      (actualNativeCompactEndOriginalCore S hS c z0 side anchor v theta htheta hc hs).val.val p =
      theta p.2.val • nativeCompactCoreCoordinateMap (ASDGeometry.endKnot (K := K) side) z0 v p.1 := by
  change actualEndSignedTestReadout S.bundle nu z0 c side
    (actualEndTailZeroExtension S side (ActualEndSuspensionTensor.actualEndReconstructedTensor S
      z0 side anchor (actualNativeCompactProductCoordinates S c z0 side v theta))) p = _
  have he : actualEndSignedTestReadout S.bundle nu z0 c side
      (actualEndTailZeroExtension S side (ActualEndSuspensionTensor.actualEndReconstructedTensor S
        z0 side anchor (actualNativeCompactProductCoordinates S c z0 side v theta))) p =
      actualEndSignedTestReadout S.bundle nu z0 c side
        (ActualEndSuspensionTensor.actualEndReconstructedTensor S z0 side anchor
          (actualNativeCompactProductCoordinates S c z0 side v theta)) p := by
    unfold actualEndSignedTestReadout NativeCovariantCalculus.oneFormLinear
    rw [actualEndTailZeroExtension_atPoint S side _ p ht]
  rw [he]
  exact actualEndSignedReconstructedTensor_readback S hS c hcSign z0 side anchor
    (fun r => theta r.2.val •
      nativeCompactCoreCoordinateMap (ASDGeometry.endKnot (K := K) side) z0 v r.1) p ht

#print axioms actualNativeSmoothCoordinates_contMDiff
#print axioms actualNativeCompactProductCoordinates_contMDiff
#print axioms actualNativeCompactProductCoordinates_support
#print axioms actualNativeCompactEndOriginalCore
#print axioms actualNativeCompactEndOriginalCore_readback
end KnotHolonomy.ContractRevision20261030.ActualEndNativeCompactTests
end
