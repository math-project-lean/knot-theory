import KnotHolonomy.ContractRevision20261030.ActualEndNativeCompactTests
import KnotHolonomy.ContractRevision20261030.ActualVariationRegularEndEquation
import KnotHolonomy.ContractRevision20261030.ActualRegularUniformReferenceTailEnergy

/-! SOURCE_ONLY. The actual reference output of a separated original
native compact test is its literal time derivative plus the SAME native
boundary Hessian and original weight shift. All signs and first jets
come from the already verified original end dictionary. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261030.ActualEndNativeCompactRows
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.SingularAnalysis SU2OneForm SU2HilbertTrace FixedCone
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.ContractRevision20261020 NativeFredholm NativeCovariantCalculus
open NativeEndParameterGeometry NativeProductEndSmoothOneForm
open KnotHolonomy.ContractRevision20261021.ASDDomains
open KnotHolonomy.ContractRevision20261021.ActualProductEndCoordinateChart
open KnotHolonomy.ContractRevision20261029
open ActualEndTensorRealTime ActualWeakEndBandTime
open KnotHolonomy.ContractRevision20261030
open ActualEndNativeCompactTests ActualVariationWeakTime ActualVariationNativeGraph
open ActualVariationSliceBounds ActualVariationPhysicalRows ActualVariationRegularEndEquation
open ActualRegularUniformReferenceTailEnergy

private theorem nativeSmoothCoordinates_injective
    (K : Representative) {nu : ℝ} (hnu : nu ≠ 0) (z0 : Circle) :
    Function.Injective (nativeSmoothCoordinateMap K nu z0) := by
  intro a b hab
  have hfield (x : KnotHolonomy.Family.KnotComplement.Complement K) :
      smoothNativeField K a x = smoothNativeField K b x := by
    have h := congrArg (fiberReconstruct K nu z0 x) (congrFun hab x)
    simpa only [nativeSmoothCoordinateMap_apply,fieldCoordinates,
      fiberReconstruct_coordinates K hnu z0 x] using h
  apply Prod.ext
  · apply ContMDiffSection.ext
    intro x
    exact congrArg Prod.fst (hfield x)
  · apply ContMDiffSection.ext
    intro x
    exact congrArg Prod.snd (hfield x)

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)

include hS in
theorem actualSeparatedCore_native_slice (k : ℕ)
    (b : OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 1 k)
    (z0 : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)
    (v : nativeCompactSmoothCore (ASDGeometry.endKnot (K := K) side) (nu : ℝ) z0)
    (theta : ℝ → ℝ)
    (hread : ∀ p : NativeEndProduct K side, 1 < p.2.val →
      actualCoreVariationReadout S k b z0 side p =
        theta p.2.val • nativeCompactCoreCoordinateMap
          (ASDGeometry.endKnot (K := K) side) z0 v p.1)
    (t : Completion.PositiveTime) (ht : 1 < t.val) :
    actualCoreVariationSmoothSlice S k b (if side then 1 else -1) side anchor t =
      theta t.val • v.val := by
  apply nativeSmoothCoordinates_injective (ASDGeometry.endKnot (K := K) side)
    (Nat.cast_ne_zero.mpr hS.metric.1.ne') z0
  funext x
  change fieldCoordinates (ASDGeometry.endKnot (K := K) side) (nu : ℝ) z0
    (smoothNativeField _ (actualCoreVariationSmoothSlice S k b
      (if side then 1 else -1) side anchor t)) x = _
  rw [← actualCoreVariationReadout_eq_slice S k b z0 side anchor (x,t),hread (x,t) ht]
  have he := congrFun ((nativeSmoothCoordinateMap (ASDGeometry.endKnot (K := K) side)
    (nu : ℝ) z0).map_smul (theta t.val) v.val) x
  exact he.symm

include hS in
theorem actualSeparatedCore_native_hessian (k : ℕ)
    (b : OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 1 (k+1))
    (z0 : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)
    (v : nativeCompactSmoothCore (ASDGeometry.endKnot (K := K) side) (nu : ℝ) z0)
    (theta : ℝ → ℝ)
    (hread : ∀ p : NativeEndProduct K side, 1 < p.2.val →
      actualCoreVariationReadout S (k+1) b z0 side p =
        theta p.2.val • nativeCompactCoreCoordinateMap
          (ASDGeometry.endKnot (K := K) side) z0 v p.1)
    (p : NativeEndProduct K side) (ht : 1 < p.2.val) :
    actualVariationHessianReadout S hS k b z0 side p =
      theta p.2.val • nativeCompactCoreHessianCoordinateMap
        (ASDGeometry.endKnot (K := K) side) (Nat.cast_pos.mpr hS.metric.1) z0
        (S.boundary side).val (S.boundary side).property.1 (S.boundary side).property.2 v p.1 := by
  rw [← actualVariationHessianReadout_eq_native S hS k b z0 side anchor p ht,
    actualSeparatedCore_native_slice S hS (k+1) b z0 side anchor v theta hread p.2 ht]
  have he := congrFun ((nativeSmoothCoordinateMap (ASDGeometry.endKnot (K := K) side)
    (nu : ℝ) z0).map_smul (theta p.2.val)
      (nativeConeExtendedHessian (ASDGeometry.endKnot (K := K) side)
        (Nat.cast_ne_zero.mpr hS.metric.1.ne') z0
        (S.boundary side).val (S.boundary side).property.1 (S.boundary side).property.2 v.val)) p.1
  rw [map_smul]
  exact he

include hS in
theorem actualSeparatedCore_time_readout (k : ℕ)
    (b : OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 1 (k+1))
    (z0 : Circle) (side : Bool)
    (v : nativeCompactSmoothCore (ASDGeometry.endKnot (K := K) side) (nu : ℝ) z0)
    (theta : ℝ → ℝ) (htheta : ContDiff ℝ ∞ theta)
    (hread : ∀ p : NativeEndProduct K side, 1 < p.2.val →
      actualCoreVariationReadout S (k+1) b z0 side p =
        theta p.2.val • nativeCompactCoreCoordinateMap
          (ASDGeometry.endKnot (K := K) side) z0 v p.1)
    (p : NativeEndProduct K side) (ht : 1 < p.2.val) :
    actualCoreVariationTimeReadout S hS k b z0 side p =
      deriv theta p.2.val • nativeCompactCoreCoordinateMap
        (ASDGeometry.endKnot (K := K) side) z0 v p.1 := by
  have hphysical := actualCoreVariationReadout_hasDerivAt S hS k b z0 side p.1 p.2 ht
  have heq : positiveTimeExtension (fun t => actualCoreVariationReadout S (k+1) b z0 side (p.1,t))
      =ᶠ[𝓝 p.2.val] (fun t => theta t • nativeCompactCoreCoordinateMap
        (ASDGeometry.endKnot (K := K) side) z0 v p.1) := by
    filter_upwards [Ioi_mem_nhds ht] with t ht'
    let tpos : Completion.PositiveTime := ⟨t,lt_trans (by norm_num : (0 : ℝ) < 1) ht'⟩
    rw [show t = tpos.val from rfl,positiveTimeExtension_atPositive]
    exact hread (p.1,tpos) ht'
  have hp := hphysical.congr_of_eventuallyEq heq.symm
  exact hp.unique (((htheta.differentiable (by simp)) p.2.val).hasDerivAt.smul_const _)

variable {delta : Bool → ℝ}
  (hphi : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
    S.bundle S.atlas (fun _ => True) delta S.weight)

include hS hphi in
theorem actualSeparatedCore_reference_physical_rows (k : ℕ)
    (b : OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 1 (k+1))
    (z0 : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)
    (v : nativeCompactSmoothCore (ASDGeometry.endKnot (K := K) side) (nu : ℝ) z0)
    (theta : ℝ → ℝ) (htheta : ContDiff ℝ ∞ theta)
    (hread : ∀ p : NativeEndProduct K side, 1 < p.2.val →
      actualCoreVariationReadout S (k+1) b z0 side p =
        theta p.2.val • nativeCompactCoreCoordinateMap
          (ASDGeometry.endKnot (K := K) side) z0 v p.1)
    (p : NativeEndProduct K side) (ht : 1 < p.2.val) :
    actualEndTensorPhysicalRows S
      (nativeConjugatedFirstTensor S.bundle S.adjoint S.metricData.metric S.reference S.nativeAdjoint
        (fun _ => 0) b.val.val b.val.property.1 S.weight) z0 side p =
      deriv theta p.2.val • nativeCompactCoreCoordinateMap
        (ASDGeometry.endKnot (K := K) side) z0 v p.1 +
      (if side then (1 : ℝ) else -1) •
        (theta p.2.val • nativeCompactCoreHessianCoordinateMap
          (ASDGeometry.endKnot (K := K) side) (Nat.cast_pos.mpr hS.metric.1) z0
          (S.boundary side).val (S.boundary side).property.1 (S.boundary side).property.2 v p.1 -
          ((if side then (1 : ℝ) else -1) * delta side) •
            (theta p.2.val • nativeCompactCoreCoordinateMap
              (ASDGeometry.endKnot (K := K) side) z0 v p.1)) := by
  have h := actualRegularCore_physical_shifted_end_equation S hS hphi k b
    (fun _ => 0) z0 side p ht
  rw [actualReference_mixedCommutator_eq_zero S,
    actualReference_physicalRows_zero_tail S hS z0 side p ht,sub_zero,
    actualSeparatedCore_time_readout S hS k b z0 side v theta htheta hread p ht,
    actualSeparatedCore_native_hessian S hS k b z0 side anchor v theta hread p ht,
    hread p ht] at h
  exact h

include hS hphi in
/-- Specialization to the constructed SAME original m-core. The readout
and order conversion are supplied, not assumed. -/
theorem actualNativeCompactEndOriginalCore_reference_rows
    (z0 : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)
    (v : nativeCompactSmoothCore (ASDGeometry.endKnot (K := K) side) (nu : ℝ) z0)
    (theta : ℝ → ℝ) (htheta : ContDiff ℝ ∞ theta)
    (hc : HasCompactSupport theta) (hs : tsupport theta ⊆ Ioi (1 : ℝ))
    (p : NativeEndProduct K side) (ht : 1 < p.2.val) :
    let b := actualNativeCompactEndOriginalCore S hS (if side then 1 else -1)
      z0 side anchor v theta htheta hc hs
    actualEndTensorPhysicalRows S
      (nativeConjugatedFirstTensor S.bundle S.adjoint S.metricData.metric S.reference S.nativeAdjoint
        (fun _ => 0) b.val.val b.val.property.1 S.weight) z0 side p =
      deriv theta p.2.val • nativeCompactCoreCoordinateMap
        (ASDGeometry.endKnot (K := K) side) z0 v p.1 +
      (if side then (1 : ℝ) else -1) •
        (theta p.2.val • nativeCompactCoreHessianCoordinateMap
          (ASDGeometry.endKnot (K := K) side) (Nat.cast_pos.mpr hS.metric.1) z0
          (S.boundary side).val (S.boundary side).property.1 (S.boundary side).property.2 v p.1 -
          ((if side then (1 : ℝ) else -1) * delta side) •
            (theta p.2.val • nativeCompactCoreCoordinateMap
              (ASDGeometry.endKnot (K := K) side) z0 v p.1)) := by
  dsimp only
  let b := actualNativeCompactEndOriginalCore S hS (if side then 1 else -1)
    z0 side anchor v theta htheta hc hs
  have horder : S.order-1+1=S.order := Nat.sub_add_cancel
    (le_trans (by norm_num : (1 : ℕ) ≤ 4) hS.order_admissible)
  have hsign : (if side then (1 : ℝ) else -1) * (if side then 1 else -1) = 1 := by
    cases side <;> norm_num
  have hread : ∀ q : NativeEndProduct K side, 1 < q.2.val →
      actualCoreVariationReadout S S.order b z0 side q =
        theta q.2.val • nativeCompactCoreCoordinateMap
          (ASDGeometry.endKnot (K := K) side) z0 v q.1 := by
    intro q hq
    exact actualNativeCompactEndOriginalCore_readback S hS (if side then 1 else -1)
      hsign z0 side anchor v theta htheta hc hs q hq
  have hall := actualSeparatedCore_reference_physical_rows S hS hphi (S.order-1)
  rw [horder] at hall
  exact hall b z0 side anchor v theta htheta hread p ht

#print axioms actualSeparatedCore_native_slice
#print axioms actualSeparatedCore_native_hessian
#print axioms actualSeparatedCore_time_readout
#print axioms actualSeparatedCore_reference_physical_rows
#print axioms actualNativeCompactEndOriginalCore_reference_rows
end KnotHolonomy.ContractRevision20261030.ActualEndNativeCompactRows
end
