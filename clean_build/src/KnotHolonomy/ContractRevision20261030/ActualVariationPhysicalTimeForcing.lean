import KnotHolonomy.ContractRevision20261030.ActualVariationRegularEndEquation
import KnotHolonomy.ContractRevision20261030.ActualVariationLocalizedTimeEnergy

/-! The SAME actual physical output minus its SAME background bracket,
read in the original time-dependent boundary Hilbert space. Its L2 and
time-slice identity are supplied from the already proved full core
derivative and Hessian, without an extra measurability or graph premise.

SOURCE_ONLY until a matching kernel-on receipt exists. The algebra is
valid for a literal background tensor; the subsequent Fredholm route
still concerns only the original Solutions and all their representatives.
No far cutoff, compact slab, adjoint or index conclusion is asserted here.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter MeasureTheory Bundle Manifold
open scoped Topology ContDiff Manifold ENNReal InnerProductSpace

namespace KnotHolonomy.ContractRevision20261030.ActualVariationPhysicalTimeForcing
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development
open SphereIntegration SingularAnalysis SU2HilbertTrace SU2OneForm FixedCone
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.ContractRevision20261020 NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261021.ASDDomains
open KnotHolonomy.ContractRevision20261021.ActualProductEndCoordinateChart
open KnotHolonomy.ContractRevision20261021.ActualProductEndMeasure
open KnotHolonomy.ContractRevision20261029
open ActualWeakEndBandTime L2WeakPairingLimit ProductL2SliceHilbert ProductL2SliceConvergence
open NativeConeHilbertSeparable ActualEndTensorRealTime
open KnotHolonomy.ContractRevision20261030
open ActualVariationWeakTime ActualVariationNativeGraph ActualVariationPhysicalRows
open ActualVariationRegularEndEquation ActualVariationLocalizedTimeEnergy ActualElectricCutoffTime

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
  {delta : Bool → ℝ}
  (hphi : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
    S.bundle S.atlas (fun _ => True) delta S.weight)

/-- The original conjugated scalar/selfdual output, with precisely its
actual zeroth-order commutator removed. No new source is substituted. -/
def actualCoreVariationPhysicalForcing (k : ℕ)
    (b : OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 1 (k+1))
    (a : CovariantTensor S.bundle 1) (z0 : Circle) (side : Bool)
    (p : NativeEndProduct K side) : RealForm :=
  actualEndTensorPhysicalRows S
      (nativeConjugatedFirstTensor S.bundle S.adjoint S.metricData.metric
        S.reference S.nativeAdjoint a b.val.val b.val.property.1 S.weight) z0 side p -
    actualEndTensorPhysicalRows S (nativeMixedCommutatorTensor S.bundle a b.val.val) z0 side p

include hS hphi in
theorem actualRegularPhysicalForcing_memLp_two (k : ℕ)
    (b : OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 1 (k+1))
    (a : CovariantTensor S.bundle 1) (z0 : Circle) (side : Bool) :
    MemLp (actualCoreVariationPhysicalForcing S k b a z0 side) 2
      (nativeProductEndTailMeasure K (nu : ℝ) side) := by
  let sigma : ℝ := if side then 1 else -1
  let shift : ℝ := sigma * delta side
  let U := actualCoreVariationReadout S (k+1) b z0 side
  let D := actualCoreVariationTimeReadout S hS k b z0 side
  let V := actualVariationHessianReadout S hS k b z0 side
  have hU := actualCoreVariationReadout_memLp_two S hS (k+1) b z0 side
  have hD := actualCoreVariationTimeReadout_memLp_two S hS k b z0 side
  have hV := actualVariationHessianReadout_memLp_two S hS k b z0 side
  have hm : MemLp (D + sigma • (V-shift • U)) 2
      (nativeProductEndTailMeasure K (nu : ℝ) side) :=
    hD.add ((hV.sub (hU.const_smul shift)).const_smul sigma)
  apply (memLp_congr_ae ?_).mpr hm
  have ht : ∀ᵐ p ∂nativeProductEndTailMeasure K (nu : ℝ) side, 1 < p.2.val :=
    Measure.quasiMeasurePreserving_snd.ae nativeEndTailTime_gt_one
  filter_upwards [ht] with p hp
  exact actualRegularCore_physical_shifted_end_equation S hS hphi k b a z0 side p hp

def actualCoreVariationPhysicalForcingHilbert (k : ℕ)
    (b : OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 1 (k+1))
    (a : CovariantTensor S.bundle 1) (z0 : Circle) (side : Bool) :
    Completion.PositiveTime → H (ASDGeometry.endKnot (K := K) side) (nu : ℝ) :=
  productL2Slice (patchedConeMeasure (ASDGeometry.endKnot (K := K) side) (nu : ℝ))
    (actualCoreVariationPhysicalForcing S k b a z0 side)

include hS hphi in
theorem actualRegularPhysicalForcingHilbert_memLp_two (k : ℕ)
    (b : OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 1 (k+1))
    (a : CovariantTensor S.bundle 1) (z0 : Circle) (side : Bool) :
    MemLp (actualCoreVariationPhysicalForcingHilbert S k b a z0 side) 2
      nativeEndTailTimeMeasure := by
  letI := nativeConeHilbert_separable (ASDGeometry.endKnot (K := K) side)
    (Nat.cast_pos.mpr hS.metric.1)
  exact productL2Slice_memLp_two _
    (actualRegularPhysicalForcing_memLp_two S hS hphi k b a z0 side)

include hS hphi in
/-- The original time Hilbert source is identified, rather than merely
postulated to satisfy the closed-graph weak equation. -/
theorem actualRegularPhysicalForcingHilbert_eq_ae (k : ℕ)
    (b : OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 1 (k+1))
    (a : CovariantTensor S.bundle 1) (z0 : Circle) (side : Bool) :
    ∀ᵐ t ∂nativeEndTailTimeMeasure,
      actualCoreVariationPhysicalForcingHilbert S k b a z0 side t =
        actualCoreVariationTimeHilbert S hS k b z0 side t +
          (if side then (1 : ℝ) else -1) •
            actualCoreVariationShiftedHilbert S hS k b z0 side delta t := by
  let mu := patchedConeMeasure (ASDGeometry.endKnot (K := K) side) (nu : ℝ)
  let sigma : ℝ := if side then 1 else -1
  let shift : ℝ := sigma * delta side
  have hU := product_memLp_two_slices mu nativeEndTailTimeMeasure
    (actualCoreVariationReadout_memLp_two S hS (k+1) b z0 side)
  have hD := product_memLp_two_slices mu nativeEndTailTimeMeasure
    (actualCoreVariationTimeReadout_memLp_two S hS k b z0 side)
  have hV := product_memLp_two_slices mu nativeEndTailTimeMeasure
    (actualVariationHessianReadout_memLp_two S hS k b z0 side)
  filter_upwards [nativeEndTailTime_gt_one,hU,hD,hV] with t ht hu hd hv
  let fU := fun x => actualCoreVariationReadout S (k+1) b z0 side (x,t)
  let fD := fun x => actualCoreVariationTimeReadout S hS k b z0 side (x,t)
  let fV := fun x => actualVariationHessianReadout S hS k b z0 side (x,t)
  have he : (fun x => actualCoreVariationPhysicalForcing S k b a z0 side (x,t)) =
      fD + sigma • (fV-shift • fU) := by
    funext x
    exact actualRegularCore_physical_shifted_end_equation S hS hphi k b a z0 side (x,t) ht
  have hm : MemLp (fD + sigma • (fV-shift • fU)) 2 mu :=
    hd.add ((hv.sub (hu.const_smul shift)).const_smul sigma)
  have hp : MemLp (fun x => actualCoreVariationPhysicalForcing S k b a z0 side (x,t)) 2 mu :=
    (memLp_congr_ae (Eventually.of_forall (congrFun he))).mpr hm
  calc
    actualCoreVariationPhysicalForcingHilbert S k b a z0 side t =
        hm.toLp (fD + sigma • (fV-shift • fU)) := by
      rw [actualCoreVariationPhysicalForcingHilbert,productL2Slice_eq _ hp]
      exact hp.toLp_congr hm (Eventually.of_forall (congrFun he))
    _ = hd.toLp fD + sigma • (hv.toLp fV-shift • hu.toLp fU) := rfl
    _ = _ := by
      have hdEq : actualCoreVariationTimeHilbert S hS k b z0 side t = hd.toLp fD :=
        productL2Slice_eq (f := actualCoreVariationTimeReadout S hS k b z0 side) (t := t) mu hd
      have hvEq : actualCoreVariationHessianHilbert S hS k b z0 side t = hv.toLp fV :=
        productL2Slice_eq (f := actualVariationHessianReadout S hS k b z0 side) (t := t) mu hv
      have huEq : actualCoreVariationHilbert S (k+1) b z0 side t = hu.toLp fU :=
        productL2Slice_eq (f := actualCoreVariationReadout S (k+1) b z0 side) (t := t) mu hu
      change _ = actualCoreVariationTimeHilbert S hS k b z0 side t +
        sigma • (actualCoreVariationHessianHilbert S hS k b z0 side t -
          shift • actualCoreVariationHilbert S (k+1) b z0 side t)
      rw [hdEq,hvEq,huEq]

include hS hphi in
/-- The cutoff commutator is retained verbatim on the original positive
time carrier. This is the physical source for the already verified energy
estimate; no homogeneity assertion or dropped derivative is used. -/
theorem actualRegularPhysicalCutoffForcing_eq_ae (k : ℕ)
    (b : OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 1 (k+1))
    (a : CovariantTensor S.bundle 1) (z0 : Circle) (side : Bool) (chi : ℝ → ℝ) :
    ∀ᵐ t ∂nativeEndTailTimeMeasure,
      actualCoreVariationCutoffForcing S hS k b z0 side delta chi t.val =
        chi t.val • actualCoreVariationPhysicalForcingHilbert S k b a z0 side t +
          deriv chi t.val • actualCoreVariationHilbert S (k+1) b z0 side t := by
  filter_upwards [actualRegularPhysicalForcingHilbert_eq_ae S hS hphi k b a z0 side] with t ht
  simp only [actualCoreVariationCutoffForcing,Pi.add_apply,Pi.smul_apply,
    originalTimeCutoff_atPositive]
  rw [ht,smul_add]
  simp only [smul_smul,mul_comm]
  abel

#print axioms actualRegularPhysicalForcing_memLp_two
#print axioms actualRegularPhysicalForcingHilbert_memLp_two
#print axioms actualRegularPhysicalForcingHilbert_eq_ae
#print axioms actualRegularPhysicalCutoffForcing_eq_ae
end KnotHolonomy.ContractRevision20261030.ActualVariationPhysicalTimeForcing
end
