import KnotHolonomy.ContractRevision20261029.ActualElectricKernelQuadratic
import KnotHolonomy.ContractRevision20261029.NativeClosedHessianKernelProjection
import KnotHolonomy.ContractRevision20261029.ProductL2SliceHilbert
import KnotHolonomy.ContractRevision20261029.NativeConeHilbertSeparable

/-! Whole original closed-kernel projection of SAME actual electric
curvature. The common AE-time identity for every original kernel vector
determines the projection. Strong time measurability of the actual L2
slice class is proved, so the resulting L1 assertion is Bochner L1 and
also gives the literal norm L1. No finite-dimensional kernel or
self-adjoint domain equality is used. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Manifold MeasureTheory Bundle
open scoped Topology Manifold ContDiff InnerProductSpace LinearPMap Matrix.Norms.Elementwise

namespace KnotHolonomy.ContractRevision20261029.ActualElectricKernelProjection
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development
open SphereIntegration GaugeGeometry ManifoldConnections SingularAnalysis
open SU2HilbertTrace SU2OneForm FixedCone
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261020.NativeFredholm
open KnotHolonomy.ContractRevision20261021.ActualProductEndCoordinateChart
open KnotHolonomy.ContractRevision20261021.ActualProductEndMeasure
open ActualElectricNativeMaximal ActualElectricNativeTimeEquation
open ActualElectricKernelTimeEquation ActualElectricKernelQuadratic
open ActualSpatialQuadraticCurvature ActualSpatialQuadraticTimeForcing
open ProductL2SliceConvergence ProductL2SliceHilbert L2WeakPairingLimit
open NativeClosedHessianKernelProjection NativeConeHilbertSeparable

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)

/-- The literal original electric field's spatial L2 class. -/
def actualNativeElectricSliceHilbert
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (z0 : Circle) (side : Bool) (t : Completion.PositiveTime) :
    H (ASDGeometry.endKnot (K := K) side) (nu : ℝ) :=
  productL2Slice (patchedConeMeasure (ASDGeometry.endKnot (K := K) side) (nu : ℝ))
    (fun p : NativeEndProduct K side => fieldCoordinates
      (ASDGeometry.endKnot (K := K) side) (nu : ℝ) z0
      (actualWeakNativeElectricField S hS u side p.2) p.1) t

/-- The SAME original a in both slots, as a genuine spatial L2 class. -/
def actualNativeSpatialQuadraticSliceHilbert
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (z0 : Circle) (side : Bool) (t : Completion.PositiveTime) :
    H (ASDGeometry.endKnot (K := K) side) (nu : ℝ) :=
  productL2Slice (patchedConeMeasure (ASDGeometry.endKnot (K := K) side) (nu : ℝ))
    (actualNativeSpatialQuadratic S hS u.val z0 side) t

/-- Projection onto exactly the kernel of the SAME original compact-core
closure, applied to the genuine actual electric slice class. -/
def actualNativeElectricKernelProjection
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (z0 : Circle) (side : Bool) (t : Completion.PositiveTime) :
    H (ASDGeometry.endKnot (K := K) side) (nu : ℝ) :=
  nativeClosedHessianKernelProjection (ASDGeometry.endKnot (K := K) side)
    (nu := (nu : ℝ)) (Nat.cast_pos.mpr hS.metric.1) z0 (S.boundary side).val
    (S.boundary side).property.1 (S.boundary side).property.2
    (actualNativeElectricSliceHilbert S hS u z0 side t)

attribute [local irreducible] actualNativeSpatialQuadratic actualWeakNativeElectricField
  nativeClosedHessianKernelProjection

/-- The actual slice-class map has strong time measurability, obtained
from product L2 and a proved countable Hilbert expansion. -/
theorem actualNativeElectricSliceHilbert_aestronglyMeasurable
    (hAbelian : EndpointIndexContracts.AbelianBoundary S)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (z0 : Circle) (side : Bool) :
    AEStronglyMeasurable (actualNativeElectricSliceHilbert S hS u z0 side)
      nativeEndTailTimeMeasure := by
  letI := nativeConeHilbert_separable (ASDGeometry.endKnot (K := K) side)
    (Nat.cast_pos.mpr hS.metric.1)
  have hm := productL2Slice_aestronglyMeasurable
    (patchedConeMeasure (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) nativeEndTailTimeMeasure
    (actualNativeElectricTime_fields_memLp S hS hAbelian u z0 side).1
  unfold actualNativeElectricSliceHilbert
  exact hm

set_option backward.isDefEq.respectTransparency true in
set_option maxHeartbeats 400000 in
/-- ONE AE time set determines the entire original kernel projection.
The genuine spatial derivative term has already cancelled against every
true closed-kernel vector, leaving exactly SAME [a,a]. -/
theorem actualNativeElectricKernelProjection_eq_quadratic_ae
    (hAbelian : EndpointIndexContracts.AbelianBoundary S)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (z0 : Circle) (side : Bool) :
    ∀ᵐ t ∂nativeEndTailTimeMeasure,
      actualNativeElectricKernelProjection S hS u z0 side t =
        (-(if side then (1 : ℝ) else -1)) •
          nativeClosedHessianKernelProjection (ASDGeometry.endKnot (K := K) side)
            (nu := (nu : ℝ)) (Nat.cast_pos.mpr hS.metric.1) z0 (S.boundary side).val
            (S.boundary side).property.1 (S.boundary side).property.2
            (actualNativeSpatialQuadraticSliceHilbert S hS u z0 side t) := by
  let Kn := ASDGeometry.endKnot (K := K) side
  let mu := patchedConeMeasure Kn (nu : ℝ)
  let eta := nativeEndTailTimeMeasure
  let U := fun p : NativeEndProduct K side => fieldCoordinates Kn (nu : ℝ) z0
    (actualWeakNativeElectricField S hS u side p.2) p.1
  let B := actualNativeSpatialQuadratic S hS u.val z0 side
  have hU : MemLp U 2 (mu.prod eta) :=
    (actualNativeElectricTime_fields_memLp S hS hAbelian u z0 side).1
  have hB : MemLp B 2 (mu.prod eta) :=
    actualNativeSpatialQuadratic_memLp_two S hS hAbelian u z0 side
  filter_upwards [actualElectricKernelCoefficient_eq_quadratic_ae S hS hAbelian u z0 side,
    product_memLp_two_slices mu eta hU,product_memLp_two_slices mu eta hB] with t ht hUt hBt
  let P := nativeClosedHessianKernelProjection Kn (nu := (nu : ℝ)) (Nat.cast_pos.mpr hS.metric.1)
    z0 (S.boundary side).val (S.boundary side).property.1 (S.boundary side).property.2
  let sigma : ℝ := if side then 1 else -1
  have hpair : ∀ xi : H Kn (nu : ℝ),
      (xi,0) ∈ (nativeClosedConeHessian Kn (nu := (nu : ℝ)) (Nat.cast_pos.mpr hS.metric.1)
        z0 (S.boundary side).val (S.boundary side).property.1 (S.boundary side).property.2).graph →
      inner ℝ (productL2Slice mu U t) xi =
        inner ℝ ((-sigma) • productL2Slice mu B t) xi := by
    intro xi hxi
    rw [real_inner_smul_left,productL2Slice_eq mu hUt,productL2Slice_eq mu hBt]
    have heU := toLp_inner_eq mu hUt (Lp.memLp xi)
    have heB := toLp_inner_eq mu hBt (Lp.memLp xi)
    simp only [Lp.toLp_coeFn] at heU heB
    rw [heU,heB]
    exact ht xi hxi
  have hp := nativeClosedHessianKernelProjection_eq_of_pairings Kn (Nat.cast_pos.mpr hS.metric.1)
    z0 (S.boundary side).val (S.boundary side).property.1 (S.boundary side).property.2
    (productL2Slice mu U t) ((-sigma) • productL2Slice mu B t) hpair
  have hm : P ((-sigma) • productL2Slice mu B t) =
      (-sigma) • P (productL2Slice mu B t) := map_smul P (-sigma) (productL2Slice mu B t)
  have he := hp.trans hm
  simpa only [actualNativeElectricKernelProjection,actualNativeElectricSliceHilbert,
    actualNativeSpatialQuadraticSliceHilbert,P,U,B,mu,Kn,sigma] using he

variable {delta : Bool → ℝ} {phi : ASDGeometry.Complement S.completion → ℝ}
  (hphi : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
    S.bundle S.atlas (fun _ => True) delta phi)

include hphi in
/-- The actual quadratic class is Bochner L1 in the original time,
with the original Regular bands and SAME original a. -/
theorem actualNativeSpatialQuadraticSliceHilbert_integrable
    (hAbelian : EndpointIndexContracts.AbelianBoundary S)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (z0 : Circle) (side : Bool) :
    Integrable (actualNativeSpatialQuadraticSliceHilbert S hS u z0 side)
      nativeEndTailTimeMeasure := by
  letI := nativeConeHilbert_separable (ASDGeometry.endKnot (K := K) side)
    (Nat.cast_pos.mpr hS.metric.1)
  have hm := productL2Slice_integrable
    (patchedConeMeasure (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) nativeEndTailTimeMeasure
    (actualNativeSpatialQuadratic_memLp_two S hS hAbelian u z0 side)
    (actualNativeSpatialQuadratic_L1_time_L2_space S hS hphi hAbelian u z0 side)
  unfold actualNativeSpatialQuadraticSliceHilbert
  exact hm

include hphi in
/-- Whole original kernel projection is Bochner L1, without assuming
finite-dimensionality or any replacement/self-adjoint operator. -/
theorem actualNativeElectricKernelProjection_integrable
    (hAbelian : EndpointIndexContracts.AbelianBoundary S)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (z0 : Circle) (side : Bool) :
    Integrable (actualNativeElectricKernelProjection S hS u z0 side)
      nativeEndTailTimeMeasure := by
  let P := nativeClosedHessianKernelProjection (ASDGeometry.endKnot (K := K) side)
    (nu := (nu : ℝ)) (Nat.cast_pos.mpr hS.metric.1) z0 (S.boundary side).val
    (S.boundary side).property.1 (S.boundary side).property.2
  have h := (P.integrable_comp
    (actualNativeSpatialQuadraticSliceHilbert_integrable S hS hphi hAbelian u z0 side)).smul
      (-(if side then (1 : ℝ) else -1))
  apply h.congr
  filter_upwards [actualNativeElectricKernelProjection_eq_quadratic_ae S hS hAbelian u z0 side]
    with t ht
  exact ht.symm

include hphi in
theorem actualNativeElectricKernelProjection_norm_integrable
    (hAbelian : EndpointIndexContracts.AbelianBoundary S)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (z0 : Circle) (side : Bool) :
    Integrable (fun t => ‖actualNativeElectricKernelProjection S hS u z0 side t‖)
      nativeEndTailTimeMeasure :=
  (actualNativeElectricKernelProjection_integrable S hS hphi hAbelian u z0 side).norm

/-- The original admitted Regular weights themselves supply the auxiliary
profile. No new weight or rate is introduced. -/
theorem originalRegular_actualNativeElectricKernelProjection_integrable
    (hRegular : KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S (fun _ => True))
    (hAbelian : EndpointIndexContracts.AbelianBoundary S)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (z0 : Circle) (side : Bool) :
    Integrable (actualNativeElectricKernelProjection S hS u z0 side)
      nativeEndTailTimeMeasure :=
  actualNativeElectricKernelProjection_integrable S hS (delta := S.delta) (phi := S.weight)
    hRegular hAbelian u z0 side

#print axioms actualNativeElectricSliceHilbert_aestronglyMeasurable
#print axioms actualNativeElectricKernelProjection_eq_quadratic_ae
#print axioms actualNativeSpatialQuadraticSliceHilbert_integrable
#print axioms actualNativeElectricKernelProjection_integrable
#print axioms actualNativeElectricKernelProjection_norm_integrable
#print axioms originalRegular_actualNativeElectricKernelProjection_integrable
end KnotHolonomy.ContractRevision20261029.ActualElectricKernelProjection
end
