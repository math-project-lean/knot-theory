import ElectricPlateaus

/-! The electric Hilbert slice retains the L² norm on every measurable time band. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1020000
set_option maxRecDepth 8192

open Set Function MeasureTheory
open scoped ENNReal

namespace Knot036.Bands

open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.SingularAnalysis SU2OneForm FixedCone
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261021.ActualProductEndCoordinateChart
open KnotHolonomy.ContractRevision20261021.ActualProductEndMeasure
open KnotHolonomy.ContractRevision20261029
open ActualWeakEndElectricL2 ActualElectricNativeMaximal ActualElectricKernelProjection
open ProductL2SliceHilbert NativeConeHilbertSeparable
open NativeForcing

open private productL2Slice_memLp_norm from ElectricPlateaus

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S)
  (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
  (z0 : Circle) (side : Bool)

private theorem electric_field_coordinates :
    (fun p : NativeEndProduct K side =>
      fieldCoordinates (ASDGeometry.endKnot (K := K) side) (nu : ℝ) z0
        (actualWeakNativeElectricField S hS u side p.2) p.1) =
      actualWeakEndElectricCoordinates S hS u z0 side := by
  funext p
  apply WithLp.ofLp_injective 2
  funext j
  exact actualWeakNativeElectricField_coordinate S hS u z0 side p.2 p.1 j

private theorem slice_eq :
    actualNativeElectricSliceHilbert S hS u z0 side =
      productL2Slice (patchedConeMeasure (ASDGeometry.endKnot (K := K) side) (nu : ℝ))
        (actualWeakEndElectricCoordinates S hS u z0 side) := by
  rw [← electric_field_coordinates]
  rfl

private theorem in_restricted_product {X T V : Type*} [MeasurableSpace X] [MeasurableSpace T]
    [NormedAddCommGroup V] (μ : Measure X) (η : Measure T) [SFinite μ] [SFinite η]
    (J : Set T) {f : X × T → V} (hf : MemLp f 2 (μ.prod η)) :
    MemLp f 2 (μ.prod (η.restrict J)) := by
  have h : μ.prod (η.restrict J) = (μ.prod η).restrict (Set.univ ×ˢ J) := by
    rw [← Measure.prod_restrict,Measure.restrict_univ]
  rw [h]
  exact hf.restrict _

include hAb in
theorem electric_product_norm (J : Set Completion.PositiveTime) (hJ : MeasurableSet J) :
    eLpNorm (actualWeakEndElectricCoordinates S hS u z0 side) 2
      ((patchedConeMeasure (ASDGeometry.endKnot (K := K) side) (nu : ℝ)).prod
        (nativeEndTailTimeMeasure.restrict J)) =
      eLpNorm (actualNativeElectricSliceHilbert S hS u z0 side) 2
        (nativeEndTailTimeMeasure.restrict J) := by
  letI := nativeConeHilbert_separable (ASDGeometry.endKnot (K := K) side)
    (Nat.cast_pos.mpr hS.metric.1)
  let μ := patchedConeMeasure (ASDGeometry.endKnot (K := K) side) (nu : ℝ)
  let η := nativeEndTailTimeMeasure.restrict J
  let f := actualWeakEndElectricCoordinates S hS u z0 side
  have hFull : MemLp f 2 (μ.prod nativeEndTailTimeMeasure) :=
    actualWeakEndElectricCoordinates_memLp_two S hS hAb u z0 side
  have hMem : MemLp f 2 (μ.prod η) :=
    in_restricted_product μ nativeEndTailTimeMeasure J hFull
  have hn := (productL2Slice_memLp_norm μ η hMem).2
  rw [slice_eq S hS u z0 side]
  exact hn.symm

#print axioms electric_product_norm
end Knot036.Bands
end
