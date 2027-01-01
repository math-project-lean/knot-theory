import KnotHolonomy.ContractRevision20261030.NativeBoundedSmoothMinimal
import KnotHolonomy.ContractRevision20261030.ActualElectricCoreSliceBound
import KnotHolonomy.ContractRevision20261029.ActualElectricOrthogonalEvolution

set_option maxHeartbeats 8000000

set_option maxRecDepth 8192

/-!
Original actual curvature evolution in the SAME original minimal graph.
The original simultaneous seven-component b_N approximation is retained.
Each b_N slice is cut off with the proven actual native Cesaro sequence;
its boundedness comes from original orbifold smoothness on the compact
ambient spatial slice.  No maximal=minimal, self-adjointness, spectral
gap or new boundary condition is assumed.  This only closes the actual
trajectory's minimal membership; it does not assert time L1 or Fredholm.
SOURCE ONLY until a matching kernel-on verification receipt is available.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Manifold MeasureTheory Bundle
open scoped Topology Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise LinearPMap ENNReal BigOperators

namespace KnotHolonomy.ContractRevision20261030.ActualElectricNativeMinimal
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development
open SphereIntegration GaugeGeometry ManifoldConnections SingularAnalysis
open SU2HilbertTrace FixedCone
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.ContractRevision20261020.NativeFredholm
open KnotHolonomy.ContractRevision20261029
open ActualElectricNativeMaximal
open ActualElectricKernelProjection ActualElectricOrthogonalEvolution
open NativeClosedHessianKernelProjection ProductL2SliceConvergence ProductL2SliceHilbert
open KnotHolonomy.ContractRevision20261030.NativeBoundedSmoothMinimal
open KnotHolonomy.ContractRevision20261030.ActualElectricCoreSliceBound
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint CovariantSobolev
open KnotHolonomy.ContractRevision20261020.NativeProductEndElectricForm
open KnotHolonomy.ContractRevision20261021.ASDDomains
open KnotHolonomy.ContractRevision20261021.ActualContinuousCurvature
open KnotHolonomy.ContractRevision20261021.ActualProductEndCoordinateChart
open KnotHolonomy.ContractRevision20261021.ActualProductEndMeasure
open ActualEndTensorReadout ActualTensorElectricSlice ActualWeakElectricTimeEvolution
open ActualWeakElectricHessianCore ActualWeakElectricFullHessianCore ActualElectricNativeSliceCore

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)

set_option backward.isDefEq.respectTransparency true in
set_option maxHeartbeats 700000 in
/-- The SAME actual electric field lies in the minimal domain of the
SAME original native closed Hessian on almost every original time slice.
Its graph output contains the proved scalar divergence and native curl.
All L2 admissions are derived here from the original common core; no
domain, regularity, scalar-constraint or gap assumption is added. -/
theorem actualWeakElectric_native_minimal_ae
    (hAbelian : EndpointIndexContracts.AbelianBoundary S)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (z0 : Circle) (side : Bool) :
    ∀ᵐ t ∂nativeEndTailTimeMeasure, 1 < t.val ∧
      ∃ hvalue : NativeMemL2 (ASDGeometry.endKnot (K := K) side) (nu : ℝ) z0
          (actualWeakNativeElectricField S hS u side t),
      ∃ houtput : NativeMemL2 (ASDGeometry.endKnot (K := K) side) (nu : ℝ) z0
          (actualWeakNativeElectricHessianField S hS hAbelian u z0 side t),
      (toH (ASDGeometry.endKnot (K := K) side) (nu : ℝ) z0
          (actualWeakNativeElectricField S hS u side t) hvalue,
        toH (ASDGeometry.endKnot (K := K) side) (nu : ℝ) z0
          (actualWeakNativeElectricHessianField S hS hAbelian u z0 side t) houtput) ∈
        (nativeClosedConeHessian (ASDGeometry.endKnot (K := K) side) (nu := (nu : ℝ))
          (Nat.cast_pos.mpr hS.metric.1) z0 (S.boundary side).val
          (S.boundary side).property.1 (S.boundary side).property.2).graph := by
  obtain ⟨b,hb⟩ := actualWeakCurvature_exists_same_electric_slice_native_core S hS hAbelian u
  obtain ⟨s,hs,hseq⟩ := hb z0 side
  filter_upwards [hseq] with t ht
  let Kside := ASDGeometry.endKnot (K := K) side
  have hnu : (0 : ℝ) < nu := Nat.cast_pos.mpr hS.metric.1
  let mu := patchedConeMeasure Kside (nu : ℝ)
  let U := actualWeakNativeElectricField S hS u side t
  let V := actualWeakNativeElectricHessianField S hS hAbelian u z0 side t
  let alpha := fun N => actualTensorElectricSmoothSlice S
    (b (s N)).val.val (b (s N)).val.property.1 side t
  let B := nativeConeExtendedHessian Kside hnu.ne' z0
    (S.boundary side).val (S.boundary side).property.1 (S.boundary side).property.2
  let Uc := fun N => smoothNativeField Kside (0,alpha N)
  let Vc := fun N => smoothNativeField Kside (B (0,alpha N))
  let coordinates := fieldCoordinates Kside (nu : ℝ) z0
  have hUc (N : ℕ) (x : Complement Kside) (j : Fin 4) :
      coordinates (Uc N) x j = Fin.cases (0 : HilbertSU2)
        (fun i => actualElectricCoreReadout S hS (b (s N)) z0 side (Sum.inl i) (x,t)) j :=
    actualCoreNativeElectricField_coordinate S hS (b (s N)) z0 side t x j
  have hVc (N : ℕ) (x : Complement Kside) (j : Fin 4) :
      coordinates (Vc N) x j =
        Fin.cases (actualElectricCoreReadout S hS (b (s N)) z0 side (Sum.inr none) (x,t))
          (fun i => actualElectricCoreReadout S hS (b (s N)) z0 side (Sum.inr (some i)) (x,t)) j :=
    actualCoreNativeElectricHessianField_coordinate S hS (b (s N)) z0 side t x j
  have hU (x : Complement Kside) (j : Fin 4) : coordinates U x j = Fin.cases (0 : HilbertSU2)
      (fun i => actualWeakElectricNativeReadout S hS hAbelian u z0 side (Sum.inl i) (x,t)) j :=
    actualWeakNativeElectricField_coordinate S hS u z0 side t x j
  have hV (x : Complement Kside) (j : Fin 4) : coordinates V x j =
      Fin.cases (actualWeakElectricNativeReadout S hS hAbelian u z0 side (Sum.inr none) (x,t))
        (fun i => actualWeakElectricNativeReadout S hS hAbelian u z0 side (Sum.inr (some i)) (x,t)) j :=
    actualWeakNativeElectricHessianField_coordinate S hS hAbelian u z0 side t x j
  have hu : MemLp (coordinates U) 2 mu := by
    apply memLp_piLp_iff.mpr
    intro j
    simp only [hU]
    refine Fin.cases ?_ (fun i => ?_) j
    · exact MemLp.zero
    · exact (ht.2 (Sum.inl i)).1
  have hv : MemLp (coordinates V) 2 mu := by
    apply memLp_piLp_iff.mpr
    intro j
    simp only [hV]
    refine Fin.cases ?_ (fun i => ?_) j
    · exact (ht.2 (Sum.inr none)).1
    · exact (ht.2 (Sum.inr (some i))).1
  have huc (N : ℕ) : MemLp (coordinates (Uc N)) 2 mu := by
    apply memLp_piLp_iff.mpr
    intro j
    simp only [hUc]
    refine Fin.cases ?_ (fun i => ?_) j
    · exact MemLp.zero
    · exact (ht.2 (Sum.inl i)).2.1 N
  have hvc (N : ℕ) : MemLp (coordinates (Vc N)) 2 mu := by
    apply memLp_piLp_iff.mpr
    intro j
    simp only [hVc]
    refine Fin.cases ?_ (fun i => ?_) j
    · exact (ht.2 (Sum.inr none)).2.1 N
    · exact (ht.2 (Sum.inr (some i))).2.1 N
  have hlimu (j : Fin 4) : Tendsto (fun N => eLpNorm
      ((fun x => coordinates (Uc N) x j)-(fun x => coordinates U x j)) 2 mu) atTop (𝓝 0) := by
    simp only [hUc,hU]
    refine Fin.cases ?_ (fun i => ?_) j
    · simpa only [Fin.cases_zero,sub_self,eLpNorm_zero] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ≥0∞)) atTop (𝓝 0))
    · exact (ht.2 (Sum.inl i)).2.2
  have hlimv (j : Fin 4) : Tendsto (fun N => eLpNorm
      ((fun x => coordinates (Vc N) x j)-(fun x => coordinates V x j)) 2 mu) atTop (𝓝 0) := by
    simp only [hVc,hV]
    refine Fin.cases ?_ (fun i => ?_) j
    · exact (ht.2 (Sum.inr none)).2.2
    · exact (ht.2 (Sum.inr (some i))).2.2
  have hlu : Tendsto (fun N => toH Kside (nu : ℝ) z0 (Uc N) (huc N))
      atTop (𝓝 (toH Kside (nu : ℝ) z0 U hu)) := by
    apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (fun N => coordinates (Uc N)) huc (coordinates U) hu).mpr
    exact piLp_L2_tendsto_of_coordinates mu _ _ huc hu hlimu
  have hlv : Tendsto (fun N => toH Kside (nu : ℝ) z0 (Vc N) (hvc N))
      atTop (𝓝 (toH Kside (nu : ℝ) z0 V hv)) := by
    apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (fun N => coordinates (Vc N)) hvc (coordinates V) hv).mpr
    exact piLp_L2_tendsto_of_coordinates mu _ _ hvc hv hlimv
  have hmem (N : ℕ) :
      (toH Kside (nu : ℝ) z0 (Uc N) (huc N),
        toH Kside (nu : ℝ) z0 (Vc N) (hvc N)) ∈
      (nativeClosedConeHessian Kside hnu z0
        (S.boundary side).val (S.boundary side).property.1 (S.boundary side).property.2).graph := by
    obtain ⟨M,hM,hbound⟩ := actualCoreElectricSlice_coefficient_bound S hS (b (s N)) z0 side t ht.1
    exact nativeBoundedSmooth_mem_minimal_graph Kside nu hS.metric.1 z0
      (S.boundary side).val (S.boundary side).property.1 (S.boundary side).property.2
      (0,alpha N) M hM hbound (huc N) (hvc N)
  have hclosed := nativeClosedConeHessian_isClosed Kside hnu z0
    (S.boundary side).val (S.boundary side).property.1 (S.boundary side).property.2
  exact ⟨ht.1,hu,hv,hclosed.mem_of_tendsto (hlu.prodMk_nhds hlv)
    (Eventually.of_forall hmem)⟩


attribute [local irreducible] actualWeakNativeElectricField actualWeakNativeElectricHessianField

set_option backward.isDefEq.respectTransparency true in
set_option maxHeartbeats 300000 in
/-- The chosen original Hilbert slice classes, used in the original
forced time equation, belong to the same original minimal graph. -/
theorem actualNativeElectricSlice_minimal_ae
    (hAbelian : EndpointIndexContracts.AbelianBoundary S)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (z0 : Circle) (side : Bool) :
    ∀ᵐ t ∂nativeEndTailTimeMeasure,
      (actualNativeElectricSliceHilbert S hS u z0 side t,
        actualNativeElectricOutputSliceHilbert S hS hAbelian u z0 side t) ∈
      (nativeClosedConeHessian (ASDGeometry.endKnot (K := K) side) (nu := (nu : ℝ))
        (Nat.cast_pos.mpr hS.metric.1) z0 (S.boundary side).val
        (S.boundary side).property.1 (S.boundary side).property.2).graph := by
  filter_upwards [actualWeakElectric_native_minimal_ae S hS hAbelian u z0 side] with t ht
  obtain ⟨ht,hu,hv,hg⟩ := ht
  have heU := productL2Slice_eq
    (patchedConeMeasure (ASDGeometry.endKnot (K := K) side) (nu : ℝ))
    (f := fun p : NativeEndProduct K side => fieldCoordinates
      (ASDGeometry.endKnot (K := K) side) (nu : ℝ) z0
      (actualWeakNativeElectricField S hS u side p.2) p.1) (t := t) hu
  have heV := productL2Slice_eq
    (patchedConeMeasure (ASDGeometry.endKnot (K := K) side) (nu : ℝ))
    (f := fun p : NativeEndProduct K side => fieldCoordinates
      (ASDGeometry.endKnot (K := K) side) (nu : ℝ) z0
      (actualWeakNativeElectricHessianField S hS hAbelian u z0 side p.2) p.1) (t := t) hv
  unfold actualNativeElectricSliceHilbert actualNativeElectricOutputSliceHilbert
  rw [heU,heV]
  exact hg

/-- Removing the already constructed original kernel projection
preserves the SAME minimal output.  This is a subtraction in the
original graph, and requires no self-adjointness or gap premise. -/
theorem actualNativeElectricOrthogonalComponent_minimal_ae
    (hAbelian : EndpointIndexContracts.AbelianBoundary S)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (z0 : Circle) (side : Bool) :
    ∀ᵐ t ∂nativeEndTailTimeMeasure,
      (actualNativeElectricOrthogonalComponent S hS u z0 side t,
        actualNativeElectricOutputSliceHilbert S hS hAbelian u z0 side t) ∈
      (nativeClosedConeHessian (ASDGeometry.endKnot (K := K) side) (nu := (nu : ℝ))
        (Nat.cast_pos.mpr hS.metric.1) z0 (S.boundary side).val
        (S.boundary side).property.1 (S.boundary side).property.2).graph := by
  filter_upwards [actualNativeElectricSlice_minimal_ae S hS hAbelian u z0 side] with t ht
  let T := nativeClosedConeHessian (ASDGeometry.endKnot (K := K) side) (nu := (nu : ℝ))
    (Nat.cast_pos.mpr hS.metric.1) z0 (S.boundary side).val
    (S.boundary side).property.1 (S.boundary side).property.2
  have hp := nativeClosedHessianKernelProjection_mem (ASDGeometry.endKnot (K := K) side)
    (Nat.cast_pos.mpr hS.metric.1) z0 (S.boundary side).val
    (S.boundary side).property.1 (S.boundary side).property.2
    (actualNativeElectricSliceHilbert S hS u z0 side t)
  have hs := T.graph.sub_mem ht hp
  change (actualNativeElectricOrthogonalComponent S hS u z0 side t,
    actualNativeElectricOutputSliceHilbert S hS hAbelian u z0 side t-0) ∈ T.graph at hs
  simpa only [sub_zero] using hs

#print axioms actualWeakElectric_native_minimal_ae
#print axioms actualNativeElectricSlice_minimal_ae
#print axioms actualNativeElectricOrthogonalComponent_minimal_ae
end KnotHolonomy.ContractRevision20261030.ActualElectricNativeMinimal
