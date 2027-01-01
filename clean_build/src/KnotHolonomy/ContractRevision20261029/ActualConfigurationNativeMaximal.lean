import KnotHolonomy.ContractRevision20261029.ActualElectricNativeMaximal
import KnotHolonomy.ContractRevision20261029.ActualConfigurationNativeSliceCore

/-! The SAME original unweighted spatial perturbation a and BOTH actual
native div/curl outputs lie in the maximal graph of the SAME original
closed Hessian on almost every original time slice. All admissions come
from ONE original configuration core and its literal first derivative. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Manifold MeasureTheory Bundle
open scoped Topology Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise LinearPMap ENNReal BigOperators

namespace KnotHolonomy.ContractRevision20261029.ActualConfigurationNativeMaximal
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development
open SphereIntegration GaugeGeometry ManifoldConnections SingularAnalysis
open SU2HilbertTrace FixedCone
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.ContractRevision20261020.NativeFredholm
open ActualElectricNativeGreen

open ActualElectricNativeMaximal

open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint CovariantSobolev
open KnotHolonomy.ContractRevision20261020.NativeProductEndSmoothOneForm
open KnotHolonomy.ContractRevision20261021.ActualSolutionCurvature
open KnotHolonomy.ContractRevision20261021.ASDDomains
open KnotHolonomy.ContractRevision20261021.ActualContinuousCurvature
open KnotHolonomy.ContractRevision20261021.ActualProductEndCoordinateChart
open KnotHolonomy.ContractRevision20261021.ActualProductEndMeasure
open ActualEndTensorReadout ActualTensorSpatialOneFormJet
open ActualConfigurationEndCore ActualConfigurationNativeReadout ActualConfigurationNativeSliceCore

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)

/-- The original actual spatial perturbation one-form, with its zero scalar INPUT. -/
def actualWeakNativeSpatialField
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Configuration S)
    (side : Bool) (t : Completion.PositiveTime) : NativeField (ASDGeometry.endKnot (K := K) side) :=
  fun x => (0,nativeProductEndSpatialOneForm S.completion S.bundle (canonicalBackground S hS u) side t x)

/-- The native field with the proved scalar and one-form OUTPUTS of the
SAME original Hessian. Original fiber reconstruction is used only to
express those proved coefficients in the original native Hilbert carrier. -/
def actualWeakNativeSpatialHessianField
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Configuration S)
    (z0 : Circle) (side : Bool) (t : Completion.PositiveTime) :
    NativeField (ASDGeometry.endKnot (K := K) side) :=
  fun x => fiberReconstruct (ASDGeometry.endKnot (K := K) side) (nu : ℝ) z0 x
    (WithLp.toLp 2 (Fin.cases (actualWeakSpatialDivergence S hS u z0 side (x,t))
      (fun i => actualWeakSpatialCurlComponent S hS u z0 side i (x,t))))

theorem actualWeakNativeSpatialField_coordinate
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Configuration S)
    (z0 : Circle) (side : Bool) (t : Completion.PositiveTime)
    (x : Complement (ASDGeometry.endKnot (K := K) side)) (j : Fin 4) :
    fieldCoordinates (ASDGeometry.endKnot (K := K) side) (nu : ℝ) z0
      (actualWeakNativeSpatialField S hS u side t) x j =
      Fin.cases (0 : HilbertSU2) (fun i => actualWeakSpatialComponent S hS u z0 side i (x,t)) j := by
  refine Fin.cases rfl (fun i => ?_) j
  fin_cases i <;> exact actualTensorSpatialSlice_frame S (canonicalBackground S hS u) z0 side t x _

theorem actualWeakNativeSpatialHessianField_coordinate
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Configuration S)
    (z0 : Circle) (side : Bool) (t : Completion.PositiveTime)
    (x : Complement (ASDGeometry.endKnot (K := K) side)) (j : Fin 4) :
    fieldCoordinates (ASDGeometry.endKnot (K := K) side) (nu : ℝ) z0
      (actualWeakNativeSpatialHessianField S hS u z0 side t) x j =
      Fin.cases (actualWeakSpatialDivergence S hS u z0 side (x,t))
        (fun i => actualWeakSpatialCurlComponent S hS u z0 side i (x,t)) j := by
  change (fiberCoordinates _ _ _ x (fiberReconstruct _ _ _ x _)) j = _
  rw [fiberCoordinates_reconstruct _ (Nat.cast_ne_zero.mpr hS.metric.1.ne')]

theorem actualCoreNativeSpatialField_coordinate
    (b : OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 1 (S.order-1))
    (z0 : Circle) (side : Bool) (t : Completion.PositiveTime)
    (x : Complement (ASDGeometry.endKnot (K := K) side)) (j : Fin 4) :
    fieldCoordinates (ASDGeometry.endKnot (K := K) side) (nu : ℝ) z0
      (smoothNativeField _ (0,nativeProductEndSpatialSmoothOneForm S.completion S.bundle S.adjoint b.val.val b.val.property.1 side t)) x j =
      Fin.cases (0 : HilbertSU2)
        (fun i => actualConfigurationCoreReadout S hS b z0 side (Sum.inl i) (x,t)) j := by
  refine Fin.cases rfl (fun i => ?_) j
  fin_cases i <;> exact actualTensorSpatialSlice_frame S b.val.val z0 side t x _

theorem actualCoreNativeSpatialHessianField_coordinate
    (b : OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 1 (S.order-1))
    (z0 : Circle) (side : Bool) (t : Completion.PositiveTime)
    (x : Complement (ASDGeometry.endKnot (K := K) side)) (j : Fin 4) :
    fieldCoordinates (ASDGeometry.endKnot (K := K) side) (nu : ℝ) z0
      (smoothNativeField _ (nativeConeExtendedHessian (ASDGeometry.endKnot (K := K) side)
        (Nat.cast_ne_zero.mpr hS.metric.1.ne') z0 (S.boundary side).val
        (S.boundary side).property.1 (S.boundary side).property.2
        (0,nativeProductEndSpatialSmoothOneForm S.completion S.bundle S.adjoint b.val.val b.val.property.1 side t))) x j =
      Fin.cases (actualConfigurationCoreReadout S hS b z0 side (Sum.inr none) (x,t))
        (fun i => actualConfigurationCoreReadout S hS b z0 side (Sum.inr (some i)) (x,t)) j := by
  refine Fin.cases rfl (fun i => ?_) j
  fin_cases i <;> rfl

set_option backward.isDefEq.respectTransparency true in
set_option maxHeartbeats 700000 in
/-- The SAME actual spatial perturbation field lies in the maximal domain of the
SAME original native closed Hessian on almost every original time slice.
Its graph output contains the proved scalar divergence and native curl.
All L2 admissions are derived here from the original common core; no
domain, regularity, scalar-constraint or gap assumption is added. -/
theorem actualConfiguration_native_maximal_ae
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Configuration S)
    (z0 : Circle) (side : Bool) :
    ∀ᵐ t ∂nativeEndTailTimeMeasure, 1 < t.val ∧
      ∃ hvalue : NativeMemL2 (ASDGeometry.endKnot (K := K) side) (nu : ℝ) z0
          (actualWeakNativeSpatialField S hS u side t),
      ∃ houtput : NativeMemL2 (ASDGeometry.endKnot (K := K) side) (nu : ℝ) z0
          (actualWeakNativeSpatialHessianField S hS u z0 side t),
      (toH (ASDGeometry.endKnot (K := K) side) (nu : ℝ) z0
          (actualWeakNativeSpatialField S hS u side t) hvalue,
        toH (ASDGeometry.endKnot (K := K) side) (nu : ℝ) z0
          (actualWeakNativeSpatialHessianField S hS u z0 side t) houtput) ∈
        (nativeClosedConeHessian (ASDGeometry.endKnot (K := K) side) (nu := (nu : ℝ))
          (Nat.cast_pos.mpr hS.metric.1) z0 (S.boundary side).val
          (S.boundary side).property.1 (S.boundary side).property.2)†.graph := by
  obtain ⟨b,hb⟩ := actualConfiguration_exists_same_spatial_slice_native_core S hS u
  obtain ⟨s,hs,hseq⟩ := hb z0 side
  filter_upwards [hseq] with t ht
  let Kside := ASDGeometry.endKnot (K := K) side
  have hnu : (0 : ℝ) < nu := Nat.cast_pos.mpr hS.metric.1
  let mu := patchedConeMeasure Kside (nu : ℝ)
  let U := actualWeakNativeSpatialField S hS u side t
  let V := actualWeakNativeSpatialHessianField S hS u z0 side t
  let alpha := fun N => nativeProductEndSpatialSmoothOneForm S.completion S.bundle S.adjoint
    (b (s N)).val.val (b (s N)).val.property.1 side t
  let B := nativeConeExtendedHessian Kside hnu.ne' z0
    (S.boundary side).val (S.boundary side).property.1 (S.boundary side).property.2
  let Uc := fun N => smoothNativeField Kside (0,alpha N)
  let Vc := fun N => smoothNativeField Kside (B (0,alpha N))
  let coordinates := fieldCoordinates Kside (nu : ℝ) z0
  have hUc (N : ℕ) (x : Complement Kside) (j : Fin 4) :
      coordinates (Uc N) x j = Fin.cases (0 : HilbertSU2)
        (fun i => actualConfigurationCoreReadout S hS (b (s N)) z0 side (Sum.inl i) (x,t)) j :=
    actualCoreNativeSpatialField_coordinate S hS (b (s N)) z0 side t x j
  have hVc (N : ℕ) (x : Complement Kside) (j : Fin 4) :
      coordinates (Vc N) x j =
        Fin.cases (actualConfigurationCoreReadout S hS (b (s N)) z0 side (Sum.inr none) (x,t))
          (fun i => actualConfigurationCoreReadout S hS (b (s N)) z0 side (Sum.inr (some i)) (x,t)) j :=
    actualCoreNativeSpatialHessianField_coordinate S hS (b (s N)) z0 side t x j
  have hU (x : Complement Kside) (j : Fin 4) : coordinates U x j = Fin.cases (0 : HilbertSU2)
      (fun i => actualWeakConfigurationNativeReadout S hS u z0 side (Sum.inl i) (x,t)) j :=
    actualWeakNativeSpatialField_coordinate S hS u z0 side t x j
  have hV (x : Complement Kside) (j : Fin 4) : coordinates V x j =
      Fin.cases (actualWeakConfigurationNativeReadout S hS u z0 side (Sum.inr none) (x,t))
        (fun i => actualWeakConfigurationNativeReadout S hS u z0 side (Sum.inr (some i)) (x,t)) j :=
    actualWeakNativeSpatialHessianField_coordinate S hS u z0 side t x j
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
  have hmem := nativeElectricSmooth_limit_mem_adjoint_graph Kside hnu z0
    (S.boundary side).val (S.boundary side).property.1 (S.boundary side).property.2
    alpha huc hvc (toH Kside (nu : ℝ) z0 U hu) (toH Kside (nu : ℝ) z0 V hv) hlu hlv
  exact ⟨ht.1,hu,hv,hmem⟩

#print axioms actualConfiguration_native_maximal_ae
end KnotHolonomy.ContractRevision20261029.ActualConfigurationNativeMaximal
end
