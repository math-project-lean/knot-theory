import KnotHolonomy.ContractRevision20261031.ActualAbelianBoundaryGaugeDomain
import KnotHolonomy.ContractRevision20261029.NativeFlatClosedKernelSplit

/-!
The scalar component of the actual closed boundary kernel is weakly parallel
against every original compact smooth one-form test. The scalar representative
is the literal zero coordinate of the original L2 element. Integrability and
the actual cone-volume integral identity are proved; no smooth representative
or pointwise parallelism is assumed. This is the required direction from the
closed scalar kernel toward a parallel-section calculation, without a new
domain or regularity input to the original contract.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter MeasureTheory
open scoped Topology Manifold ContDiff Matrix Matrix.Norms.Elementwise InnerProductSpace LinearPMap

namespace KnotHolonomy.ContractRevision20261031.ActualClosedScalarWeakParallel
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.SingularAnalysis
open SU2HilbertTrace SU2OneForm FixedCone
open KnotHolonomy.FullContracts20261013 EndpointIndexContracts
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261020.NativeFredholm
open KnotHolonomy.ContractRevision20261029.NativeFlatHessianCoreEnergy
open KnotHolonomy.ContractRevision20261029.NativeFlatClosedKernelSplit
open KnotHolonomy.ContractRevision20261029.NativeClosedHessianKernelProjection
open KnotHolonomy.ContractRevision20261030.ActualBoundaryNativeSelfAdjoint

private theorem scalarFiberProjection_inner (v w : RealForm) :
    inner ℝ (nativeScalarFiberProjection v) w = inner ℝ (v 0) (w 0) := by
  simp [nativeScalarFiberProjection, zeroFormInclusion, PiLp.inner_apply,
    Fin.sum_univ_succ]

/-- An actual L2 pairing equals the integrable physical scalar/divergence
pairing, with the untouched original compact test and native connection. -/
theorem scalarProjection_core_pairing_integral (K : Representative) {nu : ℝ}
    (hnu : 0 < nu) (z0 : Circle)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (eta : FixedCone.H K nu) (u : nativeCompactSmoothCore K nu z0) :
    let cov := hilbertNativeAdjointConnection (𝓡 3) A hA
    let hcov := hilbertNativeAdjointConnection_contMDiff (𝓡 3) A hA hreg
    let f := fun p => inner ℝ (eta p 0)
      (coneSmoothCoordinateDivergence K hnu.ne' z0 cov hcov u.val.2 p)
    Integrable f (patchedConeMeasure K nu) ∧
      inner ℝ (nativeScalarHilbertProjection K nu eta)
        (nativeCompactCoreHessianMap K hnu z0 A hA hreg u) =
          ∫ p, f p ∂patchedConeMeasure K nu := by
  dsimp only
  let P := nativeScalarHilbertProjection K nu
  let y := nativeCompactCoreHessianMap K hnu z0 A hA hreg u
  have hae : (fun p => inner ℝ ((P eta) p) (y p)) =ᵐ[patchedConeMeasure K nu]
      (fun p => inner ℝ (eta p 0)
        (coneSmoothCoordinateDivergence K hnu.ne' z0
          (hilbertNativeAdjointConnection (𝓡 3) A hA)
          (hilbertNativeAdjointConnection_contMDiff (𝓡 3) A hA hreg) u.val.2 p)) := by
    filter_upwards [nativeScalarFiberProjection.coeFn_compLpL eta,
      (nativeCompactCoreHessianCoordinateMap_memLp K hnu z0 A hA hreg u).coeFn_toLp]
      with p hp hy
    change (P eta) p = nativeScalarFiberProjection (eta p) at hp
    change y p = nativeCompactCoreHessianCoordinateMap K hnu z0 A hA hreg u p at hy
    rw [hp, hy, scalarFiberProjection_inner]
    rfl
  refine ⟨(L2.integrable_inner (P eta) y).congr hae, ?_⟩
  exact (L2.inner_def (P eta) y).trans (integral_congr_ae hae)

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)

/-- The original closed kernel supplies this weak parallel equation itself.
The original flatness in AbelianBoundary is used only to obtain its scalar
kernel projection by the already proved compact-core energy separation. -/
theorem actual_closedKernel_scalar_weak_parallel
    (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (side : Bool) (z0 : Circle)
    (eta : FixedCone.H (ASDGeometry.endKnot (K := K) side) (nu : ℝ))
    (heta : eta ∈ (nativeClosedConeHessian (ASDGeometry.endKnot (K := K) side)
      (Nat.cast_pos.mpr hS.metric.1) z0
      (S.boundary side).val (S.boundary side).property.1 (S.boundary side).property.2).ker)
    (u : nativeCompactSmoothCore (ASDGeometry.endKnot (K := K) side) (nu : ℝ) z0) :
    let cov := hilbertNativeAdjointConnection (𝓡 3)
      (S.boundary side).val (S.boundary side).property.1
    let hcov := hilbertNativeAdjointConnection_contMDiff (𝓡 3)
      (S.boundary side).val (S.boundary side).property.1 (S.boundary side).property.2
    let f := fun p => inner ℝ (eta p 0)
      (coneSmoothCoordinateDivergence (ASDGeometry.endKnot (K := K) side)
        (Nat.cast_ne_zero.mpr hS.metric.1.ne') z0 cov hcov u.val.2 p)
    Integrable f (patchedConeMeasure (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) ∧
      (∫ p, f p ∂patchedConeMeasure (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) = 0 := by
  have hflat : ∀ p, complementCurvature (ASDGeometry.endKnot (K := K) side)
      (S.boundary side).val p = 0 := by
    intro p
    apply ContinuousLinearMap.ext
    intro v
    apply ContinuousLinearMap.ext
    intro w
    exact (hAb side).1 p v w
  have hk := (nativeClosedHessian_mem_kernel_iff _ _ _ _ _ _ _).mp heta
  have hPk := nativeFlat_closedKernel_scalar_projection
    (ASDGeometry.endKnot (K := K) side) (Nat.cast_pos.mpr hS.metric.1) z0
    (S.boundary side).val (S.boundary side).property.1 (S.boundary side).property.2
    hflat eta hk
  have hPstar : (nativeScalarHilbertProjection (ASDGeometry.endKnot (K := K) side)
      (nu : ℝ) eta, 0) ∈
      (nativeClosedConeHessian (ASDGeometry.endKnot (K := K) side)
        (Nat.cast_pos.mpr hS.metric.1) z0 (S.boundary side).val
        (S.boundary side).property.1 (S.boundary side).property.2)†.graph := by
    rw [LinearPMap.isSelfAdjoint_def.mp
      (actualNativeClosedConeHessian_selfAdjoint S hS z0 side)]
    exact hPk
  have htest := (nativeClosedConeHessian_adjoint_graph_iff_core
    (ASDGeometry.endKnot (K := K) side) (Nat.cast_pos.mpr hS.metric.1) z0
    (S.boundary side).val (S.boundary side).property.1 (S.boundary side).property.2 _ _).mp
    hPstar u
  have hpair := scalarProjection_core_pairing_integral
    (ASDGeometry.endKnot (K := K) side) (Nat.cast_pos.mpr hS.metric.1) z0
    (S.boundary side).val (S.boundary side).property.1 (S.boundary side).property.2 eta u
  refine ⟨hpair.1, hpair.2.symm.trans ?_⟩
  simpa only [inner_zero_left] using htest

#print axioms scalarProjection_core_pairing_integral
#print axioms actual_closedKernel_scalar_weak_parallel

end KnotHolonomy.ContractRevision20261031.ActualClosedScalarWeakParallel
