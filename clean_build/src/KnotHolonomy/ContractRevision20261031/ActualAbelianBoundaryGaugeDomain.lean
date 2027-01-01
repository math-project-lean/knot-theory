import KnotHolonomy.ContractRevision20261031.ActualAbelianBoundaryGaugeMode
import KnotHolonomy.ContractRevision20261030.ActualBoundaryNativeSelfAdjoint

/-!
Place the original diagonal gauge mode in the same actual closed boundary
Hessian domain. Finite physical cone volume supplies L2 admission. A direct
compact-current calculation supplies the original compact-core test identity.
The already proved self-adjointness for the same Raw then gives membership in
the original closed graph. No separate domain premise or new end model is used.

This constructs a real one-dimensional subspace of the actual boundary kernel.
It does not identify the full boundary kernel or compute the four-dimensional
reference Fredholm index.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter MeasureTheory
open scoped Topology Manifold ContDiff Matrix Matrix.Norms.Elementwise InnerProductSpace LinearPMap

namespace KnotHolonomy.ContractRevision20261031.ActualAbelianBoundaryGaugeDomain
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.ChernSimonsFunctional
open KnotHolonomy.Dots.Development.SingularAnalysis
open SU2Coordinates SU2HilbertTrace FixedCone
open KnotHolonomy.FullContracts20261013 EndpointIndexContracts
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261020.NativeFredholm
open KnotHolonomy.ContractRevision20261029.NativeClosedHessianKernelProjection
open KnotHolonomy.ContractRevision20261030.ActualBoundaryNativeSelfAdjoint
open KnotHolonomy.ContractRevision20261031.ActualAbelianBoundaryGaugeMode

theorem diagonalGaugeMode_memL2 (K : Representative) {nu : ℝ}
    (hnu : 0 < nu) (z0 : Circle) (r : ℝ) :
    NativeMemL2 K nu z0 (smoothNativeField K (diagonalGaugeMode K r)) := by
  exact nativeZeroForm_memL2 K hnu z0 continuous_const
    ‖toActual.symm (diagonalInjection r)‖ (fun _ => le_rfl)

/-- The real-linear L2 realization uses exactly the existing physical native
coordinate map and the original finite cone measure. -/
def diagonalGaugeHilbert (K : Representative) {nu : ℝ} (hnu : 0 < nu)
    (z0 : Circle) : ℝ →ₗ[ℝ] FixedCone.H K nu :=
  nativeLinearL2Realization (patchedConeMeasure K nu)
    ((nativeSmoothCoordinateMap K nu z0).comp (diagonalGaugeMode K))
    (diagonalGaugeMode_memL2 K hnu z0)

@[simp] theorem diagonalGaugeHilbert_apply (K : Representative) {nu : ℝ}
    (hnu : 0 < nu) (z0 : Circle) (r : ℝ) :
    diagonalGaugeHilbert K hnu z0 r =
      toH K nu z0 (smoothNativeField K (diagonalGaugeMode K r))
        (diagonalGaugeMode_memL2 K hnu z0 r) := rfl

/-- Positive physical cone mass keeps the nonzero scalar in the actual L2
quotient. There is no pointwise-representative inference from a.e. equality. -/
theorem diagonalGaugeHilbert_ne_zero (K : Representative) {nu : ℝ}
    (hnu : 0 < nu) (z0 : Circle) {r : ℝ} (hr : r ≠ 0) :
    diagonalGaugeHilbert K hnu z0 r ≠ 0 := by
  have hd : diagonalInjection r ≠ 0 := by
    intro hz
    have hn := norm_diagonalInjection r
    rw [hz, norm_zero] at hn
    exact hr (norm_eq_zero.mp hn.symm)
  have hh : toActual.symm (diagonalInjection r) ≠ 0 := by
    intro hz
    apply hd
    have h := congrArg toActual hz
    simpa only [toActual.apply_symm_apply, map_zero] using h
  exact nativeZeroForm_toH_ne_zero K hnu z0 (chosenPoint K)
    (fun _ => toActual.symm (diagonalInjection r))
    (diagonalGaugeMode_memL2 K hnu z0 r)
    ‖toActual.symm (diagonalInjection r)‖ (fun _ => rfl) (norm_ne_zero_iff.mpr hh)

theorem diagonalGaugeHilbert_injective (K : Representative) {nu : ℝ}
    (hnu : 0 < nu) (z0 : Circle) : Function.Injective (diagonalGaugeHilbert K hnu z0) := by
  intro r s hrs
  by_contra hne
  have hz : diagonalGaugeHilbert K hnu z0 (r - s) = 0 := by
    rw [map_sub, hrs, sub_self]
  exact diagonalGaugeHilbert_ne_zero K hnu z0 (sub_ne_zero.mpr hne) hz

theorem diagonalGaugeHilbert_finrank (K : Representative) {nu : ℝ}
    (hnu : 0 < nu) (z0 : Circle) :
    Module.finrank ℝ (LinearMap.range (diagonalGaugeHilbert K hnu z0)) = 1 := by
  rw [LinearMap.finrank_range_of_inj (diagonalGaugeHilbert_injective K hnu z0)]
  exact Module.finrank_self ℝ

/-- Only the core one-form is compact here. Its compactness makes the actual
gauge current compact even though the nonzero scalar section is global. -/
private theorem diagonalGauge_core_flux_compact (K : Representative) {nu : ℝ}
    (hnu : 0 < nu) (z0 : Circle) (r : ℝ)
    (u : nativeCompactSmoothCore K nu z0) (i : Fin 3) :
    HasCompactSupport (coneGaugeFlux K nu z0 (diagonalGaugeSection K r) u.val.2 i) := by
  apply (nativeCompactSmoothCore_mem K nu z0 u).mono
  intro p hp
  contrapose! hp
  simp only [mem_support, not_not] at hp ⊢
  have he := fiberReconstruct_coordinates K hnu.ne' z0 p (u.val.1 p, u.val.2 p)
  change fiberCoordinates K nu z0 p (u.val.1 p, u.val.2 p) = 0 at hp
  rw [hp] at he
  have hzero : fiberReconstruct K nu z0 p 0 = (0, 0) := by
    simp [fiberReconstruct]
  have ha : u.val.2 p = 0 := congrArg Prod.snd (he.symm.trans hzero)
  simp [coneGaugeFlux, ha]

/-- Direct evaluation of every original compact-core functional against the
global diagonal scalar. The pointwise derivative is zero and the true
density-weighted flux has compact support, so its actual integral vanishes. -/
theorem diagonalGaugeHilbert_core_pairing_zero (K : Representative) {nu : ℝ}
    (hnu : 0 < nu) (z0 : Circle)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ p v, A p v ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (hdiag : ∀ p v, ∃ t : ℝ, A p v = t • KnotHolonomy.Analysis.SU2AngularConnection.H)
    (r : ℝ) (u : nativeCompactSmoothCore K nu z0) :
    inner ℝ (diagonalGaugeHilbert K hnu z0 r)
      (nativeCompactCoreHessianMap K hnu z0 A hA hreg u) = 0 := by
  let sigma := diagonalGaugeSection K r
  let cov := hilbertNativeAdjointConnection (𝓡 3) A hA
  let hcov := hilbertNativeAdjointConnection_contMDiff (𝓡 3) A hA hreg
  let B := nativeConeExtendedHessian K hnu.ne' z0 A hA hreg
  let mu := patchedConeMeasure K nu
  let g := fun p => inner ℝ (sigma p)
    (coneSmoothCoordinateDivergence K hnu.ne' z0 cov hcov u.val.2 p)
  let F (i : Fin 3) := patchedConeOrientedCoefficient K nu z0
    (complementDirectionalDerivative z0 (coneGaugeFlux K nu z0 sigma u.val.2 i)
      (Pi.single i 1))
  have hF (i : Fin 3) : Integrable (F i) mu ∧ (∫ p, F i p ∂mu) = 0 :=
    patchedCone_integral_coordinateDerivative_eq_zero K hnu.ne' z0
      (coneGaugeFlux_contMDiff K hnu.ne' z0 sigma u.val.2 i)
      (diagonalGauge_core_flux_compact K hnu z0 r u i) (Pi.single i 1)
  have hid : g = fun p => ∑ i : Fin 3, F i p := by
    funext p
    have h := coneGaugeGreen_pointwise K hnu.ne' z0 A hA hreg sigma u.val.2 p
    have hz := nativeSmoothD0_diagonalGaugeSection K A hA hreg hdiag r
    change nativeSmoothD0 cov hcov sigma = 0 at hz
    change nativeConeOneFormInner K nu z0 p (nativeSmoothD0 cov hcov sigma p)
      (u.val.2 p) + g p = _ at h
    rw [hz] at h
    simpa [F, patchedConeOrientedCoefficient, nativeConeCoordinateDensity,
      nativeConeOneFormInner, Finset.mul_sum] using h
  have hgzero : (∫ p, g p ∂mu) = 0 := by
    rw [hid, integral_finsetSum _ (fun i _ => (hF i).1)]
    simp only [(hF _).2, Finset.sum_const_zero]
  change inner ℝ
    (toH K nu z0 (smoothNativeField K (diagonalGaugeMode K r))
      (diagonalGaugeMode_memL2 K hnu z0 r))
    (toH K nu z0 (smoothNativeField K (B u.val))
      (compactHessian_output_memL2 K hnu z0 A hA hreg u.val u.property)) = 0
  rw [toH_inner K hnu.ne']
  calc
    _ = ∫ p, g p ∂mu := by
      apply integral_congr_ae
      filter_upwards with p
      have h := nativeConeExtendedHessian_pairing K hnu.ne' z0 A hA hreg
        (diagonalGaugeMode K r) u.val p
      simpa [g, B, sigma, cov, hcov, smoothNativeField, diagonalGaugeMode,
        nativeConeOneFormInner] using h
    _ = 0 := hgzero

theorem diagonalGaugeHilbert_mem_adjoint_graph (K : Representative) {nu : ℝ}
    (hnu : 0 < nu) (z0 : Circle)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ p v, A p v ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (hdiag : ∀ p v, ∃ t : ℝ, A p v = t • KnotHolonomy.Analysis.SU2AngularConnection.H)
    (r : ℝ) :
    (diagonalGaugeHilbert K hnu z0 r, 0) ∈
      (nativeClosedConeHessian K hnu z0 A hA hreg)†.graph := by
  apply (nativeClosedConeHessian_adjoint_graph_iff_core K hnu z0 A hA hreg _ _).mpr
  intro u
  rw [diagonalGaugeHilbert_core_pairing_zero K hnu z0 A hA hreg hdiag r u,
    inner_zero_left]

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)

/-- The same original boundary mode belongs to the actual closed kernel;
the domain inclusion follows from the already proved original self-adjointness. -/
theorem actualAbelianBoundary_gaugeHilbert_mem_kernel
    (hS : S.GeometryConditions) (hAb : AbelianBoundary S)
    (side : Bool) (z0 : Circle) (r : ℝ) :
    diagonalGaugeHilbert (ASDGeometry.endKnot (K := K) side)
      (Nat.cast_pos.mpr hS.metric.1) z0 r ∈
      (nativeClosedConeHessian (ASDGeometry.endKnot (K := K) side)
        (Nat.cast_pos.mpr hS.metric.1) z0
        (S.boundary side).val (S.boundary side).property.1
        (S.boundary side).property.2).ker := by
  have hd : ∀ p v, ∃ t : ℝ,
      (S.boundary side).val p v = t • KnotHolonomy.Analysis.SU2AngularConnection.H := by
    intro p v
    exact (hAb side).2 p v
  have hm := diagonalGaugeHilbert_mem_adjoint_graph
    (ASDGeometry.endKnot (K := K) side) (Nat.cast_pos.mpr hS.metric.1) z0
    (S.boundary side).val (S.boundary side).property.1 (S.boundary side).property.2 hd r
  rw [LinearPMap.isSelfAdjoint_def.mp
    (actualNativeClosedConeHessian_selfAdjoint S hS z0 side)] at hm
  exact (nativeClosedHessian_mem_kernel_iff _ _ _ _ _ _ _).mpr hm

/-- A concrete nonzero element of the SAME actual closed boundary kernel,
with no new input assumptions and no removal of the scalar stabilizer. -/
theorem actualAbelianBoundary_exists_nonzero_kernel
    (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (side : Bool) (z0 : Circle) :
    ∃ v : FixedCone.H (ASDGeometry.endKnot (K := K) side) (nu : ℝ), v ≠ 0 ∧
      v ∈ (nativeClosedConeHessian (ASDGeometry.endKnot (K := K) side)
        (Nat.cast_pos.mpr hS.metric.1) z0
        (S.boundary side).val (S.boundary side).property.1
        (S.boundary side).property.2).ker := by
  refine ⟨diagonalGaugeHilbert _ (Nat.cast_pos.mpr hS.metric.1) z0 1, ?_,
    actualAbelianBoundary_gaugeHilbert_mem_kernel S hS hAb side z0 1⟩
  exact diagonalGaugeHilbert_ne_zero _ _ _ one_ne_zero

#print axioms diagonalGaugeHilbert_finrank
#print axioms diagonalGaugeHilbert_core_pairing_zero
#print axioms actualAbelianBoundary_gaugeHilbert_mem_kernel
#print axioms actualAbelianBoundary_exists_nonzero_kernel

end KnotHolonomy.ContractRevision20261031.ActualAbelianBoundaryGaugeDomain
