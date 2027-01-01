import KnotHolonomy.ContractRevision20261029.ActualSpatialQuadraticCurvature
import KnotHolonomy.ContractRevision20261029.ActualElectricKernelScalarSource

/-! Actual weak curl of SAME original a has zero pairing with every
true original closed/minimal Hessian kernel vector.  The scalar part is
removed by the proved flat-kernel splitting and orthogonality; no scalar
constraint, smoothness of a weak slice, or self-adjoint domain equality
is assumed. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Manifold MeasureTheory Bundle
open scoped Topology Manifold ContDiff InnerProductSpace LinearPMap Matrix.Norms.Elementwise

namespace KnotHolonomy.ContractRevision20261029.ActualConfigurationKernelCurl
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
open NativeFlatHessianCoreEnergy NativeFlatKernelCurlPairing
open ActualElectricKernelScalarSource ActualElectricNativeKernelPairing
open ActualConfigurationNativeReadout ActualConfigurationNativeMaximal ActualSpatialQuadraticCurvature

private theorem remove_scalar_coordinates (c : HilbertSU2) (v : Fin 3 → HilbertSU2) :
    WithLp.toLp 2 (Fin.cases (0 : HilbertSU2) v) =
      (WithLp.toLp 2 (Fin.cases c v) : RealForm)-
        nativeScalarFiberProjection (WithLp.toLp 2 (Fin.cases c v)) := by
  apply WithLp.ofLp_injective 2
  funext j
  refine Fin.cases ?_ (fun i => ?_) j
  · simp [nativeScalarFiberProjection,zeroFormInclusion]
  · fin_cases i <;> simp [nativeScalarFiberProjection,zeroFormInclusion] <;> rfl

private theorem scalar_projection_inner (v w : RealForm) :
    inner ℝ (nativeScalarFiberProjection v) w = inner ℝ v (nativeScalarFiberProjection w) := by
  simp [nativeScalarFiberProjection,zeroFormInclusion,PiLp.inner_apply,Fin.sum_univ_succ]

private theorem projected_toLp_inner
    {X : Type*} [MeasurableSpace X] (mu : Measure X) (f g : X → RealForm)
    (hf : MemLp f 2 mu) (xi : Lp RealForm 2 mu)
    (hfg : ∀ x, g x = f x-nativeScalarFiberProjection (f x)) :
    (∫ x, inner ℝ (g x) (xi x) ∂mu) =
      inner ℝ (hf.toLp f) (xi-nativeScalarFiberProjection.compLpL 2 mu xi) := by
  change (∫ x, inner ℝ (g x) (xi x) ∂mu) =
    ∫ x, inner ℝ (hf.toLp f x) ((xi-nativeScalarFiberProjection.compLpL 2 mu xi) x) ∂mu
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp,nativeScalarFiberProjection.coeFn_compLpL xi,
    Lp.coeFn_sub xi (nativeScalarFiberProjection.compLpL 2 mu xi)] with x hx hp hs
  rw [hfg x,hs,Pi.sub_apply,hp,hx,inner_sub_left,inner_sub_right,scalar_projection_inner]

private theorem nativeProjectedOutput_kernel_pairing_zero
    (K : Representative) {nu : ℝ} (hnu : 0 < nu) (z0 : Circle)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ p v, A p v ∈ Analysis.SU2AngularConnection.su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ,Analysis.SU2AngularConnection.Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (x : H K nu) (V : NativeField K) (hV : NativeMemL2 K nu z0 V)
    (g : Complement K → RealForm)
    (hg : ∀ p, g p = fieldCoordinates K nu z0 V p-
      nativeScalarFiberProjection (fieldCoordinates K nu z0 V p))
    (xi : H K nu)
    (hgraph : (x,toH K nu z0 V hV) ∈ (nativeClosedConeHessian K hnu z0 A hA hreg)†.graph)
    (hkernel : (xi-nativeScalarHilbertProjection K nu xi,0) ∈
      (nativeClosedConeHessian K hnu z0 A hA hreg).graph) :
    (∫ p, inner ℝ (g p) (xi p) ∂patchedConeMeasure K nu) = 0 := by
  have hp := projected_toLp_inner (patchedConeMeasure K nu) (fieldCoordinates K nu z0 V)
    g hV xi hg
  have hz := nativeClosedHessian_maximal_output_orthogonal_kernel K hnu z0 A hA hreg
    x (toH K nu z0 V hV) (xi-nativeScalarHilbertProjection K nu xi) hgraph hkernel
  exact hp.trans hz

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)

/-- Literal coordinate removal of the genuine scalar output. -/
theorem actualNativeSpatialCurl_eq_output_remove_scalar
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Configuration S)
    (z0 : Circle) (side : Bool) (p : NativeEndProduct K side) :
    actualNativeSpatialCurl S hS u z0 side p =
      fieldCoordinates (ASDGeometry.endKnot (K := K) side) (nu : ℝ) z0
          (actualWeakNativeSpatialHessianField S hS u z0 side p.2) p.1 -
        nativeScalarFiberProjection (fieldCoordinates (ASDGeometry.endKnot (K := K) side)
          (nu : ℝ) z0 (actualWeakNativeSpatialHessianField S hS u z0 side p.2) p.1) := by
  have he : fieldCoordinates (ASDGeometry.endKnot (K := K) side) (nu : ℝ) z0
      (actualWeakNativeSpatialHessianField S hS u z0 side p.2) p.1 =
      WithLp.toLp 2 (Fin.cases (actualWeakSpatialDivergence S hS u z0 side p)
        (fun i => actualWeakSpatialCurlComponent S hS u z0 side i p)) := by
    apply WithLp.ofLp_injective 2
    funext j
    exact actualWeakNativeSpatialHessianField_coordinate S hS u z0 side p.2 p.1 j
  rw [he]
  exact remove_scalar_coordinates _ _

/-- The literal spatial pairing of the SAME native weak curl. -/
def actualSpatialCurlKernelCoefficient
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Configuration S)
    (z0 : Circle) (side : Bool)
    (xi : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) (t : Completion.PositiveTime) : ℝ :=
  ∫ x, inner ℝ (actualNativeSpatialCurl S hS u z0 side (x,t)) (xi x)
    ∂patchedConeMeasure (ASDGeometry.endKnot (K := K) side) (nu : ℝ)

/- Keep the already identified physical readouts opaque while connecting
   their proved identities. Their definitions and all assumptions remain unchanged. -/
attribute [local irreducible] actualNativeSpatialCurl actualWeakNativeSpatialHessianField

set_option backward.isDefEq.respectTransparency true in
set_option maxHeartbeats 400000 in
/-- ONE original time AE set works for every true closed kernel vector.
The actual curl source is supplied by the SAME a maximal graph; its
pairing cancellation requires no eta regularity or new domain premise. -/
theorem actualConfiguration_curl_kernel_pairing_ae
    (hAbelian : EndpointIndexContracts.AbelianBoundary S)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Configuration S)
    (z0 : Circle) (side : Bool) :
    ∀ᵐ t ∂nativeEndTailTimeMeasure,
      ∀ xi : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ),
      (xi,0) ∈ (nativeClosedConeHessian (ASDGeometry.endKnot (K := K) side)
        (nu := (nu : ℝ)) (Nat.cast_pos.mpr hS.metric.1) z0 (S.boundary side).val
        (S.boundary side).property.1 (S.boundary side).property.2).graph →
      actualSpatialCurlKernelCoefficient S hS u z0 side xi t = 0 := by
  filter_upwards [actualConfiguration_native_maximal_ae S hS u z0 side] with t ht
  obtain ⟨ht,hvalue,houtput,hgraph⟩ := ht
  intro xi hxi
  have hker := (actualOriginalKernel_split S hS hAbelian z0 side xi hxi).2
  have hcoords := fun z => actualNativeSpatialCurl_eq_output_remove_scalar S hS u z0 side (z,t)
  have h := nativeProjectedOutput_kernel_pairing_zero (ASDGeometry.endKnot (K := K) side)
    (Nat.cast_pos.mpr hS.metric.1) z0 (S.boundary side).val
    (S.boundary side).property.1 (S.boundary side).property.2
    _ _ houtput _ hcoords xi hgraph hker
  simpa only [actualSpatialCurlKernelCoefficient] using h

#print axioms actualNativeSpatialCurl_eq_output_remove_scalar
#print axioms actualConfiguration_curl_kernel_pairing_ae
end KnotHolonomy.ContractRevision20261029.ActualConfigurationKernelCurl
end
