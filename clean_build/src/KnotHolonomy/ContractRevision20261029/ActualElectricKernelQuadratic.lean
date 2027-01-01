import KnotHolonomy.ContractRevision20261029.ActualConfigurationKernelCurl
import KnotHolonomy.ContractRevision20261029.ActualSpatialQuadraticTimeForcing

/-! The SAME actual electric coefficient against every true original
closed Hessian kernel vector is exactly the signed SAME [a,a] pairing.
The actual weak curl cancels by the proved original flat kernel split
and actual configuration maximal graph. Consequently the coefficient is
L1 in original time, without self-adjointness, a spectral gap, eta
regularity, or a new decay/source-moment hypothesis. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Manifold MeasureTheory Bundle
open scoped Topology Manifold ContDiff InnerProductSpace LinearPMap

namespace KnotHolonomy.ContractRevision20261029.ActualElectricKernelQuadratic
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
open ActualElectricNativeMaximal ActualElectricNativeTimeEquation ActualWeakElectricTimeEvolution
open ActualElectricKernelTimeEquation ActualElectricKernelIntegrability
open ActualConfigurationKernelCurl ActualSpatialQuadraticCurvature ActualSpatialQuadraticTimeForcing
open ProductL2SliceConvergence

private theorem pairing_of_signed_polynomial
    {X V : Type*} [MeasurableSpace X] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (mu : Measure X) (E C B : X → V) (hE : MemLp E 2 mu) (hC : MemLp C 2 mu) (hB : MemLp B 2 mu)
    (xi : Lp V 2 mu) (sigma : ℝ)
    (hp : ∀ᵐ x ∂mu, E x+sigma • (C x+B x) = 0)
    (hc : (∫ x, inner ℝ (C x) (xi x) ∂mu) = 0) :
    (∫ x, inner ℝ (E x) (xi x) ∂mu) =
      -sigma*(∫ x, inner ℝ (B x) (xi x) ∂mu) := by
  have hi : ∀ (f : X → V) (hf : MemLp f 2 mu),
      Integrable (fun x => inner ℝ (f x) (xi x)) mu := by
    intro f hf
    apply (L2.integrable_inner (𝕜 := ℝ) (hf.toLp f) xi).congr
    filter_upwards [hf.coeFn_toLp] with x hx
    rw [hx]
  have hcI := hi C hC
  have hbI := hi B hB
  have heq : (fun x => inner ℝ (E x) (xi x)) =ᵐ[mu]
      fun x => -sigma*(inner ℝ (C x) (xi x)+inner ℝ (B x) (xi x)) := by
    filter_upwards [hp] with x hx
    have h := congrArg (fun v => inner ℝ v (xi x)) hx
    simp only [inner_add_left,real_inner_smul_left,inner_zero_left] at h
    linarith
  calc
    _ = ∫ x, -sigma*(inner ℝ (C x) (xi x)+inner ℝ (B x) (xi x)) ∂mu :=
      integral_congr_ae heq
    _ = -sigma*((∫ x, inner ℝ (C x) (xi x) ∂mu)+(∫ x, inner ℝ (B x) (xi x) ∂mu)) := by
      rw [integral_const_mul]
      congr 1
      exact integral_add hcI hbI
    _ = _ := by rw [hc,zero_add]

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)

/-- Literal quadratic spatial curvature coefficient against a fixed
original L2 vector. It contains SAME original a in BOTH bracket slots. -/
def actualElectricKernelQuadraticCoefficient
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (z0 : Circle) (side : Bool)
    (xi : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) (t : Completion.PositiveTime) : ℝ :=
  ∫ x, inner ℝ (actualNativeSpatialQuadratic S hS u.val z0 side (x,t)) (xi x)
    ∂patchedConeMeasure (ASDGeometry.endKnot (K := K) side) (nu : ℝ)

set_option backward.isDefEq.respectTransparency true in
set_option maxHeartbeats 700000 in
/-- ONE common original time AE set works for ALL original closed-kernel
vectors. The derivative term vanishes by an actual graph proof, not by a
new kernel/source condition. The original orientation sign is retained. -/
theorem actualElectricKernelCoefficient_eq_quadratic_ae
    (hAbelian : EndpointIndexContracts.AbelianBoundary S)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (z0 : Circle) (side : Bool) :
    ∀ᵐ t ∂nativeEndTailTimeMeasure,
      ∀ xi : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ),
      (xi,0) ∈ (nativeClosedConeHessian (ASDGeometry.endKnot (K := K) side)
        (nu := (nu : ℝ)) (Nat.cast_pos.mpr hS.metric.1) z0 (S.boundary side).val
        (S.boundary side).property.1 (S.boundary side).property.2).graph →
      actualElectricKernelCoefficient S hS u z0 side xi t =
        -(if side then (1 : ℝ) else -1)*actualElectricKernelQuadraticCoefficient S hS u z0 side xi t := by
  let Kn := ASDGeometry.endKnot (K := K) side
  let mu := patchedConeMeasure Kn (nu : ℝ)
  let eta := nativeEndTailTimeMeasure
  let sigma : ℝ := if side then 1 else -1
  let U := fun p : NativeEndProduct K side => fieldCoordinates Kn (nu : ℝ) z0
    (actualWeakNativeElectricField S hS u side p.2) p.1
  let C := actualNativeSpatialCurl S hS u.val z0 side
  let B := actualNativeSpatialQuadratic S hS u.val z0 side
  have hU : MemLp U 2 (mu.prod eta) := (actualNativeElectricTime_fields_memLp S hS hAbelian u z0 side).1
  have hC : MemLp C 2 (mu.prod eta) := actualNativeSpatialCurl_memLp_two S hS u.val z0 side
  have hB : MemLp B 2 (mu.prod eta) := actualNativeSpatialQuadratic_memLp_two S hS hAbelian u z0 side
  have hpoly : ∀ᵐ p ∂mu.prod eta, U p+sigma • (C p+B p) = 0 := by
    filter_upwards [actualElectric_spatial_quadratic_ae S hS hAbelian u z0 side] with p hp
    apply WithLp.ofLp_injective 2
    funext j
    change fieldCoordinates Kn (nu : ℝ) z0 (actualWeakNativeElectricField S hS u side p.2) p.1 j +
      sigma • (C p j+B p j) = 0
    rw [actualWeakNativeElectricField_coordinate]
    refine Fin.cases ?_ (fun i => ?_) j
    · change (0 : HilbertSU2)+sigma • (0+0) = 0
      simp
    · exact hp i
  have htimes : ∀ᵐ t ∂eta, ∀ᵐ x ∂mu, U (x,t)+sigma • (C (x,t)+B (x,t)) = 0 :=
    Measure.ae_ae_of_ae_prod
      ((Measure.measurePreserving_swap (μ := eta) (ν := mu)).quasiMeasurePreserving.ae hpoly)
  filter_upwards [htimes,product_memLp_two_slices mu eta hU,product_memLp_two_slices mu eta hC,
    product_memLp_two_slices mu eta hB,actualConfiguration_curl_kernel_pairing_ae S hS hAbelian u.val z0 side]
    with t ht hUt hCt hBt hc
  intro xi hxi
  have he := pairing_of_signed_polynomial mu (fun x => U (x,t)) (fun x => C (x,t)) (fun x => B (x,t))
    hUt hCt hBt xi sigma ht (hc xi hxi)
  simpa only [actualElectricKernelCoefficient,actualElectricKernelQuadraticCoefficient,U,C,B,mu,Kn,sigma] using he

variable {delta : Bool → ℝ} {phi : ASDGeometry.Complement S.completion → ℝ}
  (hphi : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
    S.bundle S.atlas (fun _ => True) delta phi)

include hphi in
/-- The SAME actual true-kernel coefficient is L1 in the original time.
This follows from the actual quadratic identity and original bands; no
spectral gap, self-adjointness or source-tail moment is assumed. -/
theorem actualElectricKernelCoefficient_integrable
    (hAbelian : EndpointIndexContracts.AbelianBoundary S)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (z0 : Circle) (side : Bool)
    (xi : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ))
    (hxi : (xi,0) ∈ (nativeClosedConeHessian (ASDGeometry.endKnot (K := K) side)
      (nu := (nu : ℝ)) (Nat.cast_pos.mpr hS.metric.1) z0 (S.boundary side).val
      (S.boundary side).property.1 (S.boundary side).property.2).graph) :
    Integrable (actualElectricKernelCoefficient S hS u z0 side xi) nativeEndTailTimeMeasure := by
  have h := (actualSpatialQuadratic_fixed_pairing_integrable S hS hphi hAbelian u z0 side xi).const_mul
    (-(if side then (1 : ℝ) else -1))
  apply h.congr
  filter_upwards [actualElectricKernelCoefficient_eq_quadratic_ae S hS hAbelian u z0 side] with t ht
  exact (ht xi hxi).symm

/-- The original admitted Regular weight data supply the SAME auxiliary
band profile at their original delta and weight, with no added premise. -/
theorem originalRegular_actualElectricKernelCoefficient_integrable
    (hRegular : KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S (fun _ => True))
    (hAbelian : EndpointIndexContracts.AbelianBoundary S)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (z0 : Circle) (side : Bool)
    (xi : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ))
    (hxi : (xi,0) ∈ (nativeClosedConeHessian (ASDGeometry.endKnot (K := K) side)
      (nu := (nu : ℝ)) (Nat.cast_pos.mpr hS.metric.1) z0 (S.boundary side).val
      (S.boundary side).property.1 (S.boundary side).property.2).graph) :
    Integrable (actualElectricKernelCoefficient S hS u z0 side xi) nativeEndTailTimeMeasure :=
  actualElectricKernelCoefficient_integrable S hS (delta := S.delta) (phi := S.weight)
    hRegular hAbelian u z0 side xi hxi

#print axioms actualElectricKernelCoefficient_eq_quadratic_ae
#print axioms actualElectricKernelCoefficient_integrable
#print axioms originalRegular_actualElectricKernelCoefficient_integrable
end KnotHolonomy.ContractRevision20261029.ActualElectricKernelQuadratic
end
