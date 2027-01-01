import KnotHolonomy.ContractRevision20261031.ActualClosedScalarLine
import KnotHolonomy.ContractRevision20261030.ActualBoundaryGraphCompact
import KnotHolonomy.ContractRevision20261029.ActualRegularCompactRemainder

set_option maxHeartbeats 8000000

/-!
Only the finite zero-mode contribution supplied by the actual scalar line
is evaluated here. Existing actual graph compactness gives finite dimension
of the SAME boundary kernel. Its scalar map has rank one, and its kernel is
identified with the original kernel elements whose literal scalar value is
zero almost everywhere. Thus the exact boundary nullity is one plus the
remaining one-form nullity. This neither computes nonzero spectral asymmetry
nor provides the absolute four-dimensional index/physical-bulk comparison.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter MeasureTheory
open scoped Topology InnerProductSpace LinearPMap

namespace KnotHolonomy.ContractRevision20261031.ActualBoundaryKernelBalance
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 EndpointIndexContracts
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.SingularAnalysis SU2HilbertTrace SU2OneForm FixedCone
open KnotHolonomy.ContractRevision20261020.NativeFredholm
open KnotHolonomy.ContractRevision20261029
open NativeFlatHessianCoreEnergy NativeClosedHessianKernelProjection ActualRegularCompactRemainder
open KnotHolonomy.ContractRevision20261030
open ActualBoundaryGraphCompact ActualBoundaryNativeSelfAdjoint
open ActualClosedScalarLine

theorem nativeScalarHilbertProjection_eq_zero_iff (K : Representative) (nu : ℝ)
    (eta : H K nu) :
    nativeScalarHilbertProjection K nu eta = 0 ↔
      ∀ᵐ p ∂patchedConeMeasure K nu, eta p 0 = 0 := by
  constructor
  · intro he
    filter_upwards [nativeScalarFiberProjection.coeFn_compLpL eta,
      Lp.coeFn_zero RealForm 2 (patchedConeMeasure K nu)] with p hp hz
    change nativeScalarHilbertProjection K nu eta p = nativeScalarFiberProjection (eta p) at hp
    rw [he] at hp
    exact congrArg (fun f : RealForm => f 0) (hp.symm.trans hz)
  · intro ha
    apply Lp.ext
    filter_upwards [nativeScalarFiberProjection.coeFn_compLpL eta,
      Lp.coeFn_zero RealForm 2 (patchedConeMeasure K nu), ha] with p hp hz hpa
    change nativeScalarHilbertProjection K nu eta p = nativeScalarFiberProjection (eta p) at hp
    rw [hp, hz]
    change zeroFormInclusion (eta p 0) = 0
    rw [hpa, map_zero]

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)
  (z0 : Circle) (side : Bool)

/-- The already proved actual compact graph inclusion and same-operator
self-adjointness supply finite dimension; no nullity premise is introduced. -/
theorem actualBoundary_kernel_finiteDimensional :
    FiniteDimensional ℝ (nativeClosedConeHessian (ASDGeometry.endKnot (K := K) side)
      (Nat.cast_pos.mpr hS.metric.1) z0 (S.boundary side).val
      (S.boundary side).property.1 (S.boundary side).property.2).ker := by
  let E := H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)
  let T := nativeClosedConeHessian (ASDGeometry.endKnot (K := K) side)
    (Nat.cast_pos.mpr hS.metric.1) z0 (S.boundary side).val
    (S.boundary side).property.1 (S.boundary side).property.2
  have hself : T† = T := LinearPMap.isSelfAdjoint_def.mp
    (actualNativeClosedConeHessian_selfAdjoint S hS z0 side)
  have hc := actualBoundaryMaximalValueMap_isCompact S hS z0 side
  change IsCompactOperator ((ContinuousLinearMap.fst ℝ E E).comp T†.graph.subtypeL) at hc
  rw [hself] at hc
  letI : CompleteSpace T.graph :=
    (nativeClosedConeHessian_isClosed _ _ _ _ _ _).completeSpace_coe
  let J : T.graph →L[ℝ] E := (ContinuousLinearMap.fst ℝ E E).comp T.graph.subtypeL
  let L : T.graph →L[ℝ] E := (ContinuousLinearMap.snd ℝ E E).comp T.graph.subtypeL
  have hbound (x : T.graph) : ‖x‖ ≤ (1 : ℝ) * (‖L x‖ + ‖J x‖) := by
    change max ‖x.val.1‖ ‖x.val.2‖ ≤ 1 * (‖x.val.2‖ + ‖x.val.1‖)
    rw [one_mul]
    exact max_le (le_add_of_nonneg_left (norm_nonneg _))
      (le_add_of_nonneg_right (norm_nonneg _))
  letI : FiniteDimensional ℝ L.ker := finiteDimensional_ker_of_compact_remainder
    L J hc 1 zero_le_one hbound
  let i : T.ker →ₗ[ℝ] L.ker := {
    toFun := fun x => ⟨⟨(x.val, 0),
      (nativeClosedHessian_mem_kernel_iff _ _ _ _ _ _ x.val).mp x.property⟩, rfl⟩
    map_add' := by
      intro x y
      apply Subtype.ext
      apply Subtype.ext
      change (x.val + y.val, (0 : E)) = (x.val, (0 : E)) + (y.val, (0 : E))
      simp only [Prod.mk_add_mk, add_zero]
    map_smul' := by
      intro c x
      apply Subtype.ext
      apply Subtype.ext
      change (c • x.val, (0 : E)) = c • (x.val, (0 : E))
      simp only [Prod.smul_mk, smul_zero] }
  have hi : Function.Injective i := by
    intro x y hxy
    apply Subtype.ext
    exact congrArg (fun z : L.ker => z.val.val.1) hxy
  exact FiniteDimensional.of_injective (V₂ := L.ker) i hi

/-- Restriction of the original scalar projection to the original closed
kernel. Its remaining kernel is not given any numerical value. -/
def actualBoundaryScalarKernelMap :
    (nativeClosedConeHessian (ASDGeometry.endKnot (K := K) side)
      (Nat.cast_pos.mpr hS.metric.1) z0 (S.boundary side).val
      (S.boundary side).property.1 (S.boundary side).property.2).ker →ₗ[ℝ]
        H (ASDGeometry.endKnot (K := K) side) (nu : ℝ) :=
  (nativeScalarHilbertProjection (ASDGeometry.endKnot (K := K) side) (nu : ℝ)).toLinearMap.domRestrict
    (nativeClosedConeHessian (ASDGeometry.endKnot (K := K) side)
      (Nat.cast_pos.mpr hS.metric.1) z0 (S.boundary side).val
      (S.boundary side).property.1 (S.boundary side).property.2).ker

/-- This is a subspace of the SAME actual boundary kernel. Membership is
exactly the vanishing of the actual scalar value almost everywhere. -/
def actualBoundaryOneFormKernel := (actualBoundaryScalarKernelMap S hS z0 side).ker

theorem mem_actualBoundaryOneFormKernel_iff
    (eta : (nativeClosedConeHessian (ASDGeometry.endKnot (K := K) side)
      (Nat.cast_pos.mpr hS.metric.1) z0 (S.boundary side).val
      (S.boundary side).property.1 (S.boundary side).property.2).ker) :
    eta ∈ actualBoundaryOneFormKernel S hS z0 side ↔
      ∀ᵐ p ∂patchedConeMeasure (ASDGeometry.endKnot (K := K) side) (nu : ℝ), eta.val p 0 = 0 :=
  nativeScalarHilbertProjection_eq_zero_iff _ _ eta.val

/-- The literal scalar zero-mode contributes exactly one real dimension.
The remaining one-form nullity is still displayed, not assumed zero. -/
theorem actualBoundary_kernel_finrank_eq_one_add_oneForm
    (hAb : AbelianBoundary S) (h0 : 0 < omega) (hhalf : omega < 1/2) :
    Module.finrank ℝ (nativeClosedConeHessian (ASDGeometry.endKnot (K := K) side)
      (Nat.cast_pos.mpr hS.metric.1) z0 (S.boundary side).val
      (S.boundary side).property.1 (S.boundary side).property.2).ker =
      1 + Module.finrank ℝ (actualBoundaryOneFormKernel S hS z0 side) := by
  letI := actualBoundary_kernel_finiteDimensional S hS z0 side
  have hrank : Module.finrank ℝ (actualBoundaryScalarKernelMap S hS z0 side).range = 1 := by
    unfold actualBoundaryScalarKernelMap
    rw [LinearMap.range_domRestrict]
    exact actual_closedKernel_scalar_projection_finrank S hS hAb h0 hhalf side z0
  have h := (actualBoundaryScalarKernelMap S hS z0 side).finrank_range_add_finrank_ker
  rw [hrank] at h
  exact h.symm

#print axioms nativeScalarHilbertProjection_eq_zero_iff
#print axioms actualBoundary_kernel_finiteDimensional
#print axioms mem_actualBoundaryOneFormKernel_iff
#print axioms actualBoundary_kernel_finrank_eq_one_add_oneForm

end KnotHolonomy.ContractRevision20261031.ActualBoundaryKernelBalance
end
