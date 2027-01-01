import KnotHolonomy.ContractRevision20261029.NativeHilbertFlatComplex
import KnotHolonomy.ContractRevision20261020.NativeConeHessianClosedOperator

set_option maxHeartbeats 8000000

/-! Actual scalar/one-form splitting of the original compact native
Hessian energy at a literally flat boundary connection.  The mixed term
vanishes by the proved native complex and original cone-volume curl Green
identity.  No closed-domain or self-adjoint conclusion is imported. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology Manifold ContDiff Matrix Matrix.Norms.Elementwise InnerProductSpace

namespace KnotHolonomy.ContractRevision20261029.NativeFlatHessianCoreEnergy
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development
open SphereIntegration GaugeGeometry ManifoldConnections SingularAnalysis
open SU2HilbertTrace SU2OneForm FixedCone
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.ContractRevision20261020.NativeFredholm
open NativeHilbertFlatComplex

def nativeScalarFiberProjection : RealForm →L[ℝ] RealForm :=
  zeroFormInclusion.comp (PiLp.proj 2 (fun _ : Fin 4 => HilbertSU2) 0)

def nativeScalarHilbertProjection (K : Representative) (nu : ℝ) : H K nu →L[ℝ] H K nu :=
  nativeScalarFiberProjection.compLpL 2 (patchedConeMeasure K nu)

def nativeCompactScalarCore (K : Representative) (nu : ℝ) (z0 : Circle)
    (u : nativeCompactSmoothCore K nu z0) : nativeCompactSmoothCore K nu z0 := by
  refine ⟨(u.val.1,0),?_⟩
  change HasCompactSupport (fun p =>
    nativeScalarFiberProjection (nativeSmoothCoordinateMap K nu z0 u.val p))
  exact u.property.comp_left (map_zero nativeScalarFiberProjection)

def nativeCompactOneFormCore (K : Representative) (nu : ℝ) (z0 : Circle)
    (u : nativeCompactSmoothCore K nu z0) : nativeCompactSmoothCore K nu z0 :=
  u - nativeCompactScalarCore K nu z0 u

theorem nativeCompactScalarCore_val (K : Representative) (nu : ℝ) (z0 : Circle)
    (u : nativeCompactSmoothCore K nu z0) :
    (nativeCompactScalarCore K nu z0 u).val = (u.val.1,0) := rfl

theorem nativeCompactOneFormCore_val (K : Representative) (nu : ℝ) (z0 : Circle)
    (u : nativeCompactSmoothCore K nu z0) :
    (nativeCompactOneFormCore K nu z0 u).val = (0,u.val.2) := by
  change u.val - (u.val.1,0) = (0,u.val.2)
  apply Prod.ext
  · exact sub_self _
  · exact sub_zero _

theorem nativeCompactCore_split (K : Representative) (nu : ℝ) (z0 : Circle)
    (u : nativeCompactSmoothCore K nu z0) :
    u = nativeCompactScalarCore K nu z0 u + nativeCompactOneFormCore K nu z0 u := by
  change u = nativeCompactScalarCore K nu z0 u + (u-nativeCompactScalarCore K nu z0 u)
  abel

private theorem toLp_comp_eq {X F : Type*} [MeasurableSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (mu : Measure X)
    (L : F →L[ℝ] F) (f g : X → F) (hf : MemLp f 2 mu) (hg : MemLp g 2 mu)
    (he : ∀ x, g x = L (f x)) :
    hg.toLp g = L.compLpL 2 mu (hf.toLp f) := by
  apply Lp.ext
  filter_upwards [hg.coeFn_toLp,hf.coeFn_toLp,L.coeFn_compLpL (hf.toLp f)]
    with x hgx hfx hLx
  rw [hgx,hLx,hfx,he]

variable (K : Representative) {nu : ℝ} (hnu : 0 < nu) (z0 : Circle)

theorem nativeCompactScalar_value_eq_projection
    (u : nativeCompactSmoothCore K nu z0) :
    nativeCompactCoreValueMap K hnu z0 (nativeCompactScalarCore K nu z0 u) =
      nativeScalarHilbertProjection K nu (nativeCompactCoreValueMap K hnu z0 u) := by
  exact toLp_comp_eq (patchedConeMeasure K nu) nativeScalarFiberProjection
    (nativeCompactCoreCoordinateMap K z0 u)
    (nativeCompactCoreCoordinateMap K z0 (nativeCompactScalarCore K nu z0 u))
    (nativeCompactCoreCoordinateMap_memLp K hnu z0 u)
    (nativeCompactCoreCoordinateMap_memLp K hnu z0 (nativeCompactScalarCore K nu z0 u))
    (fun _ => rfl)

variable (A : TangentMatrixForm (𝓡 3) (M := Complement K))
  (hA : ∀ p v, A p v ∈ su2)
  (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ,Matrix2) ∞
    (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))

/-- A compact actual native one-form makes the true gradient/curl cross
pairing integrable and zero in the original cone measure. -/
theorem nativeFlat_gradient_curl_integral
    (hflat : ∀ p, complementCurvature K A p = 0)
    (sigma : ConeSmoothSection K HilbertSU2) (alpha : ConeSmoothOneForm K HilbertSU2)
    (hc : ∀ i : Fin 3, HasCompactSupport
      (fun p => alpha p (complementCoordinateFrame K z0 p (Pi.single i 1)))) :
    let cov := hilbertNativeAdjointConnection (𝓡 3) A hA
    let hcov := hilbertNativeAdjointConnection_contMDiff (𝓡 3) A hA hreg
    let f := fun p => nativeConeOneFormInner K nu z0 p
      (nativeSmoothD0 cov hcov sigma p) (nativeSmoothHodgeD1 K hnu.ne' z0 cov hcov alpha p)
    Integrable f (patchedConeMeasure K nu) ∧ (∫ p, f p ∂patchedConeMeasure K nu) = 0 := by
  dsimp only
  have h := nativeConeCurlGreen_integral K hnu z0 A hA hreg alpha
    (nativeSmoothD0 (hilbertNativeAdjointConnection (𝓡 3) A hA)
      (hilbertNativeAdjointConnection_contMDiff (𝓡 3) A hA hreg) sigma) hc
  dsimp only at h
  refine ⟨h.2.1,?_⟩
  rw [← h.2.2,nativeHilbert_HodgeD1_D0_eq_zero_of_flat K A hA hreg hnu.ne' z0 hflat sigma]
  simp [nativeConeOneFormInner]

/-- The scalar and one-form parts of an original compact core have
orthogonal actual native Hessian outputs at a literally flat connection. -/
theorem nativeFlat_compactHessian_scalar_oneForm_orthogonal
    (hflat : ∀ p, complementCurvature K A p = 0)
    (u : nativeCompactSmoothCore K nu z0) :
    inner ℝ
      (nativeCompactCoreHessianMap K hnu z0 A hA hreg (nativeCompactScalarCore K nu z0 u))
      (nativeCompactCoreHessianMap K hnu z0 A hA hreg (nativeCompactOneFormCore K nu z0 u)) = 0 := by
  let B := nativeConeExtendedHessian K hnu.ne' z0 A hA hreg
  let cov := hilbertNativeAdjointConnection (𝓡 3) A hA
  let hcov := hilbertNativeAdjointConnection_contMDiff (𝓡 3) A hA hreg
  have hc := (nativeConePair_components_hasCompactSupport K hnu.ne' z0 u.val u.property).2
  have hcross := (nativeFlat_gradient_curl_integral K hnu z0 A hA hreg hflat u.val.1 u.val.2 hc).2
  have h0 := compactHessian_output_memL2 K hnu z0 A hA hreg
    (nativeCompactScalarCore K nu z0 u).val (nativeCompactScalarCore K nu z0 u).property
  have h1 := compactHessian_output_memL2 K hnu z0 A hA hreg
    (nativeCompactOneFormCore K nu z0 u).val (nativeCompactOneFormCore K nu z0 u).property
  change inner ℝ
    (toH K nu z0 (smoothNativeField K (B (nativeCompactScalarCore K nu z0 u).val)) h0)
    (toH K nu z0 (smoothNativeField K (B (nativeCompactOneFormCore K nu z0 u).val)) h1) = 0
  rw [toH_inner K hnu.ne']
  have hp (p : Complement K) :
      extendedInner K nu z0 p
        (smoothNativeField K (B (nativeCompactScalarCore K nu z0 u).val) p)
        (smoothNativeField K (B (nativeCompactOneFormCore K nu z0 u).val) p) =
      -(nativeConeOneFormInner K nu z0 p (nativeSmoothD0 cov hcov u.val.1 p)
        (nativeSmoothHodgeD1 K hnu.ne' z0 cov hcov u.val.2 p)) := by
    rw [nativeCompactScalarCore_val,nativeCompactOneFormCore_val]
    have hg : B (u.val.1,0) = (0,-nativeSmoothD0 cov hcov u.val.1) :=
      nativeConeExtendedHessian_gauge K hnu.ne' z0 A hA hreg u.val.1
    have ho : B (0,u.val.2) = (coneSmoothCoordinateDivergence K hnu.ne' z0 cov hcov u.val.2,
        nativeSmoothHodgeD1 K hnu.ne' z0 cov hcov u.val.2) := by
      change coneSmoothExtendedHessian K hnu.ne' z0 cov hcov (0,u.val.2) = _
      rw [coneSmoothExtendedHessian_apply]
      simp only [map_zero,neg_zero,zero_add]
    rw [hg,ho]
    change extendedInner K nu z0 p (0,-nativeSmoothD0 cov hcov u.val.1 p)
      (coneSmoothCoordinateDivergence K hnu.ne' z0 cov hcov u.val.2 p,
        nativeSmoothHodgeD1 K hnu.ne' z0 cov hcov u.val.2 p) = _
    rw [extendedInner,inner_zero_left,zero_add]
    rw [← nativeConeOneFormInner_eq_coloredCometric K hnu.ne']
    simp only [nativeConeOneFormInner,neg_apply,inner_neg_left,Finset.sum_neg_distrib]
  simp only [hp,integral_neg]
  exact neg_eq_zero.mpr hcross

/-- Exact original compact-core energy separation.  Positivity of each
block therefore bounds its Hessian norm by the full original Hessian norm. -/
theorem nativeFlat_compactHessian_norm_sq_split
    (hflat : ∀ p, complementCurvature K A p = 0)
    (u : nativeCompactSmoothCore K nu z0) :
    ‖nativeCompactCoreHessianMap K hnu z0 A hA hreg u‖^2 =
      ‖nativeCompactCoreHessianMap K hnu z0 A hA hreg (nativeCompactScalarCore K nu z0 u)‖^2 +
      ‖nativeCompactCoreHessianMap K hnu z0 A hA hreg (nativeCompactOneFormCore K nu z0 u)‖^2 := by
  have hs := congrArg (nativeCompactCoreHessianMap K hnu z0 A hA hreg)
    (nativeCompactCore_split K nu z0 u)
  rw [map_add] at hs
  rw [hs,norm_add_sq_real,
    nativeFlat_compactHessian_scalar_oneForm_orthogonal K hnu z0 A hA hreg hflat u,
    mul_zero,add_zero]

theorem nativeFlat_compactHessian_scalar_norm_le
    (hflat : ∀ p, complementCurvature K A p = 0)
    (u : nativeCompactSmoothCore K nu z0) :
    ‖nativeCompactCoreHessianMap K hnu z0 A hA hreg (nativeCompactScalarCore K nu z0 u)‖ ≤
      ‖nativeCompactCoreHessianMap K hnu z0 A hA hreg u‖ := by
  have h := nativeFlat_compactHessian_norm_sq_split K hnu z0 A hA hreg hflat u
  nlinarith [sq_nonneg ‖nativeCompactCoreHessianMap K hnu z0 A hA hreg
    (nativeCompactOneFormCore K nu z0 u)‖,
    norm_nonneg (nativeCompactCoreHessianMap K hnu z0 A hA hreg u),
    norm_nonneg (nativeCompactCoreHessianMap K hnu z0 A hA hreg
      (nativeCompactScalarCore K nu z0 u))]

#print axioms nativeCompactScalar_value_eq_projection
#print axioms nativeFlat_gradient_curl_integral
#print axioms nativeFlat_compactHessian_scalar_oneForm_orthogonal
#print axioms nativeFlat_compactHessian_norm_sq_split
#print axioms nativeFlat_compactHessian_scalar_norm_le
end KnotHolonomy.ContractRevision20261029.NativeFlatHessianCoreEnergy
end
