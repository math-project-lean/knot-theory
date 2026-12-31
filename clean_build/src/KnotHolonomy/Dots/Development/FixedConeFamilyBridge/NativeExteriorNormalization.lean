import KnotHolonomy.Dots.Development.FixedConeBridge.NativeExteriorTranspose
import KnotHolonomy.Dots.Development.FixedConeBridge.SpatialLocalCutoff

/-!
# Actual frozen principal normalization on the native exterior

The coordinate change is the proved physical orthonormal frame followed by
its genuine coordinate derivative.  Its inverse is the actual dual coframe.
The original native principal matrices therefore become the fixed Clifford
matrices at the chart center.  Continuity and a constructed compact smooth
cutoff give a literal small-principal Schwartz family, including the norm
of physical complexification used by the Euclidean graph estimate.

This file supplies geometry and coefficient smallness.  It does not assert
that an arbitrary native weak pair has already been transported through the
new linear coordinates or that exterior first regularity is complete.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000
open Set Function Filter Topology Manifold MeasureTheory Bundle
open scoped Manifold ContDiff SchwartzMap InnerProductSpace Matrix Matrix.Norms.Elementwise

namespace KnotHolonomy.Dots.Development.FixedConeFamilyBridge
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubularNeighborhood
open SphereIntegration GaugeGeometry ManifoldConnections
open SingularAnalysis SingularAnalysis.FixedCone SU2HilbertTrace SU2OneForm SpatialHessian
open FixedConeBridge EuclideanDirac KnotHolonomy.Analysis.SU2AngularConnection

/-- Coefficient transformation forced by the ordinary chain rule under an
actual invertible linear change of the Spatial coordinates. -/
def spatialLinearPrincipal (e : Spatial ≃L[ℝ] Spatial)
    (P : Fin 3 → RealForm →L[ℝ] RealForm) (j : Fin 3) : RealForm →L[ℝ] RealForm :=
  ∑ k : Fin 3, (e.symm (EuclideanSpace.basisFun (Fin 3) ℝ k)) j • P k

/-- The complete three-derivative contraction is exactly invariant under
the displayed inverse-Jacobian coefficient transformation. -/
theorem spatialLinearPrincipal_contraction (e : Spatial ≃L[ℝ] Spatial)
    (P : Fin 3 → RealForm →L[ℝ] RealForm) (D : Spatial →L[ℝ] RealForm) :
    (∑ j : Fin 3, spatialLinearPrincipal e P j
      (D (e (EuclideanSpace.basisFun (Fin 3) ℝ j)))) =
        ∑ k : Fin 3, P k (D (EuclideanSpace.basisFun (Fin 3) ℝ k)) := by
  classical
  have hb (k : Fin 3) :
      (∑ j : Fin 3, (e.symm (EuclideanSpace.basisFun (Fin 3) ℝ k)) j •
        e (EuclideanSpace.basisFun (Fin 3) ℝ j)) =
          EuclideanSpace.basisFun (Fin 3) ℝ k := by
    calc
      _ = e (∑ j : Fin 3, (e.symm (EuclideanSpace.basisFun (Fin 3) ℝ k)) j •
        EuclideanSpace.basisFun (Fin 3) ℝ j) := by simp only [map_sum, map_smul]
      _ = e (e.symm (EuclideanSpace.basisFun (Fin 3) ℝ k)) := by
        congr 1
        exact (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr _
      _ = _ := e.apply_symm_apply _
  simp only [spatialLinearPrincipal, sum_apply, smul_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  calc
    _ = P k (D (∑ j : Fin 3,
        (e.symm (EuclideanSpace.basisFun (Fin 3) ℝ k)) j •
          e (EuclideanSpace.basisFun (Fin 3) ℝ j))) := by
      simp only [map_sum, map_smul]
    _ = _ := by rw [hb]

/-- The genuine Schwartz pullback obeys the full transformed principal
expression, by the ordinary Frechet chain rule. -/
theorem spatialLinearPrincipal_schwartz (e : Spatial ≃L[ℝ] Spatial)
    (P : Fin 3 → RealForm →L[ℝ] RealForm) (f : 𝓢(Spatial,RealForm)) (y : Spatial) :
    (∑ j : Fin 3, spatialLinearPrincipal e P j
      (fderiv ℝ (SchwartzMap.compCLMOfContinuousLinearEquiv ℝ e f) y
        (EuclideanSpace.basisFun (Fin 3) ℝ j))) =
      ∑ k : Fin 3, P k (fderiv ℝ f (e y)
        (EuclideanSpace.basisFun (Fin 3) ℝ k)) := by
  have hd : fderiv ℝ (SchwartzMap.compCLMOfContinuousLinearEquiv ℝ e f) y =
      (fderiv ℝ f (e y)).comp e.toContinuousLinearMap :=
    ((f.hasFDerivAt (e y)).comp y e.hasFDerivAt).fderiv
  simp only [hd, ContinuousLinearMap.comp_apply]
  exact spatialLinearPrincipal_contraction e P (fderiv ℝ f (e y))

/-- The actual patched orthonormal frame is a genuine linear coordinate
isomorphism; its inverse is the already constructed physical coframe. -/
def nativeFrozenFrameEquiv (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ : Circle) (p₀ : Complement K) : R3 ≃L[ℝ] TangentSpace (𝓡 3) p₀ :=
  (show R3 ≃ₗ[ℝ] TangentSpace (𝓡 3) p₀ from {
    toLinearMap := patchedConeFrameMap K nu z₀ p₀
    invFun := fun v i => patchedConeCoframe K nu z₀ p₀ i v
    left_inv := fun x => funext (fun i => patchedConeCoframe_frameMap K hnu z₀ p₀ i x)
    right_inv := patchedConeFrame_reconstruct K hnu z₀ p₀ }).toContinuousLinearEquiv

/-- Frozen physical frame expressed in the actual global coordinate chart. -/
def nativeFrozenCoordinateChange (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ : Circle) (p₀ : Complement K) : R3 ≃L[ℝ] R3 :=
  (nativeFrozenFrameEquiv K hnu z₀ p₀).trans
    (complementCoordinateDerivativeEquiv K z₀ p₀)

/-- The inverse Jacobian entries are literal evaluations of the actual
coframe on the actual coordinate tangent vectors. -/
def nativeFrozenInverseCoefficient (K : Representative) (nu : ℝ)
    (z₀ : Circle) (p₀ : Complement K) (j k : Fin 3) : ℝ :=
  patchedConeCoframe K nu z₀ p₀ j
    (complementCoordinateFrame K z₀ p₀ (Pi.single k 1))

theorem nativeFrozenCoordinateChange_inverse_basis (K : Representative)
    {nu : ℝ} (hnu : nu ≠ 0) (z₀ : Circle) (p₀ : Complement K) (j k : Fin 3) :
    (nativeFrozenCoordinateChange K hnu z₀ p₀).symm (Pi.single k 1) j =
      nativeFrozenInverseCoefficient K nu z₀ p₀ j k := rfl

/-- The actual inverse Jacobian contracts the actual principal frame
matrix to the identity. -/
theorem nativeFrozenInverse_principal_identity (K : Representative)
    {nu : ℝ} (hnu : nu ≠ 0) (z₀ : Circle) (p₀ : Complement K) (j i : Fin 3) :
    (∑ k : Fin 3, nativeFrozenInverseCoefficient K nu z₀ p₀ j k *
      nativeCoordinateCovector K z₀ p₀ k (patchedConeFrame K nu z₀ p₀ i)) =
        if j = i then 1 else 0 := by
  have h := congrArg (patchedConeCoframe K nu z₀ p₀ j)
    (nativeCoordinateFrame_expansion K z₀ p₀ (patchedConeFrame K nu z₀ p₀ i))
  simpa only [map_sum, map_smul, smul_eq_mul, nativeFrozenInverseCoefficient,
    mul_comm, patchedConeCoframe_frame K hnu] using h

/-- Principal matrices after the frozen genuine coordinate change. -/
def nativeHessianFrozenPrincipal (K : Representative) (nu : ℝ) (z₀ : Circle)
    (p₀ : Complement K) (j : Fin 3) (p : Complement K) : RealForm →L[ℝ] RealForm :=
  ∑ k : Fin 3, nativeFrozenInverseCoefficient K nu z₀ p₀ j k •
    nativeHessianCoordinatePrincipal K nu z₀ k p

/-- At the chart center, the normalized original native principal symbol
is exactly the fixed physical Clifford symbol. -/
theorem nativeHessianFrozenPrincipal_center (K : Representative) {nu : ℝ}
    (hnu : nu ≠ 0) (z₀ : Circle) (p₀ : Complement K) (j : Fin 3) :
    nativeHessianFrozenPrincipal K nu z₀ p₀ j p₀ =
      clifford (EuclideanSpace.basisFun (Fin 3) ℝ j) := by
  classical
  unfold nativeHessianFrozenPrincipal nativeHessianCoordinatePrincipal
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  calc
    (∑ i : Fin 3, ∑ k : Fin 3,
      (nativeFrozenInverseCoefficient K nu z₀ p₀ j k *
        nativeCoordinateCovector K z₀ p₀ k (patchedConeFrame K nu z₀ p₀ i)) •
          clifford (EuclideanSpace.basisFun (Fin 3) ℝ i)) =
        ∑ i : Fin 3, (∑ k : Fin 3,
          nativeFrozenInverseCoefficient K nu z₀ p₀ j k *
            nativeCoordinateCovector K z₀ p₀ k (patchedConeFrame K nu z₀ p₀ i)) •
              clifford (EuclideanSpace.basisFun (Fin 3) ℝ i) := by
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_smul.symm
    _ = _ := by
      have hz (T : RealForm →L[ℝ] RealForm) : (0 : ℝ) • T = 0 := by
        apply norm_eq_zero.mp
        rw [norm_smul, norm_zero, zero_mul]
      simp only [nativeFrozenInverse_principal_identity K hnu, ite_smul, one_smul, hz]
      simp

theorem nativeHessianFrozenPrincipal_contMDiff (K : Representative) {nu : ℝ}
    (hnu : nu ≠ 0) (z₀ : Circle) (p₀ : Complement K) (j : Fin 3) :
    ContMDiff (𝓡 3) 𝓘(ℝ,RealForm →L[ℝ] RealForm) ∞
      (nativeHessianFrozenPrincipal K nu z₀ p₀ j) := by
  apply ContMDiff.sum
  intro k _
  let T : (RealForm →L[ℝ] RealForm) →L[ℝ] (RealForm →L[ℝ] RealForm) :=
    nativeFrozenInverseCoefficient K nu z₀ p₀ j k • ContinuousLinearMap.id ℝ _
  exact T.contDiff.contMDiff.comp (nativeHessianCoordinatePrincipal_contMDiff K hnu z₀ k)

/-- The same genuine frozen coordinate change on the existing Euclidean
Spatial carrier.  It need not preserve volume or the Euclidean norm. -/
def nativeFrozenSpatialChange (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ : Circle) (p₀ : Complement K) : Spatial ≃L[ℝ] Spatial :=
  (nativeSpatialToCoordinate.trans (nativeFrozenCoordinateChange K hnu z₀ p₀)).trans
    nativeSpatialToCoordinate.symm

/-- The normalized Spatial inverse has the same literal inverse-Jacobian
entries as the original coordinate/coframe construction. -/
theorem nativeFrozenSpatialChange_inverse_basis (K : Representative) {nu : ℝ}
    (hnu : nu ≠ 0) (z₀ : Circle) (p₀ : Complement K) (j k : Fin 3) :
    (nativeFrozenSpatialChange K hnu z₀ p₀).symm
        (EuclideanSpace.basisFun (Fin 3) ℝ k) j =
      nativeFrozenInverseCoefficient K nu z₀ p₀ j k := by
  change (nativeFrozenCoordinateChange K hnu z₀ p₀).symm
      (nativeSpatialToCoordinate (EuclideanSpace.basisFun (Fin 3) ℝ k)) j = _
  have hb : nativeSpatialToCoordinate (EuclideanSpace.basisFun (Fin 3) ℝ k) =
      (Pi.single k 1 : R3) := by
    ext i
    simp [nativeSpatialToCoordinate, EuclideanSpace.basisFun_apply, Pi.single_apply]
  rw [hb]
  exact nativeFrozenCoordinateChange_inverse_basis K hnu z₀ p₀ j k

/-- The actual chart center in the normalized Spatial coordinates. -/
def nativeFrozenSpatialCenter (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ : Circle) (p₀ : Complement K) : Spatial :=
  (nativeFrozenSpatialChange K hnu z₀ p₀).symm (nativeSpatialCoordinates K z₀ p₀)

/-- The genuine exterior extensions of the original principal matrices,
contracted with the inverse frozen Jacobian and pulled back by that same
linear coordinate change. -/
def nativeExteriorNormalizedPrincipal (K : Representative) {nu : ℝ}
    (hnu : nu ≠ 0) (z₀ : Circle) {R : ℝ} (hR : 0 < R) (hRt : R ≤ tubeRadius K)
    (p₀ : Complement K) (j : Fin 3) : 𝓢(Spatial,RealForm →L[ℝ] RealForm) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (nativeFrozenSpatialChange K hnu z₀ p₀)
    (∑ k : Fin 3, nativeFrozenInverseCoefficient K nu z₀ p₀ j k •
      nativeExteriorPrincipalSchwartz K hnu z₀ hR hRt k)

theorem nativeExteriorNormalizedPrincipal_center (K : Representative) {nu : ℝ}
    (hnu : nu ≠ 0) (z₀ : Circle) {R : ℝ} (hR : 0 < R) (hRt : R ≤ tubeRadius K)
    (p₀ : Complement K) (hp₀ : p₀ ∉ complementTubeBall K R) (j : Fin 3) :
    nativeExteriorNormalizedPrincipal K hnu z₀ hR hRt p₀ j
        (nativeFrozenSpatialCenter K hnu z₀ p₀) =
      clifford (EuclideanSpace.basisFun (Fin 3) ℝ j) := by
  change (∑ k : Fin 3, nativeFrozenInverseCoefficient K nu z₀ p₀ j k •
    nativeExteriorPrincipalSchwartz K hnu z₀ hR hRt k)
      ((nativeFrozenSpatialChange K hnu z₀ p₀)
        ((nativeFrozenSpatialChange K hnu z₀ p₀).symm
          (nativeSpatialCoordinates K z₀ p₀))) = _
  rw [ContinuousLinearEquiv.apply_symm_apply]
  simp only [sum_apply, smul_apply,
    nativeExteriorPrincipalSchwartz_exterior K hnu z₀ hR hRt p₀ hp₀]
  exact nativeHessianFrozenPrincipal_center K hnu z₀ p₀ j

/-- Exact coefficient identification with the ordinary chain-rule
transformation, at every normalized coordinate point. -/
theorem nativeExteriorNormalizedPrincipal_chain_rule (K : Representative) {nu : ℝ}
    (hnu : nu ≠ 0) (z₀ : Circle) {R : ℝ} (hR : 0 < R) (hRt : R ≤ tubeRadius K)
    (p₀ : Complement K) (j : Fin 3) (y : Spatial) :
    nativeExteriorNormalizedPrincipal K hnu z₀ hR hRt p₀ j y =
      spatialLinearPrincipal (nativeFrozenSpatialChange K hnu z₀ p₀)
        (fun k => nativeExteriorPrincipalSchwartz K hnu z₀ hR hRt k
          (nativeFrozenSpatialChange K hnu z₀ p₀ y)) j := by
  change (∑ k : Fin 3, nativeFrozenInverseCoefficient K nu z₀ p₀ j k •
    nativeExteriorPrincipalSchwartz K hnu z₀ hR hRt k)
      (nativeFrozenSpatialChange K hnu z₀ p₀ y) = _
  simp only [spatialLinearPrincipal, sum_apply, smul_apply,
    nativeFrozenSpatialChange_inverse_basis]

/-- The full original compact-core native Hessian has the exact frozen
principal expression.  This identifies actual derivatives of the genuine
compact native field; it is not an abstract differential-operator label. -/
theorem nativeCompactCoordinateSchwartz_frozen_hessian (K : Representative) {nu : ℝ}
    (hnu : nu ≠ 0) (z₀ : Circle) {R : ℝ} (hR : 0 < R) (hRt : R ≤ tubeRadius K)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ,Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (p₀ : Complement K) (u : compactSmoothCore K nu z₀) (p : Complement K)
    (hp : p ∉ complementTubeBall K R) :
    fieldCoordinates K nu z₀ (smoothNativeField K
      (nativeConeExtendedHessian K hnu z₀ A hA hreg u.val)) p =
        (∑ j : Fin 3, nativeExteriorNormalizedPrincipal K hnu z₀ hR hRt p₀ j
          ((nativeFrozenSpatialChange K hnu z₀ p₀).symm (nativeSpatialCoordinates K z₀ p))
          (fderiv ℝ (SchwartzMap.compCLMOfContinuousLinearEquiv ℝ
            (nativeFrozenSpatialChange K hnu z₀ p₀) (nativeCompactCoordinateSchwartz K hnu z₀ u))
            ((nativeFrozenSpatialChange K hnu z₀ p₀).symm (nativeSpatialCoordinates K z₀ p))
            (EuclideanSpace.basisFun (Fin 3) ℝ j))) +
        nativeExteriorZerothSchwartz K hnu z₀ hR hRt A hA hreg
          (nativeSpatialCoordinates K z₀ p) (nativeCompactCoordinateSchwartz K hnu z₀ u
            (nativeSpatialCoordinates K z₀ p)) := by
  simp only [nativeExteriorNormalizedPrincipal_chain_rule]
  rw [spatialLinearPrincipal_schwartz, ContinuousLinearEquiv.apply_symm_apply]
  simp only [nativeExteriorPrincipalSchwartz_exterior K hnu z₀ hR hRt p hp,
    nativeExteriorZerothSchwartz_exterior K hnu z₀ hR hRt A hA hreg p hp]
  exact nativeCompactCoordinateSchwartz_hessian K hnu z₀ A hA hreg u p

/-- The actual compactly localized deviation from the fixed Clifford
principal matrix.  The coefficient is a Schwartz function by construction. -/
def nativeExteriorLocalizedPrincipal (K : Representative) {nu : ℝ}
    (hnu : nu ≠ 0) (z₀ : Circle) {R : ℝ} (hR : 0 < R) (hRt : R ≤ tubeRadius K)
    (p₀ : Complement K) (chi : 𝓢(Spatial,ℝ)) (j : Fin 3) :
    𝓢(Spatial,RealForm →L[ℝ] RealForm) :=
  SchwartzMap.pairing (ContinuousLinearMap.lsmul ℝ ℝ) chi
      (nativeExteriorNormalizedPrincipal K hnu z₀ hR hRt p₀ j) -
    realSchwartzScalarMatrix chi (clifford (EuclideanSpace.basisFun (Fin 3) ℝ j))

@[simp] theorem nativeExteriorLocalizedPrincipal_apply (K : Representative) {nu : ℝ}
    (hnu : nu ≠ 0) (z₀ : Circle) {R : ℝ} (hR : 0 < R) (hRt : R ≤ tubeRadius K)
    (p₀ : Complement K) (chi : 𝓢(Spatial,ℝ)) (j : Fin 3) (x : Spatial) :
    nativeExteriorLocalizedPrincipal K hnu z₀ hR hRt p₀ chi j x =
      chi x • (nativeExteriorNormalizedPrincipal K hnu z₀ hR hRt p₀ j x -
        clifford (EuclideanSpace.basisFun (Fin 3) ℝ j)) := by
  simp only [nativeExteriorLocalizedPrincipal, sub_apply,
    SchwartzMap.pairing_apply_apply, ContinuousLinearMap.lsmul_apply,
    realSchwartzScalarMatrix_apply, smul_sub]

/-- A genuine compact smooth cutoff and a literal small-principal family
are constructed at every actual exterior point.  The displayed bound is
on the exact complexified physical coefficient norms required by the
Euclidean variable graph estimate, and follows from continuity at zero. -/
theorem nativeExterior_small_principal_cutoff_exists (K : Representative) {nu : ℝ}
    (hnu : nu ≠ 0) (z₀ : Circle) {R : ℝ} (hR : 0 < R) (hRt : R ≤ tubeRadius K)
    (p₀ : Complement K) (hp₀ : p₀ ∉ complementTubeBall K R) :
    ∃ chi : 𝓢(Spatial,ℝ), HasCompactSupport (chi : Spatial → ℝ) ∧
      (chi : Spatial → ℝ) =ᶠ[𝓝 (nativeFrozenSpatialCenter K hnu z₀ p₀)] (fun _ => 1) ∧
      (∀ x, 0 ≤ chi x ∧ chi x ≤ 1) ∧
      (∀ x ∈ tsupport chi, (fun y => nativeExteriorOperatorPlateau K z₀ hR hRt
        (nativeFrozenSpatialChange K hnu z₀ p₀ y)) =ᶠ[𝓝 x] (fun _ => 1)) ∧
      principalSize (fun j => (complexifiedSchwartzCoefficient
        (nativeExteriorLocalizedPrincipal K hnu z₀ hR hRt p₀ chi j)).toBoundedContinuousFunction) < 1 := by
  classical
  let Q := nativeExteriorNormalizedPrincipal K hnu z₀ hR hRt p₀
  let Ω : Set Spatial := {x | ∀ j : Fin 3,
    ‖Q j x - clifford (EuclideanSpace.basisFun (Fin 3) ℝ j)‖ < (1/12 : ℝ)} ∩
      interior {x | nativeExteriorOperatorPlateau K z₀ hR hRt
        (nativeFrozenSpatialChange K hnu z₀ p₀ x) = 1}
  have hΩ : IsOpen Ω := by
    have hQ : IsOpen (⋂ j : Fin 3, {x : Spatial |
        ‖Q j x - clifford (EuclideanSpace.basisFun (Fin 3) ℝ j)‖ < (1/12 : ℝ)}) :=
      isOpen_iInter_of_finite (fun j =>
        isOpen_lt ((Q j).continuous.sub continuous_const).norm continuous_const)
    simpa only [Ω, mem_iInter, mem_ofPred_eq, ofPred_forall] using hQ.inter
      (isOpen_interior (s := {x | nativeExteriorOperatorPlateau K z₀ hR hRt
        (nativeFrozenSpatialChange K hnu z₀ p₀ x) = 1}))
  have hx : nativeFrozenSpatialCenter K hnu z₀ p₀ ∈ Ω := by
    constructor
    · intro j
      dsimp [Q]
      rw [nativeExteriorNormalizedPrincipal_center K hnu z₀ hR hRt p₀ hp₀,
        sub_self, norm_zero]
      norm_num
    · apply mem_interior_iff_mem_nhds.mpr
      have he : Tendsto (nativeFrozenSpatialChange K hnu z₀ p₀)
          (𝓝 (nativeFrozenSpatialCenter K hnu z₀ p₀))
          (𝓝 (nativeSpatialCoordinates K z₀ p₀)) := by
        simpa only [nativeFrozenSpatialCenter, ContinuousLinearEquiv.apply_symm_apply] using
          (nativeFrozenSpatialChange K hnu z₀ p₀).continuous.tendsto
            (nativeFrozenSpatialCenter K hnu z₀ p₀)
      exact (nativeExteriorOperatorPlateau_germ K z₀ hR hRt p₀ hp₀).comp_tendsto he
  obtain ⟨chi, hcompact, hsupp, hgerm, hchi⟩ :=
    exists_spatial_local_cutoff Ω hΩ (nativeFrozenSpatialCenter K hnu z₀ p₀) hx
  refine ⟨chi, hcompact, hgerm, hchi, ?_, ?_⟩
  · intro x hx
    exact mem_interior_iff_mem_nhds.mp (hsupp hx).2
  have hb (j : Fin 3) (x : Spatial) :
      ‖nativeExteriorLocalizedPrincipal K hnu z₀ hR hRt p₀ chi j x‖ ≤ (1/12 : ℝ) := by
    rw [nativeExteriorLocalizedPrincipal_apply]
    by_cases hz : chi x = 0
    · rw [norm_smul, hz, norm_zero, zero_mul]
      norm_num
    · have hsmall := (hsupp (subset_tsupport chi (show x ∈ support chi from hz))).1 j
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hchi x).1]
      calc
        chi x * ‖Q j x - clifford (EuclideanSpace.basisFun (Fin 3) ℝ j)‖ ≤
          1 * ‖Q j x - clifford (EuclideanSpace.basisFun (Fin 3) ℝ j)‖ :=
            mul_le_mul_of_nonneg_right (hchi x).2 (norm_nonneg _)
        _ ≤ 1/12 := by simpa only [one_mul] using hsmall.le
  have hcb (j : Fin 3) : ‖(complexifiedSchwartzCoefficient
      (nativeExteriorLocalizedPrincipal K hnu z₀ hR hRt p₀ chi j)).toBoundedContinuousFunction‖ ≤
      (1/6 : ℝ) := by
    apply (BoundedContinuousFunction.norm_le (by norm_num)).mpr
    intro x
    change ‖physicalCoefficientComplexification
      (nativeExteriorLocalizedPrincipal K hnu z₀ hR hRt p₀ chi j x)‖ ≤ (1/6 : ℝ)
    calc
      _ ≤ 2 * ‖nativeExteriorLocalizedPrincipal K hnu z₀ hR hRt p₀ chi j x‖ :=
        physicalCoefficientComplexification_norm_le _
      _ ≤ 2 * (1/12 : ℝ) := mul_le_mul_of_nonneg_left (hb j x) (by norm_num)
      _ = 1/6 := by norm_num
  calc
    _ ≤ ∑ _j : Fin 3, (1/6 : ℝ) := Finset.sum_le_sum (fun j _ => hcb j)
    _ < 1 := by norm_num [Fin.sum_univ_three]

/-- Two genuine nested local cutoffs: the small-principal coefficients use
`chi`, while `eta` localizes fields where those coefficients coincide with
the full normalized native principal matrices on a neighborhood. -/
theorem nativeExterior_small_principal_nested_cutoffs_exists (K : Representative) {nu : ℝ}
    (hnu : nu ≠ 0) (z₀ : Circle) {R : ℝ} (hR : 0 < R) (hRt : R ≤ tubeRadius K)
    (p₀ : Complement K) (hp₀ : p₀ ∉ complementTubeBall K R) :
    ∃ chi eta : 𝓢(Spatial,ℝ), HasCompactSupport (chi : Spatial → ℝ) ∧
      HasCompactSupport (eta : Spatial → ℝ) ∧
      (eta : Spatial → ℝ) =ᶠ[𝓝 (nativeFrozenSpatialCenter K hnu z₀ p₀)] (fun _ => 1) ∧
      (∀ x, 0 ≤ eta x ∧ eta x ≤ 1) ∧
      (∀ x ∈ tsupport eta, (chi : Spatial → ℝ) =ᶠ[𝓝 x] (fun _ => 1)) ∧
      (∀ x ∈ tsupport eta, (fun y => nativeExteriorOperatorPlateau K z₀ hR hRt
        (nativeFrozenSpatialChange K hnu z₀ p₀ y)) =ᶠ[𝓝 x] (fun _ => 1)) ∧
      principalSize (fun j => (complexifiedSchwartzCoefficient
        (nativeExteriorLocalizedPrincipal K hnu z₀ hR hRt p₀ chi j)).toBoundedContinuousFunction) < 1 := by
  obtain ⟨chi, hc, hg, _, hbase, hsmall⟩ :=
    nativeExterior_small_principal_cutoff_exists K hnu z₀ hR hRt p₀ hp₀
  obtain ⟨eta, hec, hes, heg, heb⟩ := exists_spatial_local_cutoff
    (interior {x | chi x = 1}) isOpen_interior (nativeFrozenSpatialCenter K hnu z₀ p₀)
    (mem_interior_iff_mem_nhds.mpr hg)
  refine ⟨chi, eta, hc, hec, heg, heb,
    (fun x hx => mem_interior_iff_mem_nhds.mp (hes hx)), ?_, hsmall⟩
  intro x hx
  apply hbase x
  apply subset_tsupport
  change chi x ≠ 0
  have heq : chi x = 1 := (show (chi : Spatial → ℝ) =ᶠ[𝓝 x] (fun _ => 1) from
    mem_interior_iff_mem_nhds.mp (hes hx)).eq_of_nhds
  rw [heq]
  exact one_ne_zero

end KnotHolonomy.Dots.Development.FixedConeFamilyBridge
