import KnotHolonomy.Dots.Development.FixedConeBridge.NativeExteriorL2Return
import KnotHolonomy.Dots.Development.FixedConeBridge.NativeGraphDomain
import KnotHolonomy.Dots.Development.FixedConeBridge.NativeHessianCoordinateExpression
import KnotHolonomy.Dots.Development.SingularAnalysis.NativeCoefficientSmoothField

/-! Actual compact native test fields reconstructed from real Schwartz fields.
The physical coefficient function, original L2 value, and all first derivatives
on the exterior plateau are identified without changing the native operator. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 350000
open Set Function Filter Topology Manifold MeasureTheory Bundle
open scoped Manifold ContDiff SchwartzMap Matrix Matrix.Norms.Elementwise

namespace KnotHolonomy.Dots.Development.FixedConeBridge
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubularNeighborhood
open SingularAnalysis SingularAnalysis.FixedCone SU2OneForm SpatialHessian
open SphereIntegration ReferenceConnection GaugeGeometry ManifoldConnections
open KnotHolonomy.Analysis.SU2AngularConnection

/-- Actual coordinate pullback with the constructed compact plateau. -/
def nativeExteriorSchwartzCoefficient (K : Representative) (z₀ : Circle)
    {R : ℝ} (hR : 0 < R) (hRt : R ≤ tubeRadius K) (f : 𝓢(Spatial, RealForm))
    (p : Complement K) : RealForm :=
  nativeExteriorPlateau K z₀ hR hRt p • f (nativeSpatialCoordinates K z₀ p)

theorem nativeExteriorSchwartzCoefficient_contMDiff (K : Representative) (z₀ : Circle)
    {R : ℝ} (hR : 0 < R) (hRt : R ≤ tubeRadius K) (f : 𝓢(Spatial, RealForm)) :
    ContMDiff (𝓡 3) 𝓘(ℝ,RealForm) ∞ (nativeExteriorSchwartzCoefficient K z₀ hR hRt f) :=
  (nativeExteriorPlateau_contMDiff K z₀ hR hRt).smul
    (f.smooth'.contMDiff.comp (nativeSpatialCoordinates_contMDiff K z₀))

theorem nativeExteriorSchwartzCoefficient_hasCompactSupport (K : Representative) (z₀ : Circle)
    {R : ℝ} (hR : 0 < R) (hRt : R ≤ tubeRadius K) (f : 𝓢(Spatial, RealForm)) :
    HasCompactSupport (nativeExteriorSchwartzCoefficient K z₀ hR hRt f) :=
  (nativeExteriorPlateau_hasCompactSupport K z₀ hR hRt).smul_right

/-- The original zero-form/one-form carrier reconstructed in the genuine cone
coframe, with the actual scalar cutoff. -/
def nativeExteriorCompactField (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ : Circle) {R : ℝ} (hR : 0 < R) (hRt : R ≤ tubeRadius K)
    (f : 𝓢(Spatial, RealForm)) : SmoothExtended K :=
  nativeCoefficientSmoothField K hnu z₀ (nativeExteriorSchwartzCoefficient K z₀ hR hRt f)
    (nativeExteriorSchwartzCoefficient_contMDiff K z₀ hR hRt f)

theorem nativeExteriorCompactField_coordinates (K : Representative) {nu : ℝ}
    (hnu : nu ≠ 0) (z₀ : Circle) {R : ℝ} (hR : 0 < R) (hRt : R ≤ tubeRadius K)
    (f : 𝓢(Spatial, RealForm)) :
    fieldCoordinates K nu z₀ (smoothNativeField K (nativeExteriorCompactField K hnu z₀ hR hRt f)) =
      nativeExteriorSchwartzCoefficient K z₀ hR hRt f :=
  nativeCoefficientSmoothField_coordinates K hnu z₀ _ _

theorem nativeExteriorCompactField_hasCompactSupport (K : Representative) {nu : ℝ}
    (hnu : nu ≠ 0) (z₀ : Circle) {R : ℝ} (hR : 0 < R) (hRt : R ≤ tubeRadius K)
    (f : 𝓢(Spatial, RealForm)) :
    HasCompactSupport (fieldCoordinates K nu z₀
      (smoothNativeField K (nativeExteriorCompactField K hnu z₀ hR hRt f))) := by
  rw [nativeExteriorCompactField_coordinates]
  exact nativeExteriorSchwartzCoefficient_hasCompactSupport K z₀ hR hRt f

/-- The genuine reconstructed field has exactly the already proved continuous
return value in the unchanged native Hilbert space. -/
theorem nativeExteriorCompactField_toH (K : Representative) {nu : ℝ} (hnu : 0 < nu)
    (z₀ : Circle) {R : ℝ} (hR : 0 < R) (hRt : R ≤ tubeRadius K)
    (f : 𝓢(Spatial, RealForm)) :
    toH K nu z₀ (smoothNativeField K (nativeExteriorCompactField K hnu.ne' z₀ hR hRt f))
      (smoothNativeField_memL2 K hnu z₀ _
        (nativeExteriorCompactField_hasCompactSupport K hnu.ne' z₀ hR hRt f)) =
      nativeExteriorReturnL2 K hnu.ne' z₀ hR hRt (f.toLp 2 volume) := by
  apply Lp.ext
  have hf := nativeSpatialCoordinates_ae_comp K nu z₀ (f.coeFn_toLp 2 volume)
  filter_upwards [toH_ae K nu z₀
    (smoothNativeField K (nativeExteriorCompactField K hnu.ne' z₀ hR hRt f))
    (smoothNativeField_memL2 K hnu z₀ _
      (nativeExteriorCompactField_hasCompactSupport K hnu.ne' z₀ hR hRt f)),
    nativeExteriorReturnL2_ae K hnu.ne' z₀ hR hRt (f.toLp 2 volume),hf] with p hl hr hf
  rw [hl,hr,hf,nativeExteriorCompactField_coordinates]
  rfl

/-- The reconstructed field and its literal original Hessian form an actual
pair in the existing minimal graph. -/
theorem nativeExteriorCompactField_mem_minimal_graph (K : Representative) {nu : ℝ}
    (hnu : 0 < nu) (z₀ : Circle) {R : ℝ} (hR : 0 < R) (hRt : R ≤ tubeRadius K)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ,Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (f : 𝓢(Spatial, RealForm)) :
    (nativeExteriorReturnL2 K hnu.ne' z₀ hR hRt (f.toLp 2 volume),
      toH K nu z₀ (smoothNativeField K (nativeConeExtendedHessian K hnu.ne' z₀ A hA hreg
        (nativeExteriorCompactField K hnu.ne' z₀ hR hRt f)))
        (compactHessian_output_memL2 K hnu z₀ A hA hreg _
          (nativeExteriorCompactField_hasCompactSupport K hnu.ne' z₀ hR hRt f))) ∈
      (minimalHessian K hnu z₀ A hA hreg).graph := by
  let v : compactSmoothCore K nu z₀ :=
    ⟨nativeExteriorCompactField K hnu.ne' z₀ hR hRt f,
      nativeExteriorCompactField_hasCompactSupport K hnu.ne' z₀ hR hRt f⟩
  have h := (nativeCompactCoreToGraph K hnu z₀ A hA hreg v).property
  change (toH K nu z₀ (smoothNativeField K (nativeExteriorCompactField K hnu.ne' z₀ hR hRt f))
      (smoothNativeField_memL2 K hnu z₀ _
        (nativeExteriorCompactField_hasCompactSupport K hnu.ne' z₀ hR hRt f)), _) ∈
      (minimalHessian K hnu z₀ A hA hreg).graph at h
  rw [nativeExteriorCompactField_toH K hnu z₀ hR hRt f] at h
  exact h

/-- Near every actual exterior point the compact coefficient is the uncut
Schwartz pullback, as an equality of genuine germs. -/
theorem nativeExteriorSchwartzCoefficient_germ (K : Representative) (z₀ : Circle)
    {R : ℝ} (hR : 0 < R) (hRt : R ≤ tubeRadius K) (f : 𝓢(Spatial, RealForm))
    (p : Complement K) (hp : p ∉ complementTubeBall K R) :
    nativeExteriorSchwartzCoefficient K z₀ hR hRt f =ᶠ[𝓝 p]
      (fun q => f (nativeSpatialCoordinates K z₀ q)) := by
  filter_upwards [nativeExteriorPlateau_one_germ K z₀ hR hRt p hp] with q hq
  simp only [nativeExteriorSchwartzCoefficient,hq,one_smul]

/-- The true coordinate frame differentiates the genuine Spatial coordinates
as the fixed Euclidean coordinate directions. -/
theorem nativeSpatialCoordinates_frame (K : Representative) (z₀ : Circle)
    (p : Complement K) (v : R3) :
    mvfderiv (𝓡 3) (nativeSpatialCoordinates K z₀) p
      (complementCoordinateFrame K z₀ p v) = nativeSpatialToCoordinate.symm v := by
  change mvfderiv (𝓡 3) (fun q => nativeSpatialToCoordinate.symm.toContinuousLinearMap
    (complementCoordinates K z₀ q)) p _ = _
  rw [clm_mvfderiv_comp (𝓡 3) nativeSpatialToCoordinate.symm.toContinuousLinearMap
    ((complementCoordinates_contMDiff K z₀).mdifferentiable (by simp) p),
    ContinuousLinearMap.comp_apply,complementCoordinateFrame_velocity]
  rfl

theorem nativeSpatialCoordinates_frame_basis (K : Representative) (z₀ : Circle)
    (p : Complement K) (j : Fin 3) :
    mvfderiv (𝓡 3) (nativeSpatialCoordinates K z₀) p
      (complementCoordinateFrame K z₀ p (Pi.single j 1)) =
        EuclideanSpace.basisFun (Fin 3) ℝ j := by
  rw [nativeSpatialCoordinates_frame]
  ext k
  simp [nativeSpatialToCoordinate,EuclideanSpace.basisFun_apply]

/-- Exact chain rule along the true native coordinate frame. -/
theorem nativeSpatialSchwartz_mvfderiv (K : Representative) (z₀ : Circle)
    (f : 𝓢(Spatial, RealForm)) (p : Complement K) (j : Fin 3) :
    mvfderiv (𝓡 3) (fun q => f (nativeSpatialCoordinates K z₀ q)) p
      (complementCoordinateFrame K z₀ p (Pi.single j 1)) =
        fderiv ℝ f (nativeSpatialCoordinates K z₀ p) (EuclideanSpace.basisFun (Fin 3) ℝ j) := by
  have h := mvfderiv_comp_apply p (f.hasFDerivAt _).differentiableAt.mdifferentiableAt
    ((nativeSpatialCoordinates_contMDiff K z₀).mdifferentiable (by simp) p)
    (complementCoordinateFrame K z₀ p (Pi.single j 1))
  rw [mvfderiv_eq_fderiv] at h
  change mvfderiv (𝓡 3) (fun q => f (nativeSpatialCoordinates K z₀ q)) p
      (complementCoordinateFrame K z₀ p (Pi.single j 1)) =
    fderiv ℝ f (nativeSpatialCoordinates K z₀ p)
      (mvfderiv (𝓡 3) (nativeSpatialCoordinates K z₀) p
        (complementCoordinateFrame K z₀ p (Pi.single j 1))) at h
  rw [nativeSpatialCoordinates_frame_basis] at h
  exact h

/-- On the genuine exterior plateau the actual reconstructed physical field
has the exact ordinary Schwartz derivative, with no cutoff derivative term. -/
theorem nativeExteriorCompactField_mvfderiv (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ : Circle) {R : ℝ} (hR : 0 < R) (hRt : R ≤ tubeRadius K)
    (f : 𝓢(Spatial, RealForm)) (p : Complement K) (hp : p ∉ complementTubeBall K R)
    (j : Fin 3) :
    mvfderiv (𝓡 3) (fieldCoordinates K nu z₀
      (smoothNativeField K (nativeExteriorCompactField K hnu z₀ hR hRt f))) p
      (complementCoordinateFrame K z₀ p (Pi.single j 1)) =
        fderiv ℝ f (nativeSpatialCoordinates K z₀ p) (EuclideanSpace.basisFun (Fin 3) ℝ j) := by
  rw [nativeExteriorCompactField_coordinates]
  have he := nativeExteriorSchwartzCoefficient_germ K z₀ hR hRt f p hp
  have hd : mvfderiv (𝓡 3) (nativeExteriorSchwartzCoefficient K z₀ hR hRt f) p =
      mvfderiv (𝓡 3) (fun q => f (nativeSpatialCoordinates K z₀ q)) p := by
    unfold mvfderiv
    rw [he.mfderiv_eq]
    ext v
    rfl
  rw [hd]
  exact nativeSpatialSchwartz_mvfderiv K z₀ f p j

/-- The original Hessian of the actual compact reconstructed test, on the
exterior, is the full true coordinate first-order expression. -/
theorem nativeExteriorCompactField_hessian_exterior (K : Representative) {nu : ℝ}
    (hnu : nu ≠ 0) (z₀ : Circle) {R : ℝ} (hR : 0 < R) (hRt : R ≤ tubeRadius K)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ,Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (f : 𝓢(Spatial, RealForm)) (p : Complement K) (hp : p ∉ complementTubeBall K R) :
    fieldCoordinates K nu z₀ (smoothNativeField K (nativeConeExtendedHessian K hnu z₀ A hA hreg
      (nativeExteriorCompactField K hnu z₀ hR hRt f))) p =
      (∑ j : Fin 3, nativeHessianCoordinatePrincipal K nu z₀ j p
        (fderiv ℝ f (nativeSpatialCoordinates K z₀ p) (EuclideanSpace.basisFun (Fin 3) ℝ j))) +
      nativeHessianZerothCoefficient K hnu z₀ A hA hreg p (f (nativeSpatialCoordinates K z₀ p)) := by
  rw [nativeHessian_coordinate_expression]
  simp_rw [nativeExteriorCompactField_mvfderiv K hnu z₀ hR hRt f p hp]
  rw [nativeExteriorCompactField_coordinates,
    (nativeExteriorSchwartzCoefficient_germ K z₀ hR hRt f p hp).eq_of_nhds]

end KnotHolonomy.Dots.Development.FixedConeBridge
