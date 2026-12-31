import KnotHolonomy.Dots.Development.FixedConeFamilyBridge.NativeExteriorCoreLocalization
import KnotHolonomy.Dots.Development.FixedConeFamilyBridge.SpatialPhysicalCutoffGraph
import KnotHolonomy.Dots.Development.FixedConeFamilyBridge.NativeBoundedRealization

/-!
# Exact native exterior localized graph output

The local principal matrix is obtained from the original cone frame by its
actual frozen Jacobian.  The actual zeroth matrix and the actual derivative
of the scalar cutoff occur in a bounded L² correction.  On every original
compact core input this is precisely the localized native Hessian graph.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
open Set Function Filter Topology Manifold MeasureTheory Bundle
open scoped Manifold ContDiff SchwartzMap LineDeriv InnerProductSpace Matrix Matrix.Norms.Elementwise

namespace KnotHolonomy.Dots.Development.FixedConeFamilyBridge
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubularNeighborhood
open SphereIntegration GaugeGeometry ManifoldConnections
open SingularAnalysis SingularAnalysis.FixedCone SU2HilbertTrace SU2OneForm SpatialHessian
open FixedConeBridge EuclideanDirac KnotHolonomy.Analysis.SU2AngularConnection

theorem nativeExteriorOperatorPlateau_native (K : Representative) (z₀ : Circle)
    {R : ℝ} (hR : 0 < R) (hRt : R ≤ tubeRadius K) (p : Complement K) :
    nativeExteriorOperatorPlateau K z₀ hR hRt (nativeSpatialCoordinates K z₀ p) =
      nativeExteriorPlateau K z₀ hR hRt p := by
  rw [nativeExteriorOperatorPlateau_apply, nativeSpatialCoordinates,
    ContinuousLinearEquiv.apply_symm_apply]
  rfl

theorem nativeExteriorPrincipalSchwartz_of_plateau (K : Representative) {nu : ℝ}
    (hnu : nu ≠ 0) (z₀ : Circle) {R : ℝ} (hR : 0 < R) (hRt : R ≤ tubeRadius K)
    (p : Complement K)
    (hp : nativeExteriorOperatorPlateau K z₀ hR hRt (nativeSpatialCoordinates K z₀ p) = 1)
    (j : Fin 3) :
    nativeExteriorPrincipalSchwartz K hnu z₀ hR hRt j (nativeSpatialCoordinates K z₀ p) =
      nativeHessianCoordinatePrincipal K nu z₀ j p := by
  rw [nativeExteriorOperatorPlateau_native] at hp
  rw [nativeExteriorPrincipalSchwartz, nativeExteriorSpatialCoefficient_apply,
    nativeSpatialCoordinates, ContinuousLinearEquiv.apply_symm_apply,
    nativeExteriorCoordinateCoefficient_apply, hp, one_smul]

theorem nativeExteriorZerothSchwartz_of_plateau (K : Representative) {nu : ℝ}
    (hnu : nu ≠ 0) (z₀ : Circle) {R : ℝ} (hR : 0 < R) (hRt : R ≤ tubeRadius K)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ,Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (p : Complement K)
    (hp : nativeExteriorOperatorPlateau K z₀ hR hRt (nativeSpatialCoordinates K z₀ p) = 1) :
    nativeExteriorZerothSchwartz K hnu z₀ hR hRt A hA hreg (nativeSpatialCoordinates K z₀ p) =
      nativeHessianZerothCoefficient K hnu z₀ A hA hreg p := by
  rw [nativeExteriorOperatorPlateau_native] at hp
  rw [nativeExteriorZerothSchwartz, nativeExteriorSpatialCoefficient_apply,
    nativeSpatialCoordinates, ContinuousLinearEquiv.apply_symm_apply,
    nativeExteriorCoordinateCoefficient_apply, hp, one_smul]

/-- Actual original zeroth matrix in the same frozen coordinates. -/
def nativeExteriorNormalizedZeroth (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ : Circle) {R : ℝ} (hR : 0 < R) (hRt : R ≤ tubeRadius K)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ,Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (p₀ : Complement K) : 𝓢(Spatial,RealForm →L[ℝ] RealForm) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (nativeFrozenSpatialChange K hnu z₀ p₀)
    (nativeExteriorZerothSchwartz K hnu z₀ hR hRt A hA hreg)

/-- The actual commutator minus the original zeroth-order term.  This is
the bounded correction when the variable graph is taken with b = 0. -/
def nativeExteriorLocalizedCorrection (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ : Circle) {R : ℝ} (hR : 0 < R) (hRt : R ≤ tubeRadius K)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ,Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (p₀ : Complement K) (eta : 𝓢(Spatial,ℝ)) : 𝓢(Spatial,RealForm →L[ℝ] RealForm) :=
  physicalCutoffCommutatorMatrix eta (nativeExteriorNormalizedPrincipal K hnu z₀ hR hRt p₀) -
    SchwartzMap.pairing (ContinuousLinearMap.lsmul ℝ ℝ) eta
      (nativeExteriorNormalizedZeroth K hnu z₀ hR hRt A hA hreg p₀)

theorem nativeExteriorLocalizedCorrection_apply (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ : Circle) {R : ℝ} (hR : 0 < R) (hRt : R ≤ tubeRadius K)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ,Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (p₀ : Complement K) (eta : 𝓢(Spatial,ℝ)) (x : Spatial) :
    nativeExteriorLocalizedCorrection K hnu z₀ hR hRt A hA hreg p₀ eta x =
      physicalCutoffCommutatorMatrix eta (nativeExteriorNormalizedPrincipal K hnu z₀ hR hRt p₀) x -
      eta x • nativeExteriorZerothSchwartz K hnu z₀ hR hRt A hA hreg
        (nativeFrozenSpatialChange K hnu z₀ p₀ x) := by
  simp only [nativeExteriorLocalizedCorrection, sub_apply,
    SchwartzMap.pairing_apply_apply, ContinuousLinearMap.lsmul_apply,
    nativeExteriorNormalizedZeroth, SchwartzMap.compCLMOfContinuousLinearEquiv_apply,
    Function.comp_apply]

theorem nativeExteriorLocalizedCorrection_zero (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ : Circle) {R : ℝ} (hR : 0 < R) (hRt : R ≤ tubeRadius K)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ,Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (p₀ : Complement K) (eta : 𝓢(Spatial,ℝ)) (x : Spatial)
    (hx : x ∉ tsupport eta) :
    nativeExteriorLocalizedCorrection K hnu z₀ hR hRt A hA hreg p₀ eta x = 0 := by
  rw [nativeExteriorLocalizedCorrection_apply, physicalCutoffCommutatorMatrix_zero eta _ x hx,
    image_eq_zero_of_notMem_tsupport hx]
  have hz (T : RealForm →L[ℝ] RealForm) : (0 : ℝ) • T = 0 := by
    apply norm_eq_zero.mp
    rw [norm_smul, norm_zero, zero_mul]
  rw [hz, sub_zero]

/-- The displayed small perturbation really reconstructs the full original
normalized matrices wherever the inner scalar cutoff can be nonzero. -/
theorem nativeExteriorLocalizedPrincipal_reconstruct (K : Representative) {nu : ℝ}
    (hnu : nu ≠ 0) (z₀ : Circle) {R : ℝ} (hR : 0 < R) (hRt : R ≤ tubeRadius K)
    (p₀ : Complement K) (chi eta : 𝓢(Spatial,ℝ))
    (hchi : ∀ x ∈ tsupport eta, (chi : Spatial → ℝ) =ᶠ[𝓝 x] (fun _ => 1))
    (x : Spatial) (hx : x ∈ tsupport eta) (j : Fin 3) :
    clifford (EuclideanSpace.basisFun (Fin 3) ℝ j) +
      nativeExteriorLocalizedPrincipal K hnu z₀ hR hRt p₀ chi j x =
        nativeExteriorNormalizedPrincipal K hnu z₀ hR hRt p₀ j x := by
  rw [nativeExteriorLocalizedPrincipal_apply, (hchi x hx).eq_of_nhds, one_smul]
  abel

/-- Exact original compact-core output in the normalized coordinates at
every point on the genuine plateau, including its constructed collar. -/
theorem nativeExteriorNormalized_core_hessian (K : Representative) {nu : ℝ}
    (hnu : 0 < nu) (z₀ : Circle) {R : ℝ} (hR : 0 < R) (hRt : R ≤ tubeRadius K)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ,Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (p₀ : Complement K) (u : compactSmoothCore K nu z₀) (x : Spatial)
    (hx : nativeExteriorOperatorPlateau K z₀ hR hRt
      (nativeFrozenSpatialChange K hnu.ne' z₀ p₀ x) = 1) :
    nativeCompactCoordinateSchwartz K hnu.ne' z₀ (compactCoreHessian K z₀ hnu A hA hreg u)
        (nativeFrozenSpatialChange K hnu.ne' z₀ p₀ x) =
      (∑ j : Fin 3, nativeExteriorNormalizedPrincipal K hnu.ne' z₀ hR hRt p₀ j x
        (fderiv ℝ (SchwartzMap.compCLMOfContinuousLinearEquiv ℝ
          (nativeFrozenSpatialChange K hnu.ne' z₀ p₀) (nativeCompactCoordinateSchwartz K hnu.ne' z₀ u))
          x (EuclideanSpace.basisFun (Fin 3) ℝ j))) +
      nativeExteriorZerothSchwartz K hnu.ne' z₀ hR hRt A hA hreg
        (nativeFrozenSpatialChange K hnu.ne' z₀ p₀ x)
        (nativeCompactCoordinateSchwartz K hnu.ne' z₀ u
          (nativeFrozenSpatialChange K hnu.ne' z₀ p₀ x)) := by
  have hs : nativeFrozenSpatialChange K hnu.ne' z₀ p₀ x ∈
      tsupport (nativeExteriorOperatorPlateau K z₀ hR hRt) :=
    subset_tsupport _ (show nativeExteriorOperatorPlateau K z₀ hR hRt
      (nativeFrozenSpatialChange K hnu.ne' z₀ p₀ x) ≠ 0 by rw [hx]; exact one_ne_zero)
  obtain ⟨p, _, hp⟩ := nativeExteriorOperatorPlateau_tsupport_outer K z₀ hR hRt hs
  have he : nativeFrozenSpatialChange K hnu.ne' z₀ p₀ x = nativeSpatialCoordinates K z₀ p := by
    exact nativeSpatialToCoordinate.injective (by
      simpa only [nativeSpatialCoordinates, ContinuousLinearEquiv.apply_symm_apply] using hp.symm)
  have hpp : nativeExteriorOperatorPlateau K z₀ hR hRt (nativeSpatialCoordinates K z₀ p) = 1 :=
    he ▸ hx
  simp only [nativeExteriorNormalizedPrincipal_chain_rule]
  rw [spatialLinearPrincipal_schwartz, he]
  simp only [nativeExteriorPrincipalSchwartz_of_plateau K hnu.ne' z₀ hR hRt p hpp,
    nativeExteriorZerothSchwartz_of_plateau K hnu.ne' z₀ hR hRt A hA hreg p hpp,
    nativeCompactCoordinateSchwartz_apply]
  simpa only [compactCoreHessian, LinearMap.coe_mk, AddHom.coe_mk,
    nativeCompactCoordinateSchwartz_apply] using
    nativeCompactCoordinateSchwartz_hessian K hnu.ne' z₀ A hA hreg u p

/-- Literal native-to-local bounded correction, using exactly the same
actual outer exterior transport as the value localization. -/
def nativeExteriorCorrectionValue (K : Representative) {nu : ℝ} (hnu : 0 < nu)
    (z₀ : Circle) {R : ℝ} (hR : 0 < R) (hRt : R ≤ tubeRadius K)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ,Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (p₀ : Complement K) (eta : 𝓢(Spatial,ℝ)) : H K nu →L[ℝ] RealSpatialL2 :=
  (physicalSchwartzMatrixL2
    (nativeExteriorLocalizedCorrection K hnu.ne' z₀ hR hRt A hA hreg p₀ eta)).comp
      ((spatialLinearPullback (nativeFrozenSpatialChange K hnu.ne' z₀ p₀)).comp
        (nativeExteriorForwardL2 K hnu.ne' z₀
          (nativeExteriorOuterRadius_pos K z₀ hR hRt)
          (nativeExteriorOuterRadius_le_tube K z₀ hR hRt)))

/-- Actual local value on the original minimal graph carrier. -/
def nativeExteriorGraphValue (K : Representative) {nu : ℝ} (hnu : 0 < nu)
    (z₀ : Circle) {R : ℝ} (hR : 0 < R) (hRt : R ≤ tubeRadius K)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ,Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (p₀ : Complement K) (eta : 𝓢(Spatial,ℝ)) :
    NativeGraphDomain K hnu z₀ A hA hreg →L[ℝ] RealSpatialL2 :=
  (nativeExteriorLocalizedValue K hnu z₀ hR hRt p₀ eta).comp
    (nativeGraphValue K hnu z₀ A hA hreg)

/-- Actual local graph output, including the actual original Hessian and
the explicitly derived bounded cutoff/zeroth correction. -/
def nativeExteriorGraphOutput (K : Representative) {nu : ℝ} (hnu : 0 < nu)
    (z₀ : Circle) {R : ℝ} (hR : 0 < R) (hRt : R ≤ tubeRadius K)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ,Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (p₀ : Complement K) (eta : 𝓢(Spatial,ℝ)) :
    NativeGraphDomain K hnu z₀ A hA hreg →L[ℝ] RealSpatialL2 :=
  (nativeExteriorLocalizedValue K hnu z₀ hR hRt p₀ eta).comp
      (nativeGraphOutput K hnu z₀ A hA hreg) +
    (nativeExteriorCorrectionValue K hnu z₀ hR hRt A hA hreg p₀ eta).comp
      (nativeGraphValue K hnu z₀ A hA hreg)

theorem nativeExteriorCorrectionValue_core_ae (K : Representative) {nu : ℝ}
    (hnu : 0 < nu) (z₀ : Circle) {R : ℝ} (hR : 0 < R) (hRt : R ≤ tubeRadius K)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ,Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (p₀ : Complement K) (eta : 𝓢(Spatial,ℝ))
    (hs : ∀ x ∈ tsupport eta, nativeFrozenSpatialChange K hnu.ne' z₀ p₀ x ∈
      tsupport (nativeExteriorOperatorPlateau K z₀ hR hRt))
    (u : compactSmoothCore K nu z₀) :
    nativeExteriorCorrectionValue K hnu z₀ hR hRt A hA hreg p₀ eta
        (compactCoreToH K z₀ hnu u) =ᵐ[volume]
      fun x => nativeExteriorLocalizedCorrection K hnu.ne' z₀ hR hRt A hA hreg p₀ eta x
        (nativeCompactCoordinateSchwartz K hnu.ne' z₀ u
          (nativeFrozenSpatialChange K hnu.ne' z₀ p₀ x)) := by
  classical
  let e := nativeFrozenSpatialChange K hnu.ne' z₀ p₀
  let M := nativeExteriorLocalizedCorrection K hnu.ne' z₀ hR hRt A hA hreg p₀ eta
  let T := nativeExteriorForwardL2 K hnu.ne' z₀
    (nativeExteriorOuterRadius_pos K z₀ hR hRt)
    (nativeExteriorOuterRadius_le_tube K z₀ hR hRt)
  have hf := nativeExteriorForwardL2_of_native_ae K hnu.ne' z₀
    (nativeExteriorOuterRadius_pos K z₀ hR hRt)
    (nativeExteriorOuterRadius_le_tube K z₀ hR hRt)
    (compactCoreToH K z₀ hnu u) (nativeCompactCoordinateSchwartz K hnu.ne' z₀ u)
    (nativeCompactCoordinateSchwartz_coreToH_ae K hnu z₀ u)
  filter_upwards [physicalSchwartzMatrixL2_ae M
      (spatialLinearPullback e (T (compactCoreToH K z₀ hnu u))),
    spatialLinearPullback_ae e (T (compactCoreToH K z₀ hnu u)),
    (spatialLinear_quasiMeasurePreserving e).ae_eq_comp hf] with x h1 h2 h3
  change (physicalSchwartzMatrixL2 M
    (spatialLinearPullback e (T (compactCoreToH K z₀ hnu u)))) x = _
  simp only [Function.comp_apply] at h3
  change T (compactCoreToH K z₀ hnu u) (e x) = _ at h3
  rw [h1, h2, h3]
  by_cases hx : x ∈ tsupport eta
  · have hi : e x ∈ nativeExteriorSpatialSet K z₀ (nativeExteriorOuterRadius K z₀ hR hRt) :=
      nativeExteriorOperatorPlateau_tsupport_outer K z₀ hR hRt (hs x hx)
    rw [indicator_of_mem hi]
  · change M x _ = M x _
    have hz := nativeExteriorLocalizedCorrection_zero K hnu.ne' z₀ hR hRt A hA hreg p₀ eta x hx
    change M x = 0 at hz
    rw [hz]
    simp only [zero_apply]

/-- The actual bounded exterior value on the genuine compact graph. -/
theorem nativeExteriorGraphValue_core (K : Representative) {nu : ℝ}
    (hnu : 0 < nu) (z₀ : Circle) {R : ℝ} (hR : 0 < R) (hRt : R ≤ tubeRadius K)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ,Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (p₀ : Complement K) (eta : 𝓢(Spatial,ℝ))
    (hs : ∀ x ∈ tsupport eta, nativeFrozenSpatialChange K hnu.ne' z₀ p₀ x ∈
      tsupport (nativeExteriorOperatorPlateau K z₀ hR hRt))
    (u : compactSmoothCore K nu z₀) :
    nativeExteriorGraphValue K hnu z₀ hR hRt A hA hreg p₀ eta
        (nativeCompactCoreToGraph K hnu z₀ A hA hreg u) =
      (nativeExteriorLocalizedSchwartz K hnu.ne' z₀ p₀ eta u).toLp 2 volume := by
  rw [nativeExteriorGraphValue, ContinuousLinearMap.comp_apply, nativeCompactCoreToGraph_value]
  exact nativeExteriorLocalizedValue_core K hnu z₀ hR hRt p₀ eta hs u

/-- Exact original native Hessian graph identification on every genuine
compact core element.  The bounded correction is explicit, and no native
regularity or compactness conclusion is an input. -/
theorem nativeExteriorGraphOutput_core (K : Representative) {nu : ℝ}
    (hnu : 0 < nu) (z₀ : Circle) {R : ℝ} (hR : 0 < R) (hRt : R ≤ tubeRadius K)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ,Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (p₀ : Complement K) (chi eta : 𝓢(Spatial,ℝ))
    (hchi : ∀ x ∈ tsupport eta, (chi : Spatial → ℝ) =ᶠ[𝓝 x] (fun _ => 1))
    (hbase : ∀ x ∈ tsupport eta,
      (fun y => nativeExteriorOperatorPlateau K z₀ hR hRt
        (nativeFrozenSpatialChange K hnu.ne' z₀ p₀ y)) =ᶠ[𝓝 x] (fun _ => 1))
    (u : compactSmoothCore K nu z₀) :
    realVariableSchwartzOutput (nativeExteriorLocalizedPrincipal K hnu.ne' z₀ hR hRt p₀ chi) 0
        (nativeExteriorLocalizedSchwartz K hnu.ne' z₀ p₀ eta u) =
      nativeExteriorGraphOutput K hnu z₀ hR hRt A hA hreg p₀ eta
        (nativeCompactCoreToGraph K hnu z₀ A hA hreg u) := by
  classical
  let e := nativeFrozenSpatialChange K hnu.ne' z₀ p₀
  let Q := nativeExteriorNormalizedPrincipal K hnu.ne' z₀ hR hRt p₀
  let a := nativeExteriorLocalizedPrincipal K hnu.ne' z₀ hR hRt p₀ chi
  let f := SchwartzMap.compCLMOfContinuousLinearEquiv ℝ e
    (nativeCompactCoordinateSchwartz K hnu.ne' z₀ u)
  let M := nativeExteriorLocalizedCorrection K hnu.ne' z₀ hR hRt A hA hreg p₀ eta
  let Bu := compactCoreHessian K z₀ hnu A hA hreg u
  have hs : ∀ x ∈ tsupport eta, e x ∈ tsupport (nativeExteriorOperatorPlateau K z₀ hR hRt) := by
    intro x hx
    apply subset_tsupport _
    change nativeExteriorOperatorPlateau K z₀ hR hRt (e x) ≠ 0
    rw [(hbase x hx).eq_of_nhds]
    exact one_ne_zero
  have hc : ∀ x ∈ tsupport eta, ∀ j : Fin 3,
      clifford (EuclideanSpace.basisFun (Fin 3) ℝ j) + a j x = Q j x :=
    nativeExteriorLocalizedPrincipal_reconstruct K hnu.ne' z₀ hR hRt p₀ chi eta hchi
  have hout : realVariableSchwartzOutput a 0 (physicalScalarSchwartzProduct eta f) =ᵐ[volume]
      fun x => eta x • nativeCompactCoordinateSchwartz K hnu.ne' z₀ Bu (e x) + M x (f x) := by
    refine (physicalVariableCutoff_ae a Q eta f hc).trans (Eventually.of_forall fun x => ?_)
    change eta x • (∑ j : Fin 3, Q j x (fderiv ℝ f x
        (EuclideanSpace.basisFun (Fin 3) ℝ j))) +
      physicalCutoffCommutatorMatrix eta Q x (f x) =
      eta x • nativeCompactCoordinateSchwartz K hnu.ne' z₀ Bu (e x) + M x (f x)
    by_cases hx : x ∈ tsupport eta
    · have hB := nativeExteriorNormalized_core_hessian K hnu z₀ hR hRt A hA hreg p₀ u x
        ((hbase x hx).eq_of_nhds)
      change nativeCompactCoordinateSchwartz K hnu.ne' z₀ Bu (e x) =
        (∑ j : Fin 3, Q j x (fderiv ℝ f x (EuclideanSpace.basisFun (Fin 3) ℝ j))) +
          nativeExteriorZerothSchwartz K hnu.ne' z₀ hR hRt A hA hreg (e x) (f x) at hB
      rw [hB, smul_add]
      change _ = _ + nativeExteriorLocalizedCorrection K hnu.ne' z₀ hR hRt A hA hreg p₀ eta x (f x)
      rw [nativeExteriorLocalizedCorrection_apply]
      simp only [sub_apply, smul_apply]
      abel
    · have hz : eta x = 0 := image_eq_zero_of_notMem_tsupport hx
      have hm : M x = 0 :=
        nativeExteriorLocalizedCorrection_zero K hnu.ne' z₀ hR hRt A hA hreg p₀ eta x hx
      rw [hz, physicalCutoffCommutatorMatrix_zero eta Q x hx, hm]
      simp only [zero_smul, zero_apply]
  simp only [nativeExteriorGraphOutput, add_apply, ContinuousLinearMap.comp_apply,
    nativeCompactCoreToGraph_value, nativeCompactCoreToGraph_output]
  rw [nativeExteriorLocalizedValue_core K hnu z₀ hR hRt p₀ eta hs Bu]
  apply Lp.ext
  filter_upwards [hout,
    Lp.coeFn_add ((nativeExteriorLocalizedSchwartz K hnu.ne' z₀ p₀ eta Bu).toLp 2 volume)
      (nativeExteriorCorrectionValue K hnu z₀ hR hRt A hA hreg p₀ eta (compactCoreToH K z₀ hnu u)),
    (nativeExteriorLocalizedSchwartz K hnu.ne' z₀ p₀ eta Bu).coeFn_toLp 2 volume,
    nativeExteriorCorrectionValue_core_ae K hnu z₀ hR hRt A hA hreg p₀ eta hs u]
    with x ho hadd hv hm
  change realVariableSchwartzOutput a 0 (physicalScalarSchwartzProduct eta f) x = _
  rw [ho, hadd, Pi.add_apply, hv, hm, nativeExteriorLocalizedSchwartz_apply]
  change eta x • nativeCompactCoordinateSchwartz K hnu.ne' z₀ Bu (e x) + M x (f x) =
    eta x • nativeCompactCoordinateSchwartz K hnu.ne' z₀ Bu (e x) +
      M x (nativeCompactCoordinateSchwartz K hnu.ne' z₀ u (e x))
  simp only [f, SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply]

end KnotHolonomy.Dots.Development.FixedConeFamilyBridge
