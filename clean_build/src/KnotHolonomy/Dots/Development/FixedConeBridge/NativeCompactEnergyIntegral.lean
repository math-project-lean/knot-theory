import KnotHolonomy.Dots.Development.FixedConeBridge.NativeCompactEnergyIdentity

/-!
# Native compact energy integration

The scalar gradients and divergences here are the original smooth connection
operators. The global extensions retain the actual tube germs, and all Green
integrals are finite by the unchanged native compact-core hypothesis.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Set Function Filter Topology Manifold MeasureTheory Bundle
open scoped Manifold ContDiff InnerProductSpace Matrix.Norms.Elementwise ENNReal

namespace KnotHolonomy.Dots.Development.FixedConeBridge
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotNormalTwoFrame
open SphereIntegration GaugeGeometry ReferenceConnection ManifoldConnections SingularAnalysis
open SingularAnalysis.FixedCone SingularAnalysis.SU2HilbertTrace SingularAnalysis.SU2OneForm
open KnotHolonomy.Analysis.SU2AngularConnection

def nativeCompactGradient (K : Representative) (nu omega : ℝ) (u : SmoothExtended K) (j : Fin 4) :
    ConeSmoothOneForm K HilbertSU2 :=
  nativeSmoothD0 (hilbertNativeAdjointConnection (𝓡 3) (referenceConnection K omega)
    (referenceConnection_mem_su2 K omega))
    (hilbertNativeAdjointConnection_contMDiff (𝓡 3) (referenceConnection K omega)
      (referenceConnection_mem_su2 K omega) (referenceConnection_contMDiff K omega))
    (nativeExtendedCollarSection K nu u j)

def nativeCompactGradientDivergence (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ : Circle) (omega : ℝ) (u : SmoothExtended K) (j : Fin 4) : ConeSmoothSection K HilbertSU2 :=
  coneSmoothCoordinateDivergence K hnu z₀
    (hilbertNativeAdjointConnection (𝓡 3) (referenceConnection K omega) (referenceConnection_mem_su2 K omega))
    (hilbertNativeAdjointConnection_contMDiff (𝓡 3) (referenceConnection K omega)
      (referenceConnection_mem_su2 K omega) (referenceConnection_contMDiff K omega))
    (nativeCompactGradient K nu omega u j)

def nativeCompactGradientEnergy (K : Representative) (nu : ℝ) (z₀ : Circle) (omega : ℝ)
    (u : SmoothExtended K) (p : Complement K) : ℝ :=
  ∑ j : Fin 4, nativeConeOneFormInner K nu z₀ p
    (nativeCompactGradient K nu omega u j p) (nativeCompactGradient K nu omega u j p)

def nativeCompactGradientPairing (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ : Circle) (omega : ℝ) (u : SmoothExtended K) (p : Complement K) : ℝ :=
  ∑ j : Fin 4, ⟪nativeExtendedCollarSection K nu u j p,
    nativeCompactGradientDivergence K hnu z₀ omega u j p⟫_ℝ

theorem nativeCompactGradient_tube (K : Representative) (nu omega : ℝ) (u : SmoothExtended K)
    (j : Fin 4) (i : Fin 3) {p : Complement K} (hp : p ∈ puncturedTube K)
    (hr : ‖(tubeInverse K p).2‖ ≤ innerRadius K) :
    nativeCompactGradient K nu omega u j p (nativeTubeConeVectorField K nu i p) =
      nativeCompactCollarDerivative K nu omega u i p j := by
  change hilbertNativeAdjointConnection (𝓡 3) (referenceConnection K omega)
    (referenceConnection_mem_su2 K omega) (nativeExtendedCollarSection K nu u j) p
      (nativeTubeConeVectorField K nu i p) =
        nativeCollarDirectionalDerivative K nu (referenceConnection K omega)
          (referenceConnection_mem_su2 K omega) (nativeExtendedCollarSection K nu u j) i p
  unfold nativeCollarDirectionalDerivative
  rw [nativeCollarCoefficientExtension_near K _ hp hr]

theorem nativeCompactGradient_zero (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ : Circle) (omega : ℝ) (u : SmoothExtended K) (j : Fin 4) (p : Complement K)
    (hp : p ∉ tsupport (fieldCoordinates K nu z₀ (smoothNativeField K u))) :
    nativeCompactGradient K nu omega u j p = 0 := by
  exact hilbertNativeConnection_eq_zero_of_eventually_zero K (referenceConnection K omega)
    (referenceConnection_mem_su2 K omega) (nativeExtendedCollarSection_germ_zero K hnu z₀ u j p hp)

/-- Finite global Green energy for the four actual coefficient gradients. -/
theorem nativeCompactGradient_integral (K : Representative) {nu : ℝ} (hnu : 0 < nu)
    (z₀ : Circle) (omega : ℝ) (u : SmoothExtended K)
    (hu : HasCompactSupport (fieldCoordinates K nu z₀ (smoothNativeField K u))) :
    Integrable (nativeCompactGradientEnergy K nu z₀ omega u) (patchedConeMeasure K nu) ∧
    Integrable (nativeCompactGradientPairing K hnu.ne' z₀ omega u) (patchedConeMeasure K nu) ∧
    (∫ p, nativeCompactGradientEnergy K nu z₀ omega u p ∂patchedConeMeasure K nu) =
      -(∫ p, nativeCompactGradientPairing K hnu.ne' z₀ omega u p ∂patchedConeMeasure K nu) := by
  have hj (j : Fin 4) := nativeCompactCoefficient_gradient_energy K hnu z₀ omega u hu j
  have hG (j : Fin 4) : Integrable (fun p => nativeConeOneFormInner K nu z₀ p
      (nativeCompactGradient K nu omega u j p) (nativeCompactGradient K nu omega u j p))
        (patchedConeMeasure K nu) := (hj j).1
  have hH (j : Fin 4) : Integrable (fun p => ⟪nativeExtendedCollarSection K nu u j p,
      nativeCompactGradientDivergence K hnu.ne' z₀ omega u j p⟫_ℝ) (patchedConeMeasure K nu) := (hj j).2.1
  refine ⟨integrable_finsetSum _ (fun j _ => hG j), integrable_finsetSum _ (fun j _ => hH j), ?_⟩
  unfold nativeCompactGradientEnergy nativeCompactGradientPairing
  rw [integral_finsetSum _ (fun j _ => hG j), integral_finsetSum _ (fun j _ => hH j)]
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  exact (hj j).2.2

theorem nativeCompactGradientEnergy_tube (K : Representative) {nu : ℝ} (hnu : 0 < nu)
    (z₀ : Circle) (omega : ℝ) (u : SmoothExtended K) {p : Complement K}
    (hp : p ∈ puncturedTube K) (hr : ‖(tubeInverse K p).2‖ ≤ innerRadius K) :
    nativeCompactGradientEnergy K nu z₀ omega u p =
      ∑ i : Fin 3, ‖nativeCompactCollarDerivative K nu omega u i p‖^2 := by
  unfold nativeCompactGradientEnergy
  simp_rw [nativeConeOneFormInner_tubeFrame K hnu z₀ hp hr,
    nativeCompactGradient_tube K nu omega u _ _ hp hr, real_inner_self_eq_norm_sq]
  rw [Finset.sum_comm]
  simp only [PiLp.norm_sq_eq_of_L2]

/-- A genuine support-localized compact input identifies the global scalar
gradient energy with the squared native directional derivatives everywhere. -/
theorem nativeCompactGradientEnergy_eq_sum (K : Representative) {nu : ℝ} (hnu : 0 < nu)
    (z₀ : Circle) (omega : ℝ) (u : SmoothExtended K)
    (hinner : tsupport (fieldCoordinates K nu z₀ (smoothNativeField K u)) ⊆
      complementTubeBall K (innerRadius K)) (p : Complement K) :
    nativeCompactGradientEnergy K nu z₀ omega u p =
      ∑ i : Fin 3, ‖nativeCompactCollarDerivative K nu omega u i p‖^2 := by
  by_cases hp : p ∈ tsupport (fieldCoordinates K nu z₀ (smoothNativeField K u))
  · have hRt := (innerRadius_lt_outerRadius K).le.trans (outerRadius_lt_tubeRadius K).le
    have hpt := (mem_complementTubeBall_iff K hRt p).mp (hinner hp)
    exact nativeCompactGradientEnergy_tube K hnu z₀ omega u hpt.1 hpt.2.le
  · have hz (j : Fin 4) := nativeCompactGradient_zero K hnu.ne' z₀ omega u j p hp
    have hD (i : Fin 3) := nativeCompactCollarDerivative_eq_zero K hnu.ne' z₀ omega u i p hp
    simp [nativeCompactGradientEnergy, hz, hD, nativeConeOneFormInner]

/-- The actual B-squared pairing is the scalar Laplacian pairing plus the
exact angular covector rotation correction, at the literal native tube point. -/
theorem nativeCompact_pairing_energy_source (K : Representative) {nu : ℝ} (hnu : 0 < nu)
    (z₀ : Circle) (omega : ℝ) (u : SmoothExtended K) (x : nativeTubeSourceOpen K)
    (hx : ‖x.1.2‖ < innerRadius K) :
    let B := nativeConeExtendedHessian K hnu.ne' z₀ (referenceConnection K omega)
      (referenceConnection_mem_su2 K omega) (referenceConnection_contMDiff K omega)
    let C := fun v : SmoothExtended K => fieldCoordinates K nu z₀ (smoothNativeField K v)
    ⟪C u (nativeTubeParam K x), C (B (B u)) (nativeTubeParam K x)⟫_ℝ =
      -nativeCompactGradientPairing K hnu.ne' z₀ omega u (nativeTubeParam K x) +
        ‖nativeCompactCollarAngular K nu omega u (nativeTubeParam K x)‖^2 -
          ‖nativeCompactCollarDerivative K nu omega u 2 (nativeTubeParam K x)‖^2 := by
  dsimp only
  let B := nativeConeExtendedHessian K hnu.ne' z₀ (referenceConnection K omega)
    (referenceConnection_mem_su2 K omega) (referenceConnection_contMDiff K omega)
  let f := nativeExtendedTubeCoefficients K nu u
  let D := nativePolarFourDerivative K nu (referenceConnection K omega) (referenceConnection_mem_su2 K omega)
  let rho := nativeInverseTubeRadius K x
  let L : RealForm := WithLp.toLp 2 (fun j => nativeCompactGradientDivergence K hnu.ne' z₀ omega u j
    (nativeTubeParam K x))
  have hL : L = D (fun y => D f y 0) x 0 + D (fun y => D f y 1) x 1 +
      D (fun y => D f y 2) x 2 + rho • D f x 1 := by
    ext j
    have h := nativeCompactCoefficient_gradient_divergence K hnu z₀ omega u j x hx
    dsimp only at h
    change nativeCompactGradientDivergence K hnu.ne' z₀ omega u j (nativeTubeParam K x) = _
    unfold nativeCompactGradientDivergence nativeCompactGradient
    rw [h]
    simp only [Fin.sum_univ_three]
    rfl
  have hH : nativeCompactGradientPairing K hnu.ne' z₀ omega u (nativeTubeParam K x) =
      ⟪f x, L⟫_ℝ := by
    dsimp only [f]
    rw [← nativeCompactCollarValue_source K nu u x hx]
    rw [PiLp.inner_apply]
    rfl
  have hB2 := nativeExtended_reference_hessian_square K hnu z₀ omega u x hx
  dsimp only at hB2
  have hsplit : nativeExtendedTubeCoefficients K nu (B (B u)) x = -L +
      (-(2 * rho) • nativeAngularRotation (D f x 2) -
        rho^2 • nativeAngularRotation (nativeAngularRotation (f x))) := by
    rw [hB2, hL]
    dsimp only [D, f, rho]
    module
  change ⟪fieldCoordinates K nu z₀ (smoothNativeField K u) (nativeTubeParam K x),
    fieldCoordinates K nu z₀ (smoothNativeField K (B (B u))) (nativeTubeParam K x)⟫_ℝ = _
  rw [nativeExtendedTubeCoefficients_inner K hnu z₀ u (B (B u)) x hx.le, hsplit,
    inner_add_right, inner_neg_right, nativeAngularRotation_energy_correction]
  rw [hH, nativeCompactCollarAngular_source K nu omega u x hx,
    nativeCompactCollarDerivative_source K nu omega u 2 x hx]
  dsimp only [D, f, rho]
  ring

/-- Pointwise globalization uses only the actual support of the original u;
outside it both original value pairings vanish by genuine native locality. -/
theorem nativeCompact_pairing_energy (K : Representative) {nu : ℝ} (hnu : 0 < nu)
    (z₀ : Circle) (omega : ℝ) (u : SmoothExtended K)
    (hinner : tsupport (fieldCoordinates K nu z₀ (smoothNativeField K u)) ⊆
      complementTubeBall K (innerRadius K)) (p : Complement K) :
    let B := nativeConeExtendedHessian K hnu.ne' z₀ (referenceConnection K omega)
      (referenceConnection_mem_su2 K omega) (referenceConnection_contMDiff K omega)
    let C := fun v : SmoothExtended K => fieldCoordinates K nu z₀ (smoothNativeField K v)
    ⟪C u p, C (B (B u)) p⟫_ℝ =
      -nativeCompactGradientPairing K hnu.ne' z₀ omega u p +
        ‖nativeCompactCollarAngular K nu omega u p‖^2 -
          ‖nativeCompactCollarDerivative K nu omega u 2 p‖^2 := by
  by_cases hp : p ∈ tsupport (fieldCoordinates K nu z₀ (smoothNativeField K u))
  · have hRt := (innerRadius_lt_outerRadius K).le.trans (outerRadius_lt_tubeRadius K).le
    have hpt := (mem_complementTubeBall_iff K hRt p).mp (hinner hp)
    have h := nativeCompact_pairing_energy_source K hnu z₀ omega u
      (nativeTubeSourceOfPoint K p hpt.1) hpt.2
    simpa only [nativeTubeParam_sourceOfPoint] using h
  · have hC := image_eq_zero_of_notMem_tsupport hp
    have hS := nativeCompactCollarValue_eq_zero K hnu.ne' z₀ u p hC
    have hs (j : Fin 4) := nativeExtendedCollarSection_eq_zero K hnu.ne' z₀ u j p hC
    dsimp only
    rw [hC, inner_zero_left]
    simp only [nativeCompactGradientPairing, hs, inner_zero_left, Finset.sum_const_zero,
      nativeCompactCollarAngular, hS, map_zero, smul_zero, add_zero, neg_zero, zero_add, sub_self]

end KnotHolonomy.Dots.Development.FixedConeBridge
