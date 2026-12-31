import KnotHolonomy.ProofExecution20261113.OriginalNativeRoundSphereSuppliesItsActualCoulombEnergyEstimate

noncomputable section
open Set MeasureTheory Manifold ENNReal
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Dots.Development.SphereIntegration (E4 sphereSurfaceMeasure)
open OriginalUnitBallDilationPreservesItsActualFormFiberNorms (V)
open OriginalGoodNativeSpheresSupplyTheirActualThreeDimensionalCurvature (frame3 row3 trace3)
open OriginalNativeRoundSphereOneFormHasItsActualBochnerIdentity (IntrinsicOneFormCoefficients sphereNabla)
open OriginalNativeRoundSphereSuppliesItsActualCoulombEnergyEstimate (nativeCurvature nativeNonlinearCurvatureDensity
  nativeH1Energy nativeOneFormL4Mass)
open scoped ENNReal NNReal ContDiff Manifold _root_.Topology
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalPhysicalSpherePullbackHasItsActualNonabelianCurvature

/-- The literal A pullback by p ↦ center + radius • p in the original positive frame. -/
def actualNativePulledOneForm (center : E4) (radius : ℝ) (A : Fin 4 → E4 → V) :
    IntrinsicOneFormCoefficients :=
  fun i p => ∑ k : Fin 4, ((radius • frame3 p i : E4) k) • A k (center + radius • (p : E4))

def ExpectedWholeB2757 : Prop :=
  ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧
  ∀ (center : E4) (r : ℝ) (O : Set E4) (A : Fin 4 → E4 → V)
    (J : Fin 4 → Fin 4 → E4 → V),
    0 < r → IsOpen O → (∀ p : S3, center + r • (p : E4) ∈ O) →
    (∀ k, ContDiffOn ℝ ∞ (A k) O) →
    (∀ p : S3, ∀ i j : Fin 4, J i j (center + r • (p : E4)) =
      fderiv ℝ (A j) (center + r • (p : E4)) (S4StereographicMetric.basis i)) →
    let b := actualNativePulledOneForm center r A
    (∀ i, ContMDiff (𝓡 3) 𝓘(ℝ,V) ∞ (b i)) ∧
    (∀ p i j, nativeCurvature b p i j = row3 center A J r p i j) ∧
    (∀ p, nativeNonlinearCurvatureDensity b p = trace3 center A J r p) ∧
    (nativeOneFormL4Mass b ≤ C * nativeH1Energy b ^ 2) ∧
    ∀ δ : ℝ≥0,
      (∫⁻ p : S3, ENNReal.ofReal (trace3 center A J r p) ∂sphereSurfaceMeasure) ≤
        (576 : ℝ≥0∞) * (δ : ℝ≥0∞) →
      (∀ p : S3, ∑ i : Fin 3, sphereNabla b p i i = 0) →
      nativeOneFormL4Mass b ≤ ε →
      nativeH1Energy b ≤ (2304 : ℝ) * (δ : ℝ)


open _root_.KnotHolonomy.ProofExecution20261113.OriginalNativeRoundSphereOneFormHasItsActualBochnerIdentity
  (X Xd epsAct sphereXd the_same_read_of_any_ambient_extension_is_the_intrinsic_tangent_jet
    the_same_native_X_is_its_actual_positive_frame the_same_native_frame_has_its_actual_lie_bracket)
open _root_.KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (bracket curvatureRow)
open _root_.KnotHolonomy.ProofExecution20261113.OriginalGoodNativeSpheresSupplyTheirActualThreeDimensionalCurvature (originalF)
open _root_.KnotHolonomy.ProofExecution20261113.OriginalNativeRoundSphereSuppliesItsActualCoulombEnergyEstimate
  (the_same_native_smooth_small_coulomb_branch_has_its_actual_curvature_energy_estimate)
open private map_eps eps_skew from
  KnotHolonomy.ProofExecution20261113.OriginalNativeRoundSphereOneFormHasItsActualBochnerIdentity
open private evaluateCurvature from
  KnotHolonomy.ProofExecution20261113.OriginalNativeRadialCurvatureSuppliesItsActualTangentTrace
open private native_integrable_of_continuous native_curvatureDensity_continuous from
  KnotHolonomy.ProofExecution20261113.OriginalNativeRoundSphereSuppliesItsActualCoulombEnergyEstimate

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

private def physicalForm (A : Fin 4 → E4 → V) (x : E4) : E4 →L[ℝ] V :=
  ∑ k : Fin 4, (EuclideanSpace.proj k).smulRight (A k x)

private theorem physicalForm_apply (A : Fin 4 → E4 → V) (x v : E4) :
    physicalForm A x v = ∑ k : Fin 4, v k • A k x := by
  simp only [physicalForm, _root_.sum_apply, ContinuousLinearMap.smulRight_apply]
  rfl

private theorem physicalForm_on_basis (A : Fin 4 → E4 → V) (x : E4) (j : Fin 4) :
    physicalForm A x (S4StereographicMetric.basis j) = A j x := by
  rw [physicalForm_apply]
  simp [S4StereographicMetric.basis]

private theorem physicalForm_smooth (A : Fin 4 → E4 → V) (O : Set E4)
    (hA : ∀ i, ContDiffOn ℝ ∞ (A i) O) :
    ContDiffOn ℝ ∞ (physicalForm A) O := by
  unfold physicalForm
  exact ContDiffOn.sum fun i _ => contDiffOn_const.smulRight (hA i)

private theorem physical_basis_expansion (v : E4) :
    ∑ i : Fin 4, v i • S4StereographicMetric.basis i = v := by
  simpa only [OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr,
    OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply, S4StereographicMetric.basis]
    using (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.sum_repr v

private theorem physical_bilinear_read (B : E4 →ₗ[ℝ] E4 →ₗ[ℝ] V) (u w : E4) :
    B u w = ∑ k : Fin 4, ∑ l : Fin 4,
      (u k * w l) • B (S4StereographicMetric.basis k) (S4StereographicMetric.basis l) := by
  conv_lhs => rw [← physical_basis_expansion u, ← physical_basis_expansion w]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
    Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [mul_comm]

private def ambientPullExtension (center : E4) (r : ℝ) (A : Fin 4 → E4 → V)
    (j : Fin 3) (y : E4) : V :=
  physicalForm A (center + r • y) (r • X j y)

private theorem ambientPullExtension_restrict (center : E4) (r : ℝ) (A : Fin 4 → E4 → V)
    (j : Fin 3) (p : S3) :
    ambientPullExtension center r A j p = actualNativePulledOneForm center r A j p := by
  unfold ambientPullExtension actualNativePulledOneForm
  rw [the_same_native_X_is_its_actual_positive_frame p j]
  exact physicalForm_apply A _ _

private theorem same_pullback_tangent_read (center : E4) (r : ℝ) (O : Set E4)
    (A : Fin 4 → E4 → V) (hO : IsOpen O) (hA : ∀ k, ContDiffOn ℝ ∞ (A k) O)
    (p : S3) (hp : center + r • (p : E4) ∈ O) (i j : Fin 3) :
    sphereXd i (actualNativePulledOneForm center r A j) p =
      (fderiv ℝ (physicalForm A) (center + r • (p : E4)) (r • X i p)) (r • X j p) +
        physicalForm A (center + r • (p : E4)) (r • X j (X i p)) := by
  let x := center + r • (p : E4)
  let T : E4 →L[ℝ] E4 := r • ContinuousLinearMap.id ℝ E4
  let W : E4 →L[ℝ] E4 := r • X j
  let L := fun y : E4 => physicalForm A (center + r • y)
  have hT : HasFDerivAt (fun y : E4 => center + r • y) T (p : E4) := by
    change HasFDerivAt (fun y : E4 => center + T y) T (p : E4)
    exact T.hasFDerivAt.const_add center
  have hd : DifferentiableAt ℝ (physicalForm A) x :=
    ((physicalForm_smooth A O hA).differentiableOn (by simp) x hp).differentiableAt
      (hO.mem_nhds hp)
  have hL : HasFDerivAt L ((fderiv ℝ (physicalForm A) x).comp T) (p : E4) := by
    change HasFDerivAt ((physicalForm A) ∘ (fun y : E4 => center + r • y))
      ((fderiv ℝ (physicalForm A) (center + r • (p : E4))).comp T) (p : E4)
    have houter : HasFDerivAt (physicalForm A)
        (fderiv ℝ (physicalForm A) (center + r • (p : E4))) (center + r • (p : E4)) :=
      hd.hasFDerivAt
    exact HasFDerivAt.comp (f := fun y : E4 => center + r • y) (g := physicalForm A)
        (f' := T) (g' := fderiv ℝ (physicalForm A) (center + r • (p : E4)))
        (p : E4) houter hT
  have hW : DifferentiableAt ℝ W (p : E4) := W.differentiableAt
  have hExt : DifferentiableAt ℝ (ambientPullExtension center r A j) (p : E4) := by
    change DifferentiableAt ℝ (fun y => L y (W y)) (p : E4)
    exact hL.differentiableAt.clm_apply hW
  rw [← the_same_read_of_any_ambient_extension_is_the_intrinsic_tangent_jet i p hExt
    (ambientPullExtension_restrict center r A j)]
  change fderiv ℝ (fun y => L y (W y)) (p : E4) (X i p) = _
  rw [fderiv_clm_apply hL.differentiableAt hW, hL.fderiv, W.fderiv]
  simp [T, W, L, x, add_comm]

private theorem physicalForm_jet_basis (A : Fin 4 → E4 → V) (O : Set E4)
    (hO : IsOpen O) (hA : ∀ k, ContDiffOn ℝ ∞ (A k) O) (x : E4) (hx : x ∈ O)
    (i j : Fin 4) :
    fderiv ℝ (physicalForm A) x (S4StereographicMetric.basis i) (S4StereographicMetric.basis j) =
      fderiv ℝ (A j) x (S4StereographicMetric.basis i) := by
  have hd := ((physicalForm_smooth A O hA).differentiableOn (by simp) x hx).differentiableAt
    (hO.mem_nhds hx)
  have h : fderiv ℝ (fun y : E4 => physicalForm A y (S4StereographicMetric.basis j))
      x (S4StereographicMetric.basis i) =
        fderiv ℝ (physicalForm A) x (S4StereographicMetric.basis i) (S4StereographicMetric.basis j) := by
    rw [fderiv_clm_apply hd (differentiableAt_const (S4StereographicMetric.basis j))]
    simp
  rw [funext (fun y : E4 => physicalForm_on_basis A y j)] at h
  exact h.symm

private theorem physical_nabla_skew (center : E4) (r : ℝ) (O : Set E4)
    (A : Fin 4 → E4 → V) (hO : IsOpen O) (hA : ∀ k, ContDiffOn ℝ ∞ (A k) O)
    (p : S3) (hp : center + r • (p : E4) ∈ O) (i j : Fin 3) :
    let b := actualNativePulledOneForm center r A
    let x := center + r • (p : E4)
    sphereNabla b p i j - sphereNabla b p j i =
      (fderiv ℝ (physicalForm A) x (r • X i p)) (r • X j p) -
        (fderiv ℝ (physicalForm A) x (r • X j p)) (r • X i p) := by
  dsimp only
  let x := center + r • (p : E4)
  let L := (r : ℝ) • physicalForm A x
  let b := actualNativePulledOneForm center r A
  have hb (k : Fin 3) : L (X k p) = b k p := by
    change r • physicalForm A x (X k p) = b k p
    rw [← map_smul]
    exact ambientPullExtension_restrict center r A k p
  have hB :
      physicalForm A x (r • X j (X i p)) - physicalForm A x (r • X i (X j p)) =
        (2 : ℝ) • epsAct (fun k => b k p) i j := by
    rw [map_smul, map_smul]
    change L (X j (X i p)) - L (X i (X j p)) =
      (2 : ℝ) • epsAct (fun k => b k p) i j
    rw [← map_sub, the_same_native_frame_has_its_actual_lie_bracket i j (p : E4), map_smul]
    change (2 : ℝ) • L.toLinearMap (epsAct (fun k => X k p) i j) = _
    rw [map_eps]
    simp only [ContinuousLinearMap.coe_coe, hb]
  unfold sphereNabla
  rw [same_pullback_tangent_read center r O A hO hA p hp i j,
    same_pullback_tangent_read center r O A hO hA p hp j i]
  change _ + physicalForm A x (r • X j (X i p)) - epsAct (fun k => b k p) i j -
    (_ + physicalForm A x (r • X i (X j p)) - epsAct (fun k => b k p) j i) = _
  rw [eps_skew _ i j, ← sub_add_cancel (physicalForm A x (r • X j (X i p)))
    (physicalForm A x (r • X i (X j p))), hB, two_smul]
  abel

private theorem physical_curvature_row (center : E4) (r : ℝ) (O : Set E4)
    (A : Fin 4 → E4 → V) (J : Fin 4 → Fin 4 → E4 → V)
    (hO : IsOpen O) (hA : ∀ k, ContDiffOn ℝ ∞ (A k) O) (p : S3)
    (hp : center + r • (p : E4) ∈ O)
    (hJ : ∀ i j : Fin 4, J i j (center + r • (p : E4)) =
      fderiv ℝ (A j) (center + r • (p : E4)) (S4StereographicMetric.basis i))
    (i j : Fin 3) :
    nativeCurvature (actualNativePulledOneForm center r A) p i j =
      row3 center A J r p i j := by
  let x := center + r • (p : E4)
  let F := physicalForm A x
  let D := fderiv ℝ (physicalForm A) x
  let u := r • X i p
  let w := r • X j p
  have hi : actualNativePulledOneForm center r A i p = F u :=
    (ambientPullExtension_restrict center r A i p).symm
  have hj : actualNativePulledOneForm center r A j p = F w :=
    (ambientPullExtension_restrict center r A j p).symm
  rw [nativeCurvature, physical_nabla_skew center r O A hO hA p hp i j, hi, hj]
  let K : E4 →ₗ[ℝ] E4 →ₗ[ℝ] V :=
    LinearMap.mk₂ ℝ (fun u w => D u w - D w u + bracket (F u) (F w))
      (by intro a b z; simp only [map_add, _root_.add_apply]; abel)
      (by intro t a z; simp only [map_smul, _root_.smul_apply,
        smul_sub, smul_add])
      (by intro z a b; simp only [map_add, _root_.add_apply]; abel)
      (by intro z t a; simp only [map_smul, _root_.smul_apply,
        smul_sub, smul_add])
  change K u w = _
  rw [physical_bilinear_read]
  unfold row3 evaluateCurvature originalF
  change _ = ∑ k : Fin 4, ∑ l : Fin 4,
    ((r • frame3 p i : E4) k * (r • frame3 p j : E4) l) •
      curvatureRow (fun z => A z x) (fun a b => J a b x) k l
  have hu : u = r • frame3 p i := by simp [u, the_same_native_X_is_its_actual_positive_frame]
  have hw : w = r • frame3 p j := by simp [w, the_same_native_X_is_its_actual_positive_frame]
  rw [hu, hw]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  congr 1
  change D (S4StereographicMetric.basis k) (S4StereographicMetric.basis l) -
      D (S4StereographicMetric.basis l) (S4StereographicMetric.basis k) +
      bracket (F (S4StereographicMetric.basis k)) (F (S4StereographicMetric.basis l)) = _
  have hJx (a b : Fin 4) :
      J a b x = fderiv ℝ (A b) x (S4StereographicMetric.basis a) := hJ a b
  simp only [F, physicalForm_on_basis, D, physicalForm_jet_basis A O hO hA x hp, curvatureRow]
  rw [hJx k l, hJx l k]

theorem the_same_physical_sphere_pullback_has_its_actual_nonabelian_curvature_and_energy_rhs : ExpectedWholeB2757 := by
  obtain ⟨C, ε, hC, hε, hEnergy⟩ :=
    the_same_native_smooth_small_coulomb_branch_has_its_actual_curvature_energy_estimate
  refine ⟨C, ε, hC, hε, ?_⟩
  intro center r O A J hr hO hSphere hA hJ b
  have hb (i : Fin 3) : ContMDiff (𝓡 3) 𝓘(ℝ,V) ∞ (b i) := by
    let W := (fun y : E4 => center + r • y) ⁻¹' O
    have hScale : ContDiff ℝ ∞ (fun y : E4 => r • y) := contDiff_id.const_smul r
    have hCenter : ContDiff ℝ ∞ (fun _ : E4 => center) := contDiff_const
    have hMap : ContDiff ℝ ∞ (fun y : E4 => center + r • y) := hCenter.add hScale
    have hForm : ContDiffOn ℝ ∞ (fun y : E4 => physicalForm A (center + r • y)) W :=
      (physicalForm_smooth A O hA).comp hMap.contDiffOn (fun _ hy => hy)
    have hVec : ContDiff ℝ ∞ (fun y : E4 => r • X i y) := (X i).contDiff.const_smul r
    have hExt : ContDiffOn ℝ ∞ (ambientPullExtension center r A i) W :=
      hForm.clm_apply hVec.contDiffOn
    have hPull : ContMDiff (𝓡 3) 𝓘(ℝ,V) ∞ (fun p : S3 => ambientPullExtension center r A i p) := by
      let : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨by simp [E4]⟩
      rw [← contMDiffOn_univ]
      exact hExt.contMDiffOn.comp contMDiff_coe_sphere.contMDiffOn (fun p _ => hSphere p)
    rw [show (b i) = (fun p : S3 => ambientPullExtension center r A i p) from
      funext (fun p => (ambientPullExtension_restrict center r A i p).symm)]
    exact hPull
  have hRows (p : S3) (i j : Fin 3) :
      nativeCurvature b p i j = row3 center A J r p i j :=
    physical_curvature_row center r O A J hO hA p (hSphere p) (hJ p) i j
  have hDensity (p : S3) : nativeNonlinearCurvatureDensity b p = trace3 center A J r p := by
    simp only [nativeNonlinearCurvatureDensity, trace3, hRows]
  have hBound := hEnergy b hb
  refine ⟨hb, hRows, hDensity, hBound.1, ?_⟩
  intro δ hPhysical hCo hSmall
  have hi := native_integrable_of_continuous (native_curvatureDensity_continuous b hb)
  have hPos (p : S3) : 0 ≤ nativeNonlinearCurvatureDensity b p := by
    unfold nativeNonlinearCurvatureDensity
    positivity
  have hNormEq (p : S3) : ‖nativeNonlinearCurvatureDensity b p‖ =
      nativeNonlinearCurvatureDensity b p := Real.norm_of_nonneg (hPos p)
  have hOf :
      ENNReal.ofReal (∫ p : S3, nativeNonlinearCurvatureDensity b p ∂sphereSurfaceMeasure) =
        ∫⁻ p : S3, ENNReal.ofReal (nativeNonlinearCurvatureDensity b p) ∂sphereSurfaceMeasure := by
    simpa only [← ofReal_norm, hNormEq] using ofReal_integral_norm_eq_lintegral_enorm hi
  have hCast : ENNReal.ofReal ((576 : ℝ) * (δ : ℝ)) = (576 : ℝ≥0∞) * (δ : ℝ≥0∞) := by
    rw [ENNReal.ofReal_mul (by norm_num)]
    norm_num
  have hActualIntegral : (∫ p : S3, nativeNonlinearCurvatureDensity b p ∂sphereSurfaceMeasure) ≤
      (576 : ℝ) * (δ : ℝ) := by
    apply (ENNReal.ofReal_le_ofReal_iff (by positivity :
      0 ≤ (576 : ℝ) * (δ : ℝ))).mp
    have hIntegral :
        (∫⁻ p : S3, ENNReal.ofReal (nativeNonlinearCurvatureDensity b p) ∂sphereSurfaceMeasure) =
          ∫⁻ p : S3, ENNReal.ofReal (trace3 center A J r p) ∂sphereSurfaceMeasure :=
      lintegral_congr (fun p => congrArg ENNReal.ofReal (hDensity p))
    rwa [hOf, hCast, hIntegral]
  have hCoulomb := hBound.2 hCo hSmall
  calc
    _ ≤ 4 * (∫ p : S3, nativeNonlinearCurvatureDensity b p ∂sphereSurfaceMeasure) := hCoulomb
    _ ≤ 4 * (576 * (δ : ℝ)) := mul_le_mul_of_nonneg_left hActualIntegral (by norm_num)
    _ = _ := by ring


/-- The threshold belongs to the very same first B2749 smooth branch selected in the proof. -/
noncomputable def nativePullbackCoulombThreshold : ℝ :=
  Classical.choose (Classical.choose_spec the_same_physical_sphere_pullback_has_its_actual_nonabelian_curvature_and_energy_rhs)

theorem actual_native_pullback_coulomb_threshold_positive : 0 < nativePullbackCoulombThreshold :=
  (Classical.choose_spec (Classical.choose_spec the_same_physical_sphere_pullback_has_its_actual_nonabelian_curvature_and_energy_rhs)).2.1

theorem the_same_selected_physical_trace_supplies_its_actual_native_h1
    (center : E4) (r : ℝ) (O : Set E4) (A : Fin 4 → E4 → V)
    (J : Fin 4 → Fin 4 → E4 → V) (hr : 0 < r) (hO : IsOpen O)
    (hSphere : ∀ p : S3, center + r • (p : E4) ∈ O)
    (hA : ∀ k, ContDiffOn ℝ ∞ (A k) O)
    (hJ : ∀ p : S3, ∀ i j : Fin 4, J i j (center + r • (p : E4)) =
      fderiv ℝ (A j) (center + r • (p : E4)) (S4StereographicMetric.basis i))
    (δ : ℝ≥0)
    (hTrace : (∫⁻ p : S3, ENNReal.ofReal (trace3 center A J r p) ∂sphereSurfaceMeasure) ≤
      (576 : ℝ≥0∞) * (δ : ℝ≥0∞))
    (hCo : ∀ p : S3, ∑ i : Fin 3, sphereNabla (actualNativePulledOneForm center r A) p i i = 0)
    (hSmall : nativeOneFormL4Mass (actualNativePulledOneForm center r A) ≤ nativePullbackCoulombThreshold) :
    nativeH1Energy (actualNativePulledOneForm center r A) ≤ (2304 : ℝ) * (δ : ℝ) := by
  have h := (Classical.choose_spec (Classical.choose_spec
    the_same_physical_sphere_pullback_has_its_actual_nonabelian_curvature_and_energy_rhs)).2.2 center r O A J hr hO hSphere hA hJ
  exact h.2.2.2.2 δ hTrace hCo hSmall

end KnotHolonomy.ProofExecution20261113.OriginalPhysicalSpherePullbackHasItsActualNonabelianCurvature
