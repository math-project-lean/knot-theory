import KnotHolonomy.ProofExecution20261113.OriginalDenseBoundaryCatalogueRealizesItsNativeAffinePerturbedFunctional
import KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyGradientHasItsActualGaugeCovariance
import KnotHolonomy.ProofExecution20261113.OriginalBoundaryCompactTestsHaveTheirActualFirstPhysicalVariation
import KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyL1GradientsHaveTheirActualMixedHessian

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 700000

open Set Filter Bundle Manifold MeasureTheory
open scoped Topology Manifold ContDiff BigOperators Matrix Matrix.Norms.Elementwise InnerProductSpace
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development
open BoundaryTransport FixedConeBridge GaugeGeometry HolonomyPerturbation ManifoldConnections
open SphereIntegration ReferenceConnection SingularAnalysis SingularAnalysis.FixedCone SU2HilbertTrace
open KnotHolonomy.Family.KnotComplement KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013
open BoundaryOrbifoldSobolev CobordismPerturbations FloerPerturbations FloerCriticalContracts
open FloerGeometricContracts
open KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement (act Gauge)
open KnotHolonomy.ProofExecution20261113.OriginalBoundaryCompactTestsHaveTheirActualFirstPhysicalVariation
open KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyL1GradientsHaveTheirActualMixedHessian
open KnotHolonomy.ProofExecution20261113.OriginalBoundaryDenseCatalogueHasItsActualDominatingWeightedSeries
open KnotHolonomy.ProofExecution20261113.OriginalDenseBoundaryCatalogueRealizesItsNativeAffinePerturbedFunctional

namespace KnotHolonomy.ProofExecution20261113.OriginalBoundaryCompactVariationsHaveTheirActualGaugeRieszIsometry

attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
attribute [local instance] LieRing.ofAssociativeRing

open private adjointDirection adjointDirection_apply adjointDirection_inv_cancel
  adjoint_test_support act_affineLine tracePairing_adjoint from
  KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyGradientHasItsActualGaugeCovariance
open private nativeMatrixConnection native_tracePairing physicalZeroJet_core from
  KnotHolonomy.ProofExecution20261113.OriginalBoundarySmoothGradientAgreesWithItsActualHilbertGradient
open private compactCoreZero actual_compact_core_reads_matrix dense_original_compact_inclusion from
  KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyL1GradientsHaveTheirActualMixedHessian

/-- Only the original smooth compact variation is conjugated, not the base affine connection. -/
def originalCompactGaugeDirection {K : Representative} (ν : ℕ) (g : SmoothGauge K)
    (W : NativeCompactDirection K ν) : NativeCompactDirection K ν :=
  ⟨adjointDirection g W.1, by
    change IsCompact (tsupport (testNormSquare ν (adjointDirection g W.1)))
    rw [adjoint_test_support]
    exact W.2⟩

theorem originalCompactGaugeDirection_reads_same_matrix {K : Representative}
    (ν : ℕ) (g : SmoothGauge K) (W : NativeCompactDirection K ν)
    (x : Complement K) (u : TangentSpace (𝓡 3) x) :
    (originalCompactGaugeDirection ν g W).1.val x u =
      (g.val x : Matrix2) * W.1.val x u * ((g.val x)⁻¹ : SU2) :=
  adjointDirection_apply g W.1 x u

theorem originalCompactGaugeDirection_native_support {K : Representative}
    (ν : ℕ) (g : SmoothGauge K) (W : NativeCompactDirection K ν) :
    tsupport (testNormSquare ν (originalCompactGaugeDirection ν g W).1) =
      tsupport (testNormSquare ν W.1) :=
  adjoint_test_support ν g W.1

theorem originalCompactGaugeDirection_native_inverse {K : Representative}
    (ν : ℕ) (g : SmoothGauge K) (W : NativeCompactDirection K ν) :
    originalCompactGaugeDirection ν g (originalCompactGaugeDirection ν (Gauge.inv g) W) = W :=
  Subtype.ext (adjointDirection_inv_cancel g W.1)

theorem originalCompactGaugeDirection_native_affine {K : Representative}
    (ν : ℕ) (g : SmoothGauge K) (A : SmoothConnection K) (W : NativeCompactDirection K ν)
    (t : ℝ) :
    act g (affineLine A W.1 t) =
      affineLine (act g A) (originalCompactGaugeDirection ν g W).1 t :=
  act_affineLine g A W.1 t

abbrev OriginalCompactGaugeTangent (K : Representative) (ν ell : ℕ)
    (hν : 0 < (ν : ℝ)) (R : SmoothConnection K) :=
  L2Tangent K ν ell hν.ne' R 0

/-- The exact physical compact readout in the already proved original order-zero closure. -/
def originalCompactGaugeTestVector {K : Representative} (ν ell : ℕ)
    (hν : 0 < (ν : ℝ)) (R : SmoothConnection K) (W : NativeCompactDirection K ν) :
    OriginalCompactGaugeTangent K ν ell hν R := by
  refine ⟨actualCompactNativeL2Readout ν ell hν.ne' R W, ?_⟩
  change actualCompactNativeL2Readout ν ell hν.ne' R W ∈ l2TangentSubmodule K ν ell hν.ne' R 0
  rw [← actual_compact_test_closure_is_same_original_physical_tangent_zero ν ell hν.ne' R]
  exact Submodule.le_topologicalClosure _ ⟨W,rfl⟩

theorem original_compact_gauge_pair_is_its_actual_physical_trace {K : Representative}
    (ν ell : ℕ) (hν : 0 < (ν : ℝ)) (R R' : SmoothConnection K)
    (W Z : NativeCompactDirection K ν) :
    ⟪actualCompactNativeL2Readout ν ell hν.ne' R W,
      actualCompactNativeL2Readout ν ell hν.ne' R' Z⟫_ℝ =
      ∫ x, tracePairingDensity ν W.1 Z.1 x ∂patchedConeMeasure K (ν : ℝ) := by
  let a := compactCoreZero ν ell hν.ne' R W
  let b := compactCoreZero ν ell hν.ne' R' Z
  have hA : nativeMatrixConnection a.val = W.1 := by
    apply Subtype.ext
    funext p
    apply ContinuousLinearMap.ext
    intro u
    exact actual_compact_core_reads_matrix ν ell hν.ne' R W p u
  unfold actualCompactNativeL2Readout
  rw [physicalZeroJet_core, physicalZeroJet_core, toH_inner K hν.ne']
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x =>
    (native_tracePairing hν.ne' a.val b.val Z.1
      (actual_compact_core_reads_matrix ν ell hν.ne' R' Z) x).trans
      (congrArg (fun A : SmoothConnection K => tracePairingDensity ν A Z.1 x) hA)

theorem original_compact_gauge_preserves_its_physical_inner {K : Representative}
    (ν ell : ℕ) (hν : 0 < (ν : ℝ)) (R R' : SmoothConnection K) (g : SmoothGauge K)
    (W Z : NativeCompactDirection K ν) :
    ⟪actualCompactNativeL2Readout ν ell hν.ne' R' (originalCompactGaugeDirection ν g W),
      actualCompactNativeL2Readout ν ell hν.ne' R' (originalCompactGaugeDirection ν g Z)⟫_ℝ =
    ⟪actualCompactNativeL2Readout ν ell hν.ne' R W,
      actualCompactNativeL2Readout ν ell hν.ne' R Z⟫_ℝ := by
  rw [original_compact_gauge_pair_is_its_actual_physical_trace ν ell hν R' R'
        (originalCompactGaugeDirection ν g W) (originalCompactGaugeDirection ν g Z),
      original_compact_gauge_pair_is_its_actual_physical_trace ν ell hν R R W Z]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => tracePairing_adjoint ν g W.1 Z.1 x

#print axioms original_compact_gauge_preserves_its_physical_inner

universe u

private theorem native_inner_matrix_dist_zero {E : Type u} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (u v : E)
    (h₁ : ⟪u,u⟫_ℝ = ⟪u,v⟫_ℝ) (h₂ : ⟪v,u⟫_ℝ = ⟪v,v⟫_ℝ) : u = v := by
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  simp only [inner_sub_left, inner_sub_right, h₁, h₂, sub_self]

private theorem surjective_real_inner_preserver_is_linear_isometry
    {E F : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (f : E → F)
    (h : ∀ x y, ⟪f x,f y⟫_ℝ = ⟪x,y⟫_ℝ) (hs : Function.Surjective f) :
    ∃ L : E ≃ₗᵢ[ℝ] F, ∀ x, L x = f x := by
  have hi : Function.Injective f := by
    intro x y hxy
    apply ext_inner_right ℝ
    intro z
    rw [← h x z, ← h y z, hxy]
  let l : E →ₗ[ℝ] F :=
    { toFun := f
      map_add' := by
        intro x y
        apply ext_inner_right ℝ
        intro z
        obtain ⟨w,rfl⟩ := hs z
        simp only [inner_add_left, h]
      map_smul' := by
        intro c x
        apply ext_inner_right ℝ
        intro z
        obtain ⟨w,rfl⟩ := hs z
        simp only [RingHom.id_apply, real_inner_smul_left, h] }
  let L : E ≃ₗ[ℝ] F := LinearEquiv.ofBijective l ⟨hi,hs⟩
  have hN (x : E) : ‖L x‖ = ‖x‖ := by
    change ‖f x‖ = ‖x‖
    exact (Real.sqrt_sq (norm_nonneg (f x))).symm.trans
      ((congrArg Real.sqrt (((real_inner_self_eq_norm_sq (f x)).symm.trans
        (h x x)).trans (real_inner_self_eq_norm_sq x))).trans (Real.sqrt_sq (norm_nonneg x)))
  exact ⟨{ toLinearEquiv := L, norm_map' := hN }, fun x => rfl⟩

def OriginalCompactGaugeIsometryReads {K : Representative}
    (ν ell : ℕ) (hν : 0 < (ν : ℝ)) (R : SmoothConnection K) (g : SmoothGauge K)
    (Φ : OriginalCompactGaugeTangent K ν ell hν R ≃ₗᵢ[ℝ]
      OriginalCompactGaugeTangent K ν ell hν (act g R)) : Prop :=
  (∀ W : NativeCompactDirection K ν,
    Φ (originalCompactGaugeTestVector ν ell hν R W) =
      originalCompactGaugeTestVector ν ell hν (act g R) (originalCompactGaugeDirection ν g W)) ∧
  ∀ Z : NativeCompactDirection K ν,
    Φ.symm (originalCompactGaugeTestVector ν ell hν (act g R) Z) =
      originalCompactGaugeTestVector ν ell hν R (originalCompactGaugeDirection ν (Gauge.inv g) Z)

/-- The physical adjoint has the actual inverse on the compact dense sets and on their exact
order-zero completions; no assertion that either space is the entire ambient L². -/
theorem the_original_compact_adjoint_has_its_actual_L2_isometry {K : Representative}
    (ν ell : ℕ) (hν : 0 < (ν : ℝ)) (R : SmoothConnection K) (g : SmoothGauge K) :
    ∃ Φ : OriginalCompactGaugeTangent K ν ell hν R ≃ₗᵢ[ℝ]
      OriginalCompactGaugeTangent K ν ell hν (act g R),
      OriginalCompactGaugeIsometryReads ν ell hν R g Φ := by
  classical
  let R' : SmoothConnection K := act g R
  let e := actualCompactNativeL2Readout ν ell hν.ne' R
  let e' := actualCompactNativeL2Readout ν ell hν.ne' R'
  let S := actualCompactNativeTestSubmodule ν ell hν.ne' R
  let S' := actualCompactNativeTestSubmodule ν ell hν.ne' R'
  let U := l2TangentSubmodule K ν ell hν.ne' R 0
  let U' := l2TangentSubmodule K ν ell hν.ne' R' 0
  have hd : S.topologicalClosure = U :=
    actual_compact_test_closure_is_same_original_physical_tangent_zero ν ell hν.ne' R
  have hd' : S'.topologicalClosure = U' :=
    actual_compact_test_closure_is_same_original_physical_tangent_zero ν ell hν.ne' R'
  have hSub : S ≤ U := hd ▸ Submodule.le_topologicalClosure S
  have hSub' : S' ≤ U' := hd' ▸ Submodule.le_topologicalClosure S'
  let emb : S →ₗ[ℝ] U := Submodule.inclusion hSub
  let emb' : S' →ₗ[ℝ] U' := Submodule.inclusion hSub'
  have hDense : DenseRange emb := dense_original_compact_inclusion ν ell hν.ne' R hSub
  have hDense' : DenseRange emb' := dense_original_compact_inclusion ν ell hν.ne' R' hSub'
  letI : CompleteSpace U :=
    (show IsClosed (U : Set (FixedCone.H K (ν : ℝ))) from isClosed_closure).completeSpace_coe
  letI : CompleteSpace U' :=
    (show IsClosed (U' : Set (FixedCone.H K (ν : ℝ))) from isClosed_closure).completeSpace_coe
  let p (W : NativeCompactDirection K ν) : S := ⟨e W,⟨W,rfl⟩⟩
  let p' (W : NativeCompactDirection K ν) : S' := ⟨e' W,⟨W,rfl⟩⟩
  let get (x : S) : NativeCompactDirection K ν := Classical.choose x.property
  have hGet (x : S) : e (get x) = x.val := Classical.choose_spec x.property
  let ad := originalCompactGaugeDirection ν g
  let f (x : S) : S' := p' (ad (get x))
  have hPair (W Z : NativeCompactDirection K ν) :
      ⟪e' (ad W),e' (ad Z)⟫_ℝ = ⟪e W,e Z⟫_ℝ :=
    original_compact_gauge_preserves_its_physical_inner ν ell hν R R' g W Z
  have hf (x y : S) : ⟪f x,f y⟫_ℝ = ⟪x,y⟫_ℝ := by
    change ⟪e' (ad (get x)),e' (ad (get y))⟫_ℝ = ⟪x.val,y.val⟫_ℝ
    rw [hPair,hGet,hGet]
  have hW (W : NativeCompactDirection K ν) : f (p W) = p' (ad W) := by
    let X := get (p W)
    have hX : e X = e W := hGet (p W)
    apply Subtype.ext
    change e' (ad X) = e' (ad W)
    apply native_inner_matrix_dist_zero
    · rw [hPair,hPair,hX]
    · rw [hPair,hPair,hX]
  have hSurj : Function.Surjective f := by
    intro y
    obtain ⟨W,hWy⟩ := y.property
    refine ⟨p (originalCompactGaugeDirection ν (Gauge.inv g) W),?_⟩
    rw [hW]
    change p' (originalCompactGaugeDirection ν g
      (originalCompactGaugeDirection ν (Gauge.inv g) W)) = y
    rw [originalCompactGaugeDirection_native_inverse]
    exact Subtype.ext hWy
  obtain ⟨L,hL⟩ := surjective_real_inner_preserver_is_linear_isometry f hf hSurj
  have hNorm (x : S) : ‖emb' (L x)‖ = ‖emb x‖ := L.norm_map x
  let Φ := L.toLinearEquiv.extendOfIsometry emb emb' hDense hDense' hNorm
  have hForward (W : NativeCompactDirection K ν) :
      Φ (originalCompactGaugeTestVector ν ell hν R W) =
        originalCompactGaugeTestVector ν ell hν R' (ad W) := by
    change Φ (emb (p W)) = emb' (p' (ad W))
    change (L.toLinearEquiv.extendOfIsometry emb emb' hDense hDense' hNorm) (emb (p W)) = _
    rw [LinearEquiv.extendOfIsometry_eq]
    exact congrArg emb' ((hL (p W)).trans (hW W))
  refine ⟨Φ,hForward,?_⟩
  intro Z
  apply Φ.injective
  rw [Φ.apply_symm_apply,hForward]
  change originalCompactGaugeTestVector ν ell hν R' Z =
    originalCompactGaugeTestVector ν ell hν R'
      (originalCompactGaugeDirection ν g (originalCompactGaugeDirection ν (Gauge.inv g) Z))
  rw [originalCompactGaugeDirection_native_inverse]

#print axioms the_original_compact_adjoint_has_its_actual_L2_isometry

theorem the_same_original_fixed_Q_compact_rate_is_gauge_covariant {K : Representative}
    (ν : ℕ) (Q : WeightedFamily K) (hBudget : ActualOriginalCompactFirstBudget ν Q)
    (hFour : ActualOriginalWeightedSeriesFirstFour Q)
    (q : Perturbation) (A : SmoothConnection K) (g : SmoothGauge K)
    (W : NativeCompactDirection K ν) (t : ℝ) :
    originalSignedCompactFirstRate Q q (act g A) (originalCompactGaugeDirection ν g W).1 t =
    originalSignedCompactFirstRate Q q A W.1 t := by
  let W' := originalCompactGaugeDirection ν g W
  have h₀ := (original_fixed_family_has_its_actual_compact_test_first_series_derivative
    ν Q hBudget q A W.1 W.2 t).1
  have h₁ := (original_fixed_family_has_its_actual_compact_test_first_series_derivative
    ν Q hBudget q (act g A) W'.1 W'.2 t).1
  have hf : (fun u : ℝ => seriesValue Q q (affineLine (act g A) W'.1 u)) =
      fun u : ℝ => seriesValue Q q (affineLine A W.1 u) := by
    funext u
    rw [← originalCompactGaugeDirection_native_affine ν g A W u]
    exact hFour.2.2.2 q g (affineLine A W.1 u)
  rw [hf] at h₁
  exact h₁.unique h₀

def ActualOriginalCompactGaugeRiesz {K : Representative}
    (ν ell : ℕ) (hν : 0 < (ν : ℝ)) (R A : SmoothConnection K) (g : SmoothGauge K)
    (Q : WeightedFamily K) (q : Perturbation)
    (Φ : OriginalCompactGaugeTangent K ν ell hν R ≃ₗᵢ[ℝ]
      OriginalCompactGaugeTangent K ν ell hν (act g R)) : Prop :=
  ∃ (Γ : OriginalCompactGaugeTangent K ν ell hν R)
      (Γ' : OriginalCompactGaugeTangent K ν ell hν (act g R)),
    ‖Γ‖ ≤ ‖q‖ ∧ ‖Γ'‖ ≤ ‖q‖ ∧
    ActualOriginalCompactFirstRead ν ell hν R Q q A Γ ∧
    ActualOriginalCompactFirstRead ν ell hν (act g R) Q q (act g A) Γ' ∧
    Φ Γ = Γ' ∧
    ∀ W : NativeCompactDirection K ν,
      let W' := originalCompactGaugeDirection ν g W
      let μ := patchedConeMeasure K (ν : ℝ)
      let ρ := originalWeakFirstTraceDensity ν (Γ : FixedCone.H K (ν : ℝ)) W.1
      let ρ' := originalWeakFirstTraceDensity ν (Γ' : FixedCone.H K (ν : ℝ)) W'.1
      Integrable ρ μ ∧ Integrable ρ' μ ∧
      (∫ x, ρ x ∂μ) = (∫ x, ρ' x ∂μ) ∧
      HasDerivAt (fun t : ℝ => seriesValue Q q (affineLine A W.1 t)) (∫ x, ρ x ∂μ) 0 ∧
      HasDerivAt (fun t : ℝ => seriesValue Q q (affineLine (act g A) W'.1 t)) (∫ x, ρ' x ∂μ) 0

/-- Riesz uniqueness on the actual compact closure detects the transported vector, rather
than choosing a new pointwise smooth gradient or changing the reference connection. -/
theorem the_original_fixed_Q_has_its_actual_transported_weak_Riesz_pair {K : Representative}
    (ν ell : ℕ) (hν : 0 < (ν : ℝ)) (R A : SmoothConnection K) (g : SmoothGauge K)
    (Q : WeightedFamily K) (hBudget : ActualOriginalCompactFirstBudget ν Q)
    (hFour : ActualOriginalWeightedSeriesFirstFour Q) (q : Perturbation)
    (Φ : OriginalCompactGaugeTangent K ν ell hν R ≃ₗᵢ[ℝ]
      OriginalCompactGaugeTangent K ν ell hν (act g R))
    (hΦ : OriginalCompactGaugeIsometryReads ν ell hν R g Φ) :
    ActualOriginalCompactGaugeRiesz ν ell hν R A g Q q Φ := by
  classical
  obtain ⟨Γ,hΓ,_⟩ := original_fixed_family_has_its_unique_actual_compact_closure_first_pair
    ν ell hν R A Q hBudget q
  obtain ⟨Γ',hΓ',hUnique⟩ := original_fixed_family_has_its_unique_actual_compact_closure_first_pair
    ν ell hν (act g R) (act g A) Q hBudget q
  have hΓΦ : Φ Γ = Γ' := by
    apply hUnique
    refine ⟨(Φ.norm_map Γ).trans_le hΓ.1,?_⟩
    intro Z
    let W := originalCompactGaugeDirection ν (Gauge.inv g) Z
    have hz : originalCompactGaugeDirection ν g W = Z :=
      originalCompactGaugeDirection_native_inverse ν g Z
    have hi : Φ (originalCompactGaugeTestVector ν ell hν R W) =
        originalCompactGaugeTestVector ν ell hν (act g R) Z := (hΦ.1 W).trans
      (congrArg (originalCompactGaugeTestVector ν ell hν (act g R)) hz)
    change ⟪Φ Γ, originalCompactGaugeTestVector ν ell hν (act g R) Z⟫_ℝ = _
    rw [← hi, Φ.inner_map_map, ← hz]
    exact (hΓ.2 W).trans
      (the_same_original_fixed_Q_compact_rate_is_gauge_covariant ν Q hBudget hFour q A g W 0).symm
  refine ⟨Γ,Γ',hΓ.1,hΓ'.1,hΓ.2,hΓ'.2,hΓΦ,?_⟩
  intro W W' μ ρ ρ'
  have hInt := original_compact_test_inner_is_its_actual_signed_trace_integral
    ν ell hν.ne' R (Γ : FixedCone.H K (ν : ℝ)) W
  have hInt' := original_compact_test_inner_is_its_actual_signed_trace_integral
    ν ell hν.ne' (act g R) (Γ' : FixedCone.H K (ν : ℝ)) W'
  have hRate : (∫ x, ρ x ∂μ) = originalSignedCompactFirstRate Q q A W.1 0 :=
    hInt.2.symm.trans (hΓ.2 W)
  have hRate' : (∫ x, ρ' x ∂μ) = originalSignedCompactFirstRate Q q (act g A) W'.1 0 :=
    hInt'.2.symm.trans (hΓ'.2 W')
  refine ⟨hInt.1,hInt'.1,?_,?_,?_⟩
  · exact hRate.trans ((the_same_original_fixed_Q_compact_rate_is_gauge_covariant
      ν Q hBudget hFour q A g W 0).symm.trans hRate'.symm)
  · rw [hRate]
    exact (original_fixed_family_has_its_actual_compact_test_first_series_derivative
      ν Q hBudget q A W.1 W.2 0).1
  · rw [hRate']
    exact (original_fixed_family_has_its_actual_compact_test_first_series_derivative
      ν Q hBudget q (act g A) W'.1 W'.2 0).1

#print axioms the_original_fixed_Q_has_its_actual_transported_weak_Riesz_pair

/-- The exact baseline, dominating coefficients and family selected by B2897
are retained; covariance is on the order-zero weak pair, not an arbitrary
smooth-direction perturbation family. -/
theorem the_same_native_catalogue_has_its_actual_compact_gauge_Riesz_isometry :
  ∃ (G : (K : Representative) → ℕ → IntrinsicGenerator K)
    (baseline : (K : Representative) → (ν : ℕ) → (0 < (ν : ℝ)) → WeightedFamily K),
    (∀ (K : Representative) (ν : ℕ) (hν : 0 < (ν : ℝ)),
      (baseline K ν hν).generator = G K) ∧
    ∀ s : TargetSetup,
      let P := baseline s.x.representative s.degree (OriginalTargetPositiveDegree s)
      ∃ (Q : WeightedFamily s.x.representative) (T : Perturbation →L[ℝ] Perturbation)
        (hS : NativeCompletionExtension s Q) (hB : NativeExtension s Q) (hc : NativeCS s),
        NativeSameFamilyClaims s P Q T hS hB hc ∧
        ∀ (ell : ℕ) (R : SmoothConnection s.x.representative)
          (g : SmoothGauge s.x.representative),
          let hν := OriginalTargetPositiveDegree s
          ∃ Φ : OriginalCompactGaugeTangent s.x.representative s.degree ell hν R ≃ₗᵢ[ℝ]
              OriginalCompactGaugeTangent s.x.representative s.degree ell hν (act g R),
            OriginalCompactGaugeIsometryReads s.degree ell hν R g Φ ∧
            ∀ (A : SmoothConnection s.x.representative) (q : Perturbation),
              ActualOriginalCompactGaugeRiesz s.degree ell hν R A g Q q Φ := by
  classical
  obtain ⟨G,baseline,hBase,hAll⟩ :=
    the_dense_original_catalogue_realizes_its_same_native_affine_perturbed_functional
  refine ⟨G,baseline,fun K n hn => (hBase K n hn).1,?_⟩
  intro s P
  have hs : ∃ (Q : WeightedFamily s.x.representative) (T : Perturbation →L[ℝ] Perturbation)
      (hS : NativeCompletionExtension s Q) (hB : NativeExtension s Q) (hc : NativeCS s),
      NativeSameFamilyClaims s P Q T hS hB hc := hAll s
  obtain ⟨Q,T,hS,hB,hc,hNative⟩ := hs
  have hCompact : OriginalCompactSeriesAt s.degree Q := hNative.2.2.2.1
  refine ⟨Q,T,hS,hB,hc,hNative,?_⟩
  intro ell R g hν
  obtain ⟨Φ,hΦ⟩ := the_original_compact_adjoint_has_its_actual_L2_isometry s.degree ell hν R g
  exact ⟨Φ,hΦ,fun A q =>
    the_original_fixed_Q_has_its_actual_transported_weak_Riesz_pair s.degree ell hν R A g Q
      hCompact.2.1 hCompact.2.2.1 q Φ hΦ⟩

#print axioms the_same_native_catalogue_has_its_actual_compact_gauge_Riesz_isometry

end KnotHolonomy.ProofExecution20261113.OriginalBoundaryCompactVariationsHaveTheirActualGaugeRieszIsometry
