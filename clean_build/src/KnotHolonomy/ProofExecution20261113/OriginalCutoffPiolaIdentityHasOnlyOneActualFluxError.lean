import KnotHolonomy.ProofExecution20261113.OriginalThreeCoordinatePiolaIdentityNeedsSmoothnessOnlyOnTheTestDomain

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Metric
open scoped Topology ContDiff ENNReal NNReal BigOperators
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 13700000
set_option synthInstance.maxHeartbeats 510000
set_option maxRecDepth 10000
open scoped Matrix
open KnotHolonomy.Dots.Development.ChernSimonsFunctional
set_option maxHeartbeats 23500000
set_option maxRecDepth 15400
open KnotHolonomy.ProofExecution20261113.OriginalThreeCoordinatePiolaIdentityNeedsSmoothnessOnlyOnTheTestDomain

namespace KnotHolonomy.ProofExecution20261113.OriginalCutoffPiolaIdentityHasOnlyOneActualFluxError

theorem each_actual_test_on_the_smooth_domain_with_locally_vanishing_pullback_has_only_the_single_cutoff_flux_error :
  let E := Fin 3 → ℝ
    ∀ (U W : Set E) (F : E → E), IsOpen U → IsOpen W → W ⊆ U →
    ContDiffOn ℝ ∞ F W →
    let e : Fin 3 → E := fun j => Pi.single j 1
    let D := fun x => Matrix.of fun (i j : Fin 3) => fderiv ℝ F x (e j) i
    (∀ x, (D x).det = (fderiv ℝ F x).det) ∧
    ∀ (φ : E → ℝ), ContDiff ℝ ∞ φ →
      (∀ x ∈ U, x ∉ W → ∀ᶠ y in 𝓝 x, y ∈ W → φ (F y) = 0) →
      ∀ (χ : E → ℝ), ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ U →
      ∀ v : E,
        let g := fun x =>
          χ x * ((fderiv ℝ F x).det * fderiv ℝ φ (F x) v) +
          φ (F x) * fderiv ℝ χ x ((D x).adjugate.mulVec v)
        IntegrableOn g W ∧ (∫ x in W, g x) = 0 := by
  classical
  intro E U W F _hU hW _hWU hF e D
  obtain ⟨hdet, hpiola⟩ :=
    the_actual_three_coordinate_adjugate_has_zero_weak_divergence_against_every_compact_test_inside_the_true_smooth_locus
      W F hW hF
  refine ⟨hdet, ?_⟩
  intro φ hφ hz χ hχ hc hs v g
  let H := W.indicator (fun x => χ x * (φ ∘ F) x)
  have hsub : tsupport H ⊆ tsupport χ := by
    apply closure_mono
    intro x hx
    change H x ≠ 0 at hx
    change χ x ≠ 0
    intro he
    by_cases hw : x ∈ W <;> simp [H, hw, he] at hx
  have hcompact : HasCompactSupport H := hc.of_isClosed_subset (isClosed_tsupport H) hsub
  have hinside : tsupport H ⊆ W := by
    intro x hx
    by_contra h
    refine (show x ∉ tsupport H from ?_) hx
    apply notMem_tsupport_iff_eventuallyEq.mpr
    filter_upwards [hz x (hs (hsub hx)) h] with y hy
    by_cases hw : y ∈ W
    · simp [H, hw, hy hw]
    · simp [H, hw]
  have heq (x : E) (hx : x ∈ W) : H =ᶠ[𝓝 x] (fun y => χ y * (φ ∘ F) y) := by
    filter_upwards [hW.mem_nhds hx] with y hy
    exact indicator_of_mem hy _
  have hH : ContDiff ℝ ∞ H := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ W
    · have hf := hF.contDiffAt (hW.mem_nhds hx)
      exact (hχ.contDiffAt.mul (hφ.contDiffAt.comp x hf)).congr_of_eventuallyEq (heq x hx)
    · have ht : x ∉ tsupport H := fun h => hx (hinside h)
      exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
        (notMem_tsupport_iff_eventuallyEq.mp ht)
  have hcoords (L : E →L[ℝ] ℝ) (z : E) :
      (∑ j, L (e j) * z j) = L z := by
    have hrepr : (∑ j, z j • e j) = z := by
      refine Eq.trans ?_ (Finset.univ_sum_single z)
      apply Finset.sum_congr rfl
      intro i _
      change z i • (Pi.single i (1 : ℝ) : Fin 3 → ℝ) = Pi.single i (z i)
      rw [← Pi.single_smul' i (z i) (1 : ℝ), smul_eq_mul, mul_one]
    calc
      _ = L (∑ j, z j • e j) := by
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [map_smul, smul_eq_mul, mul_comm]
      _ = L z := congrArg L hrepr
  have hmatrix (x : E) :
      fderiv ℝ F x ((D x).adjugate.mulVec v) = (fderiv ℝ F x).det • v := by
    have hm (z : E) : (D x).mulVec z = fderiv ℝ F x z :=
      LinearMap.toMatrix'_mulVec (fderiv ℝ F x).toLinearMap z
    have hd : (D x).det = (fderiv ℝ F x).det := hdet x
    rw [← hm, Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec,
      Matrix.one_mulVec, hd]
  let A := fun x => ∑ j, fderiv ℝ H x (e j) * ((D x).adjugate.mulVec v) j
  have hA : IntegrableOn A W ∧ (∫ x in W, A x) = 0 := hpiola H hH hcompact hinside v
  have hAg : EqOn A g W := by
    intro x hx
    have hf := (hF.contDiffAt (hW.mem_nhds hx)).differentiableAt (by simp)
    have hp := hφ.differentiable (by simp) (F x)
    unfold A g
    rw [hcoords, (heq x hx).fderiv_eq, fderiv_fun_mul (hχ.differentiable (by simp) x)
      (hp.comp x hf), fderiv_comp x hp hf]
    simp only [_root_.add_apply, _root_.smul_apply,
      ContinuousLinearMap.comp_apply, hmatrix, map_smul, smul_eq_mul, Function.comp_apply]
  exact ⟨hA.1.congr_fun hAg hW.measurableSet,
    (setIntegral_congr_fun hW.measurableSet hAg).symm.trans hA.2⟩

end KnotHolonomy.ProofExecution20261113.OriginalCutoffPiolaIdentityHasOnlyOneActualFluxError
