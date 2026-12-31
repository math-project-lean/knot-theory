import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisTranslation
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisAffineOrderedRead

noncomputable section
open Set Filter Function MeasureTheory
open KnotHolonomy.ProofExecution20261113
open OriginalASDRegularSourcePRO002HigherFullAxisSmoothApproximation
open OriginalASDRegularSourcePRO002OrdinaryAffineMeasure
open OriginalASDRegularSourcePRO002HigherFullAxisAffineOrderedRead
open scoped Topology ContDiff ENNReal BigOperators

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002AffineSmoothOrderedReturn

abbrev V := EuclideanSpace ℝ (Fin 4)
abbrev Word := List (Fin 4)

open private ordered_smooth from
  KnotHolonomy.ProofExecution20261113.OriginalASDAllOrderCompactCoverApproximationsReturnTheSameClosedScalarJet
open private transform transform_apply transform_cons coeff matrixRow dir sum_basis scaled_lp_pull from
  KnotHolonomy.ProofExecution20261113.OriginalASDAffineChartTransportsAllItsActualOrderedWeakJets

/-- The finite sum for the actual constant affine matrix, in every ordered
derivative slot. Its zero word is literally unchanged. -/
def sameAffineWordRead {F : Type*} [AddCommGroup F] [Module ℝ F]
    (L : V ≃L[ℝ] V) (word : Word) (jets : Word → F) : F :=
  ∑ a : Fin word.length → Fin 4,
    (∏ j : Fin word.length,
      (L (EuclideanSpace.single (word.get j) (1 : ℝ))).ofLp (a j)) •
        jets (List.ofFn a)

theorem same_affine_zero_word_is_the_original_zero
    {F : Type*} [AddCommGroup F] [Module ℝ F]
    (L : V ≃L[ℝ] V) (jets : Word → F) :
    sameAffineWordRead L [] jets = jets [] := by
  simp [sameAffineWordRead]

private theorem same_affine_word_cons
    {F : Type*} [AddCommGroup F] [Module ℝ F]
    (L : V ≃L[ℝ] V) (word : Word) (i : Fin 4) (jets : Word → F) :
    sameAffineWordRead L (i::word) jets =
      ∑ j : Fin 4, (L (EuclideanSpace.single i (1 : ℝ))).ofLp j •
        sameAffineWordRead L word (fun v => jets (j::v)) := by
  simpa only [transform_apply,coeff,matrixRow,dir,LinearMap.id_apply,sameAffineWordRead] using
    transform_cons (matrixRow L) (LinearMap.id : F →ₗ[ℝ] F) word i jets

/-- A genuine smooth function has exactly the same all-order affine chain
rule as the preserved weak-jet transformation. Every coefficient is the
actual given matrix, including its orientation. -/
theorem same_affine_map_returns_every_literal_smooth_ordered_derivative
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (center : V) (L : V ≃L[ℝ] V) (f : V → F) (hf : ContDiff ℝ ∞ f)
    (word : Word) :
    axisOrdered word (fun z => f (center+L z)) =
      fun z => sameAffineWordRead L word (fun v => axisOrdered v f (center+L z)) := by
  classical
  induction word with
  | nil =>
      funext z
      exact (same_affine_zero_word_is_the_original_zero (F := F) L
        (fun v => axisOrdered v f (center+L z))).symm
  | cons i word ih =>
      funext z
      change fderiv ℝ (axisOrdered word (fun x => f (center+L x))) z
        (EuclideanSpace.single i (1 : ℝ)) = _
      rw [ih]
      let c (a : Fin word.length → Fin 4) :=
        ∏ j : Fin word.length,
          (L (EuclideanSpace.single (word.get j) (1 : ℝ))).ofLp (a j)
      have hDerivative (a : Fin word.length → Fin 4) :
          HasFDerivAt (fun x => axisOrdered (List.ofFn a) f (center+L x))
            ((fderiv ℝ (axisOrdered (List.ofFn a) f) (center+L z)).comp
              L.toContinuousLinearMap) z :=
        ((ordered_smooth (List.ofFn a) hf).differentiable (by simp) (center+L z)).hasFDerivAt.comp z
          (L.toContinuousLinearMap.hasFDerivAt.const_add center)
      have hSum : HasFDerivAt
          (fun x => ∑ a : Fin word.length → Fin 4,
            c a • axisOrdered (List.ofFn a) f (center+L x))
          (∑ a : Fin word.length → Fin 4,
            c a • (fderiv ℝ (axisOrdered (List.ofFn a) f) (center+L z)).comp
              L.toContinuousLinearMap) z := by
        have hFun :
            (fun x => ∑ a : Fin word.length → Fin 4,
              c a • axisOrdered (List.ofFn a) f (center+L x)) =
            ∑ a : Fin word.length → Fin 4,
              c a • (fun x => axisOrdered (List.ofFn a) f (center+L x)) := by
          funext x
          simp only [Finset.sum_apply, Pi.smul_apply]
        rw [hFun]
        exact HasFDerivAt.sum
          (fun a (_ : a ∈ Finset.univ) => (hDerivative a).const_smul (c a))
      change fderiv ℝ
        (fun x => ∑ a : Fin word.length → Fin 4,
          c a • axisOrdered (List.ofFn a) f (center+L x)) z
          (EuclideanSpace.single i (1 : ℝ)) = _
      rw [hSum.fderiv,same_affine_word_cons]
      have hBasis : L (EuclideanSpace.single i (1 : ℝ)) =
          ∑ j : Fin 4, (L (EuclideanSpace.single i (1 : ℝ))).ofLp j •
            EuclideanSpace.single j (1 : ℝ) :=
        (sum_basis (L (EuclideanSpace.single i (1 : ℝ)))).symm
      simp only [ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe]
      conv_lhs => rw [hBasis]
      simp only [map_sum,map_smul,Finset.smul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j hj
      change (∑ a : Fin word.length → Fin 4,
        c a • (L (EuclideanSpace.single i (1 : ℝ))).ofLp j •
          axisOrdered (j::List.ofFn a) f (center+L z)) =
        (L (EuclideanSpace.single i (1 : ℝ))).ofLp j •
          sameAffineWordRead L word (fun v => axisOrdered (j::v) f (center+L z))
      simp only [sameAffineWordRead,Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro a ha
      exact smul_comm _ _ _

/-- The original affine determinant supplies a bounded literal pullback for
the actual restricted measures, with no extra regularity assumption on F. -/
theorem same_affine_map_has_its_bounded_literal_restricted_L2_pullback
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (center : V) (L : V ≃L[ℝ] V) (B : Set V) :
    let e := actualAffineCoordinateEquiv center L
    let source := (volume : Measure V).restrict (e ⁻¹' B)
    let target := (volume : Measure V).restrict B
    ∃ R : Lp F 2 target →L[ℝ] Lp F 2 source,
      ∀ f : Lp F 2 target,
        (fun z => R f z) =ᵐ[source] fun z => f (e z) := by
  intro e source target
  let jac := |LinearMap.det L.toLinearEquiv.toLinearMap|
  have hJac : 0 < jac := abs_pos.mpr L.toLinearEquiv.isUnit_det'.ne_zero
  have hMap : Measure.map e source = ENNReal.ofReal jac⁻¹ • target := by
    have h := (e.toMeasurableEquiv.restrict_map (volume : Measure V) B).symm
    change Measure.map e ((volume : Measure V).restrict (e ⁻¹' B)) =
      (Measure.map e (volume : Measure V)).restrict B at h
    have hVolume : Measure.map e (volume : Measure V) =
        ENNReal.ofReal jac⁻¹ • volume :=
      same_affine_coordinate_pushes_volume_by_its_original_determinant center L
    rw [hVolume,Measure.restrict_smul] at h
    exact h
  exact scaled_lp_pull e source target (inv_pos.mpr hJac) hMap

/-- All genuine smooth approximants return through the same affine map.
Every original ordered read converges because it is a fixed finite linear
combination of the original convergent L2 reads. -/
theorem same_affine_map_returns_the_same_all_order_L2_approximants
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (center : V) (L : V ≃L[ℝ] V) (B : Set V) (k : ℕ)
    (theta : ℕ → V → F) (hTheta : ∀ n, ContDiff ℝ ∞ (theta n))
    (jets : Word → Lp F 2 ((volume : Measure V).restrict B))
    (approx : Word → ℕ → Lp F 2 ((volume : Measure V).restrict B))
    (hRead : ∀ word, word.length ≤ k → ∀ n,
      (fun z => approx word n z) =ᵐ[(volume : Measure V).restrict B]
        axisOrdered word (theta n))
    (hLim : ∀ word, word.length ≤ k → Tendsto (approx word) atTop (𝓝 (jets word))) :
    let e := actualAffineCoordinateEquiv center L
    let returned := (volume : Measure V).restrict (e ⁻¹' B)
    ∃ (out : Word → Lp F 2 returned) (outApprox : Word → ℕ → Lp F 2 returned),
      ((fun z => out [] z) =ᵐ[returned] fun z => jets [] (e z)) ∧
      ∀ word, word.length ≤ k →
        (∀ n, (fun z => outApprox word n z) =ᵐ[returned]
          axisOrdered word (fun z => theta n (e z))) ∧
        Tendsto (outApprox word) atTop (𝓝 (out word)) := by
  classical
  intro e returned
  obtain ⟨R,hR⟩ := same_affine_map_has_its_bounded_literal_restricted_L2_pullback
    (F := F) center L B
  let out : Word → Lp F 2 returned := fun word =>
    sameAffineWordRead L word (fun v => R (jets v))
  let outApprox : Word → ℕ → Lp F 2 returned := fun word n =>
    sameAffineWordRead L word (fun v => R (approx v n))
  have hZero : out [] = R (jets []) :=
    same_affine_zero_word_is_the_original_zero L _
  refine ⟨out,outApprox,?_,?_⟩
  · rw [hZero]
    exact hR (jets [])
  intro word hword
  have hConvergence : Tendsto (outApprox word) atTop (𝓝 (out word)) := by
    change Tendsto (fun n => ∑ a : Fin word.length → Fin 4,
      (∏ j : Fin word.length,
        (L (EuclideanSpace.single (word.get j) (1 : ℝ))).ofLp (a j)) •
          R (approx (List.ofFn a) n)) atTop _
    apply tendsto_finset_sum
    intro a ha
    exact ((R.continuous.tendsto (jets (List.ofFn a))).comp
      (hLim (List.ofFn a) (by simpa using hword))).const_smul _
  refine ⟨?_,hConvergence⟩
  intro n
  let c (a : Fin word.length → Fin 4) :=
    ∏ j : Fin word.length,
      (L (EuclideanSpace.single (word.get j) (1 : ℝ))).ofLp (a j)
  have hNonsingular := same_original_affine_coordinate_is_nonsingular_on_its_actual_restrictions
    center L B
  have hAll : ∀ᵐ z ∂returned, ∀ a : Fin word.length → Fin 4,
      (c a • R (approx (List.ofFn a) n)) z =
        c a • axisOrdered (List.ofFn a) (theta n) (e z) := by
    apply ae_all_iff.mpr
    intro a
    filter_upwards [Lp.coeFn_smul (c a) (R (approx (List.ofFn a) n)),
      hR (approx (List.ofFn a) n),
      hNonsingular.ae (hRead (List.ofFn a) (by simpa using hword) n)] with z hs hr hl
    rw [hs,Pi.smul_apply,hr]
    exact congrArg (fun v => c a • v) hl
  filter_upwards [Lp.coeFn_finsetSum Finset.univ
    (fun a : Fin word.length → Fin 4 => c a • R (approx (List.ofFn a) n)),hAll] with z hsum hlocal
  change (∑ a : Fin word.length → Fin 4, c a • R (approx (List.ofFn a) n)) z = _
  rw [hsum,Finset.sum_apply]
  calc
    _ = sameAffineWordRead L word (fun v => axisOrdered v (theta n) (e z)) := by
      change (∑ a : Fin word.length → Fin 4, (c a • R (approx (List.ofFn a) n)) z) =
        ∑ a : Fin word.length → Fin 4, c a • axisOrdered (List.ofFn a) (theta n) (e z)
      apply Finset.sum_congr rfl
      intro a ha
      exact hlocal a
    _ = axisOrdered word (fun x => theta n (e x)) z :=
      (congrFun (same_affine_map_returns_every_literal_smooth_ordered_derivative
        center L (theta n) (hTheta n) word) z).symm

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002AffineSmoothOrderedReturn

-- Current-session urgent validation revision; mathematical content unchanged.
