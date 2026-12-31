import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisSignedPrincipal
import Mathlib.Analysis.Matrix.Normed

noncomputable section
open Set Filter Function
open KnotHolonomy.ProofExecution20261113
open OriginalASDRegularSourcePRO002HigherFullAxisSignedPrincipal
open OriginalASDRegularSourcePRO002HigherOrdinarySmoothReferenceGain (referenceCovariantMatrix)
open scoped Topology ContDiff BigOperators Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 140000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisSignedCoefficientExtension

open private matrixRead smooth_covariant actual_compact_cutoff cutoff_smul_contDiff
  cutoff_compact cutoff_tsupport periodize periodize_contDiff periodize_periodic
  periodize_closedBox periodize_norm_le lattice openBox closedBox from
  KnotHolonomy.ProofExecution20261113.OriginalASDBodyChartParametrix

private theorem matrix_inverse_continuous_at_one :
    ContinuousAt (Inv.inv : G4 → G4) (1 : G4) := by
  have hReal : ContinuousAt (Ring.inverse : ℝ → ℝ) (1 : ℝ) := by
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ one_ne_zero
  exact continuousAt_matrix_inv (1 : G4) (by simpa only [Matrix.det_one] using hReal)

private theorem signed_principal_continuous_at_one (epsilon : ℝ) (j : Fin 4) :
    ContinuousAt (fun g : G4 => signedPrincipal g epsilon j) 1 := by
  apply matrixRead.continuous.continuousAt.comp
  apply continuousAt_pi.mpr
  intro r
  apply continuousAt_pi.mpr
  intro s
  change ContinuousAt
    (fun g : G4 => if r.1 = s.1 then signedRaw g epsilon r.2 j s.2 else 0) 1
  by_cases h : r.1 = s.1
  · simp only [if_pos h]
    dsimp only [signedRaw]
    refine Fin.cases ?_ (fun q => ?_) r.2
    · exact (continuous_id.matrix_elem j s.2).continuousAt.comp matrix_inverse_continuous_at_one
    · simp only [Fin.cases_succ]
      apply tendsto_finsetSum Finset.univ
      intro k _
      have he : Continuous (fun H : Matrix (Fin 6) (Fin 6) ℝ => H (pair3 q) k) :=
        continuous_id.matrix_elem _ _
      exact (continuousAt_const.add (continuousAt_const.mul (he.continuousAt.comp
        FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient_exact.2.2))).mul continuousAt_const
  · simpa only [if_neg h] using
      (continuousAt_const : ContinuousAt (fun _ : G4 => (0 : ℝ)) 1)

/-- One admissible original atom parameter controls the literal signed
principal coefficients for either actual orientation. Its input is exactly
the retained inverse-Gram entry bound, not a substituted direct-Gram bound. -/
theorem same_retained_inverse_gram_bound_controls_both_signed_principals :
    ∃ delta > (0 : ℝ), delta < 1 / 16 ∧
      ∀ (g : G4), g.PosDef →
      (∀ i j : Fin 4, |(1 : G4) i j - g⁻¹ i j| ≤ delta) →
      ∀ epsilon : ℝ, (epsilon = 1 ∨ epsilon = -1) →
      ∀ j : Fin 4, ‖signedPrincipal g epsilon j - signedPrincipal 1 epsilon j‖ ≤ (1 / 16 : ℝ) := by
  classical
  have hc (epsilon : ℝ) (j : Fin 4) :
      ContinuousAt (fun H : G4 => signedPrincipal H⁻¹ epsilon j) 1 := by
    simpa only [Function.comp_def] using
      (signed_principal_continuous_at_one epsilon j).comp_of_eq
        matrix_inverse_continuous_at_one (by simp)
  have hall : ∀ᶠ H : G4 in 𝓝 1, ∀ sign : Bool, ∀ j : Fin 4,
      ‖signedPrincipal H⁻¹ (if sign then 1 else -1) j -
        signedPrincipal 1 (if sign then 1 else -1) j‖ ≤ (1 / 16 : ℝ) := by
    simp only [Filter.eventually_all]
    intro sign j
    have h := Metric.tendsto_nhds.mp (hc (if sign then 1 else -1) j)
      (1 / 16) (by norm_num)
    filter_upwards [h] with H hH
    simpa only [dist_eq_norm,inv_one] using hH.le
  obtain ⟨radius,hRadius,hBall⟩ := Metric.mem_nhds_iff.mp hall
  let delta := min (radius / 2) (1 / 32 : ℝ)
  have hDelta : 0 < delta := lt_min (by linarith) (by norm_num)
  have hDeltaRadius : delta < radius := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hDelta16 : delta < (1 / 16 : ℝ) := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  refine ⟨delta,hDelta,hDelta16,?_⟩
  intro g hPos hEntries epsilon hEpsilon j
  have hInv : ‖g⁻¹ - 1‖ ≤ delta := by
    apply (Matrix.norm_le_iff hDelta.le).mpr
    intro i l
    simpa only [Matrix.sub_apply,Real.norm_eq_abs,abs_sub_comm] using hEntries i l
  have hMem : g⁻¹ ∈ Metric.ball (1 : G4) radius := by
    simpa only [Metric.mem_ball,dist_eq_norm] using hInv.trans_lt hDeltaRadius
  letI := hPos.isUnit.invertible
  rcases hEpsilon with rfl | rfl
  · simpa [Matrix.inv_inv_of_invertible] using hBall hMem true j
  · simpa [Matrix.inv_inv_of_invertible] using hBall hMem false j

/-- The original reference/rough coefficient and original logarithmic weight
combine with the signed principal in the literal lower row. -/
def signedLowerCoefficient (kappa : Fin 3 → Fin 3 → Fin 3 → ℝ)
    (g : V → G4) (epsilon : ℝ) (Gamma : V → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (Aref : V → Fin 3 → Fin 4 → ℝ) (phi : V → ℝ) (x : V) : End :=
  ∑ j : Fin 4, (signedPrincipal (g x) epsilon j).comp
    (referenceCovariantMatrix kappa (Gamma x) (Aref x) j +
      (fderiv ℝ phi x (EuclideanSpace.single j 1) / phi x) • ContinuousLinearMap.id ℝ C)

theorem same_signed_lower_is_smooth_for_the_actual_local_smooth_data
    (U : Set V) (hU : IsOpen U) (kappa : Fin 3 → Fin 3 → Fin 3 → ℝ)
    (g : V → G4) (epsilon : ℝ) (Gamma : V → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (Aref : V → Fin 3 → Fin 4 → ℝ) (phi : V → ℝ)
    (hg : ContDiffOn ℝ ∞ g U) (hGamma : ContDiffOn ℝ ∞ Gamma U)
    (hA : ContDiffOn ℝ ∞ Aref U) (hPhi : ContDiffOn ℝ ∞ phi U)
    (hPos : ∀ x ∈ U, (g x).PosDef) (hPhiPos : ∀ x ∈ U, 0 < phi x) :
    ContDiffOn ℝ ∞ (signedLowerCoefficient kappa g epsilon Gamma Aref phi) U := by
  apply ContDiffOn.sum
  intro j _
  apply (same_signed_principal_is_smooth_for_the_actual_smooth_metric U g epsilon hg hPos j).clm_comp
  have hCov : ContDiffOn ℝ ∞
      (fun x => referenceCovariantMatrix kappa (Gamma x) (Aref x) j) U :=
    smooth_covariant kappa hGamma hA j
  apply hCov.add
  have hD : ContDiffOn ℝ ∞ (fun x =>
      fderiv ℝ phi x (EuclideanSpace.single j 1) / phi x) U :=
    ((hPhi.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const).div hPhi
      (fun x hx => (hPhiPos x hx).ne')
  exact hD.smul (contDiffOn_const : ContDiffOn ℝ ∞ (fun _ : V => ContinuousLinearMap.id ℝ C) U)

/-- Compact periodization preserves the exact signed local coefficients
on the same normalized physical window and gives the same 1/16 principal
bound for either orientation. The required delta is admissible in the
original retained atom constructor. -/
theorem same_retained_inverse_gram_smallness_gives_its_signed_periodic_coefficients :
    ∃ delta > (0 : ℝ), delta < 1 / 16 ∧
    ∀ (U K : Set V) (g : V → G4) (epsilon : ℝ)
      (kappa : Fin 3 → Fin 3 → Fin 3 → ℝ)
      (Gamma : V → Fin 4 → Fin 4 → Fin 4 → ℝ)
      (Aref : V → Fin 3 → Fin 4 → ℝ) (phi : V → ℝ),
      IsOpen U → IsCompact K → K ⊆ U → U ⊆ openBox →
      (epsilon = 1 ∨ epsilon = -1) →
      ContDiffOn ℝ ∞ g U → ContDiffOn ℝ ∞ Gamma U →
      ContDiffOn ℝ ∞ Aref U → ContDiffOn ℝ ∞ phi U →
      (∀ x ∈ U, (g x).PosDef ∧ (∀ i j : Fin 4, |(1 : G4) i j - (g x)⁻¹ i j| ≤ delta) ∧ 0 < phi x) →
      ∃ theta : V → ℝ, ContDiff ℝ ∞ theta ∧ HasCompactSupport theta ∧ tsupport theta ⊆ U ∧
        (∀ x, theta x ∈ Icc (0 : ℝ) 1) ∧ K ⊆ interior {x : V | theta x = 1} ∧
      ∃ (Aper : Fin 4 → V → End) (Bper : V → End),
        (∀ j, ContDiff ℝ ∞ (Aper j)) ∧ ContDiff ℝ ∞ Bper ∧
        (∀ (n : Fin 4 → ℤ) x,
          (∀ j, Aper j (x + lattice n) = Aper j x) ∧ Bper (x + lattice n) = Bper x) ∧
        (∀ x ∈ closedBox, (∀ j, Aper j x = signedPrincipal 1 epsilon j +
          theta x • (signedPrincipal (g x) epsilon j - signedPrincipal 1 epsilon j)) ∧
          Bper x = theta x • signedLowerCoefficient kappa g epsilon Gamma Aref phi x) ∧
        (∀ j x, ‖Aper j x - signedPrincipal 1 epsilon j‖ ≤ (1 / 16 : ℝ)) := by
  obtain ⟨delta,hDelta,hDelta16,hSmall⟩ :=
    same_retained_inverse_gram_bound_controls_both_signed_principals
  refine ⟨delta,hDelta,hDelta16,?_⟩
  intro U K g epsilon kappa Gamma Aref phi hU hK hKU hUb hEpsilon hg hGamma hA hPhi hData
  let Aphys := fun j x => signedPrincipal (g x) epsilon j
  let a0 := fun j => signedPrincipal 1 epsilon j
  let lower := signedLowerCoefficient kappa g epsilon Gamma Aref phi
  obtain ⟨theta,hTheta,hThetaC,hThetaS,hTheta01,hTheta1⟩ := actual_compact_cutoff hU hK hKU
  refine ⟨theta,hTheta,hThetaC,hThetaS,hTheta01,hTheta1,?_⟩
  let F (j : Fin 4) (x : V) : End := theta x • (Aphys j x - a0 j)
  let H (x : V) : End := theta x • lower x
  have hAf (j : Fin 4) : ContDiffOn ℝ ∞ (Aphys j) U :=
    same_signed_principal_is_smooth_for_the_actual_smooth_metric U g epsilon hg
      (fun x hx => (hData x hx).1) j
  have hLf : ContDiffOn ℝ ∞ lower U :=
    same_signed_lower_is_smooth_for_the_actual_local_smooth_data U hU kappa g epsilon Gamma Aref phi
      hg hGamma hA hPhi (fun x hx => (hData x hx).1) (fun x hx => (hData x hx).2.2)
  have hFs (j : Fin 4) : ContDiff ℝ ∞ (F j) :=
    cutoff_smul_contDiff hU hTheta hThetaS ((hAf j).sub contDiffOn_const)
  have hHs : ContDiff ℝ ∞ H := cutoff_smul_contDiff hU hTheta hThetaS hLf
  have hFc (j : Fin 4) : HasCompactSupport (F j) :=
    cutoff_compact hThetaC (fun x => Aphys j x - a0 j)
  have hHc : HasCompactSupport H := cutoff_compact hThetaC lower
  have hFu (j : Fin 4) : tsupport (F j) ⊆ openBox :=
    ((cutoff_tsupport theta (fun x => Aphys j x - a0 j)).trans hThetaS).trans hUb
  have hHu : tsupport H ⊆ openBox := ((cutoff_tsupport theta lower).trans hThetaS).trans hUb
  have hFn (j : Fin 4) (x : V) : ‖F j x‖ ≤ (1 / 16 : ℝ) := by
    by_cases hx : x ∈ U
    · have hb := hSmall (g x) (hData x hx).1 (hData x hx).2.1 epsilon hEpsilon j
      change ‖theta x • (signedPrincipal (g x) epsilon j - signedPrincipal 1 epsilon j)‖ ≤ _
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hTheta01 x).1]
      exact (mul_le_mul_of_nonneg_right (hTheta01 x).2 (norm_nonneg _)).trans (by simpa using hb)
    · have hz : theta x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (hThetaS h))
      change ‖theta x • (Aphys j x - a0 j)‖ ≤ _
      rw [norm_smul,hz,Real.norm_eq_abs,abs_zero,zero_mul]
      norm_num
  let Aper (j : Fin 4) (x : V) : End := a0 j + periodize (F j) x
  let Bper : V → End := periodize H
  refine ⟨Aper,Bper,?_,periodize_contDiff hHs hHc,?_,?_,?_⟩
  · intro j
    exact contDiff_const.add (periodize_contDiff (hFs j) (hFc j))
  · intro n x
    constructor
    · intro j
      exact congrArg (fun v => a0 j + v) (periodize_periodic (F j) n x)
    · exact periodize_periodic H n x
  · intro x hx
    constructor
    · intro j
      exact congrArg (fun v => a0 j + v)
        (periodize_closedBox ((subset_tsupport (F j)).trans (hFu j)) hx)
    · exact periodize_closedBox ((subset_tsupport H).trans hHu) hx
  · intro j x
    change ‖a0 j + periodize (F j) x - a0 j‖ ≤ _
    rw [add_sub_cancel_left]
    exact periodize_norm_le ((subset_tsupport (F j)).trans (hFu j)) (by norm_num) (hFn j) x

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisSignedCoefficientExtension
