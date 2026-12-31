import KnotHolonomy.ProofExecution20261113.OriginalTheSameMetricAndLinearQuadraticCorrectionsPreserveTheActualLocalHolderEstimates

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory Matrix
open scoped _root_.Topology ENNReal ContDiff BigOperators Matrix
open KnotHolonomy.ProofExecution20261113
open OriginalCoulombCompactCoreHasItsActualP3GradientEstimate
set_option maxHeartbeats 40000000
set_option maxRecDepth 24000
set_option synthInstance.maxSize 4096
open KnotHolonomy.FullContracts20261013
open OriginalASDRegularSourcePRO002HigherFullAxisSignedPrincipal (signedRaw signedPrincipal G4 pair3)
open scoped Matrix.Norms.Elementwise
set_option maxHeartbeats 55000000
set_option maxRecDepth 26000
open OriginalTheSameMetricAndLinearQuadraticCorrectionsPreserveTheActualLocalHolderEstimates
open OriginalASDRegularSourcePRO002HigherFullAxisSignedPrincipal (C)
set_option maxHeartbeats 140000000
set_option maxRecDepth 44000

namespace KnotHolonomy.ProofExecution20261113.OriginalTheScalarPhysicalRowsAndTheActualInverseMetricMeetTheUniformLocalBootstrapBounds

/-- Fix the threshold before choosing a domain or a metric. The input
controls entries of the inverse, so the argument of inversion below is
the inverse itself. Positive definiteness supplies the second inversion. -/
private theorem inverse_threshold (η : ℝ) (hη : 0 < η) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ A : G4, A.PosDef →
      (∀ j k : Fin 4, |(1 : G4) j k - A⁻¹ j k| ≤ θ) →
      ‖A - 1‖ ≤ η := by
  have hscalar : ContinuousAt (Ring.inverse : ℝ → ℝ) 1 := by
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ one_ne_zero
  have hmatrix : ContinuousAt (Inv.inv : G4 → G4) 1 :=
    continuousAt_matrix_inv 1 (by simpa only [Matrix.det_one] using hscalar)
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hmatrix η hη
  have hθ : 0 < δ / 2 := half_pos hδ
  refine ⟨δ / 2, hθ, ?_⟩
  intro A hA hentries
  have hnorm : ‖(1 : G4) - A⁻¹‖ ≤ δ / 2 := by
    apply (Matrix.norm_le_iff hθ.le).mpr
    intro j k
    rw [Matrix.sub_apply, Real.norm_eq_abs]
    exact hentries j k
  have hnear : dist A⁻¹ (1 : G4) < δ := by
    rw [dist_comm, dist_eq_norm]
    exact hnorm.trans_lt (half_lt_self hδ)
  have hresult : dist A⁻¹⁻¹ (1 : G4)⁻¹ < η := hball hnear
  let : Invertible A := hA.isUnit.invertible
  rw [Matrix.inv_inv_of_invertible, inv_one, dist_eq_norm] at hresult
  exact hresult.le

/-- At a point of K the scalar modulus tends to zero along K. This
also applies to a field of derivatives obtained only pointwise on K. -/
private theorem continuous_from_increment
    {F : Type} [NormedAddCommGroup F]
    {K : Set E4} {p D : ℝ} (hp : 0 < p) (v : E4 → F)
    (hinc : ∀ x ∈ K, ∀ y ∈ K, ‖v x - v y‖ ≤ D * dist x y ^ p) :
    ContinuousOn v K := by
  intro x hx
  let m : E4 → ℝ := fun y => D * dist y x ^ p
  have hd : Continuous (fun y : E4 => dist y x) :=
    continuous_id.dist continuous_const
  have hm : Continuous m :=
    continuous_const.mul (hd.rpow_const (fun _ => Or.inr hp.le))
  have hm0 : m x = 0 := by
    simp only [m, dist_self, Real.zero_rpow hp.ne', mul_zero]
  apply Metric.continuousWithinAt_iff.mpr
  intro ε hε
  obtain ⟨δ, hδ, hsmall⟩ :=
    Metric.continuousAt_iff.mp (hm.continuousAt (x := x)) ε hε
  refine ⟨δ, hδ, ?_⟩
  intro y hy hyδ
  have hmy : dist (m y) (m x) < ε := hsmall hyδ
  rw [hm0, dist_zero_right, Real.norm_eq_abs] at hmy
  rw [dist_eq_norm]
  calc
    ‖v y - v x‖ ≤ m y := hinc y hy x hx
    _ ≤ |m y| := le_abs_self _
    _ < ε := hmy

/-- A single contraction can read either the unknown or the corrected
right hand side. The enlargement to M is independent of the exponent. -/
private theorem scalar_values
    {K : Set E4} {p D M : ℝ} (hDM : D ≤ M)
    (P : C →L[ℝ] ℝ) (hP : ‖P‖ ≤ 1) (v : E4 → C)
    (hv : (∀ x ∈ K, ‖v x‖ ≤ D) ∧
      ∀ x ∈ K, ∀ y ∈ K, ‖v x - v y‖ ≤ D * dist x y ^ p) :
    (∀ x ∈ K, ‖P (v x)‖ ≤ M) ∧
    ∀ x ∈ K, ∀ y ∈ K, ‖P (v x) - P (v y)‖ ≤ M * dist x y ^ p := by
  have hcontract (z : C) : ‖P z‖ ≤ ‖z‖ := by
    calc
      ‖P z‖ ≤ ‖P‖ * ‖z‖ := P.le_opNorm z
      _ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right hP (norm_nonneg _)
      _ = ‖z‖ := one_mul _
  constructor
  · intro x hx
    calc
      ‖P (v x)‖ ≤ ‖v x‖ := hcontract _
      _ ≤ D := hv.1 x hx
      _ ≤ M := hDM
  intro x hx y hy
  rw [← map_sub]
  calc
    ‖P (v x - v y)‖ ≤ ‖v x - v y‖ := hcontract _
    _ ≤ D * dist x y ^ p := hv.2 x hx y hy
    _ ≤ M * dist x y ^ p :=
      mul_le_mul_of_nonneg_right hDM (Real.rpow_nonneg dist_nonneg _)

/-- Use ambient derivatives, including at boundary points of K. The
chain rule identifies the actual derivative before taking differences. -/
private theorem scalar_derivatives
    {K : Set E4} {p D M : ℝ} (hp : 0 < p) (hDM : D ≤ M)
    (P : C →L[ℝ] ℝ) (hP : ‖P‖ ≤ 1) (v : E4 → C)
    (hv : (∀ x ∈ K, HasFDerivAt v (fderiv ℝ v x) x ∧
        ‖fderiv ℝ v x‖ ≤ D) ∧
      ∀ x ∈ K, ∀ y ∈ K,
        ‖fderiv ℝ v x - fderiv ℝ v y‖ ≤ D * dist x y ^ p) :
    let u := fun x => P (v x)
    (∀ x ∈ K, HasFDerivAt u (fderiv ℝ u x) x ∧ ‖fderiv ℝ u x‖ ≤ M) ∧
    ContinuousOn (fderiv ℝ u) K ∧
    ∀ x ∈ K, ∀ y ∈ K,
      ‖fderiv ℝ u x - fderiv ℝ u y‖ ≤ M * dist x y ^ p := by
  intro u
  have hchain (x : E4) (hx : x ∈ K) :
      HasFDerivAt u (P.comp (fderiv ℝ v x)) x :=
    P.hasFDerivAt.comp x (hv.1 x hx).1
  have hid (x : E4) (hx : x ∈ K) :
      fderiv ℝ u x = P.comp (fderiv ℝ v x) :=
    (hchain x hx).fderiv
  have hcontract (R : E4 →L[ℝ] C) : ‖P.comp R‖ ≤ ‖R‖ := by
    calc
      ‖P.comp R‖ ≤ ‖P‖ * ‖R‖ := P.opNorm_comp_le R
      _ ≤ 1 * ‖R‖ := mul_le_mul_of_nonneg_right hP (norm_nonneg _)
      _ = ‖R‖ := one_mul _
  have hinc : ∀ x ∈ K, ∀ y ∈ K,
      ‖fderiv ℝ u x - fderiv ℝ u y‖ ≤ M * dist x y ^ p := by
    intro x hx y hy
    rw [hid x hx, hid y hy, ← ContinuousLinearMap.comp_sub]
    calc
      ‖P.comp (fderiv ℝ v x - fderiv ℝ v y)‖ ≤
          ‖fderiv ℝ v x - fderiv ℝ v y‖ := hcontract _
      _ ≤ D * dist x y ^ p := hv.2 x hx y hy
      _ ≤ M * dist x y ^ p :=
        mul_le_mul_of_nonneg_right hDM (Real.rpow_nonneg dist_nonneg _)
  refine ⟨?_, continuous_from_increment hp (fderiv ℝ u) hinc, hinc⟩
  intro x hx
  rw [hid x hx]
  refine ⟨hchain x hx, ?_⟩
  calc
    ‖P.comp (fderiv ℝ v x)‖ ≤ ‖fderiv ℝ v x‖ := hcontract _
    _ ≤ D := (hv.1 x hx).2
    _ ≤ M := hDM

/-- The coordinate functional is fixed by the prescribed order of the
physical indices. No finite-dimensional equivalence constant is needed. -/
private theorem physical_coordinate
    (K : Set E4) (p D M : ℝ) (hp : 0 < p) (hDM : D ≤ M)
    (v : E4 → C) (t : Fin 3 × Fin 4)
    (hv : (∀ x ∈ K, ‖v x‖ ≤ D) ∧
      ∀ x ∈ K, ∀ y ∈ K, ‖v x - v y‖ ≤ D * dist x y ^ p) :
    let u := fun x => (v x).ofLp t
    ContinuousOn u K ∧
    (∀ x ∈ K, ‖u x‖ ≤ M) ∧
    (∀ x ∈ K, ∀ y ∈ K, ‖u x - u y‖ ≤ M * dist x y ^ p) ∧
    (((∀ x ∈ K, HasFDerivAt v (fderiv ℝ v x) x ∧ ‖fderiv ℝ v x‖ ≤ D) ∧
        ∀ x ∈ K, ∀ y ∈ K,
          ‖fderiv ℝ v x - fderiv ℝ v y‖ ≤ D * dist x y ^ p) →
      (∀ x ∈ K, HasFDerivAt u (fderiv ℝ u x) x ∧ ‖fderiv ℝ u x‖ ≤ M) ∧
      ContinuousOn (fderiv ℝ u) K ∧
      ∀ x ∈ K, ∀ y ∈ K,
        ‖fderiv ℝ u x - fderiv ℝ u y‖ ≤ M * dist x y ^ p) := by
  intro u
  let P : C →L[ℝ] ℝ :=
    PiLp.proj 2 (fun _ : Fin 3 × Fin 4 => ℝ) t
  have hP : ‖P‖ ≤ 1 := by
    apply P.opNorm_le_bound zero_le_one
    intro z
    rw [one_mul]
    exact PiLp.norm_apply_le z t
  obtain ⟨hsize, hdiff⟩ :=
    scalar_values (K := K) (p := p) hDM P hP v hv
  have hcont : ContinuousOn u K :=
    continuous_from_increment hp (fun x => P (v x)) hdiff
  refine ⟨hcont, hsize, hdiff, ?_⟩
  intro hreg
  exact scalar_derivatives (K := K) hp hDM P hP v hreg

theorem the_same_inverse_metric_threshold_supplies_the_scalar_bounds_for_the_original_and_normalized_systems :
  ∀ η : ℝ, 0 < η → ∃ θ : ℝ, 0 < θ ∧
    ∀ (Ω K : Set E4), IsOpen Ω → IsCompact K → Convex ℝ K → K ⊆ Ω →
    ∀ (g : E4 → G4), ContDiffOn ℝ ∞ g Ω → (∀ x ∈ Ω, (g x).PosDef) →
    (∀ x ∈ K, ∀ j k : Fin 4, |(1 : G4) j k - (g x)⁻¹ j k| ≤ θ) →
    ∀ (B : E4 → C →L[ℝ] C) (T : E4 → C →L[ℝ] C →L[ℝ] C),
      ContDiffOn ℝ ∞ B Ω → ContDiffOn ℝ ∞ T Ω →
    ∀ (L : ℝ), 0 ≤ L → ∃ M : ℝ, 0 < M ∧ L ≤ M ∧
    (∀ x ∈ K, ‖g x - 1‖ ≤ η) ∧
    ∀ p : ℝ, 0 < p → p ≤ 1 →
    let basic := fun (A : ℝ) (v : E4 → C) =>
      (∀ x ∈ K, ‖v x‖ ≤ A) ∧
      ∀ x ∈ K, ∀ y ∈ K, ‖v x - v y‖ ≤ A * dist x y ^ p
    let reg := fun (A : ℝ) (v : E4 → C) =>
      (∀ x ∈ K, HasFDerivAt v (fderiv ℝ v x) x ∧ ‖fderiv ℝ v x‖ ≤ A) ∧
      ∀ x ∈ K, ∀ y ∈ K, ‖fderiv ℝ v x - fderiv ℝ v y‖ ≤ A * dist x y ^ p
    let good := fun v : E4 → ℝ =>
      (∀ x ∈ K, HasFDerivAt v (fderiv ℝ v x) x ∧ ‖fderiv ℝ v x‖ ≤ M) ∧
      ContinuousOn (fderiv ℝ v) K ∧
      ∀ x ∈ K, ∀ y ∈ K, ‖fderiv ℝ v x - fderiv ℝ v y‖ ≤ M * dist x y ^ p
    (∀ k j i, good (fun x => signedRaw (g x) 1 k j i)) ∧
    ∀ (w S : E4 → C), basic L w → basic L S →
      let H := fun x => S x + B x (w x) + T x (w x) (w x)
      ∀ t : Fin 3 × Fin 4,
        let u := fun x => (w x).ofLp t
        let f := fun x => (H x).ofLp t
        ContinuousOn u K ∧ (∀ x ∈ K, ‖u x‖ ≤ M) ∧
        (∀ x ∈ K, ∀ y ∈ K, ‖u x - u y‖ ≤ M * dist x y ^ p ∧
          ‖f x - f y‖ ≤ M * dist x y ^ p) ∧
        (reg L w → reg L S → good u ∧ good f) := by
  intro η hη
  obtain ⟨θ, hθ, hthreshold⟩ := inverse_threshold η hη
  refine ⟨θ, hθ, ?_⟩
  intro Ω K hopen hcompact hconvex hsub g hg hpos hinv
  have hmetric : ∀ x ∈ K, ‖g x - 1‖ ≤ η := by
    intro x hx
    have hxΩ : x ∈ Ω := hsub hx
    have hpositive : (g x).PosDef := hpos x hxΩ
    have hentries : ∀ j k : Fin 4,
        |(1 : G4) j k - (g x)⁻¹ j k| ≤ θ :=
      hinv x hx
    exact hthreshold (g x) hpositive hentries
  intro B T hB hT L hL
  obtain ⟨D, hD, hfamily⟩ :=
    the_actual_signed_coefficients_and_the_corrected_physical_rhs_have_one_holder_and_first_derivative_bound
      Ω K hopen hcompact hconvex hsub g hg hpos B T hB hT L hL
  -- The same constant will be used for the unknown, the signed
  -- coefficients and the entire nonlinear correction for every p.
  let M := max D L
  have hDM : D ≤ M := le_max_left _ _
  have hLM : L ≤ M := le_max_right _ _
  have hM : 0 < M := hD.trans_le hDM
  refine ⟨M, hM, hLM, hmetric, ?_⟩
  intro p hp hp₁ basic reg good
  obtain ⟨hcoeff, hrhs⟩ := hfamily p hp hp₁
  constructor
  · intro k j i
    obtain ⟨hjets, hcontinuous, hdiff⟩ := hcoeff k j i
    refine ⟨?_, hcontinuous, ?_⟩
    · intro x hx
      obtain ⟨hderiv, hbound⟩ := hjets x hx
      exact ⟨hderiv, hbound.trans hDM⟩
    · intro x hx y hy
      have hscale : D * dist x y ^ p ≤ M * dist x y ^ p :=
        mul_le_mul_of_nonneg_right hDM (Real.rpow_nonneg dist_nonneg _)
      exact (hdiff x hx y hy).trans hscale
  intro w S hw hS H t u f
  have hcorrected : basic D H ∧ (reg L w → reg L S → reg D H) :=
    hrhs w S hw hS
  obtain ⟨hu, husize, hudiff, huderiv⟩ :=
    physical_coordinate K p L M hp hLM w t hw
  obtain ⟨_, _, hfdiff, hfderiv⟩ :=
    physical_coordinate K p D M hp hDM H t hcorrected.1
  refine ⟨hu, husize, ?_, ?_⟩
  · intro x hx y hy
    have hunknown : ‖u x - u y‖ ≤ M * dist x y ^ p :=
      hudiff x hx y hy
    have hforcing : ‖f x - f y‖ ≤ M * dist x y ^ p :=
      hfdiff x hx y hy
    exact ⟨hunknown, hforcing⟩
  · intro hwreg hSreg
    have hHreg : reg D H := hcorrected.2 hwreg hSreg
    have huGood : good u := huderiv hwreg
    have hfGood : good f := hfderiv hHreg
    exact ⟨huGood, hfGood⟩

end KnotHolonomy.ProofExecution20261113.OriginalTheScalarPhysicalRowsAndTheActualInverseMetricMeetTheUniformLocalBootstrapBounds
