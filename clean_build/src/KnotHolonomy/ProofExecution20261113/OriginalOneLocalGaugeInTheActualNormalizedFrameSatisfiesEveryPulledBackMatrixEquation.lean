import KnotHolonomy.ProofExecution20261113.OriginalAllFourActualGaugeRowsDefineOneSmoothCorrectedVelocityOperatorIncludingBothEndFaces
import KnotHolonomy.ProofExecution20261113.OriginalOneAdjointChartHasASingleSmoothMatrixCorrectionForAllActualConnectionRows
import KnotHolonomy.ProofExecution20261113.OriginalTheActualUniformChartRowsReadAlongEveryBoundedFamilyOfLiftedVelocities

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory Matrix
open scoped _root_.Topology ContDiff NNReal ENNReal BigOperators Matrix Matrix.Norms.Elementwise Pointwise
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open OriginalUnitBallDilationPreservesItsActualFormFiberNorms (E4 V)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (matrixRead)
set_option maxRecDepth 25000
set_option maxHeartbeats 22000000
set_option synthInstance.maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (bracket the_original_adjoint_rows_read_the_same_unitary_matrix)
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open OriginalAllFourActualGaugeRowsDefineOneSmoothCorrectedVelocityOperatorIncludingBothEndFaces OriginalOneAdjointChartHasASingleSmoothMatrixCorrectionForAllActualConnectionRows
open private gauge_equation_in_direction from
  KnotHolonomy.ProofExecution20261113.OriginalTheActualUniformChartRowsReadAlongEveryBoundedFamilyOfLiftedVelocities
set_option maxHeartbeats 182000000
set_option maxRecDepth 52000
set_option synthInstance.maxHeartbeats 2000000
set_option synthInstance.maxSize 4096

namespace KnotHolonomy.ProofExecution20261113.OriginalOneLocalGaugeInTheActualNormalizedFrameSatisfiesEveryPulledBackMatrixEquation

/-- Evaluate the classical gauge equation on the actual chart velocity. -/
private theorem gauge_on_chart_velocity
    (O : Set E4) (H : E4 → E4) (u₀ : E4 → Matrix2)
    (A B : Fin 4 → E4 → V)
    (hO : IsOpen O) (hu : ContDiffOn ℝ 1 u₀ O)
    (hrow : ∀ z ∈ O, ∀ j, fderiv ℝ u₀ z (S4StereographicMetric.basis j) =
      u₀ z * matrixRead (A j z) - matrixRead (B j z) * u₀ z)
    (x : E4) (hx : H x ∈ O) (hH : DifferentiableAt ℝ H x) :
    DifferentiableAt ℝ (u₀ ∘ H) x ∧
    ∀ v : E4,
      fderiv ℝ (u₀ ∘ H) x v =
        u₀ (H x) * (∑ j : Fin 4, (fderiv ℝ H x v) j • matrixRead (A j (H x))) -
          (∑ j : Fin 4, (fderiv ℝ H x v) j • matrixRead (B j (H x))) * u₀ (H x) := by
  have hd : DifferentiableAt ℝ u₀ (H x) :=
    (hu.differentiableOn_one (H x) hx).differentiableAt (hO.mem_nhds hx)
  refine ⟨hd.comp x hH, ?_⟩
  intro v
  have hbasis (j : Fin 4) :
      fderiv ℝ u₀ (H x) (S4StereographicMetric.basis j) +
          matrixRead (B j (H x)) * u₀ (H x) =
        u₀ (H x) * matrixRead (A j (H x)) := by
    rw [hrow (H x) hx j, sub_add_cancel]
  rw [fderiv_comp x hd hH]
  exact gauge_equation_in_direction (fderiv ℝ u₀ (H x)) (u₀ (H x))
    (fun j => A j (H x)) (fun j => B j (H x)) hbasis (fderiv ℝ H x v)

/-- Use the transported gauge on the open chart and the group identity outside.
At every chart point one neighborhood works for all directions. -/
private theorem gauge_with_local_matrix_values
    (W : Set E4) (T : E4 → Matrix2 →L[ℝ] Matrix2)
    (H : E4 → E4) (u : E4 → SU2)
    (hW : IsOpen W)
    (hgroup : ∀ x ∈ W, ∀ M ∈ SU2, T x M ∈ SU2) :
    ∃ g : E4 → SU2, ∀ x ∈ W,
      (fun y => (g y : Matrix2)) =ᶠ[𝓝 x]
        (fun y => T y (u (H y) : Matrix2)) := by
  classical
  let g : E4 → SU2 := fun x =>
    if hx : x ∈ W then
      ⟨T x (u (H x) : Matrix2), hgroup x hx _ (u (H x)).property⟩
    else 1
  refine ⟨g, ?_⟩
  intro x hx
  filter_upwards [hW.mem_nhds hx] with y hy
  simp only [g, dite_eq_left hy]

/-- The same matrix correction cancels the old reference row and retains
the transported perturbation. -/
private theorem corrected_source_reading
    (σ : V ≃ₗᵢ[ℝ] V) (T : Matrix2 →L[ℝ] Matrix2) (c : Matrix2)
    (r₀ r₁ d : V)
    (ht : ∀ a : V, T (matrixRead a) = matrixRead (σ a))
    (hc : c = matrixRead (r₁ - σ r₀)) :
    T (matrixRead (r₀ + d)) + c = matrixRead (r₁ + σ d) := by
  have hsub : ∀ a b : V, matrixRead (a - b) = matrixRead a - matrixRead b :=
    the_original_adjoint_rows_read_the_same_unitary_matrix.2.1
  have hadd : ∀ a b : V, matrixRead (a + b) = matrixRead a + matrixRead b :=
    the_original_adjoint_rows_read_the_same_unitary_matrix.2.2.1
  rw [ht, hc, map_add, hsub, hadd, hadd]
  abel

/-- A local matrix representative can be substituted into both sides of
the differential equation, including the ordinary Fréchet derivative. -/
private theorem transfer_local_gauge_equation
    (g G : E4 → Matrix2) (x v : E4)
    (a b a' b' : Matrix2)
    (heq : g =ᶠ[𝓝 x] G)
    (ha : a = a') (hb : b = b')
    (hG : fderiv ℝ G x v = G x * a - b * G x) :
    fderiv ℝ g x v = g x * a' - b' * g x := by
  have hd : fderiv ℝ g x = fderiv ℝ G x := heq.fderiv_eq
  have hv : g x = G x := heq.eq_of_nhds
  rw [hd, hv, ← ha, ← hb]
  exact hG

theorem the_single_chosen_gauge_in_the_normalized_frame_has_the_correct_equation_in_every_lifted_direction :
  ∀ (W : Set E4) (σ : E4 → V ≃ₗᵢ[ℝ] V),
    IsOpen W →
    ContDiffOn ℝ ∞ (fun x => (σ x).toContinuousLinearEquiv.toContinuousLinearMap) W →
    (∀ x ∈ W, ∃ D : Matrix2, D * star D = 1 ∧ star D * D = 1 ∧
      ∀ a : V, matrixRead (σ x a) = D * matrixRead a * star D) →
    ∀ (H : E4 → E4) (O : Set E4), ContDiffOn ℝ ∞ H W → IsOpen O → MapsTo H W O →
    ∃ P : E4 × (Fin 4 → V) → E4 →L[ℝ] Matrix2,
      ContDiffOn ℝ ∞ P (W ×ˢ Set.univ) ∧
      (∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
        (Z : Set E) (f : E → E4), IsOpen Z → ContDiffOn ℝ ∞ f Z → MapsTo f Z W →
        ContDiffOn ℝ ∞ (H ∘ f) Z ∧
        ContDiffOn ℝ ∞ (fun p : E × (Fin 4 → V) =>
          (P (f p.1, p.2)).comp (fderiv ℝ f p.1)) (Z ×ˢ Set.univ)) ∧
      ∀ (u : E4 → SU2) (A B : Fin 4 → E4 → V),
      let u₀ := fun x => (u x : Matrix2)
      ContDiffOn ℝ 1 u₀ O →
      (∀ z ∈ O, ∀ j, fderiv ℝ u₀ z (S4StereographicMetric.basis j) =
        u₀ z * matrixRead (A j z) - matrixRead (B j z) * u₀ z) →
      ∃ g : E4 → SU2,
        ∀ x ∈ W,
        (∀ D : Matrix2, D * star D = 1 →
          (∀ a : V, matrixRead (σ x a) = D * matrixRead a * star D) →
          (g x : Matrix2) = D * u₀ (H x) * star D) ∧
        let g₀ := fun x => (g x : Matrix2)
        DifferentiableAt ℝ g₀ x ∧
        ∀ (v : E4) (r₀ r₁ d : V),
        (∀ a : V, ∃ A B : E4 → V, A x = a ∧
          DifferentiableAt ℝ A x ∧ DifferentiableAt ℝ B x ∧
          (∀ᶠ y in 𝓝 x, B y = σ y (A y)) ∧
          fderiv ℝ B x v + bracket r₁ (B x) =
            σ x (fderiv ℝ A x v + bracket r₀ (A x))) →
        (∑ j : Fin 4, (fderiv ℝ H x v) j • matrixRead (A j (H x))) =
          matrixRead (r₀ + d) →
        fderiv ℝ g₀ x v = g₀ x * matrixRead (r₁ + σ x d) -
          P (x, fun j => B j (H x)) v * g₀ x := by
  intro W σ hW hσ hpoint H O hH hO hHO
  obtain ⟨T, R, hT, hR, hvalues, hat⟩ :=
    the_same_adjoint_observation_transports_all_the_classical_gauge_equations_with_one_smooth_shift
      W σ hW hσ hpoint
  obtain ⟨P, hP, hread, hpull⟩ :=
    a_single_smooth_velocity_operator_reads_every_corrected_four_tuple_and_restricts_to_each_smooth_face
      W H T R hW hH hT hR
  refine ⟨P, hP, ?_, ?_⟩
  · intro E _ _ Z f hZ hf hfW
    have h := hpull Z f hZ hf hfW
    exact ⟨h.1, h.2.1⟩
  intro u A B u₀ hu hrow
  have hgroup : ∀ x ∈ W, ∀ M ∈ SU2, T x M ∈ SU2 :=
    fun x hx => (hat x hx).2.1
  obtain ⟨g, hg⟩ := gauge_with_local_matrix_values W T H u hW hgroup
  refine ⟨g, ?_⟩
  intro x hx
  obtain ⟨hconj, _, htransport⟩ := hat x hx
  let U := u₀ ∘ H
  let G := fun y => T y (U y)
  let g₀ := fun y => (g y : Matrix2)
  have heq : g₀ =ᶠ[𝓝 x] G := hg x hx
  have hgx : g₀ x = G x := heq.eq_of_nhds
  refine ⟨?_, ?_⟩
  · intro D hD hreads
    exact hgx.trans (hconj D hD hreads (u₀ (H x)))
  have hdH : DifferentiableAt ℝ H x :=
    (hH.differentiableOn (by simp) x hx).differentiableAt (hW.mem_nhds hx)
  obtain ⟨hU, hderiv⟩ :=
    gauge_on_chart_velocity O H u₀ A B hO hu hrow x (hHO hx) hdH
  have hdT : DifferentiableAt ℝ T x :=
    (hT.differentiableOn (by simp) x hx).differentiableAt (hW.mem_nhds hx)
  have hG : DifferentiableAt ℝ G x := hdT.clm_apply hU
  have hdg : DifferentiableAt ℝ g₀ x := hG.congr_of_eventuallyEq heq
  refine ⟨hdg, ?_⟩
  intro v r₀ r₁ d hsections hsource
  obtain ⟨hshift, hequation⟩ := htransport v r₀ r₁ hsections
  let b := fun j : Fin 4 => B j (H x)
  let bval := ∑ j : Fin 4, (fderiv ℝ H x v) j • matrixRead (b j)
  have hUv : fderiv ℝ U x v = U x * matrixRead (r₀ + d) - bval * U x := by
    have h := hderiv v
    rw [hsource] at h
    exact h
  have hGv : fderiv ℝ G x v =
      G x * (T x (matrixRead (r₀ + d)) + R x v) -
        (T x bval + R x v) * G x :=
    (hequation U (matrixRead (r₀ + d)) bval hU hUv).2
  have ha : T x (matrixRead (r₀ + d)) + R x v =
      matrixRead (r₁ + σ x d) :=
    corrected_source_reading (σ x) (T x) (R x v) r₀ r₁ d (hvalues x) hshift
  have hb : T x bval + R x v = P (x,b) v :=
    (hread x hx b v).symm
  exact transfer_local_gauge_equation g₀ G x v
    (T x (matrixRead (r₀ + d)) + R x v) (T x bval + R x v)
    (matrixRead (r₁ + σ x d)) (P (x,b) v) heq ha hb hGv

end KnotHolonomy.ProofExecution20261113.OriginalOneLocalGaugeInTheActualNormalizedFrameSatisfiesEveryPulledBackMatrixEquation
