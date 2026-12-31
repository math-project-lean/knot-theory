import KnotHolonomy.ProofExecution20261113.OriginalASDWeakStabilizerRecoversItsSmoothParallelLine
import KnotHolonomy.ProofExecution20261113.OriginalWeakTransitionsRecoverTheirActualSmoothNativeRows
import KnotHolonomy.ProofExecution20261113.OriginalCoulombOverlapHasItsActualRelativeGauge
import KnotHolonomy.ProofExecution20261113.OriginalRelativeCoulombOverlapKeepsItsActualLimit
import KnotHolonomy.ProofExecution20261113.OriginalCoulombOverlapWindowsShareTheirActualSubsequence
import KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory Matrix
open scoped _root_.Topology ContDiff NNReal ENNReal BigOperators Matrix Matrix.Norms.Elementwise Pointwise
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 Ball V)
open OriginalCoulombOverlapHasItsActualRelativeGauge
open OriginalSmoothDilationGaugeHasItsActualUniformMatrixJets (direction)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (matrixRead)
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 900000
set_option maxHeartbeats 15000000
open OriginalUnitBallSecondWeakJetsHaveTheirActualSymmetry (μ)
open OriginalH1GaugeHasItsActualWeakSecondJet (GaugeSecondJet weakMatrixSecond)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 20000000
open scoped BoundedContinuousFunction
open OriginalRelativeCoulombOverlapKeepsItsActualLimit
open OriginalCoulombOverlapWindowsShareTheirActualSubsequence
open OriginalGoodBallCoulombHasItsSameHolderFields (WholeWeakRow)
set_option maxHeartbeats 34000000
open OriginalWeakTransitionsRecoverTheirActualSmoothNativeRows (actualTransitionDerivative
  the_actual_four_matrix_rows_rebuild_their_real_continuous_derivative)
open scoped InnerProductSpace
set_option maxRecDepth 18000
open private weak_local_hasFDerivAt coordBasis from
  KnotHolonomy.ProofExecution20261113.OriginalASDWeakStabilizerRecoversItsSmoothParallelLine

namespace KnotHolonomy.ProofExecution20261113.OriginalContinuousFirstComparisonRowsRecoverTheirActualClassicalDerivatives

-- Localize a scalar pairing before changing its representative.  The
-- outer set O may be nonmeasurable.  Restricting twice only uses W ⊆ O.
private theorem read_window_pairing
    {O W : Set E4} (hWO : W ⊆ O)
    {u U : E4 → Matrix2} {ψ : E4 → ℝ}
    (hψ : Continuous ψ) (hs : tsupport ψ ⊆ W)
    (hu : AEStronglyMeasurable u (volume.restrict O))
    (hn : Integrable (fun y => ‖ψ y • u y‖) (volume.restrict O))
    (he : U =ᵐ[volume.restrict W] u)
    (L : Matrix2 →L[ℝ] ℝ) :
    (∫ y, L (U y) * ψ y) =
      L (∫ y, ψ y • u y ∂(volume.restrict O)) := by
  have hmeas : AEStronglyMeasurable
      (fun y => ψ y • u y) (volume.restrict O) :=
    hψ.aestronglyMeasurable.smul hu
  have hint : Integrable (fun y => ψ y • u y) (volume.restrict O) :=
    (integrable_norm_iff hmeas).mp hn
  have hzero (y : E4) (hy : y ∉ W) : ψ y = 0 :=
    image_eq_zero_of_notMem_tsupport (f := ψ) (fun h => hy (hs h))
  have hleft :
      (∫ y in W, L (U y) * ψ y) = (∫ y, L (U y) * ψ y) := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    rw [hzero y hy, mul_zero]
  have hright :
      (∫ y in W, L (ψ y • u y) ∂(volume.restrict O)) =
        (∫ y, L (ψ y • u y) ∂(volume.restrict O)) := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    rw [hzero y hy, zero_smul, map_zero]
  have hpair :
      (fun y => L (U y) * ψ y) =ᵐ[volume.restrict W]
        (fun y => L (ψ y • u y)) := by
    filter_upwards [he] with y hy
    rw [hy, map_smul, smul_eq_mul, mul_comm]
  calc
    (∫ y, L (U y) * ψ y) =
        (∫ y in W, L (U y) * ψ y) := hleft.symm
    _ = (∫ y in W, L (ψ y • u y)) := integral_congr_ae hpair
    _ = (∫ y in W, L (ψ y • u y) ∂(volume.restrict O)) := by
      rw [Measure.restrict_restrict_of_subset hWO]
    _ = (∫ y, L (ψ y • u y) ∂(volume.restrict O)) := hright
    _ = L (∫ y, ψ y • u y ∂(volume.restrict O)) :=
      L.integral_comp_comm hint

-- Retain the sign and order of the two scalar factors required by
-- weak_local_hasFDerivAt, including for the differentiated test.
private theorem window_scalar_weak_row
    {O W : Set E4} (hWO : W ⊆ O)
    {f d H D : E4 → Matrix2} {k : Fin 4}
    (hf : MemLp f ⊤ (volume.restrict O))
    (hd : MemLp d 6 (volume.restrict O))
    (hw : overlapWeakDerivative O f d k)
    (he : H =ᵐ[volume.restrict W] f)
    (hed : D =ᵐ[volume.restrict W] d)
    (L : Matrix2 →L[ℝ] ℝ)
    (φ : E4 → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ W) :
    (∫ y, L (D y) * φ y) =
      -(∫ y, L (H y) * direction φ k y) := by
  have hsO : tsupport φ ⊆ O := hs.trans hWO
  obtain ⟨hnD, hnF, hidentity⟩ := hw φ hφ hc hsO
  have hcDir : Continuous (direction φ k) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hsDir : tsupport (direction φ k) ⊆ tsupport φ :=
    tsupport_fderiv_apply_subset ℝ (S4StereographicMetric.basis k)
  have hDpair :
      (∫ y, L (D y) * φ y) =
        L (∫ y, φ y • d y ∂(volume.restrict O)) :=
    read_window_pairing hWO hφ.continuous hs
      hd.aestronglyMeasurable hnD hed L
  have hFpair :
      (∫ y, L (H y) * direction φ k y) =
        L (∫ y, direction φ k y • f y ∂(volume.restrict O)) :=
    read_window_pairing hWO hcDir (hsDir.trans hs)
      hf.aestronglyMeasurable hnF he L
  calc
    (∫ y, L (D y) * φ y) =
        L (∫ y, φ y • d y ∂(volume.restrict O)) := hDpair
    _ = L (-(∫ y, direction φ k y • f y ∂(volume.restrict O))) :=
      congrArg L hidentity
    _ = -(L (∫ y, direction φ k y • f y ∂(volume.restrict O))) :=
      map_neg L _
    _ = -(∫ y, L (H y) * direction φ k y) :=
      congrArg Neg.neg hFpair.symm

private theorem window_derivative_continuous
    {W : Set E4} {D : Fin 4 → E4 → Matrix2}
    (hD : ∀ k, ContinuousOn (D k) W) :
    ContinuousOn
      (fun x => actualTransitionDerivative (fun k => D k x)) W := by
  let T (k : Fin 4) : Matrix2 →L[ℝ] E4 →L[ℝ] Matrix2 :=
    ContinuousLinearMap.smulRightL ℝ E4 Matrix2
      (innerSL ℝ (S4StereographicMetric.basis k))
  have hterm (k : Fin 4) :
      ContinuousOn (fun x => T k (D k x)) W :=
    (T k).continuous.comp_continuousOn (hD k)
  have hsum :
      ContinuousOn (fun x => ∑ k, T k (D k x)) W :=
    continuousOn_finsetSum Finset.univ fun k _ => hterm k
  have heq (x : E4) :
      actualTransitionDerivative (fun k => D k x) =
        ∑ k, T k (D k x) := by
    unfold actualTransitionDerivative
    apply Finset.sum_congr rfl
    intro k _
    rfl
  exact hsum.congr (fun x _ => heq x)

private theorem window_scalar_has_derivative
    {W : Set E4} (hW : IsOpen W)
    {H : E4 → Matrix2} {D : Fin 4 → E4 → Matrix2}
    (hH : ContinuousOn H W)
    (hA : ContinuousOn
      (fun x => actualTransitionDerivative (fun k => D k x)) W)
    (L : Matrix2 →L[ℝ] ℝ)
    (hw : ∀ (k : Fin 4) (φ : E4 → ℝ),
      ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ W →
      (∫ y, L (D k y) * φ y) =
        -(∫ y, L (H y) * direction φ k y)) :
    ∀ x ∈ W, HasFDerivAt (fun y => L (H y))
      (L.comp (actualTransitionDerivative (fun k => D k x))) x := by
  let A (y : E4) := actualTransitionDerivative (fun k => D k y)
  let B (y : E4) := L.comp (A y)
  have hLH : ContinuousOn (fun y => L (H y)) W :=
    L.continuous.comp_continuousOn hH
  have hL : ContinuousOn (fun _ : E4 => L) W := continuousOn_const
  have hB : ContinuousOn B W := hL.clm_comp hA
  have hbasis (i : Fin 4) :
      coordBasis i = S4StereographicMetric.basis i := by
    change EuclideanSpace.basisFun (Fin 4) ℝ i =
      EuclideanSpace.single i (1 : ℝ)
    exact EuclideanSpace.basisFun_apply _ _ _
  have hread (y : E4) (i : Fin 4) :
      A y (S4StereographicMetric.basis i) = D i y :=
    the_actual_four_matrix_rows_rebuild_their_real_continuous_derivative.1
      (fun k => D k y) i
  have hrow (y : E4) (i : Fin 4) :
      B y (coordBasis i) = L (D i y) := by
    change L (A y (coordBasis i)) = L (D i y)
    rw [hbasis i, hread y i]
  refine weak_local_hasFDerivAt hW hLH hB ?_
  intro i φ hφ hc hs
  calc
    (∫ y, B y (coordBasis i) * φ y) =
        (∫ y, L (D i y) * φ y) := by
      apply integral_congr_ae
      exact Eventually.of_forall fun y => congrArg (fun z : ℝ => z * φ y) (hrow y i)
    _ = -(∫ y, L (H y) * direction φ i y) := hw i φ hφ hc hs
    _ = -(∫ y, L (H y) * fderiv ℝ φ y (coordBasis i)) := by
      simp only [hbasis i, direction]

-- The same finite basis expansion reconstructs both the original function
-- and the proposed derivative on every tangent vector.
private theorem matrix_derivative_of_all_readings
    {H : E4 → Matrix2} {x : E4} {A : E4 →L[ℝ] Matrix2}
    (h : ∀ L : Matrix2 →L[ℝ] ℝ,
      HasFDerivAt (fun y => L (H y)) (L.comp A) x) :
    HasFDerivAt H A x := by
  let b := Module.finBasis ℝ Matrix2
  let L (j : Fin (Module.finrank ℝ Matrix2)) : Matrix2 →L[ℝ] ℝ :=
    (b.coord j).toContinuousLinearMap
  have hexpand (z : Matrix2) :
      (∑ j, L j z • b j) = z := by
    change (∑ j, b.repr z j • b j) = z
    exact b.sum_repr z
  let F (j : Fin (Module.finrank ℝ Matrix2)) (y : E4) :=
    L j (H y) • b j
  let P (j : Fin (Module.finrank ℝ Matrix2)) : E4 →L[ℝ] Matrix2 :=
    ((L j).comp A).smulRight (b j)
  have hF (j : Fin (Module.finrank ℝ Matrix2)) :
      HasFDerivAt (F j) (P j) x :=
    (h (L j)).smul_const (b j)
  have hsum :
      HasFDerivAt (fun y => ∑ j, F j y) (∑ j, P j) x :=
    HasFDerivAt.fun_sum (A := F) (A' := P) (u := Finset.univ)
      (fun j _ => hF j)
  have hvalues : (fun y => ∑ j, F j y) = H := by
    funext y
    exact hexpand (H y)
  have hmaps : (∑ j, P j) = A := by
    apply ContinuousLinearMap.ext
    intro v
    calc
      (∑ j, P j) v =
          ∑ j, P j v := by rw [_root_.sum_apply]
      _ = ∑ j, L j (A v) • b j := by
        apply Finset.sum_congr rfl
        intro j _
        rfl
      _ = A v := hexpand (A v)
  rw [hvalues, hmaps] at hsum
  exact hsum

theorem a_continuous_pair_and_its_continuous_first_weak_rows_already_recover_the_actual_matrix_derivative :
  ∀ (O W : Set E4) (f : E4 → Matrix2) (d : Fin 4 → E4 → Matrix2)
    (H : E4 → Matrix2) (D : Fin 4 → E4 → Matrix2),
    let η := (volume : Measure E4).restrict O
    let ρ := (volume : Measure E4).restrict W
    IsOpen W → W ⊆ O →
    MemLp f ⊤ η → (∀ k, MemLp (d k) 6 η ∧ overlapWeakDerivative O f (d k) k) →
    ContinuousOn H W → (∀ k, ContinuousOn (D k) W) →
    H =ᵐ[ρ] f → (∀ k, D k =ᵐ[ρ] d k) →
    ContDiffOn ℝ 1 H W ∧
    (∀ x ∈ W, HasFDerivAt H (actualTransitionDerivative (fun k => D k x)) x) ∧
    ∀ k x, x ∈ W → fderiv ℝ H x (S4StereographicMetric.basis k) = D k x := by
  intro O W f d H D η ρ hW hWO hf hd hH hD he hed
  let A (x : E4) : E4 →L[ℝ] Matrix2 :=
    actualTransitionDerivative (fun k => D k x)
  have hA : ContinuousOn A W :=
    window_derivative_continuous hD
  have hscalar (L : Matrix2 →L[ℝ] ℝ) :
      ∀ x ∈ W, HasFDerivAt (fun y => L (H y)) (L.comp (A x)) x := by
    refine window_scalar_has_derivative (D := D) hW hH hA L ?_
    intro k φ hφ hc hs
    have hdk : MemLp (d k) 6 η := (hd k).1
    have hwk : overlapWeakDerivative O f (d k) k := (hd k).2
    have hek : D k =ᵐ[ρ] d k := hed k
    exact window_scalar_weak_row hWO hf hdk hwk he hek L φ hφ hc hs
  have hderiv (x : E4) (hx : x ∈ W) :
      HasFDerivAt H (A x) x := by
    apply matrix_derivative_of_all_readings
    intro L
    exact hscalar L x hx
  have heq : EqOn (fderiv ℝ H) A W :=
    fun x hx => (hderiv x hx).fderiv
  have hcont : ContinuousOn (fderiv ℝ H) W := by
    apply hA.congr
    intro x hx
    exact heq hx
  have hdiff : DifferentiableOn ℝ H W := by
    intro x hx
    have hpoint : DifferentiableAt ℝ H x :=
      (hderiv x hx).differentiableAt
    exact hpoint.differentiableWithinAt
  have hclassical : ContDiffOn ℝ 1 H W := by
    change ContDiffOn ℝ ((0 : ℕ∞ω) + 1) H W
    rw [contDiffOn_succ_iff_fderiv_of_isOpen hW]
    refine ⟨hdiff, ?_, contDiffOn_zero.mpr hcont⟩
    intro h
    simp at h
  refine ⟨hclassical, hderiv, ?_⟩
  intro k x hx
  calc
    fderiv ℝ H x (S4StereographicMetric.basis k) =
        A x (S4StereographicMetric.basis k) := by rw [heq hx]
    _ = D k x :=
      the_actual_four_matrix_rows_rebuild_their_real_continuous_derivative.1
        (fun j => D j x) k

end KnotHolonomy.ProofExecution20261113.OriginalContinuousFirstComparisonRowsRecoverTheirActualClassicalDerivatives
