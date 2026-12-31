import KnotHolonomy.ProofExecution20261113.OriginalASDWeakStabilizerRecoversItsSmoothParallelLine
import KnotHolonomy.ProofExecution20261113.OriginalLocalWeakSixJetsHaveTheirActualSupportedApproximation
import Mathlib.Analysis.Quaternion

noncomputable section

open Set Filter MeasureTheory
open scoped _root_.Topology ContDiff BigOperators
open KnotHolonomy.ProofExecution20261113
open OriginalUnitBallSecondWeakJetsHaveTheirActualSmoothCriticalCore (E4 D)
open OriginalLocalWeakSixJetsHaveTheirActualSupportedApproximation (weakSixLocalDirection)
open private weak_local_hasFDerivAt coordBasis from
  KnotHolonomy.ProofExecution20261113.OriginalASDWeakStabilizerRecoversItsSmoothParallelLine

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 900000
set_option maxHeartbeats 20000000
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ProofExecution20261113.OriginalTheContinuousQuaternionAndItsActualWeakRowsHaveOneClassicalDerivative

-- The continuity assumptions only concern U. Both the product and its
-- compact support are global because the scalar test vanishes off U.
private theorem integrable_test_product
    {U : Set E4} (hU : IsOpen U)
    {f : E4 → Quaternion ℝ} (hf : ContinuousOn f U)
    {ψ : E4 → ℝ} (hψ : Continuous ψ)
    (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ U) :
    Integrable (fun y => ψ y • f y) (volume : Measure E4) := by
  have hsprod : tsupport (fun y => ψ y • f y) ⊆ U :=
    (tsupport_smul_subset_left ψ f).trans hs
  have hcont : Continuous (fun y => ψ y • f y) :=
    (hψ.continuousOn.smul hf).continuous_of_tsupport_subset hU hsprod
  have hcompact : HasCompactSupport (fun y => ψ y • f y) :=
    hc.smul_right (f' := f)
  exact hcont.integrable_of_hasCompactSupport hcompact

-- Put the reading on the left of the test, in the order used in the
-- scalar regularity theorem. Only the product must be integrable.
private theorem read_test_integral
    {U : Set E4} (hU : IsOpen U)
    {f : E4 → Quaternion ℝ} (hf : ContinuousOn f U)
    {ψ : E4 → ℝ} (hψ : Continuous ψ)
    (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ U)
    (L : Quaternion ℝ →L[ℝ] ℝ) :
    (∫ y, L (f y) * ψ y) = L (∫ y in U, ψ y • f y) := by
  have hint : Integrable (fun y => ψ y • f y) (volume : Measure E4) :=
    integrable_test_product hU hf hψ hc hs
  have hrestrict :
      (∫ y in U, ψ y • f y) = (∫ y, ψ y • f y) := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    have hzero : ψ y = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hy (hs h))
    rw [hzero, zero_smul]
  calc
    (∫ y, L (f y) * ψ y) = (∫ y, L (ψ y • f y)) := by
      apply integral_congr_ae
      refine Eventually.of_forall ?_
      intro y
      change L (f y) * ψ y = L (ψ y • f y)
      rw [map_smul, smul_eq_mul, mul_comm]
    _ = L (∫ y, ψ y • f y) := L.integral_comp_comm hint
    _ = L (∫ y in U, ψ y • f y) := congrArg L hrestrict.symm

private theorem scalar_weak_direction
    {U : Set E4} (hU : IsOpen U)
    {f d : E4 → Quaternion ℝ} {i : Fin 4}
    (hf : ContinuousOn f U) (hd : ContinuousOn d U)
    (hw : weakSixLocalDirection U f d i)
    (L : Quaternion ℝ →L[ℝ] ℝ)
    (φ : E4 → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ U) :
    (∫ y, L (d y) * φ y) = -(∫ y, L (f y) * D φ i y) := by
  have hD : Continuous (D φ i) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hcD : HasCompactSupport (D φ i) :=
    hc.fderiv_apply ℝ (S4StereographicMetric.basis i)
  have hsub : tsupport (D φ i) ⊆ tsupport φ :=
    tsupport_fderiv_apply_subset ℝ (S4StereographicMetric.basis i)
  have htest :
      (∫ y in U, φ y • d y) = -(∫ y in U, D φ i y • f y) :=
    hw φ hφ hc hs
  have hread := read_test_integral hU hf hD hcD (hsub.trans hs) L
  calc
    (∫ y, L (d y) * φ y) = L (∫ y in U, φ y • d y) :=
      read_test_integral hU hd hφ.continuous hc hs L
    _ = L (-(∫ y in U, D φ i y • f y)) := congrArg L htest
    _ = -L (∫ y in U, D φ i y • f y) := map_neg L _
    _ = -(∫ y, L (f y) * D φ i y) := congrArg Neg.neg hread.symm

-- This single map is used for every real reading and every direction.
private def actualDerivative
    (g : Fin 4 → E4 → Quaternion ℝ) (x : E4) :
    E4 →L[ℝ] Quaternion ℝ :=
  ∑ i : Fin 4, (EuclideanSpace.proj (𝕜 := ℝ) i).smulRight (g i x)

private theorem actualDerivative_apply
    (g : Fin 4 → E4 → Quaternion ℝ) (x v : E4) :
    actualDerivative g x v = ∑ i : Fin 4, v i • g i x := by
  unfold actualDerivative
  rw [_root_.sum_apply]
  rfl

private theorem actualDerivative_single
    (g : Fin 4 → E4 → Quaternion ℝ) (x : E4) (i : Fin 4) :
    actualDerivative g x (EuclideanSpace.single i (1 : ℝ)) = g i x := by
  rw [actualDerivative_apply]
  simp

private theorem actualDerivative_continuous
    {U : Set E4} {g : Fin 4 → E4 → Quaternion ℝ}
    (hg : ∀ i, ContinuousOn (g i) U) :
    ContinuousOn (actualDerivative g) U := by
  let T (i : Fin 4) : Quaternion ℝ →L[ℝ] E4 →L[ℝ] Quaternion ℝ :=
    ContinuousLinearMap.smulRightL ℝ E4 (Quaternion ℝ)
      (EuclideanSpace.proj (𝕜 := ℝ) i)
  have hterm (i : Fin 4) :
      ContinuousOn (fun x => T i (g i x)) U :=
    (T i).continuous.comp_continuousOn (hg i)
  have hsum :
      ContinuousOn (fun x => ∑ i, T i (g i x)) U :=
    continuousOn_finsetSum Finset.univ fun i _ => hterm i
  apply hsum.congr
  intro x _
  unfold actualDerivative
  apply Finset.sum_congr rfl
  intro i _
  rfl

private theorem coordBasis_single (i : Fin 4) :
    coordBasis i = EuclideanSpace.single i (1 : ℝ) := by
  change EuclideanSpace.basisFun (Fin 4) ℝ i = _
  exact EuclideanSpace.basisFun_apply _ _ _

private theorem read_actualDerivative
    (g : Fin 4 → E4 → Quaternion ℝ)
    (L : Quaternion ℝ →L[ℝ] ℝ) (y : E4) (i : Fin 4) :
    (L.comp (actualDerivative g y)) (coordBasis i) = L (g i y) := by
  change L (actualDerivative g y (coordBasis i)) = _
  rw [coordBasis_single, actualDerivative_single]

private theorem scalar_hasFDerivAt
    {U : Set E4} (hU : IsOpen U)
    {f : E4 → Quaternion ℝ} {g : Fin 4 → E4 → Quaternion ℝ}
    (hf : ContinuousOn f U) (hg : ∀ i, ContinuousOn (g i) U)
    (hw : ∀ i, weakSixLocalDirection U f (g i) i)
    (hA : ContinuousOn (actualDerivative g) U)
    (L : Quaternion ℝ →L[ℝ] ℝ) :
    ∀ x ∈ U, HasFDerivAt (fun y => L (f y))
      (L.comp (actualDerivative g x)) x := by
  let B (y : E4) := L.comp (actualDerivative g y)
  have hLf : ContinuousOn (fun y => L (f y)) U :=
    L.continuous.comp_continuousOn hf
  have hL : ContinuousOn (fun _ : E4 => L) U := continuousOn_const
  have hB : ContinuousOn B U := hL.clm_comp hA
  refine weak_local_hasFDerivAt hU hLf hB ?_
  intro i φ hφ hc hs
  have htest := scalar_weak_direction hU hf (hg i) (hw i) L φ hφ hc hs
  calc
    (∫ y, B y (coordBasis i) * φ y) =
        (∫ y, L (g i y) * φ y) := by
      apply integral_congr_ae
      refine Eventually.of_forall ?_
      intro y
      exact congrArg (fun r : ℝ => r * φ y) (read_actualDerivative g L y i)
    _ = -(∫ y, L (f y) * D φ i y) := htest
    _ = -(∫ y, L (f y) * fderiv ℝ φ y (coordBasis i)) := by
      simp only [coordBasis_single, D, S4StereographicMetric.basis]

-- Use the same orthonormal basis for the values and the differential.
private def reading
    (b : OrthonormalBasis (Fin 4) ℝ (Quaternion ℝ)) (j : Fin 4) :
    Quaternion ℝ →L[ℝ] ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) j).comp
    b.repr.toContinuousLinearEquiv.toContinuousLinearMap

private theorem expand_value
    (b : OrthonormalBasis (Fin 4) ℝ (Quaternion ℝ)) (z : Quaternion ℝ) :
    (∑ j, reading b j z • b j) = z := by
  change (∑ j, b.repr z j • b j) = z
  exact b.sum_repr z

private theorem expand_derivative
    (b : OrthonormalBasis (Fin 4) ℝ (Quaternion ℝ))
    (A : E4 →L[ℝ] Quaternion ℝ) :
    (∑ j, ((reading b j).comp A).smulRight (b j)) = A := by
  apply ContinuousLinearMap.ext
  intro v
  rw [_root_.sum_apply]
  exact expand_value b (A v)

private theorem assemble_four_readings
    (b : OrthonormalBasis (Fin 4) ℝ (Quaternion ℝ))
    {f : E4 → Quaternion ℝ} {x : E4} {A : E4 →L[ℝ] Quaternion ℝ}
    (h : ∀ j, HasFDerivAt (fun y => reading b j (f y))
      ((reading b j).comp A) x) :
    HasFDerivAt f A x := by
  let F (j : Fin 4) (y : E4) := reading b j (f y) • b j
  let P (j : Fin 4) : E4 →L[ℝ] Quaternion ℝ :=
    ((reading b j).comp A).smulRight (b j)
  have hterm (j : Fin 4) :
      HasFDerivAt (F j) (P j) x :=
    (h j).smul_const (b j)
  have hsum :
      HasFDerivAt (fun y => ∑ j, F j y) (∑ j, P j) x :=
    HasFDerivAt.fun_sum (A := F) (A' := P) (u := Finset.univ)
      (fun j _ => hterm j)
  have hvalues : (fun y => ∑ j, F j y) = f := by
    funext y
    exact expand_value b (f y)
  have hmaps : (∑ j, P j) = A := expand_derivative b A
  rw [hvalues, hmaps] at hsum
  exact hsum

private theorem quaternion_hasFDerivAt
    {U : Set E4} (hU : IsOpen U)
    {f : E4 → Quaternion ℝ} {g : Fin 4 → E4 → Quaternion ℝ}
    (hf : ContinuousOn f U) (hg : ∀ i, ContinuousOn (g i) U)
    (hw : ∀ i, weakSixLocalDirection U f (g i) i)
    (hA : ContinuousOn (actualDerivative g) U) :
    ∀ x ∈ U, HasFDerivAt f (actualDerivative g x) x := by
  let b : OrthonormalBasis (Fin 4) ℝ (Quaternion ℝ) :=
    OrthonormalBasis.ofRepr Quaternion.linearIsometryEquivTuple
  have hcoeff (j : Fin 4) :
      ∀ x ∈ U, HasFDerivAt (fun y => reading b j (f y))
        ((reading b j).comp (actualDerivative g x)) x :=
    scalar_hasFDerivAt hU hf hg hw hA (reading b j)
  intro x hx
  exact assemble_four_readings b fun j => hcoeff j x hx

private theorem classical_on_open
    {U : Set E4} (hU : IsOpen U)
    {f : E4 → Quaternion ℝ} {A : E4 → E4 →L[ℝ] Quaternion ℝ}
    (hA : ContinuousOn A U)
    (hd : ∀ x ∈ U, HasFDerivAt f (A x) x) :
    ContDiffOn ℝ 1 f U := by
  have hdiff : DifferentiableOn ℝ f U := by
    intro x hx
    exact (hd x hx).differentiableAt.differentiableWithinAt
  have heq : EqOn (fderiv ℝ f) A U := by
    intro x hx
    exact (hd x hx).fderiv
  have hcont : ContinuousOn (fderiv ℝ f) U :=
    hA.congr heq
  change ContDiffOn ℝ ((0 : ℕ∞ω) + 1) f U
  rw [contDiffOn_succ_iff_fderiv_of_isOpen hU]
  refine ⟨hdiff, ?_, contDiffOn_zero.mpr hcont⟩
  intro h
  simp at h

theorem the_continuous_quaternion_and_its_actual_weak_rows_have_one_classical_derivative :
  ∀ U : Set E4, IsOpen U →
    ∀ (f : E4 → Quaternion ℝ) (g : Fin 4 → E4 → Quaternion ℝ),
    ContinuousOn f U →
    (∀ i, ContinuousOn (g i) U) →
    (∀ i, weakSixLocalDirection U f (g i) i) →
    ContDiffOn ℝ 1 f U ∧
    ∀ i x, x ∈ U →
      fderiv ℝ f x (EuclideanSpace.single i (1 : ℝ)) = g i x := by
  intro U hU f g hf hg hw
  have hA : ContinuousOn (actualDerivative g) U :=
    actualDerivative_continuous hg
  have hd : ∀ x ∈ U, HasFDerivAt f (actualDerivative g x) x :=
    quaternion_hasFDerivAt hU hf hg hw hA
  refine ⟨classical_on_open hU hA hd, ?_⟩
  intro i x hx
  rw [(hd x hx).fderiv]
  exact actualDerivative_single g x i

private theorem checkedExpected :
  ∀ U : Set E4, IsOpen U →
    ∀ (f : E4 → Quaternion ℝ) (g : Fin 4 → E4 → Quaternion ℝ),
    ContinuousOn f U →
    (∀ i, ContinuousOn (g i) U) →
    (∀ i, weakSixLocalDirection U f (g i) i) →
    ContDiffOn ℝ 1 f U ∧
    ∀ i x, x ∈ U →
      fderiv ℝ f x (EuclideanSpace.single i (1 : ℝ)) = g i x := the_continuous_quaternion_and_its_actual_weak_rows_have_one_classical_derivative

end KnotHolonomy.ProofExecution20261113.OriginalTheContinuousQuaternionAndItsActualWeakRowsHaveOneClassicalDerivative
