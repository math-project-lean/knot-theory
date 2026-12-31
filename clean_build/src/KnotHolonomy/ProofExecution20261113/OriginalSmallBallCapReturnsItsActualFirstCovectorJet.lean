import KnotHolonomy.ProofExecution20261113.OriginalSmoothBallCapSuppliesItsActualPhysicalP3Rows

noncomputable section

open Set Function
open scoped _root_.Topology ContDiff BigOperators

set_option autoImplicit false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalSmallBallCapReturnsItsActualFirstCovectorJet

open OriginalNormalZeroHalfSpaceJetsHaveTheirActualReflection (E E3 flatBasis)
open OriginalNormalZeroBallJetsHaveTheirActualFlatCapRows (E4 V)
open OriginalUnitBallHasItsActualInteriorAndCapPartition (Cap)
open OriginalBallCapHasItsActualNormalizedMetricAtTheBoundary (normalizedCollar)
open OriginalNormalizedBallCapCarriesItsActualCovectorCurl (physicalDir)
open OriginalNormalizedBallCapHasItsActualInverseAndPasting (normalizedReturn chartDomain)
open OriginalSmoothBallCapSuppliesItsActualPhysicalP3Rows
  (pastedValue pastedJet smoothSupportedNormalZero)

def flatCoordinate (v : E) : Fin 4 → ℝ :=
  Fin.cases v.1 (fun l : Fin 3 => v.2 l)

def inverseCoefficient (R : E4 → E) (i k : Fin 4) (x : E4) : ℝ :=
  flatCoordinate (fderiv ℝ R x (physicalDir k)) i

def ExpectedActualSmallCapFirstJetReturn : Prop :=
  ∀ (cap : Cap) (z : E3) (A : E3 ≃L[ℝ] E3) (U : Set E) (K : Set E4)
    (a : Fin 4 → E4 → V),
    IsOpen U → U ⊆ chartDomain z A →
    let F := normalizedCollar cap z A
    let R := normalizedReturn cap z A
    IsCompact K → K ⊆ F '' U → smoothSupportedNormalZero a K →
    let w := pastedValue U F a
    let J := pastedJet U F a
    ∀ x ∈ F '' U,
      (∀ k, a k x = ∑ i : Fin 4, inverseCoefficient R i k x • w i (R x)) ∧
      ∀ l k : Fin 4,
        fderiv ℝ (a k) x (physicalDir l) =
          (∑ i : Fin 4,
            fderiv ℝ (inverseCoefficient R i k) x (physicalDir l) • w i (R x)) +
          (∑ i : Fin 4, ∑ j : Fin 4,
            (inverseCoefficient R i k x * inverseCoefficient R j l x) • J j i (R x))

def ExpectedActualSmallCapCompactInverseCoefficients : Prop :=
  ∀ (cap : Cap) (z : E3) (A : E3 ≃L[ℝ] E3) (U : Set E) (K : Set E4),
    IsOpen U → U ⊆ chartDomain z A →
    let F := normalizedCollar cap z A
    let R := normalizedReturn cap z A
    IsCompact K → K ⊆ F '' U →
    ∃ M : ℝ, 0 < M ∧ ∀ x ∈ K, ∀ i k l : Fin 4,
      |inverseCoefficient R i k x| ≤ M ∧
      |fderiv ℝ (inverseCoefficient R i k) x (physicalDir l)| ≤ M

open OriginalUnitBallCapHasItsActualPaddedReturn (physicalCap)
open OriginalNormalizedBallCapCarriesItsActualCovectorCurl (flatDir jacobian pullbackValue)
open OriginalNormalizedBallCapHasItsActualInverseAndPasting
  (the_same_normalized_ball_cap_has_its_two_smooth_inverse_rows
   the_actual_restricted_normalized_cap_keeps_its_open_image_and_compact_return
   the_actual_normalized_cap_inverse_has_its_paired_compact_derivative_bounds)
open OriginalSmoothBallCapSuppliesItsActualPhysicalP3Rows (ExpectedActualPastedCapSmoothGreen)

set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

private def flatRead (i : Fin 4) : E →L[ℝ] ℝ :=
  Fin.cases (ContinuousLinearMap.fst ℝ ℝ E3)
    (fun l => (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 3 => ℝ) l).comp
      (ContinuousLinearMap.snd ℝ ℝ E3)) i

private theorem flat_read_apply (i : Fin 4) (v : E) :
    flatRead i v = flatCoordinate v i := by
  refine Fin.cases ?_ (fun _ => ?_) i <;> rfl

private theorem flat_basis_expansion (q : E) :
    (∑ i : Fin 4, flatCoordinate q i • flatBasis i) = q := by
  have h₃ : (∑ k : Fin 3, q.2 k • EuclideanSpace.basisFun (Fin 3) ℝ k) = q.2 := by
    simpa only [EuclideanSpace.basisFun_repr] using (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr q.2
  have hTangential :
      (∑ k : Fin 3, q.2 k • ((0 : ℝ), WithLp.toLp 2 (Pi.single k (1 : ℝ)))) =
        ((0 : ℝ), q.2) := by
    have h := congrArg (ContinuousLinearMap.inr ℝ ℝ E3) h₃
    simpa only [map_sum, map_smul, ContinuousLinearMap.inr_apply, EuclideanSpace.basisFun_apply,
      EuclideanSpace.single, PiLp.single] using h
  rw [Fin.sum_univ_succ]
  simp only [flatCoordinate, flatBasis, Fin.cases_zero, Fin.cases_succ]
  rw [hTangential]
  apply Prod.ext <;> simp

private theorem flat_linear_expansion (L : E →L[ℝ] V) (q : E) :
    L q = ∑ i : Fin 4, flatCoordinate q i • L (flatBasis i) := by
  calc
    L q = L (∑ i : Fin 4, flatCoordinate q i • flatBasis i) :=
      congrArg L (flat_basis_expansion q).symm
    _ = _ := by simp only [map_sum, map_smul]

private def inverseRead (i k : Fin 4) : (E4 →L[ℝ] E) →L[ℝ] ℝ :=
  (flatRead i).comp (ContinuousLinearMap.apply ℝ E (physicalDir k))

private theorem inverse_coefficient_eq (R : E4 → E) (i k : Fin 4) :
    inverseCoefficient R i k = inverseRead i k ∘ fderiv ℝ R := by
  funext x
  exact (flat_read_apply i (fderiv ℝ R x (physicalDir k))).symm

private theorem inverse_coefficient_derivative {R : E4 → E} {x : E4}
    (hD : DifferentiableAt ℝ (fderiv ℝ R) x) (i k l : Fin 4) :
    fderiv ℝ (inverseCoefficient R i k) x (physicalDir l) =
      flatCoordinate (fderiv ℝ (fderiv ℝ R) x (physicalDir l) (physicalDir k)) i := by
  rw [inverse_coefficient_eq, ((inverseRead i k).hasFDerivAt.comp x hD.hasFDerivAt).fderiv]
  exact flat_read_apply i _

private def physicalCovector (a : Fin 4 → V) : E4 →L[ℝ] V :=
  ∑ i : Fin 4, (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => ℝ) i).smulRight (a i)

private theorem physical_covector_apply (a : Fin 4 → V) (x : E4) :
    physicalCovector a x = ∑ i : Fin 4, x i • a i := by
  simp only [physicalCovector, sum_apply, ContinuousLinearMap.smulRight_apply]
  rfl

private theorem physical_covector_direction (a : Fin 4 → V) (k : Fin 4) :
    physicalCovector a (physicalDir k) = a k := by
  rw [physical_covector_apply]
  simp [physicalDir, S4StereographicMetric.basis]

private theorem value_returns (F : E → E4) (R : E4 → E) (U : Set E)
    (a : Fin 4 → E4 → V) (x : E4) (hU : R x ∈ U) (hFx : F (R x) = x)
    (hChain : (fderiv ℝ F (R x)).comp (fderiv ℝ R x) = ContinuousLinearMap.id ℝ E4)
    (k : Fin 4) :
    a k x = ∑ i : Fin 4, inverseCoefficient R i k x • pastedValue U F a i (R x) := by
  let α := physicalCovector (fun j => a j x)
  have hDir : fderiv ℝ F (R x) (fderiv ℝ R x (physicalDir k)) = physicalDir k :=
    congrArg (fun L : E4 →L[ℝ] E4 => L (physicalDir k)) hChain
  have hRead (i : Fin 4) :
      pastedValue U F a i (R x) = (α.comp (fderiv ℝ F (R x))) (flatBasis i) := by
    rw [pastedValue, indicator_of_mem hU, ContinuousLinearMap.comp_apply, physical_covector_apply]
    simp only [pullbackValue, jacobian, flatDir, hFx]
  calc
    a k x = α (physicalDir k) := (physical_covector_direction (fun j => a j x) k).symm
    _ = (α.comp (fderiv ℝ F (R x))) (fderiv ℝ R x (physicalDir k)) := by
      rw [ContinuousLinearMap.comp_apply, hDir]
    _ = _ := by
      rw [flat_linear_expansion]
      simp only [inverseCoefficient, hRead]

set_option backward.isDefEq.respectTransparency false in
private theorem finite_weighted_derivative
    (c : Fin 4 → E4 → ℝ) (w : Fin 4 → E → V) (R : E4 → E) (x v : E4)
    (hc : ∀ i, DifferentiableAt ℝ (c i) x)
    (hw : ∀ i, DifferentiableAt ℝ (w i) (R x)) (hR : DifferentiableAt ℝ R x) :
    fderiv ℝ (fun z => ∑ i : Fin 4, c i z • w i (R z)) x v =
      ∑ i : Fin 4, (fderiv ℝ (c i) x v • w i (R x) +
        c i x • fderiv ℝ (w i) (R x) (fderiv ℝ R x v)) := by
  have hcomp (i : Fin 4) : DifferentiableAt ℝ (w i ∘ R) x := (hw i).comp x hR
  let _ : NormedSpace ℝ V := inferInstance
  have hterm (i : Fin 4) : DifferentiableAt ℝ (fun z => c i z • w i (R z)) x :=
    DifferentiableAt.smul (𝕜' := ℝ) (hc i) (hcomp i)
  rw [fderiv_fun_sum (fun i _ => hterm i), sum_apply]
  apply Finset.sum_congr rfl
  intro i hi
  change fderiv ℝ (fun z => c i z • (w i ∘ R) z) x v = _
  rw [fderiv_fun_smul (𝕜' := ℝ) (c := c i) (f := w i ∘ R) (hc i) (hcomp i),
    fderiv_comp x (hw i) hR]
  exact add_comm _ _

private theorem same_cap_first_jet (hGreen : ExpectedActualPastedCapSmoothGreen) :
    ExpectedActualSmallCapFirstJetReturn := by
  intro cap z A U K a hU hSub F R hK hKSub ha w J
  rcases the_same_normalized_ball_cap_has_its_two_smooth_inverse_rows cap z A with
    ⟨_, hOpen, _, hR, _, _, _, hRight, _, _, _, hDerivative⟩
  obtain ⟨hImage, hImageOpen, _, _, _⟩ :=
    the_actual_restricted_normalized_cap_keeps_its_open_image_and_compact_return cap z A U hU hSub
  have hImage' : F '' U = physicalCap cap ∩ R ⁻¹' U := hImage
  have hOpen' : IsOpen (F '' U) := hImageOpen
  have hR' : ContDiffOn ℝ ∞ R (physicalCap cap) := hR
  have hw (i : Fin 4) : ContDiff ℝ ∞ (w i) :=
    ((hGreen cap z A U K a hU hSub hK hKSub ha).2.1 i).1
  have hValue (x : E4) (hx : x ∈ F '' U) (k : Fin 4) :
      a k x = ∑ i : Fin 4, inverseCoefficient R i k x • w i (R x) := by
    have hx' : x ∈ physicalCap cap ∩ R ⁻¹' U := hImage' ▸ hx
    exact value_returns F R U a x hx'.2 (hRight hx'.1) (hDerivative x hx'.1) k
  have hDR : ContDiffOn ℝ ∞ (fderiv ℝ R) (physicalCap cap) :=
    hR'.fderiv_of_isOpen hOpen (by simp)
  intro x hx
  refine ⟨hValue x hx, ?_⟩
  intro l k
  have hxCap : x ∈ physicalCap cap := (hImage' ▸ hx).1
  have hRAt : DifferentiableAt ℝ R x :=
    (hR'.differentiableOn (by simp) x hxCap).differentiableAt (hOpen.mem_nhds hxCap)
  have hCAt (i : Fin 4) : DifferentiableAt ℝ (inverseCoefficient R i k) x := by
    rw [inverse_coefficient_eq]
    exact ((inverseRead i k).contDiff.comp_contDiffOn hDR |>.differentiableOn (by simp)
      x hxCap).differentiableAt (hOpen.mem_nhds hxCap)
  have hEq : a k =ᶠ[nhds x] (fun y => ∑ i : Fin 4, inverseCoefficient R i k y • w i (R y)) :=
    Filter.Eventually.mono (hOpen'.mem_nhds hx) (fun y hy => hValue y hy k)
  rw [hEq.fderiv_eq, finite_weighted_derivative _ w R x (physicalDir l) hCAt
    (fun i => (hw i).differentiable (by simp) (R x)) hRAt, Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [flat_linear_expansion, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [smul_smul]
  rfl

theorem the_same_small_cap_returns_its_actual_first_covector_jet :
    ExpectedActualSmallCapFirstJetReturn := by
  exact same_cap_first_jet
    OriginalSmoothBallCapSuppliesItsActualPhysicalP3Rows.the_same_normal_zero_smooth_cap_has_its_actual_half_green_rows

private theorem abs_flat_coordinate_le_norm (v : E) (i : Fin 4) :
    |flatCoordinate v i| ≤ ‖v‖ := by
  refine Fin.cases ?_ (fun l => ?_) i
  · simpa only [flatCoordinate, Fin.cases_zero, Prod.norm_def, Real.norm_eq_abs] using
      (le_max_left ‖v.1‖ ‖v.2‖)
  · rw [flatCoordinate, Fin.cases_succ, ← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le (p := 2) v.2 l).trans (le_max_right ‖v.1‖ ‖v.2‖)

private theorem physical_direction_norm (k : Fin 4) : ‖physicalDir k‖ = 1 := by
  simp [physicalDir, S4StereographicMetric.basis]

private theorem norm_physical_application_le {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (T : E4 →L[ℝ] W) (k : Fin 4) : ‖T (physicalDir k)‖ ≤ ‖T‖ := by
  simpa only [physical_direction_norm, mul_one] using T.le_opNorm (physicalDir k)

theorem the_same_small_cap_inverse_has_its_compact_coefficient_bounds :
    ExpectedActualSmallCapCompactInverseCoefficients := by
  intro cap z A U K hU hSub F R hK hKSub
  rcases the_same_normalized_ball_cap_has_its_two_smooth_inverse_rows cap z A with
    ⟨_, hOpen, _, hR, _, _, _, hRight, _, _, _, _⟩
  obtain ⟨hImage, _, _, _, hCompactReturn⟩ :=
    the_actual_restricted_normalized_cap_keeps_its_open_image_and_compact_return cap z A U hU hSub
  have hImage' : F '' U = physicalCap cap ∩ R ⁻¹' U := hImage
  have hR' : ContDiffOn ℝ ∞ R (physicalCap cap) := hR
  have hKReturn : IsCompact (R '' K) ∧ R '' K ⊆ U := by
    exact ⟨(hCompactReturn K hK hKSub).1, (hCompactReturn K hK hKSub).2.1⟩
  obtain ⟨M, hM, hBound⟩ :=
    the_actual_normalized_cap_inverse_has_its_paired_compact_derivative_bounds
      cap z A (R '' K) hKReturn.1 (hKReturn.2.trans hSub)
  refine ⟨M, hM, ?_⟩
  intro x hx i k l
  have hxImage : x ∈ F '' U := hKSub hx
  have hxCap : x ∈ physicalCap cap := (hImage' ▸ hxImage).1
  have hFx : F (R x) = x := hRight hxCap
  have hxR : R x ∈ R '' K := ⟨x, hx, rfl⟩
  have hPair : ‖fderiv ℝ R (F (R x))‖ ≤ M ∧ ‖fderiv ℝ (fderiv ℝ R) (F (R x))‖ ≤ M :=
    (hBound (R x) hxR).2.2
  rw [hFx] at hPair
  have hDR : ContDiffOn ℝ ∞ (fderiv ℝ R) (physicalCap cap) :=
    hR'.fderiv_of_isOpen hOpen (by simp)
  have hD : DifferentiableAt ℝ (fderiv ℝ R) x :=
    (hDR.differentiableOn (by simp) x hxCap).differentiableAt (hOpen.mem_nhds hxCap)
  constructor
  · exact (abs_flat_coordinate_le_norm _ i).trans
      ((norm_physical_application_le _ k).trans hPair.1)
  · rw [inverse_coefficient_derivative hD]
    exact (abs_flat_coordinate_le_norm _ i).trans
      ((norm_physical_application_le _ k).trans
        ((norm_physical_application_le _ l).trans hPair.2))

#print axioms the_same_small_cap_returns_its_actual_first_covector_jet
#print axioms the_same_small_cap_inverse_has_its_compact_coefficient_bounds

end KnotHolonomy.ProofExecution20261113.OriginalSmallBallCapReturnsItsActualFirstCovectorJet
