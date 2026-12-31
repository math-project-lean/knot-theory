import KnotHolonomy.ProofExecution20261113.OriginalCoulombOverlapHasItsActualRelativeGauge
import KnotHolonomy.ProofExecution20261113.OriginalRelativeCoulombOverlapKeepsItsActualLimit
import KnotHolonomy.ProofExecution20261113.OriginalCoulombOverlapWindowsShareTheirActualSubsequence
import KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Tactic.NoncommRing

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
set_option maxRecDepth 18000
set_option maxHeartbeats 56000000

namespace KnotHolonomy.ProofExecution20261113.OriginalPhysicalComparisonHasItsExactWeakIntertwiningDefect

private theorem adjointMemLp
    {ν : Measure E4} {p : ℝ≥0∞} {f : E4 → Matrix2}
    (hf : MemLp f p ν) :
    MemLp (fun x => star (f x)) p ν := by
  have entry (M : Matrix2) (i j : Fin 2) : ‖M i j‖ ≤ ‖M‖ :=
    (norm_le_pi_norm (M i) j).trans (norm_le_pi_norm M i)
  have bound (M : Matrix2) : ‖star M‖ ≤ ‖M‖ := by
    refine (Matrix.norm_le_iff (norm_nonneg M)).2 fun i j => ?_
    change ‖star (M j i)‖ ≤ ‖M‖
    rw [norm_star]
    exact entry M j i
  have hm : AEStronglyMeasurable (fun x => star (f x)) ν :=
    continuous_star.comp_aestronglyMeasurable hf.aestronglyMeasurable
  apply hf.of_le_mul (c := 1) hm
  filter_upwards with x
  rw [one_mul]
  exact bound (f x)

private theorem compactPairing
    {O : Set E4} {ψ : E4 → ℝ} {K : E4 → Matrix2}
    (hψ : Continuous ψ) (hc : HasCompactSupport ψ)
    (hs : tsupport ψ ⊆ O)
    (hK : MemLp K ⊤ (volume.restrict O)) :
    Integrable (fun x => ψ x • K x) volume ∧
    (∫ x, ψ x • K x ∂(volume.restrict O)) =
      ∫ x, ψ x • K x ∂volume := by
  have vanishes (x : E4) (hx : x ∉ O) : ψ x • K x = 0 := by
    have hnot : x ∉ tsupport ψ := fun ht => hx (hs ht)
    rw [image_eq_zero_of_notMem_tsupport hnot, zero_smul]
  have subset : Function.support (fun x => ψ x • K x) ⊆ O := by
    intro x hx
    by_contra hn
    exact hx (vanishes x hn)
  have scalar : Integrable ψ (volume.restrict O) :=
    (hψ.integrable_of_hasCompactSupport hc (μ := volume)).integrableOn
  have localPair : IntegrableOn (fun x => ψ x • K x) O volume :=
    scalar.smul_of_top_left hK
  refine ⟨(integrableOn_iff_integrable_of_support_subset subset).mp localPair, ?_⟩
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  exact vanishes

private theorem comparisonRows
    (O : Set E4) (H : E4 → Matrix2)
    (hO : IsOpen O) (hOB : O ⊆ Ball)
    (hH : ContDiffOn ℝ 1 H O)
    (hbound : ∃ C : ℝ, ∀ x ∈ O, ‖H x‖ ≤ C ∧
      ∀ k, ‖fderiv ℝ H x (S4StereographicMetric.basis k)‖ ≤ C) :
    let ν := (volume : Measure E4).restrict O
    let R := fun k x => fderiv ℝ H x (S4StereographicMetric.basis k)
    MemLp H ⊤ ν ∧
      ∀ k, MemLp (R k) 2 ν ∧ overlapWeakDerivative O H (R k) k := by
  intro ν R
  let _ : IsFiniteMeasure ν := ⟨by
    change volume.restrict O univ < ⊤
    rw [Measure.restrict_apply_univ]
    exact (measure_mono hOB).trans_lt measure_ball_lt_top⟩
  obtain ⟨C, hC⟩ := hbound
  have bounded (K : E4 → Matrix2) (hc : ContinuousOn K O)
      (hb : ∀ x ∈ O, ‖K x‖ ≤ C) : MemLp K ⊤ ν := by
    apply memLp_top_of_bound (hc.aestronglyMeasurable hO.measurableSet) C
    filter_upwards [ae_restrict_mem hO.measurableSet] with x hx
    exact hb x hx
  have htop : MemLp H ⊤ ν :=
    bounded H hH.continuousOn fun x hx => (hC x hx).1
  refine ⟨htop, fun k => ?_⟩
  have hR : ContinuousOn (R k) O :=
    (hH.continuousOn_fderiv_of_isOpen hO le_rfl).clm_apply continuousOn_const
  have rtop : MemLp (R k) ⊤ ν :=
    bounded (R k) hR fun x hx => (hC x hx).2 k
  have rtwo : MemLp (R k) 2 ν := rtop.mono_exponent le_top
  refine ⟨rtwo, ?_⟩
  intro φ hφ hc hs
  let v := S4StereographicMetric.basis k
  have dcont : Continuous (direction φ k) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have dcompact : HasCompactSupport (direction φ k) :=
    hc.fderiv_apply ℝ v
  have dsub : tsupport (direction φ k) ⊆ tsupport φ :=
    tsupport_fderiv_apply_subset ℝ v
  obtain ⟨leftInt, leftEq⟩ :=
    compactPairing hφ.continuous hc hs rtop
  obtain ⟨rightInt, rightEq⟩ :=
    compactPairing dcont dcompact (dsub.trans hs) htop
  have valueInt : Integrable (fun x => φ x • H x) volume :=
    (compactPairing hφ.continuous hc hs htop).1
  have diffTest : ∀ x ∈ tsupport H, DifferentiableAt ℝ φ x :=
    fun x _ => hφ.differentiable (by simp) x
  have diffMiddle : ∀ x ∈ tsupport φ, DifferentiableAt ℝ H x := by
    intro x hx
    have inside : x ∈ O := hs hx
    have nh : O ∈ 𝓝 x := hO.mem_nhds inside
    exact (hH.differentiableOn one_ne_zero x inside).differentiableAt nh
  refine ⟨leftInt.norm.integrableOn, rightInt.norm.integrableOn, ?_⟩
  calc
    _ = ∫ x, φ x • R k x ∂volume := leftEq
    _ = -(∫ x, direction φ k x • H x ∂volume) :=
      integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable
        (f := φ) (g := H) (v := v) rightInt leftInt valueInt diffTest diffMiddle
    _ = _ := congrArg Neg.neg rightEq.symm

private theorem productRows
    (O : Set E4) (hO : IsOpen O) (hOB : O ⊆ Ball)
    (L H T : E4 → Matrix2)
    (P R Q : Fin 4 → E4 → Matrix2)
    (hl : MemLp L ⊤ (volume.restrict O))
    (hh : MemLp H ⊤ (volume.restrict O))
    (ht : MemLp T ⊤ (volume.restrict O))
    (hp : ∀ k, MemLp (P k) 2 (volume.restrict O) ∧
      overlapWeakDerivative O L (P k) k)
    (hr : ∀ k, MemLp (R k) 2 (volume.restrict O) ∧
      overlapWeakDerivative O H (R k) k)
    (hq : ∀ k, MemLp (Q k) 2 (volume.restrict O) ∧
      overlapWeakDerivative O T (Q k) k) :
    let ν := (volume : Measure E4).restrict O
    let Z := fun x => star (L x) * H x * T x
    let D := fun k x =>
      (star (P k x) * H x + star (L x) * R k x) * T x +
      star (L x) * H x * Q k x
    MemLp Z ⊤ ν ∧
      ∀ k, MemLp (D k) 2 ν ∧ overlapWeakDerivative O Z (D k) k := by
  intro ν Z D
  let S := fun x => star (L x)
  let J := fun x => S x * H x
  let dS := fun k x => star (P k x)
  let dJ := fun k x => dS k x * H x + S x * R k x
  have sTop : MemLp S ⊤ ν := adjointMemLp hl
  have first (k : Fin 4) :
      MemLp J ⊤ ν ∧ MemLp (dJ k) 2 ν ∧
        overlapWeakDerivative O J (dJ k) k := by
    obtain ⟨pTwo, pWeak⟩ := hp k
    obtain ⟨rTwo, rWeak⟩ := hr k
    have sTwo : MemLp (dS k) 2 ν := adjointMemLp pTwo
    have sWeak : overlapWeakDerivative O S (dS k) k :=
      the_actual_weak_matrix_star_keeps_its_transposed_derivative
        O L (P k) k pWeak
    exact the_actual_bounded_weak_matrix_product_keeps_its_ordered_derivative
      O 2 S H (dS k) (R k) k hO hOB (Or.inl rfl)
      sTop hh sTwo rTwo sWeak rWeak
  have second (k : Fin 4) :
      MemLp Z ⊤ ν ∧ MemLp (D k) 2 ν ∧
        overlapWeakDerivative O Z (D k) k := by
    obtain ⟨jTop, jTwo, jWeak⟩ := first k
    obtain ⟨qTwo, qWeak⟩ := hq k
    exact the_actual_bounded_weak_matrix_product_keeps_its_ordered_derivative
      O 2 J T (dJ k) (Q k) k hO hOB (Or.inl rfl)
      jTop ht jTwo qTwo jWeak qWeak
  exact ⟨(second 0).1, fun k => (second k).2⟩

private theorem physicalCancellation
    (U W : SU2) (A B a b : V) (P Q H R : Matrix2)
    (hp : P = (U : Matrix2) * matrixRead A - matrixRead a * (U : Matrix2))
    (hq : Q = (W : Matrix2) * matrixRead B - matrixRead b * (W : Matrix2)) :
    let S := star (U : Matrix2)
    let Z := S * H * (W : Matrix2)
    let D := (star P * H + S * R) * (W : Matrix2) + S * H * Q
    D + matrixRead A * Z - Z * matrixRead B =
      S * (R + matrixRead a * H - H * matrixRead b) * (W : Matrix2) := by
  intro S Z D
  have left : (↑(U⁻¹ : SU2) : Matrix2) * (U : Matrix2) = 1 := by
    change ((U⁻¹ * U : SU2) : Matrix2) = 1
    simp
  have right : (U : Matrix2) * S = 1 :=
    Unitary.mul_star_self_of_mem U.property.1
  have inverse : (↑(U⁻¹ : SU2) : Matrix2) = S := by
    calc
      _ = (↑(U⁻¹ : SU2) : Matrix2) * ((U : Matrix2) * S) := by
        rw [right, mul_one]
      _ = S := by rw [← mul_assoc, left, one_mul]
  have cancel : S * (U : Matrix2) = 1 := by
    rw [← inverse, left]
  have inverseRow : star P = -(matrixRead A * S) + S * matrixRead a := by
    have firstTerm :
        S * ((U : Matrix2) * matrixRead A) * S = matrixRead A * S := by
      rw [← mul_assoc S (U : Matrix2), cancel, one_mul]
    have secondTerm :
        S * (matrixRead a * (U : Matrix2)) * S = S * matrixRead a := by
      rw [← mul_assoc S (matrixRead a), mul_assoc (S * matrixRead a), right, mul_one]
    calc
      star P = -(S * P * S) := by
        rw [the_actual_gauge_star_row_recovers_its_inverse_derivative U A a P hp, inverse]
      _ = -(matrixRead A * S - S * matrixRead a) := by
        rw [hp, mul_sub, sub_mul, firstTerm, secondTerm]
      _ = _ := by abel
  have identity (s h w r α β γ η : Matrix2) :
      ((-(α * s) + s * γ) * h + s * r) * w +
        s * h * (w * β - η * w) +
        α * (s * h * w) - s * h * w * β =
      s * (r + γ * h - h * η) * w := by
    noncomm_ring
  dsimp only [D, Z]
  rw [inverseRow, hq]
  exact identity S H (W : Matrix2) R
    (matrixRead A) (matrixRead B) (matrixRead a) (matrixRead b)

theorem the_actual_inverse_middle_and_forward_gauges_have_one_weak_derivative_and_their_exact_physical_error_row :
  ∀ (O : Set E4) (G F : GaugeSecondJet) (U W : E4 → SU2)
    (A B a b : Fin 4 → E4 → V) (H : E4 → Matrix2),
    let ν := (volume : Measure E4).restrict O
    let e := S4StereographicMetric.basis
    let Z := fun x => star (U x : Matrix2) * H x * (W x : Matrix2)
    let E := fun k x => fderiv ℝ H x (e k) +
      matrixRead (a k x) * H x - H x * matrixRead (b k x)
    IsOpen O → O ⊆ Ball → weakMatrixSecond G → weakMatrixSecond F →
    ((fun x => G.1 x) =ᵐ[μ] fun x => (U x : Matrix2)) →
    ((fun x => F.1 x) =ᵐ[μ] fun x => (W x : Matrix2)) →
    (∀ᵐ x ∂μ, ∀ k, G.2.1 k x = (U x : Matrix2) * matrixRead (A k x) -
      matrixRead (a k x) * (U x : Matrix2)) →
    (∀ᵐ x ∂μ, ∀ k, F.2.1 k x = (W x : Matrix2) * matrixRead (B k x) -
      matrixRead (b k x) * (W x : Matrix2)) →
    ContDiffOn ℝ 1 H O →
    (∃ C : ℝ, ∀ x ∈ O, ‖H x‖ ≤ C ∧ ∀ k, ‖fderiv ℝ H x (e k)‖ ≤ C) →
    MemLp Z ⊤ ν ∧
    ∃ D : Fin 4 → E4 → Matrix2,
      (∀ k, MemLp (D k) 2 ν ∧ overlapWeakDerivative O Z (D k) k) ∧
      ∀ᵐ x ∂ν, ∀ k,
        D k x + matrixRead (A k x) * Z x - Z x * matrixRead (B k x) =
          star (U x : Matrix2) * E k x * (W x : Matrix2) := by
  intro O G F U W A B a b H ν e Z E hO hOB hG hF hU hW hP hQ hH hbound
  let L := fun x => (U x : Matrix2)
  let T := fun x => (W x : Matrix2)
  let P := fun k (x : E4) => G.2.1 k x
  let Q := fun k (x : E4) => F.2.1 k x
  let R := fun k x => fderiv ℝ H x (e k)
  let D := fun k x =>
    (star (P k x) * H x + star (L x) * R k x) * T x +
    star (L x) * H x * Q k x
  obtain ⟨leftTop, leftRows⟩ :=
    the_actual_weak_gauges_restrict_to_their_original_overlap O G U hO hOB hG hU
  obtain ⟨rightTop, rightRows⟩ :=
    the_actual_weak_gauges_restrict_to_their_original_overlap O F W hO hOB hF hW
  obtain ⟨middleTop, middleRows⟩ :=
    comparisonRows O H hO hOB hH hbound
  have assembled : MemLp Z ⊤ ν ∧
      ∀ k, MemLp (D k) 2 ν ∧ overlapWeakDerivative O Z (D k) k :=
    productRows O hO hOB L H T P R Q
      leftTop middleTop rightTop leftRows middleRows rightRows
  refine ⟨assembled.1, D, assembled.2, ?_⟩
  have restrict : ν ≤ μ := Measure.restrict_mono hOB le_rfl
  have firstEquation : ∀ᵐ x ∂ν, ∀ k,
      P k x = L x * matrixRead (A k x) - matrixRead (a k x) * L x :=
    ae_mono restrict hP
  have secondEquation : ∀ᵐ x ∂ν, ∀ k,
      Q k x = T x * matrixRead (B k x) - matrixRead (b k x) * T x :=
    ae_mono restrict hQ
  filter_upwards [firstEquation, secondEquation] with x hp hq k
  exact physicalCancellation (U x) (W x)
    (A k x) (B k x) (a k x) (b k x)
    (P k x) (Q k x) (H x) (R k x) (hp k) (hq k)

end KnotHolonomy.ProofExecution20261113.OriginalPhysicalComparisonHasItsExactWeakIntertwiningDefect
