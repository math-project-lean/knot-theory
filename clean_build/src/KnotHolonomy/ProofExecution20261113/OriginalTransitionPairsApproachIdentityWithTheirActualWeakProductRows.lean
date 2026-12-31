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

namespace KnotHolonomy.ProofExecution20261113.OriginalTransitionPairsApproachIdentityWithTheirActualWeakProductRows

private theorem adjointNorm (M : Matrix2) : ‖star M‖ = ‖M‖ := by
  have entry (A : Matrix2) (i j : Fin 2) : ‖A i j‖ ≤ ‖A‖ :=
    (norm_le_pi_norm (A i) j).trans (norm_le_pi_norm A i)
  apply le_antisymm
  · refine (Matrix.norm_le_iff (norm_nonneg M)).2 fun i j => ?_
    change ‖star (M j i)‖ ≤ ‖M‖
    rw [norm_star]
    exact entry M j i
  · refine (Matrix.norm_le_iff (norm_nonneg (star M))).2 fun i j => ?_
    have h := entry (star M) j i
    change ‖star (M i j)‖ ≤ ‖star M‖ at h
    rwa [norm_star] at h

private theorem weakPairOnOpenWindow
    (O : Set E4) (h : ℕ → E4 → Matrix2) (D : ℕ → Fin 4 → E4 → Matrix2)
    (hO : IsOpen O) (hOB : O ⊆ Ball)
    (rows : ∀ n, MemLp (h n) ⊤ (volume.restrict O) ∧
      ∀ k, MemLp (D n k) ⊤ (volume.restrict O) ∧ overlapWeakDerivative O (h n) (D n k) k)
    (m n : ℕ) :
    let η := (volume : Measure E4).restrict O
    let H := fun x => h m x * star (h n x)
    let J := fun k x => D m k x * star (h n x) + h m x * star (D n k x)
    MemLp H ⊤ η ∧ ∀ k, MemLp (J k) 6 η ∧ overlapWeakDerivative O H (J k) k := by
  intro η H J
  letI : IsFiniteMeasure η := ⟨by
    change volume.restrict O univ < ⊤
    rw [Measure.restrict_apply_univ]
    exact (measure_mono hOB).trans_lt measure_ball_lt_top⟩
  have adjointTop (f : E4 → Matrix2) (hf : MemLp f ⊤ η) :
      MemLp (fun x => star (f x)) ⊤ η := by
    have hmeas : AEStronglyMeasurable (fun x => star (f x)) η :=
      continuous_star.comp_aestronglyMeasurable hf.aestronglyMeasurable
    apply hf.of_le_mul (c := 1) hmeas
    exact Eventually.of_forall fun x => by rw [one_mul, adjointNorm]
  have rightTop := adjointTop (h n) (rows n).1
  have paired (k : Fin 4) :
      MemLp H ⊤ η ∧ MemLp (J k) 6 η ∧ overlapWeakDerivative O H (J k) k := by
    obtain ⟨hm, hwm⟩ := (rows m).2 k
    obtain ⟨hn, hwn⟩ := (rows n).2 k
    have hm6 : MemLp (D m k) 6 η := by
      have ht : MemLp (D m k) ⊤ η := hm
      exact ht.mono_exponent le_top
    have hn6 : MemLp (fun x => star (D n k x)) 6 η :=
      (adjointTop (D n k) hn).mono_exponent le_top
    have hstar := the_actual_weak_matrix_star_keeps_its_transposed_derivative
      O (h n) (D n k) k hwn
    exact the_actual_bounded_weak_matrix_product_keeps_its_ordered_derivative
      O 6 (h m) (fun x => star (h n x)) (D m k) (fun x => star (D n k x)) k
      hO hOB (Or.inr rfl) (rows m).1 rightTop hm6 hn6 hwm hstar
  exact ⟨(paired 0).1, fun k => (paired k).2⟩

private theorem continuousPairRepresentsBothRows
    {K : Set E4} {h : ℕ → E4 → Matrix2} {D : ℕ → Fin 4 → E4 → Matrix2}
    {L : OverlapWindowLimit K} (hl : OverlapWindowLimitOf h D L) (m n : ℕ) :
    let W := fun x : ↥K => L.rep m x * star (L.rep n x)
    let T := fun k (x : ↥K) =>
      L.firstRep m k x * star (L.rep n x) + L.rep m x * star (L.firstRep n k x)
    Continuous W ∧ (∀ k, Continuous (T k)) ∧
      ∀ᵐ x ∂(volume : Measure E4).restrict K, ∀ hx : x ∈ K,
        W ⟨x,hx⟩ = h m x * star (h n x) ∧
        ∀ k, T k ⟨x,hx⟩ = D m k x * star (h n x) + h m x * star (D n k x) := by
  intro W T
  have cm := (L.rep m).continuous
  have cn := (L.rep n).continuous.star
  refine ⟨cm.mul cn, ?_, ?_⟩
  · intro k
    have left := (L.firstRep m k).continuous.mul cn
    have right := cm.mul (L.firstRep n k).continuous.star
    exact left.add right
  · have allRows (r : ℕ) :
        ∀ᵐ x ∂(volume : Measure E4).restrict K, ∀ k, ∀ hx : x ∈ K,
          L.firstRep r k ⟨x,hx⟩ = D r k x :=
      eventually_all.mpr fun k => hl.2.1 r k
    filter_upwards [hl.1 m, hl.1 n, allRows m, allRows n] with x hm hn dm dn
    intro hx
    constructor
    · dsimp only [W]
      rw [hm hx, hn hx]
    · intro k
      dsimp only [T]
      rw [dm k hx, dn k hx, hm hx, hn hx]

private theorem uniformMixedProduct
    {K : Set E4} (f g : ℕ → (K →ᵇ Matrix2)) (a b : K →ᵇ Matrix2)
    (hf : Tendsto f atTop (𝓝 a)) (hg : Tendsto g atTop (𝓝 b))
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ p : ℕ × ℕ in atTop, ∀ x : ↥K,
      ‖f p.1 x * star (g p.2 x) - a x * star (b x)‖ < δ := by
  obtain ⟨C, hC, _, bound⟩ :=
    OriginalSmoothDilationGaugeHasItsActualUniformMatrixJets.the_actual_special_unitary_chart_matrices_have_their_uniform_bounds.2
  have fstTop : Tendsto (@Prod.fst ℕ ℕ) atTop atTop := by
    rw [← prod_atTop_atTop_eq]
    exact tendsto_fst
  have sndTop : Tendsto (@Prod.snd ℕ ℕ) atTop atTop := by
    rw [← prod_atTop_atTop_eq]
    exact tendsto_snd
  have hf' : Tendsto (fun p : ℕ × ℕ => f p.1) atTop (𝓝 a) := hf.comp fstTop
  have hg' : Tendsto (fun p : ℕ × ℕ => g p.2) atTop (𝓝 b) := hg.comp sndTop
  have df : Tendsto (fun p : ℕ × ℕ => ‖f p.1 - a‖) atTop (𝓝 0) := by
    simpa only [sub_self, norm_zero] using (hf'.sub (tendsto_const_nhds (x := a))).norm
  have dg : Tendsto (fun p : ℕ × ℕ => ‖g p.2 - b‖) atTop (𝓝 0) := by
    simpa only [sub_self, norm_zero] using (hg'.sub (tendsto_const_nhds (x := b))).norm
  let E := fun p : ℕ × ℕ =>
    C * ‖f p.1 - a‖ * ‖g p.2‖ + C * ‖a‖ * ‖g p.2 - b‖
  have small : Tendsto E atTop (𝓝 0) := by
    have left := ((tendsto_const_nhds (x := C)).mul df).mul hg'.norm
    have right := (tendsto_const_nhds (x := C * ‖a‖)).mul dg
    simpa only [E, mul_zero, zero_mul, add_zero] using left.add right
  filter_upwards [small.eventually (gt_mem_nhds hδ)] with p hp
  intro x
  have estimate (u v : K →ᵇ Matrix2) :
      ‖u x * star (v x)‖ ≤ C * ‖u‖ * ‖v‖ := by
    apply (bound (u x) (star (v x))).trans
    rw [adjointNorm]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (u.norm_coe_le_norm x) hC.le)
      (v.norm_coe_le_norm x) (norm_nonneg _) (mul_nonneg hC.le (norm_nonneg _))
  have split :
      f p.1 x * star (g p.2 x) - a x * star (b x) =
      (f p.1 - a) x * star (g p.2 x) + a x * star ((g p.2 - b) x) := by
    change _ = (f p.1 x - a x) * star (g p.2 x) + a x * star (g p.2 x - b x)
    rw [sub_mul, star_sub, mul_sub, sub_add_sub_cancel]
  rw [split]
  exact lt_of_le_of_lt ((norm_add_le _ _).trans
    (add_le_add (estimate (f p.1 - a) (g p.2)) (estimate a (g p.2 - b)))) hp

private theorem interiorDiagonal
    {K : Set E4} (L : OverlapWindowLimit K)
    (unit : ∀ x ∈ interior K, onAmbient L.value x ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ)
    (row : ∀ k x, ∃ a b : V, L.firstValue k x =
      L.value x * matrixRead b - matrixRead a * L.value x)
    (x : ↥K) (hx : x.val ∈ interior K) :
    L.value x * star (L.value x) = 1 ∧
    ∀ k, L.firstValue k x * star (L.value x) + L.value x * star (L.firstValue k x) = 0 := by
  classical
  have hu : L.value x ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
    have he : onAmbient L.value x.val = L.value x := by simp [onAmbient, x.property]
    rw [← he]
    exact unit x.val hx
  let U : SU2 := ⟨L.value x, hu⟩
  have cancel : L.value x * star (L.value x) = 1 :=
    Unitary.mul_star_self_of_mem hu.1
  have invLeft : (↑(U⁻¹ : SU2) : Matrix2) * L.value x = 1 := by
    change ((U⁻¹ * U : SU2) : Matrix2) = 1
    simp
  have invStar : (↑(U⁻¹ : SU2) : Matrix2) = star (L.value x) := by
    calc
      _ = (↑(U⁻¹ : SU2) : Matrix2) * (L.value x * star (L.value x)) := by
        rw [cancel, mul_one]
      _ = star (L.value x) := by rw [← mul_assoc, invLeft, one_mul]
  refine ⟨cancel, ?_⟩
  intro k
  obtain ⟨a, b, hP⟩ := row k x
  have hstar := the_actual_gauge_star_row_recovers_its_inverse_derivative
    U b a (L.firstValue k x) hP
  rw [invStar] at hstar
  rw [hstar, mul_neg, ← mul_assoc, ← mul_assoc, cancel, one_mul, add_neg_cancel]

theorem the_quotients_of_two_late_transitions_have_their_true_weak_row_and_approach_identity_in_both_slots :
  ∀ (O K : Set E4) (h : ℕ → E4 → Matrix2) (D : ℕ → Fin 4 → E4 → Matrix2)
    (L : OverlapWindowLimit K),
    let η := (volume : Measure E4).restrict O
    let H := fun m n x => h m x * star (h n x)
    let J := fun m n k x => D m k x * star (h n x) + h m x * star (D n k x)
    let W := fun m n (x : ↥K) => L.rep m x * star (L.rep n x)
    let T := fun m n k (x : ↥K) =>
      L.firstRep m k x * star (L.rep n x) + L.rep m x * star (L.firstRep n k x)
    IsOpen O → O ⊆ Ball → IsCompact K → K ⊆ O →
    (∀ n, MemLp (h n) ⊤ η ∧ ∀ k, MemLp (D n k) ⊤ η ∧ overlapWeakDerivative O (h n) (D n k) k) →
    OverlapWindowLimitOf h D L →
    (∀ x ∈ interior K, onAmbient L.value x ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) →
    (∀ k x, ∃ a b : V, L.firstValue k x =
      L.value x * matrixRead b - matrixRead a * L.value x) →
    (∀ m n, MemLp (H m n) ⊤ η ∧
      (∀ k, MemLp (J m n k) 6 η ∧ overlapWeakDerivative O (H m n) (J m n k) k) ∧
      Continuous (W m n) ∧ (∀ k, Continuous (T m n k)) ∧
      ∀ᵐ x ∂(volume : Measure E4).restrict K, ∀ hx : x ∈ K,
        W m n ⟨x,hx⟩ = H m n x ∧ ∀ k, T m n k ⟨x,hx⟩ = J m n k x) ∧
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ∀ x : ↥K, x.val ∈ interior K →
      ‖W m n x - 1‖ < ε ∧ ∀ k, ‖T m n k x‖ < ε := by
  intro O K h D L η H J W T hO hOB _hK _hKO rows hl unit row
  constructor
  · intro m n
    obtain ⟨hH, hJ⟩ := weakPairOnOpenWindow O h D hO hOB rows m n
    exact ⟨hH, hJ, continuousPairRepresentsBothRows hl m n⟩
  · intro ε hε
    have hrep : Tendsto L.rep atTop (𝓝 L.value) := hl.2.2.1
    have hfirst : ∀ k, Tendsto (fun n => L.firstRep n k) atTop (𝓝 (L.firstValue k)) :=
      hl.2.2.2.1
    have valueBound := uniformMixedProduct L.rep L.rep L.value L.value hrep hrep hε
    have leftBound :
        ∀ᶠ p : ℕ × ℕ in atTop, ∀ k, ∀ x : ↥K,
          ‖L.firstRep p.1 k x * star (L.rep p.2 x) -
            L.firstValue k x * star (L.value x)‖ < ε / 2 := by
      apply eventually_all.mpr
      intro k
      exact uniformMixedProduct (fun n => L.firstRep n k) L.rep
        (L.firstValue k) L.value (hfirst k) hrep (half_pos hε)
    have rightBound :
        ∀ᶠ p : ℕ × ℕ in atTop, ∀ k, ∀ x : ↥K,
          ‖L.rep p.1 x * star (L.firstRep p.2 k x) -
            L.value x * star (L.firstValue k x)‖ < ε / 2 := by
      apply eventually_all.mpr
      intro k
      exact uniformMixedProduct L.rep (fun n => L.firstRep n k)
        L.value (L.firstValue k) hrep (hfirst k) (half_pos hε)
    obtain ⟨N, hN⟩ := eventually_atTop_prod_self.mp
      (valueBound.and (leftBound.and rightBound))
    refine ⟨N, ?_⟩
    intro m hm n hn x hx
    obtain ⟨hv, hlm, hrn⟩ := hN m n hm hn
    obtain ⟨hid, hzero⟩ := interiorDiagonal L unit row x hx
    constructor
    · rw [← hid]
      exact hv x
    · intro k
      let A := L.firstRep m k x * star (L.rep n x)
      let B := L.rep m x * star (L.firstRep n k x)
      let a := L.firstValue k x * star (L.value x)
      let b := L.value x * star (L.firstValue k x)
      have hz : a + b = 0 := hzero k
      have ha : ‖A - a‖ < ε / 2 := hlm k x
      have hb : ‖B - b‖ < ε / 2 := hrn k x
      have split : T m n k x = (A - a) + (B - b) := by
        change A + B = _
        rw [sub_add_sub_comm, hz, sub_zero]
      rw [split]
      calc
        _ ≤ ‖A - a‖ + ‖B - b‖ := norm_add_le _ _
        _ < ε / 2 + ε / 2 := add_lt_add ha hb
        _ = ε := add_halves ε


end KnotHolonomy.ProofExecution20261113.OriginalTransitionPairsApproachIdentityWithTheirActualWeakProductRows
