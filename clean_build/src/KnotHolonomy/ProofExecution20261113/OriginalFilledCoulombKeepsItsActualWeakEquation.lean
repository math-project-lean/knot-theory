import KnotHolonomy.ProofExecution20261113.OriginalFilledCoulombRowsShareTheirActualSubsequence
import KnotHolonomy.ProofExecution20261113.OriginalFilledForcingHasItsActualBoundedWeakLimit

noncomputable section
open Set Filter MeasureTheory
open scoped _root_.Topology ContDiff ENNReal BigOperators InnerProductSpace
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option maxHeartbeats 600000

namespace KnotHolonomy.ProofExecution20261113.OriginalFilledCoulombKeepsItsActualWeakEquation

open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V Ball μ)
open OriginalPhysicalCoulombHasItsSameLocalW16 (physicalVolume)
open OriginalCoulombGaugeHasItsActualFourCoordinateRows (PairValues)
open OriginalGaugeCarriesItsActualSelfDualForcing (conjugateForcing)
open OriginalFilledCoulombRowsShareTheirActualSubsequence (UnitL2 UnitL3 FirstRows ForcingRows)

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩

abbrev Field := Fin 4 → UnitL3 V
abbrev Derivatives := FirstRows V
abbrev Forcing := ForcingRows V
abbrev RowTest := Fin 4 × Fin 4 → E4 → ℝ

def principalTest (P : RowTest) (L : V →L[ℝ] ℝ) (J : Derivatives) : ℝ :=
  ∑ i : Fin 4, ∑ j : Fin 4, ∫ x, P (i,j) x * L (J (i,j) x) ∂μ

def quadraticTest (B : V →L[ℝ] V →L[ℝ] V) (Q : RowTest)
    (L : V →L[ℝ] ℝ) (a : Field) : ℝ :=
  ∑ i : Fin 4, ∑ j : Fin 4, ∫ x, Q (i,j) x * L (B (a i x) (a j x)) ∂μ

def SameWeakRows (a : Field) (J : Derivatives) : Prop :=
  ∀ (i j : Fin 4) (ψ : E4 → ℝ) (L : V →L[ℝ] ℝ),
    ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ball →
    (∫ x, ψ x * L (J (j,i) x) ∂μ) =
      -(∫ x, fderiv ℝ ψ x (S4StereographicMetric.basis j) * L (a i x) ∂μ)

def ExpectedActualJointWeakTestsHaveTheirIndividualReads : Prop :=
  ∀ (l : Filter ℕ) (J : ℕ → Derivatives) (b : ℕ → Forcing) (J₀ : Derivatives) (b₀ : Forcing),
    (∀ f : (Derivatives × Forcing) →L[ℝ] ℝ,
      Tendsto (fun n => f (J n,b n)) l (nhds (f (J₀,b₀)))) →
    (∀ f : Derivatives →L[ℝ] ℝ, Tendsto (fun n => f (J n)) l (nhds (f J₀))) ∧
    ∀ f : Forcing →L[ℝ] ℝ, Tendsto (fun n => f (b n)) l (nhds (f b₀))

def ExpectedActualSmoothCompactTestsHaveTheirOriginalBoundedReads : Prop :=
  ∀ ψ : E4 → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
    (∀ j : Fin 4, MemLp (fun x => fderiv ℝ ψ x (S4StereographicMetric.basis j)) ⊤ μ) ∧
    MemLp ψ ⊤ μ ∧ MemLp ψ 2 μ

def ExpectedActualL3ValuesKeepTheirLinearTests : Prop :=
  ∀ (t : E4 → ℝ) (L : V →L[ℝ] ℝ), MemLp t ⊤ μ →
    Continuous (fun a : UnitL3 V => ∫ x, t x * L (a x) ∂μ)

def ExpectedActualMixedPhysicalBracketTestsAreContinuous : Prop :=
  ∀ (B : V →L[ℝ] V →L[ℝ] V) (t : E4 → ℝ) (L : V →L[ℝ] ℝ), MemLp t ⊤ μ →
    Continuous (fun a : UnitL3 V × UnitL3 V => ∫ x, t x * L (B (a.1 x) (a.2 x)) ∂μ)

def ExpectedActualProjectedQuadraticUsesItsSameStrongValues : Prop :=
  ∀ (B : V →L[ℝ] V →L[ℝ] V) (Q : RowTest) (L : V →L[ℝ] ℝ),
    (∀ i, MemLp (Q i) ⊤ μ) → Continuous (quadraticTest B Q L)

def ExpectedActualProjectedPrincipalHasItsExactLinearTest : Prop :=
  ∀ (P : RowTest) (L : V →L[ℝ] ℝ), (∀ i, MemLp (P i) 2 μ) →
    ∃ T : Derivatives →L[ℝ] ℝ, ∀ J, T J = principalTest P L J

def ExpectedActualCommonWeakLimitKeepsAllOriginalWeakRows : Prop :=
  ∀ (a : ℕ → Field) (J : ℕ → Derivatives) (A : Field) (D : Derivatives),
    Tendsto a atTop (nhds A) → (∀ n, SameWeakRows (a n) (J n)) →
    (∀ f : Derivatives →L[ℝ] ℝ, Tendsto (fun n => f (J n)) atTop (nhds (f D))) →
    SameWeakRows A D

def ExpectedActualPhysicalTermsKeepTheirJointTestLimit : Prop :=
  ∀ (a : ℕ → Field) (J : ℕ → Derivatives) (A : Field) (D : Derivatives)
    (B : V →L[ℝ] V →L[ℝ] V) (P Q : RowTest) (L : V →L[ℝ] ℝ),
    Tendsto a atTop (nhds A) →
    (∀ f : Derivatives →L[ℝ] ℝ, Tendsto (fun n => f (J n)) atTop (nhds (f D))) →
    (∀ i, MemLp (P i) 2 μ) → (∀ i, MemLp (Q i) ⊤ μ) →
    Tendsto (fun n => principalTest P L (J n) + quadraticTest B Q L (a n)) atTop
      (nhds (principalTest P L D + quadraticTest B Q L A))

def ExpectedActualFilledStagePhysicalEquationPassesToItsLimit : Prop :=
  ∀ (a : ℕ → Field) (J : ℕ → Derivatives) (A : Field) (D : Derivatives)
    (B : V →L[ℝ] V →L[ℝ] V) (P Q : RowTest) (L : V →L[ℝ] ℝ) (z : ℕ → ℝ) (Z : ℝ),
    Tendsto a atTop (nhds A) →
    (∀ f : Derivatives →L[ℝ] ℝ, Tendsto (fun n => f (J n)) atTop (nhds (f D))) →
    (∀ i, MemLp (P i) 2 μ) → (∀ i, MemLp (Q i) ⊤ μ) → Tendsto z atTop (nhds Z) →
    (∀ n, principalTest P L (J n) + quadraticTest B Q L (a n) = z n) →
    principalTest P L D + quadraticTest B Q L A = Z

def ExpectedActualCoulombZeroTestKeepsTheSamePhysicalLimit : Prop :=
  ∀ (a : ℕ → Field) (J : ℕ → Derivatives) (A : Field) (D : Derivatives)
    (P : RowTest) (T : Field →L[ℝ] ℝ) (L : V →L[ℝ] ℝ),
    Tendsto a atTop (nhds A) →
    (∀ f : Derivatives →L[ℝ] ℝ, Tendsto (fun n => f (J n)) atTop (nhds (f D))) →
    (∀ i, MemLp (P i) 2 μ) →
    (∀ n, principalTest P L (J n) + T (a n) = 0) →
    principalTest P L D + T A = 0

def ExpectedActualSelectedFillKeepsItsBoundedOriginalPhysicalForcing : Prop :=
  ∀ (ρ : E4 → ℝ) (U : ℕ → E4 → SU2) (ξ : ℕ → E4 → PairValues)
    (a : ℕ → Field) (A : Field) (J : ℕ → Derivatives) (b e : ℕ → Forcing)
    (N M : ℝ) (rate : ℕ → ℕ),
    Measurable ρ → (∀ x ∈ Ball, 0 < ρ x) → (∀ x ∈ Ball, ρ x ≤ 2) →
    (∀ n, Measurable (U n)) → 0 ≤ M → 0 ≤ N →
    Tendsto a atTop (nhds A) → Tendsto e atTop (nhds 0) →
    (∀ n, ‖J n‖ + ‖b n‖ ≤ N) →
    (∀ n p, MemLp (fun x => ξ n x p) ⊤ (physicalVolume Ball ρ) ∧
      eLpNorm (fun x => ξ n x p) ⊤ (physicalVolume Ball ρ) ≤ ENNReal.ofReal M) →
    (∀ n p, (fun x => b n p x) =ᵐ[μ] fun x => conjugateForcing (U n x) (ξ n x) p) →
    ∃ (s : ℕ → ℕ) (D : Derivatives) (Z : Forcing),
      StrictMono s ∧ (∀ k, rate k ≤ s k) ∧ ‖D‖ + ‖Z‖ ≤ N ∧
      Tendsto (a ∘ s) atTop (nhds A) ∧
      (∀ f : Derivatives →L[ℝ] ℝ, Tendsto (fun k => f (J (s k))) atTop (nhds (f D))) ∧
      (∀ p, MemLp (Z p) ⊤ (physicalVolume Ball ρ) ∧
        eLpNorm (Z p) ⊤ (physicalVolume Ball ρ) ≤ ENNReal.ofReal M) ∧
      ∀ (p : Fin 6) (ψ : E4 → ℝ) (L : V →L[ℝ] ℝ),
        Continuous ψ → HasCompactSupport ψ →
        Tendsto (fun k => ∫ x, ψ x * L ((b (s k) p + e (s k) p) x) ∂physicalVolume Ball ρ) atTop
          (nhds (∫ x, ψ x * L (Z p x) ∂physicalVolume Ball ρ))

def ExpectedActualFilledPhysicalRowsKeepTheSameCoulombLimit : Prop :=
  ∀ (ρ : E4 → ℝ) (U : ℕ → E4 → SU2) (ξ : ℕ → E4 → PairValues)
    (a : ℕ → Field) (A : Field) (J : ℕ → Derivatives) (b e : ℕ → Forcing)
    (N M : ℝ) (rate : ℕ → ℕ) (B : V →L[ℝ] V →L[ℝ] V),
    Measurable ρ → (∀ x ∈ Ball, 0 < ρ x) → (∀ x ∈ Ball, ρ x ≤ 2) →
    (∀ n, Measurable (U n)) → 0 ≤ M → 0 ≤ N →
    Tendsto a atTop (nhds A) → Tendsto e atTop (nhds 0) →
    (∀ n, ‖J n‖ + ‖b n‖ ≤ N) → (∀ n, SameWeakRows (a n) (J n)) →
    (∀ n p, MemLp (fun x => ξ n x p) ⊤ (physicalVolume Ball ρ) ∧
      eLpNorm (fun x => ξ n x p) ⊤ (physicalVolume Ball ρ) ≤ ENNReal.ofReal M) →
    (∀ n p, (fun x => b n p x) =ᵐ[μ] fun x => conjugateForcing (U n x) (ξ n x) p) →
    ∃ (s : ℕ → ℕ) (D : Derivatives) (Z : Forcing),
      StrictMono s ∧ (∀ k, rate k ≤ s k) ∧ ‖D‖ + ‖Z‖ ≤ N ∧ SameWeakRows A D ∧
      (∀ p, MemLp (Z p) ⊤ (physicalVolume Ball ρ) ∧
        eLpNorm (Z p) ⊤ (physicalVolume Ball ρ) ≤ ENNReal.ofReal M) ∧
      (∀ (P : RowTest) (T : Field →L[ℝ] ℝ) (L : V →L[ℝ] ℝ),
        (∀ i, MemLp (P i) 2 μ) →
        (∀ n, principalTest P L (J n) + T (a n) = 0) →
        principalTest P L D + T A = 0) ∧
      ∀ (p : Fin 6) (ψ : E4 → ℝ) (P Q : RowTest) (L : V →L[ℝ] ℝ),
        Continuous ψ → HasCompactSupport ψ → (∀ i, MemLp (P i) 2 μ) →
        (∀ i, MemLp (Q i) ⊤ μ) →
        (∀ n, principalTest P L (J n) + quadraticTest B Q L (a n) =
          ∫ x, ψ x * L ((b n p + e n p) x) ∂physicalVolume Ball ρ) →
        principalTest P L D + quadraticTest B Q L A =
          ∫ x, ψ x * L (Z p x) ∂physicalVolume Ball ρ

local instance : IsFiniteMeasure μ where
  measure_univ_lt_top := by
    rw [μ, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    exact measure_ball_lt_top

theorem the_actual_joint_weak_tests_have_their_individual_reads :
    ExpectedActualJointWeakTestsHaveTheirIndividualReads := by
  intro l J b J₀ b₀ hJoint
  exact ⟨fun f => hJoint (f.comp (ContinuousLinearMap.fst ℝ Derivatives Forcing)),
    fun f => hJoint (f.comp (ContinuousLinearMap.snd ℝ Derivatives Forcing))⟩

private theorem compact_zero_outside_memLp {g : E4 → ℝ} {K : Set E4}
    (hg : Continuous g) (hK : IsCompact K) (hZero : ∀ x, x ∉ K → g x = 0) :
    MemLp g ⊤ μ ∧ MemLp g 2 μ := by
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hg.continuousOn
  have hBound (x : E4) : ‖g x‖ ≤ max B 0 := by
    by_cases hx : x ∈ K
    · exact (hB x hx).trans (le_max_left _ _)
    · rw [hZero x hx, norm_zero]
      exact le_max_right _ _
  exact ⟨memLp_top_of_bound hg.aestronglyMeasurable (max B 0) (Eventually.of_forall hBound),
    MemLp.of_bound hg.aestronglyMeasurable (max B 0) (Eventually.of_forall hBound)⟩

private theorem fderiv_zero_outside_tsupport {ψ : E4 → ℝ} {x : E4}
    (hx : x ∉ tsupport ψ) : fderiv ℝ ψ x = 0 := by
  have hEv : ψ =ᶠ[𝓝 x] (fun _ : E4 => (0 : ℝ)) := by
    filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hx] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  exact hEv.fderiv_eq.trans (fderiv_const_apply (0 : ℝ))

theorem the_actual_smooth_compact_tests_have_their_original_bounded_reads :
    ExpectedActualSmoothCompactTestsHaveTheirOriginalBoundedReads := by
  intro ψ hψ hcs
  have hSelf := compact_zero_outside_memLp hψ.continuous hcs
    (fun _ hx => image_eq_zero_of_notMem_tsupport hx)
  refine ⟨fun j => ?_, hSelf⟩
  have hfderiv : Continuous (fderiv ℝ ψ) := hψ.continuous_fderiv (by simp)
  have hDir : Continuous (fun x => fderiv ℝ ψ x (S4StereographicMetric.basis j)) :=
    (ContinuousLinearMap.apply ℝ ℝ (S4StereographicMetric.basis j)).continuous.comp hfderiv
  exact (compact_zero_outside_memLp hDir hcs fun x hx => by
    rw [fderiv_zero_outside_tsupport hx]
    rfl).1

private theorem ae_bound_of_memLp_top {t : E4 → ℝ} (ht : MemLp t ⊤ μ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ x ∂μ, ‖t x‖ ≤ M := by
  refine ⟨(eLpNorm t ⊤ μ).toReal, ENNReal.toReal_nonneg, ?_⟩
  have htop : eLpNormEssSup t μ ≠ ⊤ := by
    rw [← eLpNorm_exponent_top ht.aestronglyMeasurable]
    exact ht.eLpNorm_lt_top.ne
  filter_upwards [ae_le_eLpNormEssSup (f := t) (μ := μ)] with x hx
  have h := ENNReal.toReal_mono htop hx
  simpa only [toReal_enorm, ← eLpNorm_exponent_top ht.aestronglyMeasurable] using h

theorem the_actual_l3_values_keep_their_linear_tests :
    ExpectedActualL3ValuesKeepTheirLinearTests := by
  intro t L ht
  obtain ⟨M, hM, hBound⟩ := ae_bound_of_memLp_top ht
  obtain ⟨_, _, hOp⟩ :=
    OriginalUnitBallSecondWeakJetsHaveTheirActualSymmetry.the_same_bounded_weak_test_is_an_actual_continuous_linear_map
      ℝ
  have hAbs : ∀ᵐ x ∂OriginalUnitBallSecondWeakJetsHaveTheirActualSymmetry.μ, |t x| ≤ M := by
    change ∀ᵐ x ∂μ, |t x| ≤ M
    simpa only [Real.norm_eq_abs] using hBound
  obtain ⟨T, hT, _⟩ := hOp t M ht.aestronglyMeasurable hM hAbs
  let Φ : UnitL3 V →L[ℝ] ℝ :=
    T.comp (L.compLpL 3 OriginalUnitBallSecondWeakJetsHaveTheirActualSymmetry.μ)
  have hEq : (fun a : UnitL3 V => ∫ x, t x * L (a x) ∂μ) = fun a => Φ a := by
    funext a
    change (∫ x, t x * L (a x) ∂OriginalUnitBallSecondWeakJetsHaveTheirActualSymmetry.μ) =
      T (L.compLpL 3 OriginalUnitBallSecondWeakJetsHaveTheirActualSymmetry.μ a)
    rw [hT]
    apply integral_congr_ae
    filter_upwards [L.coeFn_compLpL (p := 3)
      (μ := OriginalUnitBallSecondWeakJetsHaveTheirActualSymmetry.μ) a] with x hx
    rw [smul_eq_mul, hx]
  rw [hEq]
  exact Φ.continuous

private theorem l3_to_l2_norm_bound (u : UnitL3 V) :
    (eLpNorm u 2 μ).toReal ≤ (μ univ ^ (1 / 6 : ℝ)).toReal * ‖u‖ := by
  have hExp : 1 / (2 : ℝ≥0∞).toReal - 1 / (3 : ℝ≥0∞).toReal = (1 / 6 : ℝ) := by norm_num
  have hLp := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
    (by norm_num : (2 : ℝ≥0∞) ≤ 3) (Lp.aestronglyMeasurable u)
  rw [hExp] at hLp
  have hVol : μ univ ^ (1 / 6 : ℝ) ≠ (⊤ : ℝ≥0∞) :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 6) (measure_ne_top μ univ)
  rw [Lp.norm_def, mul_comm, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top (Lp.eLpNorm_ne_top u) hVol) hLp

private theorem l3_prod_norm_integrable_and_bound (u v : UnitL3 V) :
    Integrable (fun x => ‖u x‖ * ‖v x‖) μ ∧
      (∫ x, ‖u x‖ * ‖v x‖ ∂μ) ≤ ((μ univ ^ (1 / 6 : ℝ)).toReal ^ 2) * (‖u‖ * ‖v‖) := by
  have hu2 : MemLp (fun x => ‖u x‖) 2 μ := ((Lp.memLp u).mono_exponent (by norm_num)).norm
  have hv2 : MemLp (fun x => ‖v x‖) 2 μ := ((Lp.memLp v).mono_exponent (by norm_num)).norm
  have hInt : Integrable (fun x => ‖u x‖ * ‖v x‖) μ := by
    refine (L2.integrable_inner (𝕜 := ℝ) (hu2.toLp _) (hv2.toLp _)).congr ?_
    filter_upwards [hu2.coeFn_toLp, hv2.coeFn_toLp] with x hx hy
    rw [Real.inner_apply, hx, hy, mul_comm]
  refine ⟨hInt, ?_⟩
  have hInner : (∫ x, ‖u x‖ * ‖v x‖ ∂μ) = inner ℝ (hu2.toLp _) (hv2.toLp _) := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hu2.coeFn_toLp, hv2.coeFn_toLp] with x hx hy
    rw [Real.inner_apply, hx, hy, mul_comm]
  have hCS : (∫ x, ‖u x‖ * ‖v x‖ ∂μ) ≤ ‖hu2.toLp _‖ * ‖hv2.toLp _‖ := by
    rw [hInner]
    exact real_inner_le_norm _ _
  have huNorm : ‖hu2.toLp _‖ ≤ (μ univ ^ (1 / 6 : ℝ)).toReal * ‖u‖ := by
    rw [Lp.norm_toLp, eLpNorm_norm]
    · exact l3_to_l2_norm_bound u
    · exact Lp.aestronglyMeasurable u
  have hvNorm : ‖hv2.toLp _‖ ≤ (μ univ ^ (1 / 6 : ℝ)).toReal * ‖v‖ := by
    rw [Lp.norm_toLp, eLpNorm_norm]
    · exact l3_to_l2_norm_bound v
    · exact Lp.aestronglyMeasurable v
  have hProd : ‖hu2.toLp _‖ * ‖hv2.toLp _‖ ≤
      ((μ univ ^ (1 / 6 : ℝ)).toReal * ‖u‖) * ((μ univ ^ (1 / 6 : ℝ)).toReal * ‖v‖) :=
    mul_le_mul huNorm hvNorm (norm_nonneg _)
      (mul_nonneg ENNReal.toReal_nonneg (norm_nonneg u))
  exact hCS.trans (hProd.trans_eq (by ring))

private theorem bracket_integrable_and_bound
    (B : V →L[ℝ] V →L[ℝ] V) (t : E4 → ℝ) (L : V →L[ℝ] ℝ)
    (ht : MemLp t ⊤ μ) {M : ℝ} (hM : 0 ≤ M) (hBound : ∀ᵐ x ∂μ, ‖t x‖ ≤ M)
    (u v : UnitL3 V) :
    Integrable (fun x => t x * L (B (u x) (v x))) μ ∧
      ‖∫ x, t x * L (B (u x) (v x)) ∂μ‖ ≤
        (M * ‖L‖ * ‖B‖ * ((μ univ ^ (1 / 6 : ℝ)).toReal ^ 2)) * ‖u‖ * ‖v‖ := by
  obtain ⟨hProdInt, hProdBound⟩ := l3_prod_norm_integrable_and_bound u v
  have hMeas : AEStronglyMeasurable (fun x => t x * L (B (u x) (v x))) μ :=
    ht.aestronglyMeasurable.mul
      (L.continuous.comp_aestronglyMeasurable
        (B.isBoundedBilinearMap.continuous.comp_aestronglyMeasurable
          ((Lp.aestronglyMeasurable u).prodMk (Lp.aestronglyMeasurable v))))
  have hDom : ∀ᵐ x ∂μ, ‖t x * L (B (u x) (v x))‖ ≤ (M * ‖L‖ * ‖B‖) * (‖u x‖ * ‖v x‖) := by
    filter_upwards [hBound] with x hx
    calc
      ‖t x * L (B (u x) (v x))‖ = ‖t x‖ * ‖L (B (u x) (v x))‖ := norm_mul _ _
      _ ≤ M * (‖L‖ * ‖B (u x) (v x)‖) :=
        mul_le_mul hx (L.le_opNorm _) (norm_nonneg _) hM
      _ ≤ M * (‖L‖ * (‖B‖ * ‖u x‖ * ‖v x‖)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (B.le_opNorm₂ (u x) (v x)) (norm_nonneg L)) hM
      _ = (M * ‖L‖ * ‖B‖) * (‖u x‖ * ‖v x‖) := by ring
  have hInt : Integrable (fun x => t x * L (B (u x) (v x))) μ :=
    (hProdInt.const_mul (M * ‖L‖ * ‖B‖)).mono' hMeas hDom
  refine ⟨hInt, ?_⟩
  have hConst : 0 ≤ M * ‖L‖ * ‖B‖ := by positivity
  calc
    ‖∫ x, t x * L (B (u x) (v x)) ∂μ‖
      ≤ ∫ x, (M * ‖L‖ * ‖B‖) * (‖u x‖ * ‖v x‖) ∂μ :=
        norm_integral_le_of_norm_le (hProdInt.const_mul (M * ‖L‖ * ‖B‖)) hDom
    _ = (M * ‖L‖ * ‖B‖) * ∫ x, ‖u x‖ * ‖v x‖ ∂μ := integral_const_mul _ _
    _ ≤ (M * ‖L‖ * ‖B‖) * (((μ univ ^ (1 / 6 : ℝ)).toReal ^ 2) * (‖u‖ * ‖v‖)) :=
        mul_le_mul_of_nonneg_left hProdBound hConst
    _ = (M * ‖L‖ * ‖B‖ * ((μ univ ^ (1 / 6 : ℝ)).toReal ^ 2)) * ‖u‖ * ‖v‖ := by ring

theorem the_actual_mixed_physical_bracket_tests_are_continuous :
    ExpectedActualMixedPhysicalBracketTestsAreContinuous := by
  intro B t L ht
  obtain ⟨M, hM, hBound⟩ := ae_bound_of_memLp_top ht
  have hI (u v : UnitL3 V) : Integrable (fun x => t x * L (B (u x) (v x))) μ :=
    (bracket_integrable_and_bound B t L ht hM hBound u v).1
  have hBilin : IsBoundedBilinearMap ℝ
      (fun a : UnitL3 V × UnitL3 V => ∫ x, t x * L (B (a.1 x) (a.2 x)) ∂μ) :=
    { add_left := fun u₁ u₂ v => by
        rw [← integral_add (hI u₁ v) (hI u₂ v)]
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_add u₁ u₂] with x hx
        simp only [hx, Pi.add_apply, map_add, add_apply, mul_add]
      smul_left := fun c u v => by
        change (∫ x, t x * L (B ((c • u) x) (v x)) ∂μ) = c * ∫ x, t x * L (B (u x) (v x)) ∂μ
        rw [← integral_const_mul]
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_smul c u] with x hx
        simp only [hx, Pi.smul_apply, map_smul, smul_apply, smul_eq_mul]
        ring
      add_right := fun u v₁ v₂ => by
        rw [← integral_add (hI u v₁) (hI u v₂)]
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_add v₁ v₂] with x hx
        simp only [hx, Pi.add_apply, map_add, mul_add]
      smul_right := fun c u v => by
        change (∫ x, t x * L (B (u x) ((c • v) x)) ∂μ) = c * ∫ x, t x * L (B (u x) (v x)) ∂μ
        rw [← integral_const_mul]
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_smul c v] with x hx
        simp only [hx, Pi.smul_apply, map_smul, smul_eq_mul]
        ring
      bound := by
        let K : ℝ := M * ‖L‖ * ‖B‖ * ((μ univ ^ (1 / 6 : ℝ)).toReal ^ 2)
        refine ⟨K + 1, by positivity, fun u v => ?_⟩
        have hEst := (bracket_integrable_and_bound B t L ht hM hBound u v).2
        have hExtra : 0 ≤ ‖u‖ * ‖v‖ := mul_nonneg (norm_nonneg u) (norm_nonneg v)
        nlinarith only [hEst, hExtra] }
  exact hBilin.continuous

theorem the_actual_projected_quadratic_uses_its_same_strong_values :
    ExpectedActualProjectedQuadraticUsesItsSameStrongValues := by
  intro B Q L hQ
  unfold quadraticTest
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
  have hPair : Continuous (fun a : Field => (a i, a j)) :=
    (continuous_apply i).prodMk (continuous_apply j)
  exact (the_actual_mixed_physical_bracket_tests_are_continuous B (Q (i, j)) L (hQ (i, j))).comp hPair

theorem the_actual_projected_principal_has_its_exact_linear_test :
    ExpectedActualProjectedPrincipalHasItsExactLinearTest := by
  intro P L hP
  have hEach (k : Fin 4 × Fin 4) :
      ∃ f : UnitL2 V →L[ℝ] ℝ, ∀ a : UnitL2 V, f a = ∫ x, P k x * L (a x) ∂μ :=
    OriginalFilledForcingHasItsActualBoundedWeakLimit.the_actual_l2_test_is_its_exact_continuous_linear_functional
      V (P k) L (hP k)
  choose f hf using hEach
  refine ⟨∑ i : Fin 4, ∑ j : Fin 4,
    (f (i, j)).comp (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin 4 × Fin 4 => UnitL2 V) (i, j)), ?_⟩
  intro J
  simp only [principalTest, FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, hf]

theorem the_actual_common_weak_limit_keeps_all_original_weak_rows :
    ExpectedActualCommonWeakLimitKeepsAllOriginalWeakRows := by
  intro a J A D ha hRows hWeak i j ψ L hψ hcs hsupp
  obtain ⟨hDeriv, _, hψ2⟩ :=
    the_actual_smooth_compact_tests_have_their_original_bounded_reads ψ hψ hcs
  obtain ⟨g, hg⟩ :=
    OriginalFilledForcingHasItsActualBoundedWeakLimit.the_actual_l2_test_is_its_exact_continuous_linear_functional
      V ψ L hψ2
  let f : Derivatives →L[ℝ] ℝ :=
    g.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 × Fin 4 => UnitL2 V) (j, i))
  have hf (K : Derivatives) : f K = ∫ x, ψ x * L (K (j, i) x) ∂μ := hg (K (j, i))
  have hLHS : Tendsto (fun n => ∫ x, ψ x * L (J n (j, i) x) ∂μ) atTop
      (nhds (∫ x, ψ x * L (D (j, i) x) ∂μ)) := by
    simpa only [hf] using hWeak f
  have hCont : Continuous
      (fun u : Field => -(∫ x, fderiv ℝ ψ x (S4StereographicMetric.basis j) * L (u i x) ∂μ)) :=
    ((the_actual_l3_values_keep_their_linear_tests
      (fun x => fderiv ℝ ψ x (S4StereographicMetric.basis j)) L (hDeriv j)).comp
      (continuous_apply i)).neg
  have hRHS : Tendsto
      (fun n => -(∫ x, fderiv ℝ ψ x (S4StereographicMetric.basis j) * L (a n i x) ∂μ)) atTop
      (nhds (-(∫ x, fderiv ℝ ψ x (S4StereographicMetric.basis j) * L (A i x) ∂μ))) :=
    (hCont.tendsto A).comp ha
  have hLHS' : Tendsto
      (fun n => -(∫ x, fderiv ℝ ψ x (S4StereographicMetric.basis j) * L (a n i x) ∂μ)) atTop
      (nhds (∫ x, ψ x * L (D (j, i) x) ∂μ)) :=
    hLHS.congr fun n => hRows n i j ψ L hψ hcs hsupp
  exact tendsto_nhds_unique hLHS' hRHS

theorem the_actual_physical_terms_keep_their_joint_test_limit :
    ExpectedActualPhysicalTermsKeepTheirJointTestLimit := by
  intro a J A D B P Q L ha hWeak hP hQ
  obtain ⟨T, hT⟩ := the_actual_projected_principal_has_its_exact_linear_test P L hP
  have hPrin : Tendsto (fun n => principalTest P L (J n)) atTop (nhds (principalTest P L D)) := by
    simpa only [hT] using hWeak T
  have hQuad : Tendsto (fun n => quadraticTest B Q L (a n)) atTop (nhds (quadraticTest B Q L A)) :=
    ((the_actual_projected_quadratic_uses_its_same_strong_values B Q L hQ).tendsto A).comp ha
  exact hPrin.add hQuad

theorem the_actual_filled_stage_physical_equation_passes_to_its_limit :
    ExpectedActualFilledStagePhysicalEquationPassesToItsLimit := by
  intro a J A D B P Q L z Z ha hWeak hP hQ hz hEq
  have hLim :=
    (the_actual_physical_terms_keep_their_joint_test_limit a J A D B P Q L ha hWeak hP hQ).congr hEq
  exact tendsto_nhds_unique hLim hz

theorem the_actual_coulomb_zero_test_keeps_the_same_physical_limit :
    ExpectedActualCoulombZeroTestKeepsTheSamePhysicalLimit := by
  intro a J A D P T L ha hWeak hP hEq
  obtain ⟨S, hS⟩ := the_actual_projected_principal_has_its_exact_linear_test P L hP
  have hPrin : Tendsto (fun n => principalTest P L (J n)) atTop (nhds (principalTest P L D)) := by
    simpa only [hS] using hWeak S
  have hLin : Tendsto (fun n => T (a n)) atTop (nhds (T A)) :=
    (T.continuous.tendsto A).comp ha
  have hLim := (hPrin.add hLin).congr hEq
  exact tendsto_nhds_unique hLim tendsto_const_nhds

theorem the_actual_selected_fill_keeps_its_bounded_original_physical_forcing :
    ExpectedActualSelectedFillKeepsItsBoundedOriginalPhysicalForcing := by
  intro ρ U ξ a A J b e N M rate hρ hpos hupper hU hM hN ha he hBound hξ hb
  obtain ⟨s, D, Z, hs, hRate, hNorm, haSub, heSub, hJointWeak, _⟩ :=
    OriginalFilledCoulombRowsShareTheirActualSubsequence.the_same_filled_coulomb_rows_use_one_original_physical_subsequence
      V V a A J b e N rate ha he hN hBound
  obtain ⟨hJWeak, hbWeak⟩ :=
    the_actual_joint_weak_tests_have_their_individual_reads
      atTop (fun k => J (s k)) (fun k => b (s k)) D Z hJointWeak
  obtain ⟨hZBound, _, hForcingLim⟩ :=
    OriginalFilledForcingHasItsActualBoundedWeakLimit.the_same_filled_gauge_forcing_has_its_physical_bounded_weak_limit
      ρ U ξ b e Z s M hρ hpos hupper hU hM hs hξ hb hbWeak heSub
  exact ⟨s, D, Z, hs, hRate, hNorm, haSub, hJWeak, hZBound, hForcingLim⟩

theorem the_same_actual_filled_physical_rows_keep_their_coulomb_limit :
    ExpectedActualFilledPhysicalRowsKeepTheSameCoulombLimit := by
  intro ρ U ξ a A J b e N M rate B hρ hpos hupper hU hM hN ha he hBound hWeakRows hξ hb
  obtain ⟨s, D, Z, hs, hRate, hNorm, haSub, hJWeak, hZBound, hForcingLim⟩ :=
    the_actual_selected_fill_keeps_its_bounded_original_physical_forcing
      ρ U ξ a A J b e N M rate hρ hpos hupper hU hM hN ha he hBound hξ hb
  refine ⟨s, D, Z, hs, hRate, hNorm, ?_, hZBound, ?_, ?_⟩
  · exact the_actual_common_weak_limit_keeps_all_original_weak_rows
      (a ∘ s) (J ∘ s) A D haSub (fun k => hWeakRows (s k)) hJWeak
  · intro P T L hP hEq
    exact the_actual_coulomb_zero_test_keeps_the_same_physical_limit
      (a ∘ s) (J ∘ s) A D P T L haSub hJWeak hP (fun k => hEq (s k))
  · intro p ψ P Q L hψ hcs hP hQ hEq
    exact the_actual_filled_stage_physical_equation_passes_to_its_limit
      (a ∘ s) (J ∘ s) A D B P Q L
      (fun k => ∫ x, ψ x * L ((b (s k) p + e (s k) p) x) ∂physicalVolume Ball ρ)
      (∫ x, ψ x * L (Z p x) ∂physicalVolume Ball ρ)
      haSub hJWeak hP hQ (hForcingLim p ψ L hψ hcs) (fun k => hEq (s k))

end KnotHolonomy.ProofExecution20261113.OriginalFilledCoulombKeepsItsActualWeakEquation
