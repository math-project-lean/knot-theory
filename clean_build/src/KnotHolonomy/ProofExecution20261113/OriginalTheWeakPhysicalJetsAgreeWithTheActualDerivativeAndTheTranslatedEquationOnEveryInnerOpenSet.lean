import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import KnotHolonomy.ProofExecution20261113.OriginalGoodBallCoulombHasItsSameHolderFields
import KnotHolonomy.ProofExecution20261113.OriginalPhysicalCoulombHasItsSameLocalW16

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function
open scoped Topology
set_option maxRecDepth 12000
set_option maxHeartbeats 12500000
open MeasureTheory KnotHolonomy.ProofExecution20261113
open scoped ENNReal ContDiff BigOperators
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4)
open OriginalPhysicalCoulombHasItsSameLocalW16 (lebesgueWeakJet coordinateDerivative)
open OriginalGoodBallCoulombHasItsSameHolderFields
set_option maxHeartbeats 54000000
set_option maxRecDepth 28000

namespace KnotHolonomy.ProofExecution20261113.OriginalTheWeakPhysicalJetsAgreeWithTheActualDerivativeAndTheTranslatedEquationOnEveryInnerOpenSet

/-- Only the values on the test support need be continuous. In particular
there is no extension or boundary regularity assumption on the physical field. -/
private theorem integrable_test_product
    (Ω : Set E4) (v φ : E4 → ℝ)
    (hv : ContinuousOn v Ω)
    (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ Ω) :
    Integrable (fun x => v x * φ x) volume := by
  have hprod : ContinuousOn (fun x => v x * φ x) (tsupport φ) :=
    (hv.mono hs).mul hφ.continuous.continuousOn
  have hin : IntegrableOn (fun x => v x * φ x) (tsupport φ) volume :=
    hprod.integrableOn_compact hc
  have hsub : support (fun x => v x * φ x) ⊆ tsupport φ := by
    intro x hx
    apply subset_tsupport φ
    change φ x ≠ 0
    intro hz
    apply hx
    change v x * φ x = 0
    rw [hz, mul_zero]
  exact (integrableOn_iff_integrable_of_support_subset hsub).mp hin

/-- Compare the two integration by parts formulas on the very same test.
The support condition is used also for differentiability of the first factor. -/
private theorem pair_difference_with_test
    (Ω : Set E4) (j : Fin 4) (v w : E4 → ℝ)
    (hv : ∀ x ∈ Ω, HasFDerivAt v (fderiv ℝ v x) x)
    (hd : ContinuousOn (coordinateDerivative v j) Ω)
    (hw : WholeWeakRow Ω j v w)
    (φ : E4 → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ Ω) :
    (∫ x, φ x • (w - coordinateDerivative v j) x) = 0 := by
  have hvcont : ContinuousOn v Ω := by
    intro x hx
    exact (hv x hx).continuousAt.continuousWithinAt
  have hvφ := integrable_test_product Ω v φ hvcont hφ hc hs
  have hdφ := integrable_test_product Ω (coordinateDerivative v j) φ hd hφ hc hs
  obtain ⟨hwφ, hvdφ, heq⟩ := hw φ hφ hc hs
  have hvdiff : ∀ x ∈ tsupport φ, DifferentiableAt ℝ v x :=
    fun x hx => (hv x (hs hx)).differentiableAt
  have hφdiff : ∀ x ∈ tsupport v, DifferentiableAt ℝ φ x :=
    fun x _ => (hφ.differentiable (by simp)) x
  have hibp :
      (∫ x, v x * fderiv ℝ φ x (S4StereographicMetric.basis j)) =
      -(∫ x, coordinateDerivative v j x * φ x) := by
    exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (f := v) (g := φ) (v := S4StereographicMetric.basis j)
      hdφ hvdφ hvφ hvdiff hφdiff
  have hequal :
      (∫ x, w x * φ x) = (∫ x, coordinateDerivative v j x * φ x) := by
    rw [heq, hibp, neg_neg]
  calc
    _ = ∫ x, (w x * φ x - coordinateDerivative v j x * φ x) := by
      apply integral_congr_ae
      filter_upwards with x
      rw [Pi.sub_apply, smul_eq_mul, mul_comm, sub_mul]
    _ = 0 := by
      rw [integral_sub hwφ hdφ, hequal, sub_self]

/-- Local separation is applied to a single scalar difference, with the
restricted L⁶ hypothesis providing local integrability on an arbitrary open set. -/
private theorem identify_one_row
    (Ω : Set E4) (hΩ : IsOpen Ω)
    (j : Fin 4) (v w : E4 → ℝ)
    (hv : ∀ x ∈ Ω, HasFDerivAt v (fderiv ℝ v x) x)
    (hd : ContinuousOn (coordinateDerivative v j) Ω)
    (hw6 : MemLp w 6 ((volume : Measure E4).restrict Ω))
    (hw : lebesgueWeakJet Ω v w j) :
    ∀ᵐ x ∂(volume : Measure E4).restrict Ω, w x = coordinateDerivative v j x := by
  have hwhole : WholeWeakRow Ω j v w :=
    (the_actual_local_tests_are_the_same_whole_supported_tests Ω hΩ j v w).mp hw
  have hwloc : LocallyIntegrableOn w Ω volume :=
    locallyIntegrableOn_of_locallyIntegrable_restrict
      (hw6.locallyIntegrable (by norm_num))
  have hdloc : LocallyIntegrableOn (coordinateDerivative v j) Ω volume :=
    hd.locallyIntegrableOn hΩ.measurableSet
  have hloc : LocallyIntegrableOn (w - coordinateDerivative v j) Ω volume :=
    hwloc.sub hdloc
  have hz : ∀ᵐ x ∂(volume : Measure E4),
      x ∈ Ω → (w - coordinateDerivative v j) x = 0 :=
    hΩ.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc
      (pair_difference_with_test Ω j v w hv hd hwhole)
  apply (ae_restrict_iff' hΩ.measurableSet).mpr
  filter_upwards [hz] with x hx
  intro hmem
  exact sub_eq_zero.mp (hx hmem)

/-- Pass to the continuous representative before using positivity of
Lebesgue measure on open sets. No continuity of the weak representative is used. -/
private theorem recover_continuous_equation
    (Ω : Set E4) (hΩ : IsOpen Ω)
    (A : E4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (f : Fin 4 → E4 → ℝ)
    (J D : Fin 4 → Fin 4 → E4 → ℝ)
    (heq : ∀ᵐ x ∂(volume : Measure E4).restrict Ω, ∀ k,
      (∑ j, ∑ i, A x k j i * J j i x) = f k x)
    (hJD : ∀ᵐ x ∂(volume : Measure E4).restrict Ω, ∀ j i,
      J j i x = D j i x)
    (hD : ∀ j i, ContinuousOn (D j i) Ω)
    (hA : ∀ k j i, ContinuousOn (fun x => A x k j i) Ω)
    (hf : ∀ k, ContinuousOn (f k) Ω) :
    ∀ x ∈ Ω, ∀ k, (∑ j, ∑ i, A x k j i * D j i x) = f k x := by
  intro x hx k
  let row : E4 → ℝ := fun y => ∑ j, ∑ i, A y k j i * D j i y
  have hrow : ContinuousOn row Ω := by
    unfold row
    refine continuousOn_finsetSum _ fun j _ => ?_
    refine continuousOn_finsetSum _ fun i _ => ?_
    exact (hA k j i).mul (hD j i)
  have hae : row =ᵐ[(volume : Measure E4).restrict Ω] f k := by
    filter_upwards [heq, hJD] with y hy hdy
    refine Eq.trans ?_ (hy k)
    unfold row
    refine Finset.sum_congr rfl fun j _ => ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    exact congrArg (A y k j i * ·) (hdy j i).symm
  exact Measure.eqOn_open_of_ae_eq hae hΩ hrow (hf k) hx

/-- Expand at the unshifted coefficient. The scale is arbitrary, so this
identity will apply unchanged when the displacement vanishes. -/
private theorem subtract_two_rows
    (a b v w d : Fin 4 → Fin 4 → ℝ)
    (r s c : ℝ)
    (hbase : (∑ j, ∑ i, a j i * v j i) = r)
    (hnext : (∑ j, ∑ i, b j i * w j i) = s)
    (hwd : ∀ j i, w j i = d j i) :
    (∑ j, ∑ i, a j i * (c * (w j i - v j i))) =
      c * (s - r) - ∑ j, ∑ i, c * (b j i - a j i) * d j i := by
  have hentry (j i : Fin 4) :
      a j i * (c * (w j i - v j i)) + c * (b j i - a j i) * d j i =
        c * (b j i * w j i - a j i * v j i) := by
    rw [← hwd j i]
    ring
  have hinner (j : Fin 4) :
      (∑ i, a j i * (c * (w j i - v j i))) +
        (∑ i, c * (b j i - a j i) * d j i) =
      c * ((∑ i, b j i * w j i) - ∑ i, a j i * v j i) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => hentry j i
  apply eq_sub_iff_add_eq.mpr
  rw [← hnext, ← hbase, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => hinner j

theorem the_weak_rows_are_the_same_classical_derivatives_and_satisfy_the_actual_normalized_equation :
  ∀ (Ω : Set E4), IsOpen Ω →
    ∀ (A : E4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
      (u f : Fin 4 → E4 → ℝ) (J : Fin 4 → Fin 4 → E4 → ℝ),
      let μ : Measure E4 := volume
      (∀ i, (∀ x ∈ Ω, HasFDerivAt (u i) (fderiv ℝ (u i) x) x) ∧
        ContinuousOn (fderiv ℝ (u i)) Ω) →
      (∀ j i, MemLp (J j i) 6 (μ.restrict Ω) ∧ lebesgueWeakJet Ω (u i) (J j i) j) →
      (∀ᵐ x ∂μ.restrict Ω, ∀ k, (∑ j, ∑ i, A x k j i * J j i x) = f k x) →
      let D := fun (j i : Fin 4) (x : E4) => coordinateDerivative (u i) j x
      (∀ᵐ x ∂μ.restrict Ω, ∀ j i, J j i x = D j i x) ∧
      ((∀ k j i, ContinuousOn (fun x => A x k j i) Ω) → (∀ k, ContinuousOn (f k) Ω) →
        ∀ x ∈ Ω, ∀ k, (∑ j, ∑ i, A x k j i * D j i x) = f k x) ∧
      ∀ (U : Set E4), IsOpen U → U ⊆ Ω →
        ∀ h : E4, (∀ x ∈ U, x + h ∈ Ω) →
        let Q := fun (v : E4 → ℝ) (x : E4) => ‖h‖⁻¹ * (v (x + h) - v x)
        let F := fun (k : Fin 4) (x : E4) => Q (f k) x -
          ∑ j, ∑ i, Q (fun y => A y k j i) x * D j i (x + h)
        ∀ᵐ x ∂μ.restrict U, ∀ k, (∑ j, ∑ i, A x k j i * Q (J j i) x) = F k x := by
  intro Ω hΩ A u f J μ hu hJ heq D
  have hD (j i : Fin 4) : ContinuousOn (D j i) Ω := by
    change ContinuousOn
      (fun x => fderiv ℝ (u i) x (S4StereographicMetric.basis j)) Ω
    exact (hu i).2.clm_apply continuousOn_const
  have hJD : ∀ᵐ x ∂μ.restrict Ω, ∀ j i, J j i x = D j i x := by
    refine ae_all_iff.mpr fun j => ?_
    refine ae_all_iff.mpr fun i => ?_
    exact identify_one_row Ω hΩ j (u i) (J j i)
      (hu i).1 (hD j i) (hJ j i).1 (hJ j i).2
  refine ⟨hJD, ?_, ?_⟩
  · exact recover_continuous_equation Ω hΩ A f J D heq hJD hD
  intro U hU hsub h hshift Q F
  -- Translate the implications on the whole space. Restriction to U
  -- comes afterwards, so there is no invariance assumption on Ω or U.
  have hbase : ∀ᵐ x ∂μ, x ∈ Ω → ∀ k,
      (∑ j, ∑ i, A x k j i * J j i x) = f k x :=
    (ae_restrict_iff' hΩ.measurableSet).mp heq
  have hrow : ∀ᵐ x ∂μ, x ∈ Ω → ∀ j i, J j i x = D j i x :=
    (ae_restrict_iff' hΩ.measurableSet).mp hJD
  have htrans := (measurePreserving_add_right μ h).quasiMeasurePreserving
  have hnext : ∀ᵐ x ∂μ, x + h ∈ Ω → ∀ k,
      (∑ j, ∑ i, A (x + h) k j i * J j i (x + h)) = f k (x + h) :=
    htrans.ae hbase
  have hnextRow : ∀ᵐ x ∂μ, x + h ∈ Ω → ∀ j i,
      J j i (x + h) = D j i (x + h) :=
    htrans.ae hrow
  apply (ae_restrict_iff' hU.measurableSet).mpr
  filter_upwards [hbase, hnext, hnextRow] with x hx hy hdy
  intro hxU k
  have hxΩ := hsub hxU
  have hyΩ := hshift x hxU
  exact subtract_two_rows
    (A x k)
    (A (x + h) k)
    (fun j i => J j i x)
    (fun j i => J j i (x + h))
    (fun j i => D j i (x + h))
    (f k x) (f k (x + h)) ‖h‖⁻¹
    (hx hxΩ k) (hy hyΩ k) (hdy hyΩ)

end KnotHolonomy.ProofExecution20261113.OriginalTheWeakPhysicalJetsAgreeWithTheActualDerivativeAndTheTranslatedEquationOnEveryInnerOpenSet
