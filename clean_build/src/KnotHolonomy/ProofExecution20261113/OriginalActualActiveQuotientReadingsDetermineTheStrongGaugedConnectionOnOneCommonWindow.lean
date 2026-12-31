import KnotHolonomy.ProofExecution20261113.OriginalEveryFixedLateFrameReadsTheSameStrongNormalizedGaugeAndItsActualActedConnection
import KnotHolonomy.ProofExecution20261113.OriginalTheLocalStrongMatrixAlgebraKeepsOneMoreDerivativeThroughPositiveNormalization
import KnotHolonomy.ProofExecution20261113.OriginalFiniteDimensionalGaugeReadingsKeepEveryStrongLocalWordUnderTheActualSmoothProducts
import KnotHolonomy.ProofExecution20261113.OriginalSmoothFourDimensionalOverlapTransfersAllActualCompactTests

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory Function
open scoped _root_.Topology ContDiff ENNReal InnerProductSpace BigOperators Classical
open KnotHolonomy.ProofExecution20261113
open OriginalASDRegularSourcePRO002HigherFixedReadWeakJets (OrderedWeakJets)
open OriginalASDRegularSourcePRO002HigherOrdinaryWeakJetAlgebra
set_option maxHeartbeats 580000000
set_option maxRecDepth 134000
set_option synthInstance.maxHeartbeats 4700000
set_option synthInstance.maxSize 6000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open OriginalEveryFixedLateFrameReadsTheSameStrongNormalizedGaugeAndItsActualActedConnection OriginalTheLocalStrongMatrixAlgebraKeepsOneMoreDerivativeThroughPositiveNormalization OriginalFiniteDimensionalGaugeReadingsKeepEveryStrongLocalWordUnderTheActualSmoothProducts
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open scoped Matrix Matrix.Norms.Elementwise
set_option maxHeartbeats 845000000
set_option maxRecDepth 152000

namespace KnotHolonomy.ProofExecution20261113.OriginalActualActiveQuotientReadingsDetermineTheStrongGaugedConnectionOnOneCommonWindow

theorem one_uniform_comparison_radius_recovers_every_strong_acted_row_from_the_actual_ae_quotient_partition :
  ∃ ε : ℝ, 0 < ε ∧
    ∀ (k : ℕ) {ι : Type} [Fintype ι]
      (O : Set V) (w : ι → V → ℝ) (U : ℕ → V → SU2)
      (P : ι → ℕ → V → SU2 → Prop) (m : ℕ) (t : ℕ → ℕ)
      (Q H : ℕ → V → Matrix2) (b : Fin 4 → ℕ → V → Matrix2),
      IsOpen O → O ⊆ Metric.ball (0 : V) 1 → Tendsto t atTop atTop →
      (∀ i, ContDiffOn ℝ ∞ (w i) O) →
      (∀ z ∈ O, (∀ i, 0 ≤ w i z) ∧ ∑ i, w i z = 1) →
      let N := fun M : Matrix2 => (Real.sqrt M.det.re)⁻¹ • M
      let A := fun n => N ∘ H n
      (∀ n, ContinuousOn (A n) O) →
      (∀ n, ∀ᵐ z ∂(volume : Measure V).restrict O,
        (∀ i, w i z ≠ 0 → ∃! g, P i n z g) ∧
        (∀ g : ι → SU2, (∀ i, w i z ≠ 0 → P i n z (g i)) →
          Q n z = ∑ i, w i z • (g i : Matrix2)) ∧
        H n z = (U m z : Matrix2) * Q n z * star (U (t n) z : Matrix2)) →
      ∀ x ∈ O, (∀ j, StrongReadAt k x (b j)) →
        (∀ i, (∀ᶠ z in 𝓝 x, w i z = 0) ∨
          ∃ (Y : Set V) (L : ℕ → V → Matrix2),
            IsOpen Y ∧ x ∈ Y ∧ StrongWithRowsAt k x L ∧
            (∀ z ∈ Y, ∀ n, ‖L m z * star (L (t n) z) - 1‖ ≤ ε) ∧
            ∀ n, ∀ᵐ z ∂(volume : Measure V).restrict Y,
              ∀ g, P i n z g →
                L m z * star (L (t n) z) =
                  (U m z : Matrix2) * (g : Matrix2) * star (U (t n) z : Matrix2)) →
        StrongWithRowsAt k x A ∧
        ∀ j, StrongReadAt k x (fun n z =>
          (A n z * b j n z - fderiv ℝ (A n) z (EuclideanSpace.single j (1 : ℝ))) * star (A n z)) := by
  classical
  obtain ⟨ε, hε, recover⟩ :=
    a_single_near_identity_radius_handles_all_finite_comparisons_their_true_normalization_and_each_acted_row
  refine ⟨ε, hε, ?_⟩
  intro k ι inst O w U P m t Q H b hO hball ht hw hpart N A hA hraw x hx hb hlocal
  have windows : ∀ i, ∃ (Y : Set V) (L : ℕ → V → Matrix2),
      IsOpen Y ∧ x ∈ Y ∧
      ((∀ᶠ z in 𝓝 x, w i z = 0) ∨ StrongWithRowsAt k x L) ∧
      (∀ z ∈ Y, ∀ n, w i z ≠ 0 → ‖L m z * star (L (t n) z) - 1‖ ≤ ε) ∧
      ∀ n, ∀ᵐ z ∂(volume : Measure V).restrict Y,
        w i z ≠ 0 → ∀ g, P i n z g →
          L m z * star (L (t n) z) =
            (U m z : Matrix2) * (g : Matrix2) * star (U (t n) z : Matrix2) := by
    intro i
    rcases hlocal i with hi | ⟨Y, L, hY, hxY, hL, hbound, hread⟩
    · obtain ⟨Y, hsub, hY, hxY⟩ := mem_nhds_iff.mp hi
      refine ⟨Y, 0, hY, hxY, Or.inl hi, ?_, ?_⟩
      · exact fun z hz _ hn => False.elim (hn (hsub hz))
      · intro n
        filter_upwards [ae_restrict_mem (μ := (volume : Measure V)) hY.measurableSet] with z hz
        exact fun hn => False.elim (hn (hsub hz))
    · exact ⟨Y, L, hY, hxY, Or.inr hL, fun z hz n _ => hbound z hz n,
        fun n => (hread n).mono fun _ hr _ => hr⟩
  choose Y L hY hxY hL hbound hread using windows
  let S := O ∩ ⋂ i, Y i
  have hS : IsOpen S := hO.inter (isOpen_iInter_of_finite hY)
  have hxS : x ∈ S := ⟨hx, mem_iInter.mpr hxY⟩
  have subO : S ⊆ O := fun _ hz => hz.1
  have subY (i : ι) : S ⊆ Y i := fun _ hz => mem_iInter.mp hz.2 i
  refine recover k x (hball hx) S w L m t A b hS hxS ht
    (fun i => (hw i).mono subO) (fun z hz => hpart z (subO hz)) hL ?_
    (fun n => (hA n).mono subO) ?_ hb
  · filter_upwards [hS.mem_nhds hxS] with z hz
    exact fun n i => hbound i z (subY i hz) n
  · intro n
    filter_upwards [ae_restrict_of_ae_restrict_of_subset subO (hraw n),
      ae_all_iff.mpr (fun i => ae_restrict_of_ae_restrict_of_subset (subY i) (hread i n))]
      with z hz hr
    have pick : ∀ i, ∃ g : SU2, w i z ≠ 0 → P i n z g := by
      intro i
      by_cases hi : w i z = 0
      · exact ⟨1, fun hn => False.elim (hn hi)⟩
      · obtain ⟨g, hg, _⟩ := hz.1 i hi
        exact ⟨g, fun _ => hg⟩
    choose g hg using pick
    have heq : H n z = ∑ i, w i z • (L i m z * star (L i (t n) z)) := by
      rw [hz.2.2, hz.2.1 g hg, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [Matrix.mul_smul, Matrix.smul_mul]
      by_cases hi : w i z = 0
      · rw [hi, zero_smul, zero_smul]
      · rw [hr i hi (g i) (hg i hi)]
    exact congrArg N heq

end KnotHolonomy.ProofExecution20261113.OriginalActualActiveQuotientReadingsDetermineTheStrongGaugedConnectionOnOneCommonWindow
