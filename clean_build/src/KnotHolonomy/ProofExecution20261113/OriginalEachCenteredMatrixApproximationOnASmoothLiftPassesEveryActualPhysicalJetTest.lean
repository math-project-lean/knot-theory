import KnotHolonomy.ProofExecution20261113.OriginalAllTrueRegularFrobeniusSlotsHaveTheirActualPositiveMetricAndSmoothRecursion
import KnotHolonomy.ProofExecution20261113.OriginalEveryTrueOffAxisLiftGivesAnOpenPhysicalPatchAndBothNativeMeasureBounds
import KnotHolonomy.ProofExecution20261113.OriginalOneNativeCompactSlotFamilyGivesAllTheTrueMetricCauchyAndStrongLimits
import KnotHolonomy.ProofExecution20261113.OriginalOneOffAxisInverseRealizesEveryLocalSmoothSectionAndTheMeasurableGaugeReadout
import KnotHolonomy.ProofExecution20261113.ChartMetricCoefficients
import KnotHolonomy.ProofExecution20261113.EndTensorChartWeakGreen
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeWeakGaugesHaveTheirActualRegularNormalizedCores
import KnotHolonomy.ProofExecution20261113.OriginalASDActualNormalizedPatchHasItsLocalSmoothEndJetRead
import KnotHolonomy.ProofExecution20261113.OriginalASDEndCoverHasItsActualNativeFrobeniusConnection
import KnotHolonomy.ProofExecution20261113.EndHigherCovariantJets
import KnotHolonomy.ProofExecution20261113.EndPositiveJetLimitRecovery
import KnotHolonomy.ProofExecution20261113.EndTensorBorelInverse
import KnotHolonomy.ProofExecution20261113.EndTensorBorelReadout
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
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.ProofExecution20261113 KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold Bundle ENNReal NNReal BigOperators InnerProductSpace Classical
set_option maxHeartbeats 890000000
set_option maxRecDepth 85000
set_option synthInstance.maxHeartbeats 3500000
set_option synthInstance.maxSize 6800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open EndPositiveJetLimitRecovery EndTensorBorelReadout EndTensorBorelInverse
open EndHigherCovariantJets

set_option maxHeartbeats 1450000000
set_option maxRecDepth 160000
open OriginalAllTrueRegularFrobeniusSlotsHaveTheirActualPositiveMetricAndSmoothRecursion OriginalEveryTrueOffAxisLiftGivesAnOpenPhysicalPatchAndBothNativeMeasureBounds OriginalOneNativeCompactSlotFamilyGivesAllTheTrueMetricCauchyAndStrongLimits OriginalOneOffAxisInverseRealizesEveryLocalSmoothSectionAndTheMeasurableGaugeReadout
set_option maxHeartbeats 1750000000
set_option maxRecDepth 168000

namespace KnotHolonomy.ProofExecution20261113.OriginalEachCenteredMatrixApproximationOnASmoothLiftPassesEveryActualPhysicalJetTest

universe u

theorem one_local_slot_sequence_on_a_true_branch_gives_both_the_gauge_limit_and_every_positive_native_cauchy_test :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    let E := S.bundle
    let H := S.endGeometry
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := H.fiberBundle
    letI := H.vectorBundle
    letI := H.smoothBundle
    let P := ASDGeometry.Complement G
    let X := Model 4
    let F := ASDWeightedGauge.EndModel
    let V := ASDWeightedGauge.EndFiber E
    let T := fun p : ℕ => CovariantSobolev.Tensor (n := 4) (V := V) p
    letI : MeasurableSpace P := borel _
    let g := S.metricData.metric
    let μ := S.measure
    let rank := fun j : ℕ => CovariantSobolev.tensorRank 0 j
    let R := fun (p : ℕ) (A : T p) => globalReadout E H g standardEndBasis A
    let Approx := fun (p : ℕ) (W : Set P) (A : ℕ → T p) (a : T p) =>
        (∀ n, Measurable (R p (A n))) ∧ Measurable (R p a) ∧
        (∀ n, MemLp (R p (A n)) 2 (μ.restrict W)) ∧ MemLp (R p a) 2 (μ.restrict W) ∧
        Tendsto (fun n => eLpNorm (fun y => R p (A n) y - R p a y) 2 (μ.restrict W))
          atTop (𝓝 0)
    S.GeometryConditions → 0 < ν →
    ∀ γ : ASDWeightedGauge.ContinuousGauge E,
      let a₀ := ASDWeightedGauge.gaugeTensor E γ
      let Good := fun (W : Set P) (a : ℕ → T 0)
          (ha : ∀ n, CovariantSobolev.SmoothTensor F (a n)) =>
        IsOpen W ∧ Approx 0 W a a₀ ∧
        ∀ j : Fin S.order,
          let f := fun n => R (rank j.succ.val)
            (smoothEndJetTensor E H g S.reference.val.val S.nativeEnd (a n) (ha n) j.succ.val)
          (∀ n, MemLp (f n) 2 (μ.restrict W)) ∧
          ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
            eLpNorm (fun p => f m p - f n p) 2 (μ.restrict W) < ENNReal.ofReal ε
    ∀ (p : P),
      let χ := extChartAt (𝓡 4) p
      let e := trivializationAt F V p
      let ctr := fun y : X => χ p + y
      let q := fun y => χ.symm (ctr y)
      let U := ctr ⁻¹' CovariantWeakSobolev.chartDomain (n := 4) F (V := V) p
      let get := fun (a : T 0) (y : X) =>
        e.continuousLinearMapAt ℝ (q y) (a (q y) Fin.elim0)
      ∀ (O Q : Set X) (φ ψ : X → X), IsOpen O → IsCompact Q → Q ⊆ O →
        ContDiffOn ℝ ∞ φ O →
        (∀ z ∈ O, ContDiffAt ℝ ∞ ψ (φ z) ∧ ψ (φ z) = z ∧
          ∀ᶠ y in 𝓝 (φ z), φ (ψ y) = y) →
        φ '' O ⊆ U →
        let Word := fun k : ℕ => Fin k → Fin 4
        let d := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ)
        let ρ := (volume : Measure X).restrict Q
        ∀ (a : ℕ → T 0) (ha : ∀ n, CovariantSobolev.SmoothTensor F (a n)),
          (∀ᵐ z ∂ρ, Tendsto (fun n => get (a n) (φ z)) atTop (𝓝 (get a₀ (φ z)))) →
          (∀ (C : Fin 4 → X → F →L[ℝ] F) (Γ : X → Fin 4 → Fin 4 → Fin 4 → ℝ),
            (∀ i, ContDiffOn ℝ ∞ (C i) U) →
            (∀ i j l, ContDiffOn ℝ ∞ (fun y => Γ y i j l) U) →
            ∃ D : ∀ k : ℕ, (X → F) → Word k → X → F,
              (∀ f w, D 0 f w = f) ∧
              (∀ k f i (w : Word k) y, D (k+1) f (Fin.cons i w) y =
                fderiv ℝ (D k f w) y (d i) + C i y (D k f w y) -
                  ∑ l : Fin k, ∑ j : Fin 4, Γ y i (w l) j • D k f (Function.update w l j) y) ∧
              ∀ k, k ≤ S.order → ∀ w : Word k,
                let B := fun n z => D k (get (a n)) w (φ z)
                (∀ n, MemLp (B n) 2 ρ) ∧
                ∃ f : X → F, MemLp f 2 ρ ∧
                  Tendsto (fun n => eLpNorm (fun z => B n z - f z) 2 ρ) atTop (𝓝 0)) →
          Good ((q ∘ φ) '' interior Q) a ha := by
  classical
  intro Knot disk ν omega S G E H P X F V T
  let := G.ambientCharts
  let := G.ambientManifold
  let := H.fiberBundle
  let := H.vectorBundle
  let := H.smoothBundle
  let : MeasurableSpace P := borel _
  intro g μ rank R Approx hS hν γ a₀ Good p χ e ctr q U get O Q φ ψ hO hQ hsub hφ hψ hmap
    Word d ρ a ha hlim happrox
  have hOmap : MapsTo φ O U := fun z hz => hmap ⟨z, hz, rfl⟩
  have hQmap : MapsTo φ Q U := fun _ hz => hOmap (hsub hz)
  let projQ := q ∘ φ
  let W := projQ '' interior Q
  have hchart (z : X) (hz : z ∈ O) :
      projQ z ∈ χ.source ∧ χ (projQ z) = χ p + φ z := by
    have ht : ctr (φ z) ∈ χ.target := (hOmap hz).1
    exact ⟨χ.map_target ht, χ.right_inv ht⟩
  obtain ⟨hW, _, _, hproj, _, hdom⟩ :=
    the_same_centered_regular_chart_and_the_lifted_inverse_keep_the_full_local_measure_class
      S hS O Q φ ψ hO hQ hsub hφ hψ p projQ hchart
  obtain ⟨_, g₁, C, Γ, hg, hp, hframe, hC, hΓ, hrec⟩ :=
    one_centered_end_chart_realizes_the_gram_frame_and_all_actual_native_covariant_words_of_any_smooth_section
      S hS hν p
  obtain ⟨hγ, hget⟩ :=
    the_preferred_zero_tensor_is_measurable_and_all_smooth_functions_on_a_lift_extend_on_one_shared_patch S
  obtain ⟨D, hzero, hstep, hslot⟩ := happrox C Γ hC hΓ
  let read (k : ℕ) (t : T k) (w : Word k) (z : X) :=
    e.continuousLinearMapAt ℝ (projQ z)
      (t (projQ z) (fun j =>
        KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.chartFrame p (ctr (φ z)) (w j)))
  have hae : ∀ᵐ z ∂ρ, z ∈ Q := ae_restrict_mem hQ.measurableSet
  have pass := fun k : ℕ =>
    the_same_smooth_tensors_pass_the_native_metric_cauchy_test_and_converge_to_every_actual_slot_limit
      S k Q (g₁ ∘ φ) hQ
      (fun i j => (hg i j).comp (hφ.continuousOn.mono hsub) hQmap)
      (fun _ hz => hp _ (hQmap hz)) projQ W hproj hdom (read k) (by
        filter_upwards [hae] with z hz
        obtain ⟨L, A, hmetric, hread⟩ := hframe (φ z) (hQmap hz)
        exact ⟨L, A, hmetric, hread k⟩)
  have transport (k : ℕ) (hk : k ≤ S.order) (w : Word k) (B : ℕ → X → F)
      (heq : ∀ n, ∀ᵐ z ∂ρ, B n z = D k (get (a n)) w (φ z)) :
      (∀ n, MemLp (B n) 2 ρ) ∧ ∃ f : X → F, MemLp f 2 ρ ∧
        Tendsto (fun n => eLpNorm (fun z => B n z - f z) 2 ρ) atTop (𝓝 0) := by
    obtain ⟨hm, f, hf, ht⟩ := hslot k hk w
    refine ⟨fun n => MemLp.ae_eq (EventuallyEq.symm (heq n)) (hm n), f, hf, ht.congr' ?_⟩
    filter_upwards with n
    apply eLpNorm_congr_ae
    filter_upwards [heq n] with z hz
    exact congrArg (fun x => x - f z) hz.symm
  refine ⟨hW, ?_, ?_⟩
  · have hr (t : T 0) (w : Word 0) (z : X) : read 0 t w z = get t (φ z) := by
      apply congrArg (e.continuousLinearMapAt ℝ (projQ z))
      apply congrArg (fun v => t (projQ z) v)
      exact funext fun i => Fin.elim0 i
    obtain ⟨hmeas, hmem, _, hstrong⟩ := pass 0 a ha (by
      intro w
      apply transport 0 (Nat.zero_le _) w
      intro n
      exact Eventually.of_forall fun z => (hr (a n) w z).trans
        (congrFun (hzero (get (a n)) w) (φ z)).symm)
    obtain ⟨hmem₀, hconv⟩ := hstrong a₀ (hγ γ) (by
      filter_upwards [hlim] with z hz
      intro w
      simp only [hr]
      exact hz)
    exact ⟨hmeas, hγ γ, hmem, hmem₀, hconv⟩
  · intro j f
    let k := j.succ.val
    let B := fun n => smoothEndJetTensor E H g S.reference.val.val S.nativeEnd (a n) (ha n) k
    have hB := fun n =>
      smoothEndJetTensor_smooth E H g S.reference.val.val S.nativeEnd (a n) (ha n) k
    have hrank : ∀ i, rank i = i :=
      fun i => Nat.rec (motive := fun m => rank m = m) rfl (fun _ ih => congrArg Nat.succ ih) i
    obtain ⟨_, hmem, hcauchy, _⟩ := pass (rank k) B hB (by
      intro w
      apply transport k (Nat.le_of_lt_succ j.succ.isLt) (fun i => w (Fin.cast (hrank k).symm i))
      intro n
      filter_upwards [hae] with z hz
      exact hrec D hzero hstep (a n) (ha n) ((hget p).2.2.1 (a n) (ha n))
        k (hrank k) w (φ z) (hQmap hz))
    exact ⟨hmem, hcauchy⟩

end KnotHolonomy.ProofExecution20261113.OriginalEachCenteredMatrixApproximationOnASmoothLiftPassesEveryActualPhysicalJetTest
