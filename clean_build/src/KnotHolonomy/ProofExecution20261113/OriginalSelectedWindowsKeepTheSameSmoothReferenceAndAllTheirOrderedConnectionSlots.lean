import KnotHolonomy.ProofExecution20261113.OriginalOrdinaryPhysicalConnectionsHaveTheirContinuousNormalizedRowsWithTheSameSobolevJet
import KnotHolonomy.ProofExecution20261113.OriginalBranchedPhysicalConnectionsHaveTheirContinuousNormalizedRowsWithTheSameSobolevJet
import KnotHolonomy.ProofExecution20261113.OriginalRegularAndBranchedGermsTransportTheSamePhysicalRowsAndAllSectionValues
import KnotHolonomy.ProofExecution20261113.OriginalNativeRealizationsAndTheirReferenceRowsAgreeOnTheActualCover

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle
open Module hiding Flat
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.SharedGeometry hiding E4
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis
open scoped _root_.Topology ContDiff Manifold BigOperators Bundle ENNReal NNReal InnerProductSpace
open KnotHolonomy.ProofExecution20261113
open OriginalUnitBallDilationPreservesItsActualFormFiberNorms (V)
open OriginalASDRegularSourcePRO002HigherOrdinaryTwelveCoordinates (FullRead Colors)
open OriginalASDRegularSourcePRO002HigherFixedReadWeakJets (E4 Flat OrderedWeakJets)
set_option maxHeartbeats 48000000
set_option synthInstance.maxHeartbeats 1000000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open OriginalASDRegularSourcePRO002HigherFullAxisPhysicalWeakJets
open OriginalASDRegularSourcePRO002HigherFullAxisWeakDensityTransport
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (bracket)

open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (ClosedBall)
open OriginalRegularAndBranchedGermsTransportTheSamePhysicalRowsAndAllSectionValues (SameOriginalChartRows)
open OriginalNativeRealizationsAndTheirReferenceRowsAgreeOnTheActualCover
open OriginalOrdinaryPhysicalConnectionsHaveTheirContinuousNormalizedRowsWithTheSameSobolevJet OriginalBranchedPhysicalConnectionsHaveTheirContinuousNormalizedRowsWithTheSameSobolevJet
set_option maxHeartbeats 66000000

namespace KnotHolonomy.ProofExecution20261113.OriginalSelectedWindowsKeepTheSameSmoothReferenceAndAllTheirOrderedConnectionSlots

universe u

private theorem scaled_window
    (c : E4) (R : ℝ) (L : E4 ≃L[ℝ] E4) (t : ℝ) (α : E4 ≃ₜ E4)
    (ht : 0 < t)
    (hα : ∀ z, α z = L (L.symm c + t • z))
    (hs : α '' ClosedBall ⊆ Metric.ball c R) :
    let e := S4StereographicMetric.basis
    let W := Metric.ball (0 : E4) (1/2)
    ∃ M : E4 ≃L[ℝ] E4,
      MapsTo (fun z => c + M z) W (Metric.ball c R) ∧
      ∀ (F : Fin 4 → E4 → V) (j : Fin 4) (z : E4),
        t • (∑ k : Fin 4, (L (e j)).ofLp k • F k (α z)) =
          ∑ k : Fin 4, (M (e j)).ofLp k • F k (c + M z) := by
  intro e W
  let D : E4 ≃L[ℝ] E4 :=
    (LinearEquiv.smulOfNeZero ℝ E4 t ht.ne').toContinuousLinearEquiv
  let M := L.trans D
  have hM (z : E4) : M z = t • L z := by
    rfl
  have hθ (z : E4) : α z = c + M z := by
    rw [hα z, map_add, L.apply_symm_apply, map_smul, hM]
  have hW : W ⊆ ClosedBall :=
    (Metric.ball_subset_ball (by norm_num : (1 : ℝ)/2 ≤ 1)).trans
      Metric.ball_subset_closedBall
  refine ⟨M, ?_, ?_⟩
  · intro z hz
    change c + M z ∈ Metric.ball c R
    rw [← hθ z]
    exact hs ⟨z, hW hz, rfl⟩
  · intro F j z
    rw [hθ z, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro k _
    have hk : (M (e j)).ofLp k = t * (L (e j)).ofLp k := by
      rw [hM]
      rfl
    rw [hk, mul_smul]

private theorem pulled_reference_smooth
    (c : E4) (R : ℝ) (M : E4 ≃L[ℝ] E4)
    (r : Fin 4 → E4 → V)
    (hr : ∀ j, ContDiffOn ℝ ∞ (r j) (Metric.ball c R))
    (hθ : MapsTo (fun z => c + M z) (Metric.ball (0 : E4) (1/2))
      (Metric.ball c R)) :
    let e := S4StereographicMetric.basis
    let W := Metric.ball (0 : E4) (1/2)
    ∀ j : Fin 4, ContDiffOn ℝ ∞
      (fun z => ∑ k : Fin 4, (M (e j)).ofLp k • r k (c + M z)) W := by
  intro e W j
  have hd : ContDiff ℝ ∞ (fun z => c + M z) :=
    contDiff_const.add M.contDiff
  have hcomp (k : Fin 4) :
      ContDiffOn ℝ ∞ (fun z => r k (c + M z)) W :=
    (hr k).comp hd.contDiffOn hθ
  apply ContDiffOn.sum
  intro k _
  exact (hcomp k).const_smul ((M (e j)).ofLp k)

private theorem cover_reference_smooth
    (U : Set E4) (c : E4) (R : ℝ)
    (hU : Metric.closedBall c R ⊆ U)
    (Y : E4 → E4 →L[ℝ] V →L[ℝ] V)
    (Z : (V →L[ℝ] V) →L[ℝ] V)
    (hY : ContDiffOn ℝ ∞ Y U) :
    let e := S4StereographicMetric.basis
    ∀ j : Fin 4, ContDiffOn ℝ ∞
      (fun z => Z (Y z (e j))) (Metric.ball c R) := by
  intro e j
  have hv : ContDiffOn ℝ ∞ (fun _ : E4 => e j) U :=
    contDiffOn_const
  have hB : ContDiffOn ℝ ∞ (fun z => Y z (e j)) U :=
    hY.clm_apply hv
  have hr : ContDiffOn ℝ ∞ (fun z => Z (Y z (e j))) U :=
    Z.contDiff.comp_contDiffOn hB
  exact hr.mono (Metric.ball_subset_closedBall.trans hU)

private theorem common_reference_on_ball
    (c : E4) (R : ℝ) (D : Set E4)
    (r r' : Fin 4 → E4 → V)
    (hr : ∀ j, ContDiffOn ℝ ∞ (r j) (Metric.ball c R))
    (hr' : ∀ j, ContDiffOn ℝ ∞ (r' j) (Metric.ball c R))
    (hD : ∀ᵐ z ∂(Flat (Metric.ball c R)), z ∈ D)
    (heq : ∀ z : ↥D, z.val ∈ Metric.ball c R →
      ∀ j, r j z.val = r' j z.val) :
    ∀ j, EqOn (r j) (r' j) (Metric.ball c R) := by
  intro j
  have hΩ : ∀ᵐ z ∂(Flat (Metric.ball c R)), z ∈ Metric.ball c R :=
    ae_restrict_mem measurableSet_ball
  have hAE : r j =ᵐ[Flat (Metric.ball c R)] r' j := by
    filter_upwards [hD, hΩ] with z hz hmem
    exact heq ⟨z, hz⟩ hmem j
  exact Measure.eqOn_open_of_ae_eq hAE Metric.isOpen_ball
    (hr j).continuousOn (hr' j).continuousOn

private theorem ordered_slots_common_reference
    (c : E4) (R : ℝ) (M : E4 ≃L[ℝ] E4)
    (r r' A : Fin 4 → E4 → V)
    (heq : ∀ j, EqOn (r j) (r' j) (Metric.ball c R))
    (order : ℕ) :
    let e := S4StereographicMetric.basis
    let b := stdOrthonormalBasis ℝ V
    let W := Metric.ball (0 : E4) (1/2)
    let θ := fun z => c + M z
    let act := fun (F : Fin 4 → E4 → V) (j : Fin 4) (z : E4) =>
      ∑ k : Fin 4, (M (e j)).ofLp k • F k (θ z)
    MapsTo θ W (Metric.ball c R) →
    (∃ J₀ : List (Fin 4) → Lp (FullRead 1) 2 (Flat W),
      OrderedWeakJets W order J₀ ∧
      ∀ᵐ z ∂(Flat W), ∀ j (l : Fin Colors),
        (J₀ [] z).ofLp (![j], l) = b.repr (act A j z - act r' j z) l) →
    ∃ J₀ : List (Fin 4) → Lp (FullRead 1) 2 (Flat W),
      OrderedWeakJets W order J₀ ∧
      ∀ᵐ z ∂(Flat W), ∀ j (l : Fin Colors),
        (J₀ [] z).ofLp (![j], l) = b.repr (act A j z - act r j z) l := by
  intro e b W θ act hθ hslots
  have href (z : E4) (hz : z ∈ W) (j : Fin 4) :
      act r j z = act r' j z := by
    apply Finset.sum_congr rfl
    intro k _
    exact congrArg (fun v : V => (M (e j)).ofLp k • v)
      (heq k (hθ hz))
  obtain ⟨J₀, hjet, hread⟩ := hslots
  refine ⟨J₀, hjet, ?_⟩
  have hW : ∀ᵐ z ∂(Flat W), z ∈ W :=
    ae_restrict_mem measurableSet_ball
  filter_upwards [hW, hread] with z hz hval
  intro j l
  rw [href z hz j]
  exact hval j l


theorem each_chosen_affine_window_has_one_smooth_reference_and_the_actual_continuous_read_for_every_original_sample :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let P := ASDGeometry.Complement G
    let I := P ⊕ Completion.Surface disk
    let C := fun s => S.atlas.charts s
    let χ := fun a : P => extChartAt (𝓡 4) a
    let ctr := fun i : I => Sum.elim (fun a : P => χ a a)
      (fun s => (C s).chart.chart.symm (Completion.surfaceMap disk s)) i
    let e := S4StereographicMetric.basis
    let b := stdOrthonormalBasis ℝ V
    let W := Metric.ball (0 : E4) (1/2)
    let Q := Metric.closedBall (0 : E4) (1/4)
    S.GeometryConditions → 0 < ν →
    ∀ (x : ℕ → S.Configuration) (i : I) (R : ℝ) (A : ℕ → Fin 4 → E4 → V)
      (L : E4 ≃L[ℝ] E4) (t : ℝ) (α : E4 ≃ₜ E4),
      let A₀ := fun (n : ℕ) (j : Fin 4) (z : E4) =>
        t • ∑ k : Fin 4, (L (e j)).ofLp k • A n k (α z)
      SameOriginalChartRows S x i R A →
      0 < t → (∀ z, α z = L (L.symm (ctr i) + t • z)) →
      α '' ClosedBall ⊆ Metric.ball (ctr i) R →
      ∃ r : Fin 4 → E4 → V, (∀ j, ContDiffOn ℝ ∞ (r j) W) ∧
        ∀ n : ℕ,
          (∃ J₀ : List (Fin 4) → Lp (FullRead 1) 2 (Flat W),
            OrderedWeakJets W (S.order - 1) J₀ ∧
            ∀ᵐ z ∂(Flat W), ∀ j (c : Fin Colors),
              (J₀ [] z).ofLp (![j], c) = b.repr (A₀ n j z - r j z) c) ∧
          ∃ f : Fin 4 → E4 → V,
            (∀ j, ContinuousOn (f j) Q) ∧
            (∀ᵐ z ∂(Flat Q), ∀ j, f j z = A₀ n j z) ∧
            ∃ B : ℝ, 0 ≤ B ∧ ∀ j z, z ∈ Q → ‖f j z‖ ≤ B := by
  intro K disk ν omega S G
  let := G.ambientT2
  let := G.ambientCharts
  let := G.ambientManifold
  intro P I C χ ctr e b W Q hG hν x i R A L t α A₀ hrows ht hα hs
  let E := S.bundle
  let J := S.adjoint
  let := J.fiberBundle
  let := J.vectorBundle
  let := J.smoothBundle
  let : MeasurableSpace P := borel _
  obtain ⟨M, hθ, hact⟩ := scaled_window (ctr i) R L t α ht hα hs
  have hA₀ : A₀ = fun n j z =>
      ∑ k : Fin 4, (M (e j)).ofLp k • A n k (ctr i + M z) := by
    funext n j z
    exact hact (A n) j z
  rw [hA₀]
  cases i with
  | inl a =>
    obtain ⟨hR, hU, r, H, hH, hr, _, hA⟩ := hrows
    let c := χ a a
    let ref := fun (j : Fin 4) (z : E4) =>
      ∑ k : Fin 4, (M (e j)).ofLp k • r k (c + M z)
    have hrΩ (j : Fin 4) : ContDiffOn ℝ ∞ (r j) (Metric.ball c R) :=
      (hr j).mono (Metric.ball_subset_closedBall.trans hU)
    have hsm : ∀ j, ContDiffOn ℝ ∞ (ref j) W :=
      pulled_reference_smooth c R M r hrΩ hθ
    refine ⟨ref, hsm, ?_⟩
    intro n
    have hAn : A n = fun j z => r j z +
        ∑ l, CovariantWeakSobolev.tensorCoefficient V ASDDomains.coefficientBasis
          (H n) a ![j] l z • ASDDomains.coefficientBasis l :=
      congrFun hA n
    exact the_ordinary_physical_connection_has_all_normalized_slots_and_its_actual_continuous_value_on_the_quarter
      S hG a R hR hU (x n) (H n) r (A n) (hH n) hr hAn M hθ
  | inr s =>
    obtain ⟨hR, hnormal, hU, hsample⟩ := hrows
    let c := (C s).chart.chart.symm (Completion.surfaceMap disk s)
    let Ω := Metric.ball c R
    let D := ASDAdjoint.OffAxisSource (G := G) ν (C s).chart
    let T := ASDGeometry.uniformizingSource G ν (C s).chart
    obtain ⟨H₀, Y₀, Z₀, hH₀, hY₀, hZ₀, _, _⟩ := hsample 0
    let r := fun (j : Fin 4) (z : E4) => Z₀ (Y₀ z (e j))
    have hr : ∀ j, ContDiffOn ℝ ∞ (r j) Ω :=
      cover_reference_smooth T c R hU Y₀ Z₀ hY₀.1
    let ref := fun (j : Fin 4) (z : E4) =>
      ∑ k : Fin 4, (M (e j)).ofLp k • r k (c + M z)
    have hsm : ∀ j, ContDiffOn ℝ ∞ (ref j) W :=
      pulled_reference_smooth c R M r hr hθ
    obtain ⟨hcomparison, hrealization⟩ :=
      the_same_completed_configuration_and_reference_determine_the_physical_cover_coefficients_almost_everywhere
        S hG s c R hnormal hR hU
    have hD : ∀ᵐ z ∂(Flat Ω), z ∈ D := by
      have hfull := (hrealization (x 0) H₀ H₀ hH₀ hH₀).2
      filter_upwards [hfull] with z hz
      obtain ⟨hzD, _⟩ := hz
      exact hzD
    refine ⟨ref, hsm, ?_⟩
    intro n
    obtain ⟨H, Y, Z, hH, hY, _, hrecover, hA⟩ := hsample n
    let r' := fun (j : Fin 4) (z : E4) => Z (Y z (e j))
    have hr' : ∀ j, ContDiffOn ℝ ∞ (r' j) Ω :=
      cover_reference_smooth T c R hU Y Z hY.1
    have heqD (z : ↥D) (hz : z.val ∈ Ω) :
        ∀ j, r j z.val = r' j z.val :=
      (hcomparison Y₀ Y Z₀ Z hY₀ hY hZ₀ hrecover z).2 hz
    have heq : ∀ j, EqOn (r j) (r' j) Ω :=
      common_reference_on_ball c R D r r' hr hr' hD heqD
    obtain ⟨hjet, hcontinuous⟩ :=
      the_branched_physical_connection_has_all_normalized_slots_and_its_actual_continuous_value_through_the_axis
        S hG hν s c R hR hU (x n) H Y Z (A n) hH hY hA M hθ
    exact ⟨ordered_slots_common_reference c R M r r' (A n)
      heq (S.order - 1) hθ hjet, hcontinuous⟩

end KnotHolonomy.ProofExecution20261113.OriginalSelectedWindowsKeepTheSameSmoothReferenceAndAllTheirOrderedConnectionSlots
