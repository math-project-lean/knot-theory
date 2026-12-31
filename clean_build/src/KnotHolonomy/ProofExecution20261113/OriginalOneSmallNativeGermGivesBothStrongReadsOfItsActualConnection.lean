import KnotHolonomy.ProofExecution20261113.OriginalOneContinuousGermSeesTheActualTensorInEveryPhysicalRepresentative
import Mathlib.Analysis.Quaternion

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1510000000
set_option maxRecDepth 183000
set_option synthInstance.maxHeartbeats 6700000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis
open scoped _root_.Topology ContDiff Manifold Bundle ENNReal NNReal BigOperators InnerProductSpace Classical
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open OriginalASDRegularSourcePRO002OrdinaryAnchoredHomRead (anchoredHomRead)
open OriginalASDRegularSourcePRO002HigherOrdinaryWeakJetAlgebra (V)
open OriginalASDRegularSourcePRO002HigherOrdinaryTwelveCoordinates (FullRead)
open OriginalASDRegularSourcePRO002HigherFixedReadWeakJets (OrderedWeakJets)
open OriginalASDRegularSourcePRO002HigherFullAxisAffineTensorSlots (fullTensorCoefficients)
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalFiniteDimensionalGaugeReadingsKeepEveryStrongLocalWordUnderTheActualSmoothProducts
open OriginalEveryOrdinaryConnectionChartReturnsItsOwnClosedNativeEstimateOnTheActualUnscaledLifts
open OriginalEveryFullAxisWindowReturnsItsOwnClosedNativeEstimateOnTheActualUnscaledLifts
open OriginalAllAffineWordsAndScalesShareOneContinuousRead

open OriginalASDRegularSourcePRO002HigherOrdinaryTwelveCoordinates (Colors)
open OriginalOneContinuousGermSeesTheActualTensorInEveryPhysicalRepresentative

local notation "Form₄" => ContinuousMultilinearMap ℝ (fun _ : Fin 1 => V) ASDAdjoint.AdjointModel
local notation "flat₄" => Measure.restrict (volume : Measure V)

namespace KnotHolonomy.ProofExecution20261113.OriginalOneSmallNativeGermGivesBothStrongReadsOfItsActualConnection

universe u

/-- Pick the whole colour column associated to one argument of the tensor. -/
private def column (j : Fin 4) :
    FullRead 1 →L[ℝ] EuclideanSpace ℝ (Fin Colors) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => WithLp.toLp 2 (fun c : Fin Colors => v.ofLp (fun _ => j, c))
      map_add' := by
        intro v w
        apply PiLp.ext
        intro c
        rfl
      map_smul' := by
        intro t v
        apply PiLp.ext
        intro c
        rfl }

/-- Undo the orthonormal coordinates before applying an adjoint observation. -/
private def recover (j : Fin 4) : FullRead 1 →L[ℝ] ASDAdjoint.AdjointModel :=
  (stdOrthonormalBasis ℝ ASDAdjoint.AdjointModel).repr.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (column j)

private theorem column_tensor (j : Fin 4) (T : Form₄) :
    column j (fullTensorCoefficients 1 T) =
      (stdOrthonormalBasis ℝ ASDAdjoint.AdjointModel).repr
        (T (fun _ => EuclideanSpace.single j (1 : ℝ))) := by
  apply PiLp.ext
  intro c
  rfl

private theorem recover_affine (j : Fin 4) (T : Form₄) (L : V ≃L[ℝ] V) :
    recover j (fullTensorCoefficients 1
      (T.compContinuousLinearMap (fun _ => L.toContinuousLinearMap))) =
      T (fun _ => L (EuclideanSpace.single j (1 : ℝ))) := by
  let b := stdOrthonormalBasis ℝ ASDAdjoint.AdjointModel
  change b.repr.symm (column j (fullTensorCoefficients 1
    (T.compContinuousLinearMap (fun _ => L.toContinuousLinearMap)))) = _
  rw [column_tensor]
  exact b.repr.symm_apply_apply _

/-- The fixed linear reading does not depend on the chosen physical lift. -/
private theorem identify_rows (U : Set V) (hU : IsOpen U)
    (hsub : U ⊆ Metric.closedBall 0 (1 / 4))
    (ψ : ASDAdjoint.AdjointModel →L[ℝ] Quaternion ℝ)
    (L : V ≃L[ℝ] V) (F : V → FullRead 1) (T : V → Form₄)
    (D : Fin 4 → V → Quaternion ℝ)
    (hc : Continuous F) (hd : ∀ j, ContinuousOn (D j) U)
    (hf : F =ᵐ[flat₄ (Metric.closedBall (0 : V) (1 / 4))]
      (fun z => fullTensorCoefficients 1
        ((T z).compContinuousLinearMap (fun _ => L.toContinuousLinearMap))))
    (he : ∀ᵐ z ∂volume.restrict U, ∀ j,
      D j z = ψ (T z (fun _ => L (EuclideanSpace.single j (1 : ℝ))))) :
    ∀ j, EqOn (fun z => (ψ.comp (recover j)) (F z)) (D j) U := by
  intro j
  have hfU : F =ᵐ[flat₄ U] (fun z => fullTensorCoefficients 1
      ((T z).compContinuousLinearMap (fun _ => L.toContinuousLinearMap))) :=
    ae_mono (Measure.restrict_mono hsub le_rfl) hf
  have ha : (fun z => (ψ.comp (recover j)) (F z)) =ᵐ[flat₄ U] D j := by
    filter_upwards [hfU, he] with z hz hrow
    change ψ (recover j (F z)) = D j z
    rw [hz]
    exact (congrArg ψ (recover_affine j (T z) L)).trans (hrow j).symm
  exact Measure.eqOn_of_ae_eq ha
    ((ψ.comp (recover j)).continuous.comp hc).continuousOn (hd j)
    (by rw [hU.interior_eq]; exact subset_closure)

private theorem smoothReading {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (U : Set V) (hU : IsOpen U) (h0 : (0 : V) ∈ U)
    (A : V → E →L[ℝ] F) (f : ℕ → V → E)
    (hA : ContDiffOn ℝ ∞ A U) (hf : StrongReadAt 3 0 f) :
    StrongReadAt 3 0 (fun n z => A z (f n z)) := by
  obtain ⟨he, hc, _, _, hp⟩ :=
    local_strong_words_tested_by_linear_readings_allow_sums_and_every_smooth_bilinear_observation
      3 0 (Metric.mem_ball_self one_pos)
  let S := ContinuousLinearMap.smulRightL ℝ ℝ (E →L[ℝ] F) (ContinuousLinearMap.id ℝ ℝ)
  have hs : ContDiff ℝ ∞ (fun a : E →L[ℝ] F => S a) :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := E →L[ℝ] F) (F := ℝ →L[ℝ] E →L[ℝ] F) S
  refine he _ _ (hp _ f U (fun z => S (A z)) (hc (1 : ℝ)) hf hU h0
    (hs.comp_contDiffOn hA)) ?_
  refine Eventually.of_forall fun z n => ?_
  change (1 : ℝ) • A z (f n z) = A z (f n z)
  exact one_smul ℝ _

/-- A smooth coefficient reads the constant scalar one. -/
private theorem fixedReading {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (U : Set V) (hU : IsOpen U) (h0 : (0 : V) ∈ U)
    (f : V → F) (hf : ContDiffOn ℝ ∞ f U) :
    StrongReadAt 3 0 (fun _ => f) := by
  obtain ⟨he, hc, _, _, _⟩ :=
    local_strong_words_tested_by_linear_readings_allow_sums_and_every_smooth_bilinear_observation
      3 0 (Metric.mem_ball_self one_pos)
  let S := ContinuousLinearMap.smulRightL ℝ ℝ F (ContinuousLinearMap.id ℝ ℝ)
  have hs : ContDiff ℝ ∞ (fun y : F => S y) :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := F) (F := ℝ →L[ℝ] F) S
  refine he _ _ (smoothReading U hU h0 (fun z => S (f z)) _
    (hs.comp_contDiffOn hf) (hc (1 : ℝ))) ?_
  refine Eventually.of_forall fun z _ => ?_
  change (1 : ℝ) • f z = f z
  exact one_smul ℝ _

/-- Add the reference row using the finite sum rule on a two point set. -/
private theorem restore_reference
    (U : Set V) (hU : IsOpen U) (h0 : (0 : V) ∈ U)
    (A : ℕ → V → Quaternion ℝ) (B : V → Quaternion ℝ)
    (hb : ContDiffOn ℝ ∞ B U)
    (hd : StrongReadAt 3 0 (fun n z => A n z - B z)) :
    StrongReadAt 3 0 A := by
  have h :=
    local_strong_words_tested_by_linear_readings_allow_sums_and_every_smooth_bilinear_observation
      3 0 (Metric.mem_ball_self one_pos)
  let f : Bool → ℕ → V → Quaternion ℝ
    | false => fun n z => A n z - B z
    | true => fun _ => B
  have hf : ∀ b, StrongReadAt 3 0 (f b) := by
    intro b
    cases b
    · exact hd
    · exact fixedReading U hU h0 B hb
  refine h.1 _ _ (h.2.2.2.1 f hf) (Eventually.of_forall ?_)
  intro z n
  simp only [Fintype.sum_bool, f]
  abel

/-- Both scales use the same neighbourhood for all indices. -/
private theorem transport_reading
    (U : Set V) (hU : IsOpen U) (h0 : (0 : V) ∈ U)
    (F : ℕ → V → FullRead 1) (t : ℕ → ℝ)
    (A : FullRead 1 →L[ℝ] Quaternion ℝ) (D : ℕ → V → Quaternion ℝ)
    (he : ∀ n, EqOn (fun z => A (F n z)) (D n) U)
    (hf : StrongReadAt 3 0 F)
    (hs : StrongReadAt 3 0 (fun n z => t n • F n z))
    (hu : TendstoUniformlyOn (fun n z => t n • F n z) (fun _ => 0)
      atTop (Metric.ball (0 : V) (1 / 4))) :
    StrongReadAt 3 0 D ∧
    StrongReadAt 3 0 (fun n z => t n • D n z) ∧
    TendstoUniformlyOn (fun n z => t n • D n z) (fun _ => 0)
      atTop (U ∩ Metric.ball 0 (1 / 4)) := by
  have h :=
    local_strong_words_tested_by_linear_readings_allow_sums_and_every_smooth_bilinear_observation
      3 0 (Metric.mem_ball_self one_pos)
  have hscale (n : ℕ) (z : V) (hz : z ∈ U) :
      A (t n • F n z) = t n • D n z := by
    rw [map_smul, show A (F n z) = D n z from he n hz]
  refine ⟨h.1 _ _ (h.2.2.1 A F hf) ?_, h.1 _ _ (h.2.2.1 A _ hs) ?_, ?_⟩
  · filter_upwards [hU.mem_nhds h0] with z hz n
    exact he n hz
  · filter_upwards [hU.mem_nhds h0] with z hz n
    exact hscale n z hz
  · have ha : TendstoUniformlyOn (fun n z => A (t n • F n z)) (fun _ => A 0)
        atTop (Metric.ball (0 : V) (1 / 4)) :=
      A.lipschitzWith.uniformContinuous.comp_tendstoUniformlyOn hu
    rw [map_zero] at ha
    refine Metric.tendstoUniformlyOn_iff.mpr ?_
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp ha ε hε] with n hn z hz
    rw [← hscale n z hz.1]
    exact hn z hz.2

theorem one_small_native_germ_gives_both_strong_reads_of_its_actual_connection :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let P := ASDGeometry.Complement G
    letI : MeasurableSpace P := borel _
    let E := S.bundle
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let μ := S.measure
    let g := S.metricData.metric
    let A₀ := S.reference.val.val
    let D₀ := S.nativeAdjoint
    let k := S.order - 1
    let X := originalNativeSobolevSubmodule S 1 k
    let x := fun a : S.Configuration => (⟨a.val, by
      change a.val ∈ (X : Set (ASDDomains.JetSpace μ 1 k))
      rw [show (X : Set (ASDDomains.JetSpace μ 1 k)) = _ from
        originalNativeSobolevSubmodule_has_exactly_the_original_carrier S 1 k]
      exact a.property⟩ : X)
    S.GeometryConditions → 0 < ν →
    ∀ (i : P ⊕ Completion.Surface disk) (R : ℝ),
    let charts := fun s => S.atlas.charts s
    let χ := fun a : P => extChartAt (𝓡 4) a
    let τ := fun a : P => trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) a
    let ctr := fun j : P ⊕ Completion.Surface disk => Sum.elim
      (fun a : P => χ a a)
      (fun s => (charts s).chart.chart.symm (Completion.surfaceMap disk s)) j
    let valid := fun j : P ⊕ Completion.Surface disk => Sum.elim
      (fun a : P => (χ a).target ∩ ((χ a).symm ⁻¹' (τ a).baseSet))
      (fun s => ASDGeometry.uniformizingSource G ν (charts s).chart) j
    let D := Sum.elim (fun a : P => (χ a).target)
      (fun s => ASDAdjoint.OffAxisSource (G := G) ν (charts s).chart) i
    let read := fun (j : P ⊕ Completion.Surface disk)
        (H : ASDAdjoint.CovariantTensor E 1) (z : V) =>
      Sum.elim (fun a : P =>
        (continuousMultilinearCurryFin1 ℝ V ASDAdjoint.AdjointModel).symm
          (anchoredHomRead ASDAdjoint.AdjointModel a H z))
        (fun s => originalActualOffAxisCoverTensor E J (charts s) 1 H z) j
    0 < R → Metric.closedBall (ctr i) R ⊆ valid i →
    (∀ᵐ z ∂flat₄ (Metric.ball (ctr i) R), z ∈ D) →
    ∀ P₁ : V ≃L[ℝ] V,
    let α := fun z : V => ctr i + P₁ z
    α '' Metric.closedBall 0 1 ⊆ Metric.ball (ctr i) R →
    ∀ (u : ℕ → S.Configuration) (t : ℕ → ℝ),
      Tendsto (fun n => x (u n)) atTop (𝓝 0) →
      Tendsto (fun n => t n • x (u n)) atTop (𝓝 0) →
      ∀ U : Set V, IsOpen U → 0 ∈ U → U ⊆ Metric.closedBall 0 (1 / 4) →
      ∀ (ψ : ASDAdjoint.AdjointModel →L[ℝ] Quaternion ℝ)
        (B : Fin 4 → V → Quaternion ℝ) (Aq : ℕ → Fin 4 → V → Quaternion ℝ),
        (∀ j, ContDiffOn ℝ ∞ (B j) U) →
        (∀ n j, ContinuousOn (Aq n j) U) →
        (∀ n, ∃ H : ASDAdjoint.CovariantTensor E 1,
          ASDDomains.PhysicalRealization E J S.atlas g μ A₀ D₀ 1 k (fun _ => 1) (u n) H ∧
          ∀ᵐ z ∂volume.restrict U, ∀ j,
            Aq n j z - B j z =
              ψ (read i H (α z) (fun _ => P₁ (EuclideanSpace.single j (1 : ℝ))))) →
        let D₁ := fun j n z => Aq n j z - B j z
        (∀ j, StrongReadAt 3 0 (fun n => Aq n j)) ∧
        (∀ j, StrongReadAt 3 0 (D₁ j)) ∧
        (∀ j, StrongReadAt 3 0 (fun n z => t n • D₁ j n z)) ∧
        (∀ j, TendstoUniformlyOn (fun n z => t n • D₁ j n z) (fun _ => 0)
          atTop (U ∩ Metric.ball 0 (1 / 4))) := by
  intro Knot disk ν omega S G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := G.ambientSecondCountable
  intro P
  let _ : MeasurableSpace P := borel _
  let _ : BorelSpace P := ⟨rfl⟩
  intro E J
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  intro μ g A₀ D₀ k X x hG hν i R charts χ τ ctr valid D read hR hvalid hD P₁ α hα u t hu ht
    U hU h0 hsub ψ B Aq hB hA hrow D₁
  obtain ⟨F, hF, _, hf, hs, hu'⟩ :=
    one_continuous_germ_sees_the_actual_tensor_in_every_physical_representative
      S hG hν i R hR hvalid hD P₁ hα u t hu ht
  have hid (n : ℕ) (j : Fin 4) :
      EqOn (fun z => (ψ.comp (recover j)) (F n z)) (D₁ j n) U := by
    obtain ⟨H, hp, he⟩ := hrow n
    exact identify_rows U hU hsub ψ P₁ (F n) (fun z => read i H (α z))
      (fun j => D₁ j n) (hF n).1
      (fun j => (hA n j).sub (hB j).continuousOn)
      ((hF n).2 H hp) he j
  have hboth := fun j => transport_reading U hU h0 F t (ψ.comp (recover j))
    (D₁ j) (fun n => hid n j) hf hs hu'
  exact ⟨fun j => restore_reference U hU h0 (fun n => Aq n j) (B j) (hB j)
      (hboth j).1,
    fun j => (hboth j).1, fun j => (hboth j).2.1, fun j => (hboth j).2.2⟩

private theorem checkedExpected :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let P := ASDGeometry.Complement G
    letI : MeasurableSpace P := borel _
    let E := S.bundle
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let μ := S.measure
    let g := S.metricData.metric
    let A₀ := S.reference.val.val
    let D₀ := S.nativeAdjoint
    let k := S.order - 1
    let X := originalNativeSobolevSubmodule S 1 k
    let x := fun a : S.Configuration => (⟨a.val, by
      change a.val ∈ (X : Set (ASDDomains.JetSpace μ 1 k))
      rw [show (X : Set (ASDDomains.JetSpace μ 1 k)) = _ from
        originalNativeSobolevSubmodule_has_exactly_the_original_carrier S 1 k]
      exact a.property⟩ : X)
    S.GeometryConditions → 0 < ν →
    ∀ (i : P ⊕ Completion.Surface disk) (R : ℝ),
    let charts := fun s => S.atlas.charts s
    let χ := fun a : P => extChartAt (𝓡 4) a
    let τ := fun a : P => trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) a
    let ctr := fun j : P ⊕ Completion.Surface disk => Sum.elim
      (fun a : P => χ a a)
      (fun s => (charts s).chart.chart.symm (Completion.surfaceMap disk s)) j
    let valid := fun j : P ⊕ Completion.Surface disk => Sum.elim
      (fun a : P => (χ a).target ∩ ((χ a).symm ⁻¹' (τ a).baseSet))
      (fun s => ASDGeometry.uniformizingSource G ν (charts s).chart) j
    let D := Sum.elim (fun a : P => (χ a).target)
      (fun s => ASDAdjoint.OffAxisSource (G := G) ν (charts s).chart) i
    let read := fun (j : P ⊕ Completion.Surface disk)
        (H : ASDAdjoint.CovariantTensor E 1) (z : V) =>
      Sum.elim (fun a : P =>
        (continuousMultilinearCurryFin1 ℝ V ASDAdjoint.AdjointModel).symm
          (anchoredHomRead ASDAdjoint.AdjointModel a H z))
        (fun s => originalActualOffAxisCoverTensor E J (charts s) 1 H z) j
    0 < R → Metric.closedBall (ctr i) R ⊆ valid i →
    (∀ᵐ z ∂flat₄ (Metric.ball (ctr i) R), z ∈ D) →
    ∀ P₁ : V ≃L[ℝ] V,
    let α := fun z : V => ctr i + P₁ z
    α '' Metric.closedBall 0 1 ⊆ Metric.ball (ctr i) R →
    ∀ (u : ℕ → S.Configuration) (t : ℕ → ℝ),
      Tendsto (fun n => x (u n)) atTop (𝓝 0) →
      Tendsto (fun n => t n • x (u n)) atTop (𝓝 0) →
      ∀ U : Set V, IsOpen U → 0 ∈ U → U ⊆ Metric.closedBall 0 (1 / 4) →
      ∀ (ψ : ASDAdjoint.AdjointModel →L[ℝ] Quaternion ℝ)
        (B : Fin 4 → V → Quaternion ℝ) (Aq : ℕ → Fin 4 → V → Quaternion ℝ),
        (∀ j, ContDiffOn ℝ ∞ (B j) U) →
        (∀ n j, ContinuousOn (Aq n j) U) →
        (∀ n, ∃ H : ASDAdjoint.CovariantTensor E 1,
          ASDDomains.PhysicalRealization E J S.atlas g μ A₀ D₀ 1 k (fun _ => 1) (u n) H ∧
          ∀ᵐ z ∂volume.restrict U, ∀ j,
            Aq n j z - B j z =
              ψ (read i H (α z) (fun _ => P₁ (EuclideanSpace.single j (1 : ℝ))))) →
        let D₁ := fun j n z => Aq n j z - B j z
        (∀ j, StrongReadAt 3 0 (fun n => Aq n j)) ∧
        (∀ j, StrongReadAt 3 0 (D₁ j)) ∧
        (∀ j, StrongReadAt 3 0 (fun n z => t n • D₁ j n z)) ∧
        (∀ j, TendstoUniformlyOn (fun n z => t n • D₁ j n z) (fun _ => 0)
          atTop (U ∩ Metric.ball 0 (1 / 4))) := one_small_native_germ_gives_both_strong_reads_of_its_actual_connection.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneSmallNativeGermGivesBothStrongReadsOfItsActualConnection
