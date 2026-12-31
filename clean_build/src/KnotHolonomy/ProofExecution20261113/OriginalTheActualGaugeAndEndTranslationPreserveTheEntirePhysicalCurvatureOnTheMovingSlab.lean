import KnotHolonomy.ProofExecution20261113.OriginalASDClosedAdjointJetsHaveTheirActualWeakWitness
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalZeroReadIsInvariantUnderItsActualGauge
import KnotHolonomy.ProofExecution20261113.OriginalASDWeakCurvatureTransformsUnderItsActualGauge
import KnotHolonomy.ProofExecution20261113.OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndStripCutoffsMultiplyEveryNativeJetWithUniformLocalEnergy
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeEndGivenRegionsMeasure
import KnotHolonomy.ProofExecution20261113.OriginalASDEndProductMeasureReadsItsActualRestrictedRealTime
import KnotHolonomy.ProofExecution20261113.OriginalASDActualRegularEndWeightExists
import KnotHolonomy.ProofExecution20261113.OriginalASDActualEndPlateausLocalizeTheNativeConnection
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherWeightOperators
import KnotHolonomy.ProofExecution20261113.OriginalNativeWeakGaugeOrbitHasItsExactSmoothGraphClosureTest
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeGaugeActionEndJetLimits
import KnotHolonomy.ProofExecution20261113.OriginalASDFiniteCompactAdjointPartitionGivesSameSobolevAdmission
import KnotHolonomy.ProofExecution20261113.OriginalASDActualRegularEndShiftConstructsTheSupportedNativeValue

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.ProofExecution20261113
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open scoped _root_.Topology ContDiff Manifold Bundle ENNReal NNReal BigOperators InnerProductSpace Classical

set_option maxHeartbeats 1070000000
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open KnotHolonomy.Family.KnotComplement
open OriginalNativeWeakGaugeOrbitHasItsExactSmoothGraphClosureTest (Measured)
open OriginalASDActualEndPlateausLocalizeTheNativeConnection
open OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open OriginalASDWeakCurvatureTransformsUnderItsActualGauge
open private adjoint_norm_of_conjugacy from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalZeroReadIsInvariantUnderItsActualGauge
open private unweighted_tensor_readout from
  KnotHolonomy.ProofExecution20261113.OriginalASDClosedAdjointJetsHaveTheirActualWeakWitness
open private physical_tensor_readout_norm_eq_of_isometry from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndStripCutoffsMultiplyEveryNativeJetWithUniformLocalEnergy
set_option maxHeartbeats 580000000
set_option maxRecDepth 164000

namespace KnotHolonomy.ProofExecution20261113.OriginalTheActualGaugeAndEndTranslationPreserveTheEntirePhysicalCurvatureOnTheMovingSlab

universe u

private theorem transported_energy
    {P V : Type*} [MeasurableSpace P] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {μ : Measure P} {A B : Set P} {push : P → P}
    (hp : MeasurePreserving push (μ.restrict A) (μ.restrict B))
    (v : Lp V 2 μ) (w : P → V)
    (hw : ∀ᵐ p ∂μ.restrict A, ‖w p‖ = ‖v (push p)‖)
    (c : ℝ) :
    IntegrableOn (fun p => ‖c • w p‖ ^ 2 / 2) A μ ∧
    (∫ p in A, ‖c • w p‖ ^ 2 / 2 ∂μ) =
      c^2 * (∫ p in B, ‖v p‖ ^ 2 / 2 ∂μ) := by
  let F : P → ℝ := fun p => ‖v p‖ ^ 2 / 2
  have hv : Integrable (fun p => ‖v p‖ ^ 2) μ :=
    (Lp.memLp v).norm.integrable_sq
  have hF : Integrable F μ := hv.div_const 2
  have hB : Integrable F (μ.restrict B) := hF.integrableOn
  have hm : AEStronglyMeasurable F ((μ.restrict A).map push) := by
    rw [hp.map_eq]
    exact hB.aestronglyMeasurable
  have hcomp : Integrable (fun p => F (push p)) (μ.restrict A) :=
    (integrable_map_measure hm hp.measurable.aemeasurable).mp (by rw [hp.map_eq]; exact hB)
  have hscale :
      (fun p => ‖c • w p‖ ^ 2 / 2) =ᵐ[μ.restrict A]
        (fun p => c^2 * F (push p)) := by
    filter_upwards [hw] with p he
    change ‖c • w p‖ ^ 2 / 2 = c^2 * (‖v (push p)‖ ^ 2 / 2)
    rw [norm_smul, he, Real.norm_eq_abs, mul_pow, sq_abs, mul_div_assoc]
  constructor
  · exact (hcomp.const_mul (c^2)).congr hscale.symm
  · calc
      _ = ∫ p in A, c^2 * F (push p) ∂μ := integral_congr_ae hscale
      _ = c^2 * (∫ p in A, F (push p) ∂μ) := integral_const_mul _ _
      _ = c^2 * (∫ p, F p ∂((μ.restrict A).map push)) :=
        congrArg (fun x : ℝ => c^2 * x) (integral_map hp.measurable.aemeasurable hm).symm
      _ = c^2 * (∫ p in B, F p ∂μ) := by rw [hp.map_eq]

private theorem rank_two_values
    {V X : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] [CompleteSpace V]
    (U : V ≃ₗᵢ[ℂ] V)
    (F H : (Fin 2 → X) → ASDAdjoint.AdjointFiber V)
    (hEq : ∀ (v w : X) (s : V),
      ASDAdjoint.AdjointFiber.toEnd _ (H ![v,w]) (U s) =
        U (ASDAdjoint.AdjointFiber.toEnd _ (F ![v,w]) s))
    (z : Fin 2 → X) : ‖F z‖ = ‖H z‖ := by
  have hEta : ![z 0,z 1] = z := by
    funext i
    fin_cases i <;> rfl
  apply adjoint_norm_of_conjugacy U
  intro x
  simpa only [hEta] using hEq (z 0) (z 1) x

theorem the_true_weak_curvature_after_acting_and_returning_to_the_thick_strip_has_the_exact_original_local_energy :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.ambientSecondCountable
    let P := ASDGeometry.Complement G
    letI : MeasurableSpace P := borel _
    let E := S.bundle
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let μ := S.measure
    let h := fun p : P => actualCompletedHeight disk p.val
    let Emap := fun e => ASDGeometry.openEndMap (d := disk) e
    let W := fun (e : Bool) (t l : ℕ) =>
      {p : P | p.val ∈ Set.range (Emap e) ∧ ((t-l : ℕ) : ℝ) ≤ h p ∧ h p < ((t+l+1 : ℕ) : ℝ)}
    let U := fun e => {p : P | p.val ∈ Set.range (Emap e) ∧ 1 < h p}
    let TF := ASDClosedGraph.TwoForm E
    let pull := fun (e : Bool) (f : OpenPartialHomeomorph P P) (D : TF) =>
      CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel S.metricData.metric
        ASDDomains.coefficientBasis (fun _ => 1)
        (originalActualAdjointTensorPullback E J e f (fun p => (D p).toContinuousMultilinearMap))
    S.GeometryConditions →
    ∀ (a u : S.Configuration) (R : TF) (v : Lp ActualReadVector 2 μ),
      S.Equivalent a u → sameNativeWeakCurvature S a R →
      ((fun p => v p) =ᵐ[μ] readOriginalFullCurvature S R) →
      ∃ D : TF, sameNativeWeakCurvature S u D ∧
        (∀ᵐ p ∂μ, ‖readOriginalFullCurvature S D p‖ = ‖v p‖ ∧
          ‖readOriginalFullCurvature S (ASDClosedGraph.selfDualPart E S.metricData.metric D) p‖ =
          ‖readOriginalFullCurvature S (ASDClosedGraph.selfDualPart E S.metricData.metric R) p‖) ∧
        ∀ (e : Bool) (t : ℕ) (f : OpenPartialHomeomorph P P),
          f.source = U e → f.target ⊆ U e →
          (∀ p ∈ U e, ∀ (x y : TangentSpace (𝓡 4) p),
            S.metricData.metric.tensor p x y = S.metricData.metric.tensor (f p)
              (mfderiv (𝓡 4) (𝓡 4) (f : P → P) p x)
              (mfderiv (𝓡 4) (𝓡 4) (f : P → P) p y)) →
          let push : P → P := by classical exact (U e).piecewise f id
          MeasurePreserving push (μ.restrict (W e 3 1)) (μ.restrict (W e t 1)) →
          (∀ᵐ p ∂μ.restrict (W e 3 1), ‖pull e f D p‖ = ‖v (f p)‖ ∧
            ‖pull e f (ASDClosedGraph.selfDualPart E S.metricData.metric D) p‖ =
            ‖readOriginalFullCurvature S (ASDClosedGraph.selfDualPart E S.metricData.metric R) (f p)‖) ∧
          ∀ c : ℝ,
            IntegrableOn (fun p => ‖c • pull e f D p‖ ^ 2 / 2) (W e 3 1) μ ∧
            (∫ p in W e 3 1, ‖c • pull e f D p‖ ^ 2 / 2 ∂μ) =
              c^2 * (∫ p in W e t 1, ‖v p‖ ^ 2 / 2 ∂μ) := by
  classical
  intro K disk ν omega S G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := G.ambientSecondCountable
  intro P
  let _ : MeasurableSpace P := borel P
  let _ : BorelSpace P := ⟨rfl⟩
  intro E J
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  intro μ h Emap W U TF pull hS a u R v he hR hv
  let _ : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  let _ : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  let _ : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  let _ : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  let _ : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  let _ : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  let _ : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let g := S.metricData.metric
  let plus := ASDClosedGraph.selfDualPart E g
  let read := readOriginalFullCurvature S
  let Tan := TangentSpace (𝓡 4) (M := P)
  let ad := ASDAdjoint.AdjointModel
  let bf := ASDDomains.coefficientBasis
  let tensor (F : TF) : ASDAdjoint.CovariantTensor E 2 :=
    fun p => (F p).toContinuousMultilinearMap
  have hRead (F : TF) (q : P) :
      read F q =
        CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) (p := 2)
          ad g q bf (tensor F q) :=
    unweighted_tensor_readout bf g (tensor F) q
  have hConjugate (F H : TF) (q : P) (L : E.Fiber q ≃ₗᵢ[ℂ] E.Fiber q)
      (hEq : ∀ (x y : Tan q) (s : E.Fiber q),
        ASDAdjoint.AdjointFiber.toEnd _ (H q ![x,y]) (L s) =
          L (ASDAdjoint.AdjointFiber.toEnd _ (F q ![x,y]) s)) :
      ‖read F q‖ = ‖read H q‖ := by
    let Iq := ContinuousLinearMap.id ℝ (Tan q)
    have hMetric : ∀ x y : Tan q, g.tensor q x y = g.tensor q (Iq x) (Iq y) :=
      fun _ _ => rfl
    have hPoint (z : Fin 2 → Tan q) :
        ‖tensor F q z‖ = ‖tensor H q (fun i => Iq (z i))‖ :=
      rank_two_values L (fun w => F q w) (fun w => H q w) hEq z
    rw [hRead F q, hRead H q]
    exact physical_tensor_readout_norm_eq_of_isometry S 2 q q Iq hMetric
      (tensor F q) (tensor H q) hPoint
  obtain ⟨b, _, ⟨_, D, _, hD⟩, hBoth, _⟩ :=
    the_same_original_weak_curvatures_and_equations_transform_under_the_gauge_witness
      S hS a u he
  let gm := ASDWeightedGauge.gaugeMap E S.endGeometry S.atlas g μ
    S.reference.val.val S.nativeEnd S.order
  have hGauge : ∀ᵐ p ∂μ, ‖read D p‖ = ‖v p‖ ∧
      ‖read (plus D) p‖ = ‖read (plus R) p‖ := by
    filter_upwards [hBoth R D hR hD, hv] with q hq hval
    let L : E.Fiber q ≃ₗᵢ[ℂ] E.Fiber q :=
      { toLinearEquiv := ((gm b).map q).toLinearEquiv
        norm_map' := by
          intro x
          apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
          change ‖(gm b).map q x‖ ^ 2 = ‖x‖ ^ 2
          rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ)]
          exact congrArg Complex.re ((gm b).hermitian q x x) }
    have hFull := hConjugate R D q L hq.1
    have hPlus := hConjugate (plus R) (plus D) q L hq.2
    change v q = read R q at hval
    exact ⟨hFull.symm.trans (congrArg norm hval.symm), hPlus.symm⟩
  refine ⟨D, hD, hGauge, ?_⟩
  intro e t f hSource hTarget hMetric push hp
  have hh : Continuous h :=
    (actualCompletedHeight_continuous disk).comp continuous_subtype_val
  have hRange : IsOpen {p : P | p.val ∈ Set.range (Emap e)} := by
    have emb : Topology.IsOpenEmbedding (Emap e) := by
      cases e
      · exact G.innerOpenEnd_openEmbedding
      · exact G.outerOpenEnd_openEmbedding
    exact emb.isOpen_range.preimage continuous_subtype_val
  have hW : MeasurableSet (W e 3 1) :=
    hRange.measurableSet.inter (measurableSet_Ico.preimage hh.measurable)
  have hInside : W e 3 1 ⊆ U e := by
    intro p hW₀
    exact ⟨hW₀.1, lt_of_lt_of_le (by norm_num : (1 : ℝ) < ((3-1 : ℕ) : ℝ)) hW₀.2.1⟩
  have hMaps (p : P) (hp₀ : p ∈ U e) : f p ∈ U e :=
    hTarget (f.map_source (show p ∈ f.source from hSource.symm ▸ hp₀))
  have hPush (p : P) (hp₀ : p ∈ U e) : push p = f p :=
    by simp only [push, Set.piecewise, ite_eq_left hp₀]
  have hCoord (p : P) (hp₀ : p ∈ U e) :
      ∃ (z : UnitS3 × Completion.PositiveTime)
        (hz : Emap e z ∉ Set.range (Completion.surfaceMap disk)),
        ASDGeometry.endPoint G e z hz = p := by
    obtain ⟨z, hz⟩ := hp₀.1
    have hn : Emap e z ∉ Set.range (Completion.surfaceMap disk) := by
      rw [hz]
      exact p.property
    exact ⟨z, hn, Subtype.ext hz⟩
  have hCoeff (p : P) (hp₀ : p ∈ U e) :
      ∀ x : ASDAdjoint.Fiber E p, ‖originalActualAdjointEndCoefficient E e p x‖ = ‖x‖ := by
    obtain ⟨z, hz, rfl⟩ := hCoord p hp₀
    exact fun x => original_actual_adjoint_end_coefficient_norm E e z hz x
  have hPull (F : TF) (p : P) (hp₀ : p ∈ U e) :
      ‖pull e f F p‖ = ‖read F (f p)‖ := by
    obtain ⟨z, hz, rfl⟩ := hCoord p hp₀
    let q := ASDGeometry.endPoint G e z hz
    let L := mfderiv (𝓡 4) (𝓡 4) (f : P → P) q
    let T := tensor F
    let A := originalActualAdjointTensorPullback E J e f T
    have hInv := original_actual_adjoint_end_coefficient_linear_isInvertible E e z hz
    have hEval (w : Fin 2 → Tan q) :
        ‖A q w‖ = ‖T (f q) (fun i => L (w i))‖ := by
      have hTransport := (original_actual_tensor_pullback_coefficient_at_vectors
        E J e f A T q hInv rfl w (fun i => L (w i)) (fun _ => rfl)).symm
      calc
        ‖A q w‖ = ‖originalActualAdjointEndCoefficient E e q (A q w)‖ :=
          (hCoeff q hp₀ _).symm
        _ = ‖originalActualAdjointEndCoefficient E e (f q)
            (T (f q) (fun i => L (w i)))‖ := congrArg norm hTransport
        _ = ‖T (f q) (fun i => L (w i))‖ := hCoeff (f q) (hMaps q hp₀) _
    have hLeft : pull e f F q =
        CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) (p := 2)
          ad g q bf (A q) :=
      unweighted_tensor_readout bf g A q
    have hIso := physical_tensor_readout_norm_eq_of_isometry S 2 q (f q)
      L (hMetric q hp₀) (A q) (T (f q)) hEval
    exact (congrArg norm hLeft).trans
      (hIso.trans (congrArg norm (hRead F (f q))).symm)
  have hMove : ∀ᵐ p ∂μ.restrict (W e 3 1),
      ‖read D (push p)‖ = ‖v (push p)‖ ∧
      ‖read (plus D) (push p)‖ = ‖read (plus R) (push p)‖ :=
    hp.quasiMeasurePreserving.ae (ae_restrict_of_ae hGauge)
  have hSlab : ∀ᵐ p ∂μ.restrict (W e 3 1),
      ‖pull e f D p‖ = ‖v (f p)‖ ∧
      ‖pull e f (plus D) p‖ = ‖read (plus R) (f p)‖ := by
    filter_upwards [ae_restrict_mem hW, hMove] with p hpW hm
    have hpU := hInside hpW
    change ‖read D (push p)‖ = ‖v (push p)‖ ∧
      ‖read (plus D) (push p)‖ = ‖read (plus R) (push p)‖ at hm
    rw [hPush p hpU] at hm
    exact ⟨(hPull D p hpU).trans hm.1, (hPull (plus D) p hpU).trans hm.2⟩
  refine ⟨hSlab, ?_⟩
  have hEnergy : ∀ᵐ p ∂μ.restrict (W e 3 1), ‖pull e f D p‖ = ‖v (push p)‖ := by
    filter_upwards [ae_restrict_mem hW, hSlab] with p hpW hm
    rw [hPush p (hInside hpW)]
    exact hm.1
  exact transported_energy hp v (pull e f D) hEnergy

end KnotHolonomy.ProofExecution20261113.OriginalTheActualGaugeAndEndTranslationPreserveTheEntirePhysicalCurvatureOnTheMovingSlab
