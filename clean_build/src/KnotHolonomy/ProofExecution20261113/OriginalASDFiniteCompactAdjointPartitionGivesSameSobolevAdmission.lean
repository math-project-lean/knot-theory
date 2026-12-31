import KnotHolonomy.ProofExecution20261113.OriginalASDActualNativeReferenceGradientAndCodifferential
import KnotHolonomy.ProofExecution20261113.OriginalASDHighNativeDomainHasItsPhysicalChartAndAffineConfiguration
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeGaugeFirstJetAndOrbit
import KnotHolonomy.ProofExecution20261113.OriginalASDAmbientHasOneCountableOrbifoldPartition
import KnotHolonomy.ProofExecution20261113.OriginalASDClosedAdjointJetsHaveTheirActualWeakWitness
import KnotHolonomy.ProofExecution20261113.OriginalASDAdjointWeakJetsCutToTheirActualCompactSupports
import KnotHolonomy.ProofExecution20261113.OriginalASDCompactRegularWeakAdjointJetsHaveTheirActualOrbifoldCore
import KnotHolonomy.ProofExecution20261113.OriginalASDCompactAxisWeakAdjointJetsHaveTheirActualOrbifoldCore

noncomputable section
open Set Function MeasureTheory Filter ContinuousLinearMap KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open scoped _root_.Topology ContDiff MeasureTheory ENNReal InnerProductSpace BigOperators Matrix.Norms.Elementwise Pointwise
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 280000
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option maxHeartbeats 16000000

open KnotHolonomy.FullContracts20261013.ASDSectors

open Bundle Manifold KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open scoped Manifold
namespace KnotHolonomy.ProofExecution20261113.OriginalASDFiniteCompactAdjointPartitionGivesSameSobolevAdmission
universe u

private def expectedType : Prop :=
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let M := ASDGeometry.Complement G;
  let E := S.bundle;
  let H := S.endGeometry;
  let V := SU2Model;
  let X := ASDWeightedGauge.EndModel;
  let Y := ASDWeightedGauge.EndFiber E;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := H.fiberBundle;
  letI := H.vectorBundle;
  letI := H.smoothBundle;
  letI : ∀ q : M, NormedAddCommGroup (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber E q;
  letI : ∀ q : M, InnerProductSpace ℂ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber E q;
  letI : ∀ q : M, NormedSpace ℝ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber E q;
  letI : ∀ q : M, IsScalarTower ℝ ℂ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower E q;
  letI : ∀ q : M, FiniteDimensional ℂ (E.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional E q;
  letI : ∀ q : M, CompleteSpace (E.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace E q;
  let J := S.adjoint;
  let F := ASDAdjoint.AdjointModel;
  let W := ASDAdjoint.Fiber E;
  letI := J.fiberBundle;
  letI := J.vectorBundle;
  letI := J.smoothBundle;
  letI : MeasurableSpace M := borel M;
  let Z := Model 4;
  let g := S.metricData.metric;
  let μ := S.measure;
  let Aref := S.reference.val.val;
  let Dref := S.nativeAdjoint;
  let b := ASDDomains.coefficientBasis;
  0 < ν → S.GeometryConditions →
  let FrameZ := Model 4;
  let FrameTan := TangentSpace (𝓡 4) (M := M);
  let FiberMap := F →L[ℝ] F;
  let TangentMap := FrameZ →L[ℝ] FrameZ;
  (∀ a : M,
    @Measurable M FiberMap (borel M) (borel FiberMap)
      (fun q => ((trivializationAt F W q).continuousLinearMapAt ℝ q).comp
        ((trivializationAt F W a).symmL ℝ q)) ∧
    @Measurable M FiberMap (borel M) (borel FiberMap)
      (fun q => ((trivializationAt F W a).continuousLinearMapAt ℝ q).comp
        ((trivializationAt F W q).symmL ℝ q)) ∧
    @Measurable M TangentMap (borel M) (borel TangentMap)
      (fun q => ((trivializationAt FrameZ FrameTan q).continuousLinearMapAt ℝ q).comp
        ((trivializationAt FrameZ FrameTan a).symmL ℝ q)) ∧
    @Measurable M TangentMap (borel M) (borel TangentMap)
      (fun q => ((trivializationAt FrameZ FrameTan a).continuousLinearMapAt ℝ q).comp
        ((trivializationAt FrameZ FrameTan q).symmL ℝ q))) →
  ∀ (degree order : ℕ) (φ : M → ℝ), S.SobolevAdmissionOutput degree order φ

private def incomingJets : Prop :=
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let M := ASDGeometry.Complement G;
  let E := S.bundle;
  let H := S.endGeometry;
  let V := SU2Model;
  let X := ASDWeightedGauge.EndModel;
  let Y := ASDWeightedGauge.EndFiber E;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := H.fiberBundle;
  letI := H.vectorBundle;
  letI := H.smoothBundle;
  letI : ∀ q : M, NormedAddCommGroup (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber E q;
  letI : ∀ q : M, InnerProductSpace ℂ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber E q;
  letI : ∀ q : M, NormedSpace ℝ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber E q;
  letI : ∀ q : M, IsScalarTower ℝ ℂ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower E q;
  letI : ∀ q : M, FiniteDimensional ℂ (E.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional E q;
  letI : ∀ q : M, CompleteSpace (E.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace E q;
  let J := S.adjoint;
  let F := ASDAdjoint.AdjointModel;
  let W := ASDAdjoint.Fiber E;
  letI := J.fiberBundle;
  letI := J.vectorBundle;
  letI := J.smoothBundle;
  letI : MeasurableSpace M := borel M;
  let Z := Model 4;
  let g := S.metricData.metric;
  let μ := S.measure;
  let Aref := S.reference.val.val;
  let Dref := S.nativeAdjoint;
  let b := ASDDomains.coefficientBasis;
  0 < ν → S.GeometryConditions →
  let FrameZ := Model 4;
  let FrameTan := TangentSpace (𝓡 4) (M := M);
  let FiberMap := F →L[ℝ] F;
  let TangentMap := FrameZ →L[ℝ] FrameZ;
  (∀ a : M,
    @Measurable M FiberMap (borel M) (borel FiberMap)
      (fun q => ((trivializationAt F W q).continuousLinearMapAt ℝ q).comp
        ((trivializationAt F W a).symmL ℝ q)) ∧
    @Measurable M FiberMap (borel M) (borel FiberMap)
      (fun q => ((trivializationAt F W a).continuousLinearMapAt ℝ q).comp
        ((trivializationAt F W q).symmL ℝ q)) ∧
    @Measurable M TangentMap (borel M) (borel TangentMap)
      (fun q => ((trivializationAt FrameZ FrameTan q).continuousLinearMapAt ℝ q).comp
        ((trivializationAt FrameZ FrameTan a).symmL ℝ q)) ∧
    @Measurable M TangentMap (borel M) (borel TangentMap)
      (fun q => ((trivializationAt FrameZ FrameTan a).continuousLinearMapAt ℝ q).comp
        ((trivializationAt FrameZ FrameTan q).symmL ℝ q))) →
  ∀ (p k : ℕ),
    let Q := Completion.Ambient disk;
    let Sob := ASDDomains.Sobolev E J S.atlas g μ Aref Dref p k;
    let Core := ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref p k;
    let Weak := CovariantWeakSobolev.WeakJetWitness (n := 4) (V := W)
      F g Dref.val b μ (fun _ => 1) p k;
    let jet := CovariantWeakSobolev.weakJetLpMap (n := 4) (V := W)
      F g Dref.val b μ (fun _ => 1) p k;
    let sj := ASDDomains.jetMap E J S.atlas g μ Aref Dref p k;
    let supported := fun (K : Set Q) (T : Weak) =>
      ∀ j, ∀ᵐ x ∂μ, x.val ∉ K → T.val j x = 0;
    let approximates := fun (K : Set Q) (T : Weak) =>
      ∃ v : ℕ → Core, (∀ n x, x.val ∉ K → (v n).val.val x = 0) ∧
        Tendsto (fun n => sj (v n)) atTop (𝓝 (jet T));
    (∀ u : Sob, ∃ T : Weak, jet T = u.val ∧
      ∀ φ : M → ℝ, ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref p k φ u
        (fun q => φ q • T.val (0 : Fin (k+1)) q)) ∧
    (∀ T : Weak, ∃ (K : ℕ → Set Q) (Tn : ℕ → Weak),
      (∀ n, IsCompact (K n) ∧ supported (K n) (Tn n)) ∧
        Tendsto (fun n => jet (Tn n)) atTop (𝓝 (jet T))) ∧
    (∀ (a : M) (R r : ℝ),
      let c := extChartAt (𝓡 4) a;
      let coord := fun z : Z => c a + z;
      let D := coord ⁻¹' CovariantWeakSobolev.chartDomain (n := 4) F (V := W) a;
      let K := fun t : ℝ => (fun z : Z => (c.symm (coord z)).val) '' Metric.closedBall (0 : Z) t;
      0 < R → R < Real.pi → Metric.closedBall (0 : Z) R ⊆ D →
      0 < r → r < R/5 → ∀ T : Weak, supported (K r) T → approximates (K (3*r)) T) ∧
    (∀ (s : Completion.Surface disk) (R r : ℝ),
      let C := S.atlas.charts s;
      let U := ASDGeometry.uniformizingSource G ν C.chart;
      let c := C.chart.chart.symm (Completion.surfaceMap disk s);
      let coord := fun z : Z => c + z;
      let D := coord ⁻¹' U;
      let Φ := ASDGeometry.uniformizingMap G ν C.chart;
      let K := fun t : ℝ => (Φ ∘ coord) '' Metric.closedBall (0 : Z) t;
      0 < R → R < Real.pi → Metric.closedBall (0 : Z) R ⊆ D →
      0 < r → r < R/5 → ∀ T : Weak, supported (K r) T → approximates (K (3*r)) T)



open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open KnotHolonomy.Dots.Development.GaugeGeometry
open scoped MatrixOrder Matrix.Norms.L2Operator

open private ScalarFamily realCoeff correction weakCutFamily weak_cut_each_successor
  weak_cut_slot_memLp native_adjoint_weak_coefficients_continuous
  weakCutFamily_initial_tensor splitStart mixedTensor tensorCoefficient_mixed
  localL2_congr continuous_times_localL2 smooth_real_first_chart_formula
  weakCutFamily_constant_scalar weakCutFamily_zero_of_scalar_zero
  jetSplits splitJetTerm list_tensor_eval_sum shuffleProduct_apply
  metricFiberRead_eq
  from KnotHolonomy.ProofExecution20261113.OriginalASDAdjointWeakJetsCutToTheirActualCompactSupports

open private scalar_jet_step jet_evaluation_mdifferentiable scalar_jets_pullback
  from KnotHolonomy.ProofExecution20261113.OriginalASDCompactBodyWeightHasAllItsNormalizedPhysicalJetBounds

open private measurable_tensor_evaluation
  from KnotHolonomy.ProofExecution20261113.OriginalASDNormalizedWeightJetCoefficientsHaveActualMeasuredMultipliers

section CompactScalarGerms

variable {P : Type u} [TopologicalSpace P] [T2Space P]
  [ChartedSpace (Model 4) P] [IsManifold (𝓡 4) ∞ P]

private theorem scalar_jet_sum_of_constant_germ
    (g : SmoothMetric (n := 4) P) (I : Finset ℕ)
    (f : ℕ → P → ℝ) (hf : ∀ i, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (f i))
    (O : Set P) (hO : IsOpen O) (c : ℝ)
    (hc : ∀ q ∈ O, ∑ i ∈ I, f i q = c) :
    ∀ j q, q ∈ O →
      ∀ v : Fin (CovariantSobolev.tensorRank 0 j) → TangentSpace (𝓡 4) q,
        (∑ i ∈ I, originalRealScalarJet g (f i) (hf i) j q v) =
          if j = 0 then c else 0 := by
  classical
  intro j
  induction j with
  | zero =>
    intro q hq v
    change (∑ i ∈ I, f i q) = if (0 : ℕ) = 0 then c else 0
    simpa only [ite_true] using hc q hq
  | succ j ih =>
    intro q hq v
    choose X hX hValue using (fun i : Fin (CovariantSobolev.tensorRank 0 j + 1) =>
      original_global_smooth_vector_field_with_value q (v i))
    let J i := originalRealScalarJet g (f i) (hf i)
    let Xt (i : Fin (CovariantSobolev.tensorRank 0 j)) := X i.succ
    let ψ (i : ℕ) (y : P) := J i j y (fun s => Xt s y)
    let σ (s : Fin (CovariantSobolev.tensorRank 0 j)) :=
      fun y => Function.update Xt s (CovariantSobolev.leviCivitaFormula g (Xt s) (X 0)) y q
    have hMd (i : ℕ) : MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℝ) (ψ i) q :=
      jet_evaluation_mdifferentiable g (f i) (hf i) j Xt (fun s => hX s.succ) q
    have hMdSum (A : Finset ℕ) :
        MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℝ) (fun y => ∑ i ∈ A, ψ i y) q := by
      induction A using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        exact mdifferentiableAt_const
      | @insert i A hi hind =>
        simp only [Finset.sum_insert hi]
        change MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℝ) (ψ i + fun y => ∑ l ∈ A, ψ l y) q
        exact (hMd i).add hind
    have hDsum (A : Finset ℕ) : mvfderiv (𝓡 4) (fun y => ∑ i ∈ A, ψ i y) q =
        ∑ i ∈ A, mvfderiv (𝓡 4) (ψ i) q := by
      induction A using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        exact mvfderiv_const (I := 𝓡 4) (0 : ℝ)
      | @insert i A hi hind =>
        simp only [Finset.sum_insert hi]
        change mvfderiv (𝓡 4) (ψ i + fun y => ∑ l ∈ A, ψ l y) q = _
        rw [mvfderiv_add (hMd i) (hMdSum A), hind]
    have hGerm : (fun y => ∑ i ∈ I, ψ i y) =ᶠ[𝓝 q]
        fun _ => if j = 0 then c else 0 := by
      filter_upwards [hO.mem_nhds hq] with y hy
      exact ih y hy (fun s => Xt s y)
    have hDx : (∑ i ∈ I, mvfderiv (𝓡 4) (ψ i) q (X 0 q)) = 0 := by
      rw [← sum_apply, ← hDsum I, original_mvfderiv_eq_of_scalar_germ hGerm,
        mvfderiv_const, zero_apply]
    have hsteps (i : ℕ) : J i (j+1) q v =
        mvfderiv (𝓡 4) (ψ i) q (X 0 q) - ∑ s, J i j q (σ s) := by
      rw [← show (fun b => X b q) = v from funext hValue]
      exact scalar_jet_step g (f i) (hf i) j q X (fun s => (hX s).contMDiffAt)
    have hCorr : (∑ i ∈ I, ∑ s, J i j q (σ s)) = 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro s _
      change (∑ i ∈ I, originalRealScalarJet g (f i) (hf i) j q (σ s)) = 0
      have hs := ih q hq (σ s)
      cases j with
      | zero => exact Fin.elim0 s
      | succ j => simpa only [Nat.succ_ne_zero, ite_false] using hs
    change (∑ i ∈ I, J i (j+1) q v) = _
    simp only [hsteps, Finset.sum_sub_distrib, hDx, hCorr, sub_zero, Nat.succ_ne_zero, ite_false]

private theorem scalar_jet_zero_off_support
    (g : SmoothMetric (n := 4) P) (f : P → ℝ)
    (hf : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ f) (j : ℕ) (q : P)
    (hq : q ∉ tsupport f) : originalRealScalarJet g f hf j q = 0 := by
  apply ContinuousMultilinearMap.ext
  intro v
  have h := scalar_jet_sum_of_constant_germ g {0} (fun _ => f) (fun _ => hf)
    (tsupport f)ᶜ (isClosed_tsupport f).isOpen_compl 0
    (by intro x hx; simpa using image_eq_zero_of_notMem_tsupport hx) j q hq v
  simpa using h

end CompactScalarGerms

private theorem sum_list_sum_eq_sum_finset_sum {ι A : Type*}
    [AddCommMonoid A] (L : List ι) (I : Finset ℕ) (f : ι → ℕ → A) :
    (L.map (fun s => ∑ i ∈ I, f s i)).sum = ∑ i ∈ I, (L.map (fun s => f s i)).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]

private theorem cutoff_finite_sum
    {p k : ℕ} {P : Type u} [TopologicalSpace P]
    [ChartedSpace (Model 4) P] [IsManifold (𝓡 4) ∞ P]
    {W : P → Type*} [∀ q, NormedAddCommGroup (W q)] [∀ q, InnerProductSpace ℝ (W q)]
    (I : Finset ℕ) (α : ℕ → ScalarFamily (n := 4) P k)
    (T : CovariantWeakSobolev.WeakJetFamily (n := 4) (V := W) p k)
    (j : Fin (k+1)) (q : P) :
    (∑ i ∈ I, weakCutFamily (α i) T j q) =
      weakCutFamily (fun s x => ∑ i ∈ I, α i s x) T j q := by
  apply ContinuousMultilinearMap.ext
  intro v
  rw [sum_apply]
  simp_rw [weakCutFamily, list_tensor_eval_sum, List.map_map]
  symm
  rw [← sum_list_sum_eq_sum_finset_sum]
  apply congrArg List.sum
  apply List.map_congr_left
  intro s _
  simp only [Function.comp_apply, splitJetTerm, mixedTensor, shuffleProduct_apply,
    sum_apply, Finset.sum_smul]
/-- A locally finite family of closed supports has one finite set of indices
containing every active index on a neighborhood of a given compact set. -/
private theorem finite_partition_near_compact {Q : Type u} [TopologicalSpace Q]
    {K : Set Q} (hK : IsCompact K) (η : ℕ → Q → ℝ)
    (hη : LocallyFinite (fun i => tsupport (η i)))
    (hOne : ∀ q, ∑ᶠ i, η i q = 1) :
    ∃ I : Finset ℕ, ∃ O : Set Q, IsOpen O ∧ K ⊆ O ∧
      (∀ i ∈ I, (tsupport (η i) ∩ K).Nonempty) ∧
      (∀ q ∈ O, ∀ i ∉ I, q ∉ tsupport (η i)) ∧
      ∀ q ∈ O, ∑ i ∈ I, η i q = 1 := by
  classical
  let hFin := hη.finite_nonempty_inter_compact hK
  let I := hFin.toFinset
  let tail (i : ℕ) : Set Q := if i ∈ I then ∅ else tsupport (η i)
  let O := (⋃ i, tail i)ᶜ
  have hTail : LocallyFinite tail := hη.subset (fun i => by
    by_cases hi : i ∈ I <;> simp [tail, hi])
  have hO : IsOpen O := (hTail.isClosed_iUnion (fun i => by
    by_cases hi : i ∈ I <;> simp [tail, hi, isClosed_tsupport])).isOpen_compl
  have hKO : K ⊆ O := by
    intro q hq hTailq
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hTailq
    by_cases hiI : i ∈ I
    · simp [tail, hiI] at hi
    · exact hiI (hFin.mem_toFinset.mpr ⟨q, by simpa [tail, hiI] using hi, hq⟩)
  have hOff (q : Q) (hq : q ∈ O) (i : ℕ) (hi : i ∉ I) :
      q ∉ tsupport (η i) := by
    intro hqi
    exact hq (Set.mem_iUnion.mpr ⟨i, by simpa [tail, hi] using hqi⟩)
  refine ⟨I, O, hO, hKO, fun i hi => hFin.mem_toFinset.mp hi, hOff, fun q hq => ?_⟩
  rw [← hOne q]
  symm
  refine finsum_eq_sum_of_support_subset _ ?_
  intro i hi
  by_contra hiI
  exact hi (image_eq_zero_of_notMem_tsupport (hOff q hq i hiI))

private theorem choose_buffer {Z : Type*} [PseudoMetricSpace Z] {D : Set Z} {c : Z}
    (hD : IsOpen D) (hc : c ∈ D) :
    ∃ R : ℝ, 0 < R ∧ R < Real.pi ∧ Metric.closedBall c R ⊆ D := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hD.mem_nhds hc)
  refine ⟨min (ε / 2) (Real.pi / 2), lt_min (by positivity) (by positivity),
    (min_le_right _ _).trans_lt (by linarith [Real.pi_pos]), ?_⟩
  exact (Metric.closedBall_subset_ball
    ((min_le_left _ _).trans_lt (by linarith))).trans hball

private theorem at_chart_center
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := J.fiberBundle
    letI := J.vectorBundle
    ∀ a : ASDGeometry.Complement G,
      (extChartAt (𝓡 4) a) a ∈ AdjointTensorChartReadout.chartDomain E J a := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  intro a
  let c := extChartAt (𝓡 4) a
  let t := J.fiberBundle.trivializationAt' a
  have ha : a ∈ c.source := mem_extChartAt_source (I := 𝓡 4) a
  change c a ∈ c.target ∩ c.symm ⁻¹' t.baseSet
  exact ⟨c.map_source ha, by
    change c.symm (c a) ∈ t.baseSet
    rw [c.left_inv ha]
    exact J.fiberBundle.mem_baseSet_trivializationAt' a⟩

set_option linter.style.haveILetI false in
private theorem original_compact_windows
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hν : 0 < ν) (hGeom : S.GeometryConditions) :
    let G := S.completion
    let M := ASDGeometry.Complement G
    let Q := Completion.Ambient disk
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : ∀ q : M, NormedAddCommGroup (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
    letI : ∀ q : M, InnerProductSpace ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
    letI : ∀ q : M, NormedSpace ℝ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
    letI : ∀ q : M, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
    letI : ∀ q : M, FiniteDimensional ℂ (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
    letI : ∀ q : M, CompleteSpace (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
    let Z := Model 4
    let Ordinary := fun (W : Set Q) =>
      ∃ (a : M) (R r : ℝ),
        let c := extChartAt (𝓡 4) a
        let coord := fun z : Z => c a + z
        let D := coord ⁻¹' CovariantWeakSobolev.chartDomain (n := 4)
          ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber S.bundle) a
        0 < R ∧ R < Real.pi ∧ Metric.closedBall (0 : Z) R ⊆ D ∧
          0 < r ∧ r < R / 5 ∧
          W = (fun z : Z => (c.symm (coord z)).val) '' Metric.ball (0 : Z) r
    let Singular := fun (W : Set Q) =>
      ∃ (s : Completion.Surface disk) (R r : ℝ),
        let C := S.atlas.charts s
        let U := ASDGeometry.uniformizingSource G ν C.chart
        let c := C.chart.chart.symm (Completion.surfaceMap disk s)
        let coord := fun z : Z => c + z
        let D := coord ⁻¹' U
        let Φ := ASDGeometry.uniformizingMap G ν C.chart
        0 < R ∧ R < Real.pi ∧ Metric.closedBall (0 : Z) R ⊆ D ∧
          0 < r ∧ r < R / 5 ∧ W = (Φ ∘ coord) '' Metric.ball (0 : Z) r
    ∃ (W : ℕ → Set Q) (η : ℕ → Q → ℝ),
      LocallyFinite (fun i => tsupport (η i)) ∧
      (∀ q : Q, ∑ᶠ i, η i q = 1) ∧
      ∀ i, IsOpen (W i) ∧ IsCompact (closure (W i)) ∧
        ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (η i) ∧ HasCompactSupport (η i) ∧
        tsupport (η i) ⊆ W i ∧
        (∀ s : Completion.Surface disk,
          let C := S.atlas.charts s
          let U := ASDGeometry.uniformizingSource G ν C.chart
          let Φ := ASDGeometry.uniformizingMap G ν C.chart
          ContDiffOn ℝ ∞ (η i ∘ Φ) U ∧
            ∀ j : ℤ, Set.EqOn ((η i ∘ Φ) ∘ ASDAdjoint.deckCoordinates ν j) (η i ∘ Φ) U) ∧
        (W i = ∅ ∨ Ordinary (W i) ∨ Singular (W i)) ∧
        ∃ hβ : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (fun q : M => η i q.val), ∀ j : ℕ,
          ∃ D > (0 : ℝ), ∀ q : M,
            ∀ v : Fin (CovariantSobolev.tensorRank 0 j) → TangentSpace (𝓡 4) q,
              (∀ a, S.metricData.metric.tensor q (v a) (v a) ≤ 1) →
              ‖originalRealScalarJet S.metricData.metric (fun x : M => η i x.val) hβ j q v‖ ≤ D := by
  classical
  intro G M Q
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : ∀ q : M, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  letI : ∀ q : M, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  letI : ∀ q : M, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  letI : ∀ q : M, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  letI : ∀ q : M, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  letI : ∀ q : M, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  intro Z Ordinary Singular
  let COrd (a : M) := extChartAt (𝓡 4) a
  let DOrd (a : M) := (fun z : Z => COrd a a + z) ⁻¹'
    AdjointTensorChartReadout.chartDomain S.bundle S.adjoint a
  have hOrd (a : M) : ∃ R : ℝ, 0 < R ∧ R < Real.pi ∧
      Metric.closedBall (0 : Z) R ⊆ DOrd a := by
    apply choose_buffer
    · exact (AdjointTensorLocalOperator.chartDomain_isOpen S.bundle S.adjoint a).preimage
        (continuous_const.add continuous_id)
    · simpa [DOrd, COrd] using at_chart_center S.bundle S.adjoint a
  let CAxis (s : Completion.Surface disk) := (S.atlas.charts s).chart
  let center (s : Completion.Surface disk) :=
    (CAxis s).chart.symm (Completion.surfaceMap disk s)
  let DAxis (s : Completion.Surface disk) := (fun z : Z => center s + z) ⁻¹'
    ASDGeometry.uniformizingSource G ν (CAxis s)
  have hAxis (s : Completion.Surface disk) : ∃ R : ℝ, 0 < R ∧ R < Real.pi ∧
      Metric.closedBall (0 : Z) R ⊆ DAxis s := by
    apply choose_buffer
    · exact (ASDGeometry.uniformizingSource_isOpen G ν (CAxis s)).preimage
        (continuous_const.add continuous_id)
    · have hCenter :=
        (OriginalASDAtlasChartHasItsActualFiniteDeckAndAxisCenter.same_original_axis_chart_has_its_actual_finite_free_punctured_deck
          S s).1
      simpa [DAxis, CAxis, center] using hCenter
  choose ROrd hROrd using hOrd
  choose RAxis hRAxis using hAxis
  obtain ⟨W, η, _, hW, _, hLocal, hη, hSum, _⟩ :=
    OriginalASDAmbientHasOneCountableOrbifoldPartition.the_same_original_ambient_has_one_countable_locally_finite_orbifold_partition
      S hν hGeom (fun _ => ContinuousLinearEquiv.refl ℝ Z)
      (fun a => ROrd a / 5) (fun s => RAxis s / 5)
      (fun a => div_pos (hROrd a).1 (by norm_num))
      (fun s => div_pos (hRAxis s).1 (by norm_num))
  refine ⟨W, η, hLocal, hSum, fun i => ?_⟩
  obtain ⟨hOpen, hCompact, hShape⟩ := hW i
  obtain ⟨hSmooth, hSupp, hηW, _, hLift⟩ := hη i
  let β : M → ℝ := fun q => η i q.val
  have hβ : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ β :=
    hSmooth.comp (contMDiff_subtype_val (I := 𝓡 4) (U := G.complementOpen))
  let g := S.metricData.metric
  have hSuppβ : tsupport β ⊆ (Subtype.val : M → Q) ⁻¹' tsupport (η i) := by
    apply closure_minimal
    · intro x hx
      exact subset_tsupport (η i) hx
    · exact (isClosed_tsupport (η i)).preimage continuous_subtype_val
  refine ⟨hOpen, hCompact, hSmooth, hSupp, hηW, hLift, ?_⟩
  rcases hShape with hEmpty | hReg | hSing
  · refine ⟨Or.inl hEmpty, hβ, fun j => ⟨1, zero_lt_one, ?_⟩⟩
    intro q v _
    have hq : q ∉ tsupport β := fun hq => by
      have hh := hηW (hSuppβ hq)
      rwa [hEmpty] at hh
    change ‖originalRealScalarJet g β hβ j q v‖ ≤ (1 : ℝ)
    rw [scalar_jet_zero_off_support g β hβ j q hq]
    simpa only [zero_apply, norm_zero] using (zero_le_one : (0 : ℝ) ≤ 1)
  · obtain ⟨a, r, _, hr, hrR, _, hImage, _, _, hCut⟩ := hReg
    obtain ⟨_, hβComp, _⟩ := hCut (η i) hSmooth hSupp hηW
    refine ⟨Or.inr (Or.inl ⟨a, ROrd a, r, (hROrd a).1, (hROrd a).2.1,
      (hROrd a).2.2, hr, hrR, ?_⟩), hβ, fun j => ?_⟩
    · rw [hImage, image_image]
      rfl
    · obtain ⟨D, hD, hBound⟩ := original_smooth_real_tensor_has_metric_unit_compact_bound g
        (originalRealScalarJet g β hβ j) (original_real_scalar_jet_smooth g β hβ j)
        (tsupport β) hβComp
      refine ⟨D, hD, fun q v hv => ?_⟩
      by_cases hq : q ∈ tsupport β
      · exact hBound q hq v hv
      · change ‖originalRealScalarJet g β hβ j q v‖ ≤ D
        rw [scalar_jet_zero_off_support g β hβ j q hq]
        simpa only [zero_apply, norm_zero] using hD.le
  · obtain ⟨s, r, _, hr, hrR, _, _, _, hShell, hImage, _, _, _, _, hCut⟩ := hSing
    let C := (S.atlas.charts s).chart
    let U := ASDGeometry.uniformizingSource G ν C
    let Φ := ASDGeometry.uniformizingMap G ν C
    let Off := ASDAdjoint.OffAxisSource (G := G) ν C
    have hTranslate : (fun z : Z => center s + z) '' Metric.ball (0 : Z) r =
        Metric.ball (center s) r := by
      ext z
      constructor
      · rintro ⟨y, hy, rfl⟩
        simpa [Metric.mem_ball, dist_eq_norm] using hy
      · intro hz
        refine ⟨z - center s, ?_, by abel_nf⟩
        simpa [Metric.mem_ball, dist_eq_norm] using hz
    refine ⟨Or.inr (Or.inr ⟨s, RAxis s, r, (hRAxis s).1,
      (hRAxis s).2.1, (hRAxis s).2.2, hr, hrR, ?_⟩), hβ, fun j => ?_⟩
    · rw [hImage, Set.image_comp, hTranslate]
    · obtain ⟨χ, hχ, _, hχRead, _, _⟩ := hCut (η i) hSmooth hSupp hηW hLift
      have hχ' : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ χ := hχ.contMDiff
      obtain ⟨gc, hMetric⟩ := same_original_raw_atlas_has_smooth_cover_metric S hGeom s
      obtain ⟨D, hD, hBound⟩ := original_smooth_real_tensor_has_metric_unit_compact_bound gc
        (originalRealScalarJet gc χ hχ' j) (original_real_scalar_jet_smooth gc χ hχ' j)
        (Metric.closedBall (center s) r) (isCompact_closedBall _ _)
      refine ⟨D, hD, fun q v hv => ?_⟩
      by_cases hq : q.val ∈ W i
      · rw [hImage] at hq
        obtain ⟨z, hz, hzq⟩ := hq
        have hzK : z ∈ Metric.closedBall (center s) r := Metric.ball_subset_closedBall hz
        have hzOff : z ∈ Off := ⟨hShell hzK, by rw [hzq]; exact q.property⟩
        let zz : Off := ⟨z, hzOff⟩
        obtain ⟨e, O, hO, hzO, hOff, _, hPoint, hSmooth, hInv, hPullMetric⟩ :=
          original_complement_cover_local_metric_data G (Nat.ne_of_gt hGeom.metric.1)
            C g gc hMetric zz
        have hEq : EqOn χ (β ∘ e) O := by
          intro x hx
          rw [hχRead x (hOff hx).1]
          exact congrArg β (hPoint (⟨x, hOff hx⟩ : Off) hx).symm
        have hPointq : e z = q := (hPoint zz hzO).trans (Subtype.ext hzq)
        have hAt : ∀ v : Fin (CovariantSobolev.tensorRank 0 j) → TangentSpace (𝓡 4) (e z),
            (∀ a, g.tensor (e z) (v a) (v a) ≤ 1) →
            ‖originalRealScalarJet g β hβ j (e z) v‖ ≤ D := by
          intro v hv
          obtain ⟨L, hL⟩ := hInv z hzO
          let v₀ := fun i => L.symm (v i)
          have hV₀ (i : Fin (CovariantSobolev.tensorRank 0 j)) :
              mfderiv (𝓡 4) (𝓡 4) e z (v₀ i) = v i := by
            rw [← hL]
            exact L.apply_symm_apply (v i)
          have hUnit (i : Fin (CovariantSobolev.tensorRank 0 j)) :
              gc.tensor z (v₀ i) (v₀ i) ≤ 1 := by
            rw [hPullMetric z hzO, hV₀ i]
            exact hv i
          have hj := scalar_jets_pullback gc g e O hO hSmooth hInv hPullMetric
            β hβ χ hχ' hEq j z hzO v₀
          rw [show (fun i => mfderiv (𝓡 4) (𝓡 4) e z (v₀ i)) = v from funext hV₀] at hj
          rw [← hj]
          exact hBound z hzK v₀ hUnit
        rw [hPointq] at hAt
        exact hAt v hv
      · have hOff : q ∉ tsupport β := fun hh => hq (hηW (hSuppβ hh))
        change ‖originalRealScalarJet g β hβ j q v‖ ≤ D
        rw [scalar_jet_zero_off_support g β hβ j q hOff]
        simpa only [zero_apply, norm_zero] using hD.le
private theorem core_closure_from_tendsto {X : Type*} {A : Type*}
    [TopologicalSpace X] (sj : A → X) {v : ℕ → A} {x : X}
    (hv : Tendsto (fun n => sj (v n)) atTop (𝓝 x)) : x ∈ closure (Set.range sj) :=
  mem_closure_of_tendsto hv (Eventually.of_forall fun n => Set.mem_range_self (v n))

private theorem finite_sum_mem_core_closure {X : Type*} [AddCommMonoid X]
    [TopologicalSpace X] [ContinuousAdd X] {s : Set X}
    (h0 : 0 ∈ s) (hAdd : ∀ x ∈ s, ∀ y ∈ s, x + y ∈ s)
    (I : Finset ℕ) (piece : ℕ → X)
    (hPiece : ∀ i ∈ I, piece i ∈ closure s) :
    (∑ i ∈ I, piece i) ∈ closure s := by
  classical
  have hAddClosure (x y : X) (hx : x ∈ closure s) (hy : y ∈ closure s) :
      x + y ∈ closure s := by
    have hprod : (x, y) ∈ closure (s ×ˢ s) := by simpa [closure_prod_eq] using And.intro hx hy
    have himage : (fun p : X × X => p.1 + p.2) '' (s ×ˢ s) ⊆ s := by
      rintro _ ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
      exact hAdd a ha b hb
    exact closure_mono himage (mem_closure_image continuous_add.continuousAt hprod)
  induction I using Finset.induction_on with
  | empty => simpa using subset_closure h0
  | @insert i I hi ih =>
    rw [Finset.sum_insert hi]
    exact hAddClosure _ _ (hPiece i (Finset.mem_insert_self i I))
      (ih (fun j hj => hPiece j (Finset.mem_insert_of_mem hj)))

private def compactClosureType : Prop :=
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let M := ASDGeometry.Complement G;
  let E := S.bundle;
  let H := S.endGeometry;
  let V := SU2Model;
  let X := ASDWeightedGauge.EndModel;
  let Y := ASDWeightedGauge.EndFiber E;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := H.fiberBundle;
  letI := H.vectorBundle;
  letI := H.smoothBundle;
  letI : ∀ q : M, NormedAddCommGroup (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber E q;
  letI : ∀ q : M, InnerProductSpace ℂ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber E q;
  letI : ∀ q : M, NormedSpace ℝ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber E q;
  letI : ∀ q : M, IsScalarTower ℝ ℂ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower E q;
  letI : ∀ q : M, FiniteDimensional ℂ (E.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional E q;
  letI : ∀ q : M, CompleteSpace (E.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace E q;
  let J := S.adjoint;
  let F := ASDAdjoint.AdjointModel;
  let W := ASDAdjoint.Fiber E;
  letI := J.fiberBundle;
  letI := J.vectorBundle;
  letI := J.smoothBundle;
  letI : MeasurableSpace M := borel M;
  let Z := Model 4;
  let g := S.metricData.metric;
  let μ := S.measure;
  let Aref := S.reference.val.val;
  let Dref := S.nativeAdjoint;
  let b := ASDDomains.coefficientBasis;
  0 < ν → S.GeometryConditions →
  let FrameZ := Model 4;
  let FrameTan := TangentSpace (𝓡 4) (M := M);
  let FiberMap := F →L[ℝ] F;
  let TangentMap := FrameZ →L[ℝ] FrameZ;
  (∀ a : M,
    @Measurable M FiberMap (borel M) (borel FiberMap)
      (fun q => ((trivializationAt F W q).continuousLinearMapAt ℝ q).comp
        ((trivializationAt F W a).symmL ℝ q)) ∧
    @Measurable M FiberMap (borel M) (borel FiberMap)
      (fun q => ((trivializationAt F W a).continuousLinearMapAt ℝ q).comp
        ((trivializationAt F W q).symmL ℝ q)) ∧
    @Measurable M TangentMap (borel M) (borel TangentMap)
      (fun q => ((trivializationAt FrameZ FrameTan q).continuousLinearMapAt ℝ q).comp
        ((trivializationAt FrameZ FrameTan a).symmL ℝ q)) ∧
    @Measurable M TangentMap (borel M) (borel TangentMap)
      (fun q => ((trivializationAt FrameZ FrameTan a).continuousLinearMapAt ℝ q).comp
        ((trivializationAt FrameZ FrameTan q).symmL ℝ q))) →
  ∀ (p k : ℕ) (K : Set (Completion.Ambient disk)), IsCompact K →
    let Weak := CovariantWeakSobolev.WeakJetWitness (n := 4) (V := W)
      F g Dref.val b μ (fun _ => 1) p k
    let jet := CovariantWeakSobolev.weakJetLpMap (n := 4) (V := W)
      F g Dref.val b μ (fun _ => 1) p k
    ∀ T : Weak, (∀ j, ∀ᵐ x ∂μ, x.val ∉ K → T.val j x = 0) →
      jet T ∈ ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref p k

set_option maxHeartbeats 24000000 in
private theorem compact_local_closure_of_partition (incoming : incomingJets.{u}) :
    compactClosureType.{u} := by
  classical
  intro K disk ν omega S G M E H V X Y
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  letI : ∀ q : M, NormedAddCommGroup (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber E q
  letI : ∀ q : M, InnerProductSpace ℂ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber E q
  letI : ∀ q : M, NormedSpace ℝ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber E q
  letI : ∀ q : M, IsScalarTower ℝ ℂ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower E q
  letI : ∀ q : M, FiniteDimensional ℂ (E.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional E q
  letI : ∀ q : M, CompleteSpace (E.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace E q
  intro J F W
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace M := borel M
  letI : BorelSpace M := ⟨rfl⟩
  intro Z g μ Aref D b hν hGeom FrameZ FrameTan FiberMap TangentMap hFrames
    p k K hK Weak jet T hT
  obtain ⟨_, _, regular, singular⟩ := incoming S hν hGeom hFrames p k
  obtain ⟨windows, η, hLocal, hSum, hPieces⟩ :=
    original_compact_windows S hν hGeom
  obtain ⟨I, O, hO, hKO, hIndex, _, hSumO⟩ :=
    finite_partition_near_compact hK η hLocal hSum
  let β (i : ℕ) (q : M) := η i q.val
  choose hβ hBound using fun i => (hPieces i).2.2.2.2.2.2.2
  let α (i : ℕ) : ScalarFamily (n := 4) M k :=
    fun j => originalRealScalarJet g (β i) (hβ i) j.val
  have hβSupp (i : ℕ) : tsupport (β i) ⊆ Subtype.val ⁻¹' tsupport (η i) := by
    apply closure_minimal
    · intro x hx
      exact subset_tsupport (η i) hx
    · exact (isClosed_tsupport (η i)).preimage continuous_subtype_val
  obtain ⟨hOpen, hConnection, hGamma⟩ := native_adjoint_weak_coefficients_continuous S
  have hAlphaChart (i : ℕ) (j : Fin (k+1)) (q : M)
      (w : Fin (CovariantSobolev.tensorRank 0 j.val) → Fin 4) :
      ContDiffOn ℝ ∞ (realCoeff (α i j) q w)
        (CovariantWeakSobolev.chartDomain (n := 4) F (V := W) q) :=
    ((TrivialTensorChartSmoothness.original_smooth_iff_chart ℝ (α i j)).mp
      (original_real_scalar_jet_smooth g (β i) (hβ i) j.val) q w).mono (fun _ hz => hz.1)
  have hDAlpha (i : ℕ) (j : Fin k) (q : M) (a : Fin 4)
      (w : Fin (CovariantSobolev.tensorRank 0 j.val) → Fin 4) (z : Z)
      (hz : z ∈ CovariantWeakSobolev.chartDomain (n := 4) F (V := W) q) :
      fderiv ℝ (realCoeff (α i j.castSucc) q w) z (EuclideanSpace.basisFun (Fin 4) ℝ a) =
        realCoeff (α i j.succ) q (Fin.cases a w) z +
        correction (fun l s => CovariantSobolev.christoffel g q z l a s) w
          (fun v => realCoeff (α i j.castSucc) q v z) := by
    let Dr := trivialNativeCovariantDerivative (M := M) (𝓡 4) ℝ
    have hnext : α i j.succ = FirstCovariantTensor.firstTensor ℝ g Dr (α i j.castSucc)
        (original_real_scalar_jet_smooth g (β i) (hβ i) j.val) :=
      OriginalRealHigherJets.smoothJetTensor_succ ℝ g Dr (originalRealScalarTensor (β i))
        (original_real_scalar_tensor_smooth (β i) (hβ i))
        original_real_trivial_covariant_derivative_smooth_on j.val
    rw [hnext]
    exact smooth_real_first_chart_formula G g (α i j.castSucc)
      (original_real_scalar_jet_smooth g (β i) (hβ i) j.val) q a w z hz.1
  have hBaseLocal (i : ℕ) (q : M) (w : Fin p → Fin 4)
      (l : Fin ASDDomains.coefficientDimension) :
      CovariantWeakSobolev.LocallyL2 (CovariantWeakSobolev.chartDomain (n := 4) F (V := W) q)
        (CovariantWeakSobolev.tensorCoefficient F b (weakCutFamily (α i) T.val 0) q w l) := by
    rw [weakCutFamily_initial_tensor]
    apply localL2_congr (fun z hz => tensorCoefficient_mixed b _ _ _ q w l z hz)
    exact continuous_times_localL2 (hAlphaChart i 0 q _).continuousOn (T.property.1 q w l)
  have hMem (i : ℕ) (j : Fin (k+1)) :
      MemLp (CovariantWeakSobolev.weightedTensor F g b (fun _ => 1)
        (weakCutFamily (α i) T.val j)) 2 μ := by
    choose B hBpos hBj using (fun l : Fin (k+1) => hBound i l.val)
    let C := ∑ l, B l
    let X (l : Fin (k+1)) (w : Fin (CovariantSobolev.tensorRank 0 l.val) → Fin 4)
        (a : Fin (CovariantSobolev.tensorRank 0 l.val)) (q : M) :=
      CovariantSobolev.metricFrame g q (w a)
    have hCoefficient (l : Fin (k+1)) (w : Fin (CovariantSobolev.tensorRank 0 l.val) → Fin 4) :
        let f := fun q => α i l q (fun a => X l w a q)
        Measurable f ∧ ∀ q, ‖f q‖ ≤ C := by
      refine ⟨?_, ?_⟩
      · exact measurable_tensor_evaluation (α i l)
          (original_real_scalar_jet_smooth g (β i) (hβ i) l.val) (X l w)
          (fun a => original_actual_preferred_CFC_metric_frame_measurable g
            (fun q => (hFrames q).2.2.2) (w a))
      · intro q
        apply (hBj l q (fun a => X l w a q) fun a => le_of_eq
          (original_preferred_metric_frame_has_native_unit_length g q (w a))).trans
        exact Finset.single_le_sum (fun s _ => (hBpos s).le) (Finset.mem_univ l)
    exact weak_cut_slot_memLp g b (α i) T.val C
      (Finset.sum_nonneg fun l _ => (hBpos l).le) hCoefficient T.property.2.2 j
  let U (i : ℕ) : Weak := ⟨weakCutFamily (α i) T.val,
    hBaseLocal i, weak_cut_each_successor g D.val b hOpen hConnection hGamma
      (α i) T.val (hAlphaChart i) (hDAlpha i) T.property.2.1, hMem i⟩
  have hSupp (i : ℕ) (j : Fin (k+1)) (q : M) (hq : q.val ∉ windows i) :
      (U i).val j q = 0 :=
    weakCutFamily_zero_of_scalar_zero (α i) T.val q
      (fun a => scalar_jet_zero_off_support g (β i) (hβ i) a.val q
        (fun hm => hq ((hPieces i).2.2.2.2.1 (hβSupp i hm)))) j
  let sj := ASDDomains.jetMap E J S.atlas g μ Aref D p k
  have hPiece (i : ℕ) (hi : i ∈ I) : jet (U i) ∈ closure (Set.range sj) := by
    rcases (hPieces i).2.2.2.2.2.2.1 with hEmpty | hReg | hAxis
    · obtain ⟨x, hx, _⟩ := hIndex i hi
      have hxW := (hPieces i).2.2.2.2.1 hx
      rw [hEmpty] at hxW
      exact (Set.notMem_empty x hxW).elim
    · obtain ⟨a, R, r, hR, hπ, hBuffer, hr, hr5, hW⟩ := hReg
      obtain ⟨v, _, hLimit⟩ := regular a R r hR hπ hBuffer hr hr5 (U i) (by
        intro j
        apply Eventually.of_forall
        intro q hq
        apply hSupp i j q
        rw [hW]
        exact fun hh => hq (Set.image_mono Metric.ball_subset_closedBall hh))
      exact core_closure_from_tendsto sj hLimit
    · obtain ⟨s, R, r, hR, hπ, hBuffer, hr, hr5, hW⟩ := hAxis
      obtain ⟨v, _, hLimit⟩ := singular s R r hR hπ hBuffer hr hr5 (U i) (by
        intro j
        apply Eventually.of_forall
        intro q hq
        apply hSupp i j q
        rw [hW]
        exact fun hh => hq (Set.image_mono Metric.ball_subset_closedBall hh))
      exact core_closure_from_tendsto sj hLimit
  have hPart : ∀ᵐ q ∂μ, ∀ j : Fin (k+1), (∑ i ∈ I, (U i).val j q) = T.val j q := by
    filter_upwards [ae_all_iff.mpr hT] with q hq j
    change (∑ i ∈ I, weakCutFamily (α i) T.val j q) = _
    rw [cutoff_finite_sum]
    let αI : ScalarFamily (n := 4) M k := fun s x => ∑ i ∈ I, α i s x
    have hCut := weakCutFamily_constant_scalar αI T.val q
    by_cases hqK : q.val ∈ K
    · have hScalar := scalar_jet_sum_of_constant_germ g I β hβ
        (Subtype.val ⁻¹' O) (hO.preimage continuous_subtype_val) 1
        (fun x hx => hSumO x.val hx)
      have hqO : q.val ∈ O := hKO hqK
      have h0 : αI 0 q Fin.elim0 = 1 := by
        simpa [αI, α, sum_apply] using hScalar 0 q hqO Fin.elim0
      have hpos (s : Fin (k+1)) (hs : 0 < s.val) : αI s q = 0 := by
        apply ContinuousMultilinearMap.ext
        intro v
        simpa [αI, α, sum_apply, Nat.ne_of_gt hs] using
          hScalar s.val q hqO v
      apply ContinuousMultilinearMap.ext
      intro v
      have h := congrArg (fun m : ContinuousMultilinearMap ℝ
        (fun _ : Fin (CovariantSobolev.tensorRank p j.val) => TangentSpace (𝓡 4) q) (W q) => m v)
        (hCut 1 h0 hpos j)
      simpa only [smul_apply, one_smul] using h
    · have ht : ∀ s, T.val s q = 0 := fun s => hq s hqK
      rw [ht j]
      apply ContinuousMultilinearMap.ext
      intro v
      rw [weakCutFamily, list_tensor_eval_sum, List.map_map]
      change _ = 0
      apply List.sum_eq_zero
      intro x hx
      obtain ⟨s, _, rfl⟩ := List.mem_map.mp hx
      simp [splitJetTerm, mixedTensor, shuffleProduct_apply, ht]
  have hJetSum : (∑ i ∈ I, jet (U i)) = jet T := by
    apply PiLp.ext
    intro j
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    apply MeasureTheory.Lp.ext
    let read (a : Weak) := CovariantWeakSobolev.weightedTensor F g b (fun _ => 1) (a.val j)
    have hCoe (a : Weak) : (fun q => (jet a).ofLp j q) =ᵐ[μ] read a :=
      (a.property.2.2 j).coeFn_toLp
    filter_upwards [MeasureTheory.Lp.coeFn_fun_finsetSum I (fun i => (jet (U i)).ofLp j),
      ae_all_iff.mpr (fun i => hCoe (U i)), hCoe T, hPart] with q hq hUi hTq hPartq
    rw [hq, hTq]
    simp only [hUi]
    apply PiLp.ext
    intro a
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    let v := fun t => CovariantSobolev.metricFrame g q (a.1 t)
    have hRead := congrArg (fun z : ContinuousMultilinearMap ℝ
      (fun _ : Fin (CovariantSobolev.tensorRank p j.val) => TangentSpace (𝓡 4) q) (W q) => z v)
      (hPartq j)
    have hReadEq : (∑ i ∈ I, (U i).val j q v) = T.val j q v := by
      simpa only [sum_apply] using hRead
    simp only [read, CovariantWeakSobolev.weightedTensor, WithLp.ofLp_toLp, one_mul]
    simp_rw [← metricFiberRead_eq]
    rw [← map_sum, hReadEq]
  rw [← hJetSum]
  exact finite_sum_mem_core_closure
    (AdjointCoreSubspace.jetRange_zero E J S.atlas g μ Aref D p k)
    (AdjointCoreSubspace.jetRange_add E J S.atlas g μ Aref D p k)
    I (fun i => jet (U i)) hPiece

private theorem admission_of_compact_local_closure
    (incoming : incomingJets.{u}) (compactClosure : compactClosureType.{u}) :
    expectedType.{u} := by
  classical
  intro K disk ν omega S G M E H V X Y
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  letI : ∀ q : M, NormedAddCommGroup (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber E q
  letI : ∀ q : M, InnerProductSpace ℂ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber E q
  letI : ∀ q : M, NormedSpace ℝ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber E q
  letI : ∀ q : M, IsScalarTower ℝ ℂ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower E q
  letI : ∀ q : M, FiniteDimensional ℂ (E.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional E q
  letI : ∀ q : M, CompleteSpace (E.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace E q
  intro J F W
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace M := borel M
  intro Z g μ Aref D b hν hGeom FrameZ FrameTan FiberMap TangentMap hFrames p k φ
  obtain ⟨readClosed, truncate, _, _⟩ := incoming S hν hGeom hFrames p k
  refine ⟨?_, ?_, AdjointZeroJetFaithfulness.zeroJetFaithfulGoal
    E J S.atlas g μ Aref D p k hGeom.volume, ?_⟩
  · let e := AdjointNativeGraph.oldCompletionEquiv E J S.atlas g μ Aref D p k
    refine ⟨e, fun a => ?_⟩
    apply Subtype.ext
    exact UniformSpace.Completion.extension_coe
      (show Isometry (ASDDomains.jetMap E J S.atlas g μ Aref D p k) from
        Isometry.of_dist_eq (fun _ _ => rfl)).uniformContinuous a
  · unfold ASDDomains.MaximalWeakIdentificationGoal
    apply Set.Subset.antisymm
    · intro z hz
      obtain ⟨T, hjet, _⟩ := readClosed ⟨z, hz⟩
      exact ⟨T, hjet⟩
    · rintro _ ⟨T, rfl⟩
      obtain ⟨K, Tn, hK, hLimit⟩ := truncate T
      apply isClosed_closure.mem_of_tendsto hLimit
      exact Eventually.of_forall (fun n => compactClosure S hν hGeom hFrames p k (K n) (hK n).1
        (Tn n) (hK n).2)
  · intro x
    obtain ⟨T, _, hPhysical⟩ := readClosed x
    exact ⟨fun q => φ q • T.val 0 q, hPhysical φ⟩

private def axisIncomingType : Prop :=
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let M := ASDGeometry.Complement G;
  let E := S.bundle;
  let H := S.endGeometry;
  let V := SU2Model;
  let X := ASDWeightedGauge.EndModel;
  let Y := ASDWeightedGauge.EndFiber E;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := H.fiberBundle;
  letI := H.vectorBundle;
  letI := H.smoothBundle;
  letI : ∀ q : M, NormedAddCommGroup (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber E q;
  letI : ∀ q : M, InnerProductSpace ℂ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber E q;
  letI : ∀ q : M, NormedSpace ℝ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber E q;
  letI : ∀ q : M, IsScalarTower ℝ ℂ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower E q;
  letI : ∀ q : M, FiniteDimensional ℂ (E.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional E q;
  letI : ∀ q : M, CompleteSpace (E.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace E q;
  let J := S.adjoint;
  let F := ASDAdjoint.AdjointModel;
  let W := ASDAdjoint.Fiber E;
  letI := J.fiberBundle;
  letI := J.vectorBundle;
  letI := J.smoothBundle;
  letI : MeasurableSpace M := borel M;
  let Z := Model 4;
  let g := S.metricData.metric;
  let μ := S.measure;
  let Aref := S.reference.val.val;
  let Dref := S.nativeAdjoint;
  let b := ASDDomains.coefficientBasis;
  0 < ν → S.GeometryConditions →
  let FrameZ := Model 4;
  let FrameTan := TangentSpace (𝓡 4) (M := M);
  let FiberMap := F →L[ℝ] F;
  let TangentMap := FrameZ →L[ℝ] FrameZ;
  (∀ a : M,
    @Measurable M FiberMap (borel M) (borel FiberMap)
      (fun q => ((trivializationAt F W q).continuousLinearMapAt ℝ q).comp
        ((trivializationAt F W a).symmL ℝ q)) ∧
    @Measurable M FiberMap (borel M) (borel FiberMap)
      (fun q => ((trivializationAt F W a).continuousLinearMapAt ℝ q).comp
        ((trivializationAt F W q).symmL ℝ q)) ∧
    @Measurable M TangentMap (borel M) (borel TangentMap)
      (fun q => ((trivializationAt FrameZ FrameTan q).continuousLinearMapAt ℝ q).comp
        ((trivializationAt FrameZ FrameTan a).symmL ℝ q)) ∧
    @Measurable M TangentMap (borel M) (borel TangentMap)
      (fun q => ((trivializationAt FrameZ FrameTan a).continuousLinearMapAt ℝ q).comp
        ((trivializationAt FrameZ FrameTan q).symmL ℝ q))) →
  ∀ (s : Completion.Surface disk) (R r : ℝ),
    let C := S.atlas.charts s;
    let U := ASDGeometry.uniformizingSource G ν C.chart;
    let c := C.chart.chart.symm (Completion.surfaceMap disk s);
    let coord := fun z : Z => c + z;
    let Dc := coord ⁻¹' U;
    let Φ := ASDGeometry.uniformizingMap G ν C.chart;
    let K := fun t : ℝ => (Φ ∘ coord) '' Metric.closedBall (0 : Z) t;
    0 < R → R < Real.pi → Metric.closedBall (0 : Z) R ⊆ Dc →
    0 < r → r < R/5 →
    ∀ (degree order : ℕ),
      let Weak := CovariantWeakSobolev.WeakJetWitness (n := 4) (V := W)
        F g Dref.val b μ (fun _ => 1) degree order;
      let jet := CovariantWeakSobolev.weakJetLpMap (n := 4) (V := W)
        F g Dref.val b μ (fun _ => 1) degree order;
      ∀ T : Weak,
        (∀ j, ∀ᵐ x ∂μ, x.val ∉ K r → T.val j x = 0) →
        ∃ v : ℕ → ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref degree order,
          (∀ n x, x.val ∉ K (3*r) → (v n).val.val x = 0) ∧
          (∀ n j, ∀ᵐ x ∂μ, x.val ∉ K (3*r) →
            (ASDDomains.jetMap E J S.atlas g μ Aref Dref degree order (v n)).ofLp j x = 0) ∧
          Tendsto (fun n => ASDDomains.jetMap E J S.atlas g μ Aref Dref degree order (v n))
            atTop (𝓝 (jet T))

set_option linter.style.haveILetI false in
private theorem incoming_of_published_cuts_and_local_cores (axisCore : axisIncomingType.{u}) :
    incomingJets.{u} := by
  classical
  intro K disk ν omega S G M E H V X Y
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  letI : ∀ q : M, NormedAddCommGroup (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber E q
  letI : ∀ q : M, InnerProductSpace ℂ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber E q
  letI : ∀ q : M, NormedSpace ℝ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber E q
  letI : ∀ q : M, IsScalarTower ℝ ℂ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower E q
  letI : ∀ q : M, FiniteDimensional ℂ (E.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional E q
  letI : ∀ q : M, CompleteSpace (E.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace E q
  intro J F W
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace M := borel M
  intro Z g μ Aref D b hν hGeom FrameZ FrameTan FiberMap TangentMap hFrames
    p k Q Sob Core Weak jet sj supported approximates
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z
    obtain ⟨T, _, hjet, hRealization⟩ :=
      OriginalASDClosedAdjointJetsHaveTheirActualWeakWitness.the_same_original_closed_adjoint_jets_are_actual_weak_jets
        S hGeom p k z
    exact ⟨T, hjet, hRealization⟩
  · intro T
    obtain ⟨_, _, χ, _, _, _, _, hχ, _, hTruncate⟩ :=
      OriginalASDAdjointWeakJetsCutToTheirActualCompactSupports.the_same_original_adjoint_weak_jets_cut_to_actual_compact_supports
        S hGeom hFrames
    obtain ⟨_, _, hT⟩ := hTruncate p k
    obtain ⟨Tn, _, hSupp, _, _, hLimit⟩ := hT T
    exact ⟨fun n => tsupport (χ n), Tn,
      fun n => ⟨(hχ n).2.1, fun j => Eventually.of_forall (hSupp n j)⟩, hLimit⟩
  · intro a R r c coord Dreg Kreg hR hπ hBuffer hr hr5 T hT
    obtain ⟨v, hv, _, hLimit⟩ :=
      OriginalASDCompactRegularWeakAdjointJetsHaveTheirActualOrbifoldCore.the_same_regular_compact_weak_adjoint_jets_are_limits_of_the_actual_orbifold_core
        S hGeom hFrames a R r hR hπ hBuffer hr hr5 p k T (by
          intro j
          filter_upwards [hT j] with x hx hxmem
          apply hx
          rintro ⟨y, hy, he⟩
          exact hxmem ⟨y, hy, Subtype.ext he⟩)
    refine ⟨v, ?_, hLimit⟩
    intro n x hx
    apply hv n x
    rintro ⟨y, hy, he⟩
    exact hx ⟨y, hy, congrArg (fun x : M => x.val) he⟩
  · intro s R r C U c coord Daxis Φ Kaxis hR hπ hBuffer hr hr5 T hT
    obtain ⟨v, hv, _, hLimit⟩ := axisCore S hν hGeom hFrames s R r
      hR hπ hBuffer hr hr5 p k T hT
    exact ⟨v, hv, hLimit⟩

theorem the_same_original_adjoint_core_equals_the_actual_maximal_weak_domain :
    expectedType.{u} :=
  let incoming : incomingJets.{u} :=
    incoming_of_published_cuts_and_local_cores
      OriginalASDCompactAxisWeakAdjointJetsHaveTheirActualOrbifoldCore.the_same_compact_axis_weak_adjoint_jets_are_limits_of_the_actual_orbifold_core
  admission_of_compact_local_closure incoming (compact_local_closure_of_partition incoming)
end KnotHolonomy.ProofExecution20261113.OriginalASDFiniteCompactAdjointPartitionGivesSameSobolevAdmission