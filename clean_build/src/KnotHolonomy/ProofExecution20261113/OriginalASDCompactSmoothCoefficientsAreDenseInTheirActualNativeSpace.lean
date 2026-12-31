import KnotHolonomy.ProofExecution20261113.OriginalASDActualEndPlateausLocalizeTheNativeConnection
import KnotHolonomy.ProofExecution20261113.OriginalASDAdjointWeakJetsCutToTheirActualCompactSupports
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherWeightOperators
import KnotHolonomy.ProofExecution20261113.OriginalASDRealBodyCutoffsPreserveTheSameRankOneJets
import KnotHolonomy.ProofExecution20261113.OriginalASDCompactAmbientSupportBoundsTheSameNativeJets

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient KnotHolonomy.ProofExecution20261113 KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm KnotHolonomy.Dots.Development.SingularAnalysis
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal NNReal Pointwise Matrix.Norms.Elementwise InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 14000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDCompactSmoothCoefficientsAreDenseInTheirActualNativeSpace
universe u

def ExpectedWholeB2278 : Prop :=
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  let M := Completion.Ambient disk;
  letI := G.ambientT2;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := S.adjoint.fiberBundle;
  letI := S.adjoint.vectorBundle;
  letI := S.adjoint.smoothBundle;

  letI : MeasurableSpace P := borel P;
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let A := S.reference.val.val;
  let D := S.nativeAdjoint;
  let μ := S.measure;
  let X := OriginalASDRegularSourcePRO002RealizationNativeSubmodules.originalNativeSobolevSubmodule S;
  let Core := fun k => ASDDomains.OrbifoldCore E J S.atlas g μ A D 1 k;
  let jet := fun k (b : Core k) => ASDDomains.jetMap E J S.atlas g μ A D 1 k b;
  let row := fun k (b : Core k) (j : ℕ) => CovariantSobolev.weightedJet
    ASDAdjoint.AdjointModel g D.val ASDDomains.coefficientBasis (fun _ => 1) b.val.val j;
  S.GeometryConditions →
  (∀ a : P, Measurable fun q : P =>
    Trivialization.continuousLinearMapAt ℝ
        (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) q) q ∘SL
      Trivialization.symmL ℝ
        (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) a) q) →
  (∀ a : P, Measurable fun q : P =>
    Trivialization.continuousLinearMapAt ℝ
        (trivializationAt (Model 4) (TangentSpace (𝓡 4)) a) q ∘SL
      Trivialization.symmL ℝ
        (trivializationAt (Model 4) (TangentSpace (𝓡 4)) q) q) →
  ∀ k : ℕ, Dense {x : X 1 k | ∃ (a : Core k) (Q : Set M) (B : ℝ),
    x.val = jet k a ∧ IsCompact Q ∧ 0 ≤ B ∧
    ∀ j ≤ k, ∀ q : P, ‖row k a j q‖ ≤ B ∧ (q.val ∉ Q → row k a j q = 0)}

set_option linter.style.haveILetI false

open private one_form_core_plateau from
  KnotHolonomy.ProofExecution20261113.OriginalASDActualEndPlateausLocalizeTheNativeConnection
open private finite_slots_dominated_limit from
  KnotHolonomy.ProofExecution20261113.OriginalASDAdjointWeakJetsCutToTheirActualCompactSupports

theorem the_same_original_compact_smooth_coefficients_are_dense_in_their_actual_native_space :
    ExpectedWholeB2278.{u} := by
  classical
  intro K disk ν omega S G P M
  letI := G.ambientT2
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  intro E J g A D μ X Core jet row hGeom hAdj hTan k
  let h := actualCompletedHeight disk
  let cutoff (n : ℕ) (x : M) := 1 - Real.smoothTransition (h x - ((n : ℝ) + 2))
  let band (n : ℕ) : Set M := {x | h x ≤ (n : ℝ) + 3}
  let supportWindow (n : ℕ) : Set P := Subtype.val ⁻¹' band n
  let plateauWindow (n : ℕ) : Set P := {q | h q.val < (n : ℝ) + 2}
  obtain ⟨hCutoff, hUniform⟩ := OriginalASDRealBodyCutoffsPreserveTheSameRankOneJets.the_same_original_real_body_cutoffs_preserve_the_same_rank_one_jets S hGeom
  obtain ⟨C, hC, hJet⟩ := hUniform k
  have hHeightOnP : Continuous (fun q : P => h q.val) :=
    (actualCompletedHeight_continuous disk).comp continuous_subtype_val
  have hSupportWindow (n : ℕ) : MeasurableSet (supportWindow n) := by
    change MeasurableSet {q : P | h q.val ≤ (n : ℝ) + 3}
    exact (isClosed_le hHeightOnP continuous_const).measurableSet
  have hPlateauWindow (n : ℕ) : MeasurableSet (plateauWindow n) := by
    change MeasurableSet {q : P | h q.val < (n : ℝ) + 2}
    exact (isOpen_lt hHeightOnP continuous_const).measurableSet
  have hApproximants (a : Core k) := fun n : ℕ =>
    one_form_core_plateau S hGeom k (supportWindow n) (plateauWindow n)
      (hSupportWindow n) (hPlateauWindow n) (cutoff n)
      (hCutoff n).2.1 (hCutoff n).2.2.2 hAdj hTan C hC.le
      (fun b i q => (hJet n b.val.val b.val.property.1 b.property i q).1)
      (fun b i q => (hJet n b.val.val b.val.property.1 b.property i q).2.1)
      (fun b i q => (hJet n b.val.val b.val.property.1 b.property i q).2.2) a
  let Good : Set (X 1 k) := {x | ∃ (a : Core k) (Q : Set M) (B : ℝ),
    x.val = jet k a ∧ IsCompact Q ∧ 0 ≤ B ∧
    ∀ j ≤ k, ∀ q : P, ‖row k a j q‖ ≤ B ∧ (q.val ∉ Q → row k a j q = 0)}
  change Dense Good
  have hCarrier := OriginalASDRegularSourcePRO002RealizationNativeSubmodules.originalNativeSobolevSubmodule_has_exactly_the_original_carrier S 1 k
  have hCarrier' : (↑(X 1 k) : Set _) = closure (Set.range (jet k)) := hCarrier
  let lift (a : Core k) : X 1 k := ⟨jet k a, by
    change jet k a ∈ (↑(X 1 k) : Set _)
    rw [hCarrier']
    exact subset_closure (Set.mem_range_self a)⟩
  have hDense (x : X 1 k) : x ∈ closure (Set.range lift) := by
    rw [closure_subtype]
    have hImage : Subtype.val '' Set.range lift = Set.range (jet k) := by
      rw [← Set.range_comp]
      rfl
    rw [hImage, ← hCarrier']
    exact x.property
  refine fun x => closure_minimal ?_ isClosed_closure (hDense x)
  rintro _ ⟨a, rfl⟩
  choose b hb using hApproximants a
  have hbZero (n : ℕ) (q : P) (hq : q.val ∉ band n) : (b n).val.val q = 0 := by
    have hz : cutoff n q.val = 0 :=
      image_eq_zero_of_notMem_tsupport (fun hmem => hq ((hCutoff n).2.2.1 hmem))
    rw [(hb n).1]
    change cutoff n q.val • a.val.val q = 0
    exact (congrArg (fun c : ℝ => c • a.val.val q) hz).trans (zero_smul ℝ (a.val.val q))
  have hbGood (n : ℕ) : lift (b n) ∈ Good := by
    obtain ⟨B, hB, hRows⟩ := OriginalASDCompactAmbientSupportBoundsTheSameNativeJets.the_original_asd_compact_ambient_support_bounds_the_same_native_jets S hGeom 1 k
      (b n).val.val (b n).val.property.1 (b n).property (band n) (hCutoff n).1 (hbZero n)
    exact ⟨b n, band n, B, rfl, (hCutoff n).1, hB, hRows⟩
  have hDiff (n : ℕ) (j : Fin (k + 1)) (q : P) :
      ‖row k (b n) j.val q - row k a j.val q‖ ≤
        (C + 1) * ∑ i : Fin (k + 1), ‖row k a i.val q‖ := by
    let total := ∑ i : Fin (k + 1), ‖row k a i.val q‖
    have hBound : ‖row k (b n) j.val q‖ ≤ C * total := by
      change ‖CovariantSobolev.weightedJet ASDAdjoint.AdjointModel g D.val
        ASDDomains.coefficientBasis (fun _ => 1) (b n).val.val j.val q‖ ≤ C * total
      rw [(hb n).1]
      exact (hJet n a.val.val a.val.property.1 a.property j q).1
    have hSlot : ‖row k a j.val q‖ ≤ total :=
      Finset.single_le_sum (fun i _ => norm_nonneg (row k a i.val q)) (Finset.mem_univ j)
    calc
      ‖row k (b n) j.val q - row k a j.val q‖ ≤
          ‖row k (b n) j.val q‖ + ‖row k a j.val q‖ := norm_sub_le _ _
      _ ≤ C * total + total := add_le_add hBound hSlot
      _ = (C + 1) * total := by ring
  have hEventually (j : Fin (k + 1)) (q : P) :
      ∀ᶠ n in atTop, row k (b n) j.val q = row k a j.val q := by
    obtain ⟨N, hN⟩ := exists_nat_gt (h q.val)
    filter_upwards [eventually_ge_atTop N] with n hn
    have hn' : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    change CovariantSobolev.weightedJet ASDAdjoint.AdjointModel g D.val
      ASDDomains.coefficientBasis (fun _ => 1) (b n).val.val j.val q = row k a j.val q
    rw [(hb n).1]
    exact (hJet n a.val.val a.val.property.1 a.property j q).2.2 (by linarith)
  have hTendsto : Tendsto (fun n => jet k (b n)) atTop (𝓝 (jet k a)) :=
    finite_slots_dominated_limit (μ := μ)
      (fun n (i : Fin (k + 1)) => row k (b n) i.val)
      (fun i : Fin (k + 1) => row k a i.val)
      (fun n i => (b n).val.property.2 i) (fun i => a.val.property.2 i)
      (C + 1) (by linarith) hDiff hEventually
  have hTendstoNative : Tendsto (fun n => lift (b n)) atTop (𝓝 (lift a)) :=
    tendsto_subtype_rng.mpr hTendsto
  exact mem_closure_of_tendsto hTendstoNative (Eventually.of_forall hbGood)

end KnotHolonomy.ProofExecution20261113.OriginalASDCompactSmoothCoefficientsAreDenseInTheirActualNativeSpace
