import KnotHolonomy.ProofExecution20261113.OriginalScalarNativeGraphHasItsActualFiniteLocalCutoffs
import KnotHolonomy.ProofExecution20261113.OriginalScalarRegularPhysicalCellsControlTheirActualFirstJet
import KnotHolonomy.ProofExecution20261113.OriginalScalarSingularPhysicalCellsControlTheirActualFirstJet
import KnotHolonomy.ProofExecution20261113.OriginalScalarNativeGraphUsesItsActualSmoothCoreSequences
import KnotHolonomy.ProofExecution20261113.OriginalScalarNativeGraphCutoffEnergyUsesItsActualTrace

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient KnotHolonomy.ProofExecution20261113 KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.GaugeGeometry
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal NNReal Pointwise Matrix.Norms.Elementwise InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 14000000

namespace KnotHolonomy.ProofExecution20261113.OriginalScalarNativeGraphHasItsActualCompactBodyEnergy

universe u

set_option linter.unusedVariables false in
def ExpectedWholeB2324 : Prop :=
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let M := Completion.Ambient disk;
  let P := ASDGeometry.Complement G;
  letI := G.ambientT2;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI : MeasurableSpace P := borel P;
  let g := S.metricData.metric;
  let μ := S.measure;
  let V₂ := EuclideanSpace ℝ (Fin 6);
  let V₃ := EuclideanSpace ℝ (Fin 4 × Fin 4 × Fin 4);
  let H₂ := Lp V₂ 2 μ;
  let H₃ := Lp V₃ 2 μ;
  let V₁ := EuclideanSpace ℝ (Fin 4);
  let H₁ := Lp V₁ 2 μ;
  let F := ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ;
  let e := fun q (i : Fin 4) => CovariantSobolev.metricFrame g q i;
  let Dref := trivialNativeCovariantDerivative (M := P) (𝓡 4) ℝ;
  let tensor := fun (β : F) (q : P) => (β q).toContinuousMultilinearMap;
  let hodge := fun (β : F) (q : P) => ASDGeometry.hodgeAt G g q (β q);
  let readZero := fun (β : F) (q : P) =>
    (WithLp.toLp 2 (fun i : Fin 6 => β q ![e q (ASDGeometry.pairFirst i),
      e q (ASDGeometry.pairSecond i)]) : V₂);
  let readOne := fun (β : F) (q : P) =>
    (WithLp.toLp 2 (fun i : Fin 4 × Fin 4 × Fin 4 =>
      CovariantSobolev.jetAt ℝ g Dref (tensor β) 1 q
        ![e q i.1,e q i.2.1,e q i.2.2]) : V₃);
  let Core := {β : F //
    (∀ q, hodge β q = β q) ∧
    CovariantSobolev.SmoothTensor ℝ (tensor β) ∧
    (∃ Q : Set M, IsCompact Q ∧ ∀ q : P, q.val ∉ Q → β q = 0) ∧
    (∀ s : Completion.Surface disk,
      let chart := (S.atlas.charts s).chart;
      let U := ASDGeometry.uniformizingSource G ν chart;
      ∃ lift : Model 4 → (Model 4 [⋀^Fin 2]→L[ℝ] ℝ),
        ContDiffOn ℝ ∞ lift U ∧
        (∀ z : ASDAdjoint.OffAxisSource ν chart, ∀ v : Fin 2 → Model 4,
          lift z.val v = β (ASDAdjoint.coverPoint ν chart z)
            (fun i => ASDAdjoint.coverTangent ν chart z (v i))) ∧
        ∀ (a : ℤ) (z : Model 4), z ∈ U → ∀ v : Fin 2 → Model 4,
          lift (ASDAdjoint.deckCoordinates ν a z)
            (fun i => fderiv ℝ (ASDAdjoint.deckCoordinates ν a) z (v i)) = lift z v) ∧
    MemLp (readZero β) 2 μ ∧ MemLp (readOne β) 2 μ};
  let graph := fun β : Core => (WithLp.toLp 2
    (β.property.2.2.2.2.1.toLp (readZero β.val), β.property.2.2.2.2.2.toLp (readOne β.val)) :
      WithLp 2 (H₂ × H₃));
  let X := (Submodule.span ℝ (range graph)).topologicalClosure;
  let expand := fun (v : V₂) (i j : Fin 4) => ∑ k : Fin 6,
    ((if i = ASDGeometry.pairFirst k ∧ j = ASDGeometry.pairSecond k then (1 : ℝ) else 0) -
     (if j = ASDGeometry.pairFirst k ∧ i = ASDGeometry.pairSecond k then (1 : ℝ) else 0)) * v k;
  let Z := fun (x : X) => (WithLp.ofLp x.val).1;
  let A := fun (x : X) => (WithLp.ofLp x.val).2;
  S.GeometryConditions →
  OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
  ∀ (T : ℝ) (Bbody : Set M), IsCompact Bbody →
    Bbody ⊆ interior (originalCompletionCompactBody disk T) →
    ∃ (Blarge : Set M) (C : ℝ) (δ : X →L[ℝ] H₁),
      IsCompact Blarge ∧ Bbody ⊆ Blarge ∧ Blarge ⊆ originalCompletionCompactBody disk T ∧
      0 < C ∧
      (∀ x : X, ∀ᵐ q ∂μ, ∀ i : Fin 4, δ x q i = -(∑ j : Fin 4, A x q (j,j,i))) ∧
      ∀ x : X,
        (∫ q in {q : P | q.val ∈ Bbody}, ‖A x q‖ ^ 2 ∂μ) ≤
          C * (‖δ x‖ ^ 2 + ∫ q in {q : P | q.val ∈ Blarge}, ‖Z x q‖ ^ 2 ∂μ)


private theorem compact_preimage_of_openEmbedding {P M : Type*}
    [TopologicalSpace P] [TopologicalSpace M] {ι : P → M}
    (hι : Topology.IsOpenEmbedding ι) (V : Set P) (Q : Set M)
    (hQ : IsCompact Q) (hQV : Q ⊆ ι '' V) :
    IsCompact (ι ⁻¹' Q) ∧ ι ⁻¹' Q ⊆ V := by
  have hRange : Q ⊆ range ι := fun _ h => image_subset_range _ _ (hQV h)
  constructor
  · apply hι.isEmbedding.isCompact_iff.mpr
    rw [image_preimage_eq_inter_range, inter_eq_left.mpr hRange]
    exact hQ
  · intro q hq
    obtain ⟨p, hp, hqp⟩ := hQV hq
    exact hι.injective hqp ▸ hp

private theorem integral_norm_sq_lp {P V : Type*} [MeasurableSpace P]
    [NormedAddCommGroup V] (μ : Measure P) (a : Lp V 2 μ) :
    Integrable (fun q => ‖a q‖ ^ 2) μ :=
  (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable a)).mp (Lp.memLp a)

private theorem integral_lp_square_cover {P V I : Type*} [MeasurableSpace P]
    [NormedAddCommGroup V] [Fintype I] (μ : Measure P) (S : Set P)
    (a : Lp V 2 μ) (rows : I → Lp V 2 μ)
    (hCover : ∀ᵐ q ∂μ.restrict S, ∃ i, rows i q = a q) :
    (∫ q in S, ‖a q‖ ^ 2 ∂μ) ≤ ∑ i, ∫ q, ‖rows i q‖ ^ 2 ∂μ := by
  classical
  have hInt (i : I) : Integrable (fun q => ‖rows i q‖ ^ 2) μ :=
    integral_norm_sq_lp μ (rows i)
  have hSum : Integrable (fun q => ∑ i, ‖rows i q‖ ^ 2) μ :=
    integrable_finsetSum _ fun i _ => hInt i
  calc
    _ ≤ ∫ q in S, ∑ i, ‖rows i q‖ ^ 2 ∂μ := by
      apply integral_mono_ae (integral_norm_sq_lp μ a).restrict hSum.restrict
      filter_upwards [hCover] with q hq
      obtain ⟨i, hi⟩ := hq
      rw [← hi]
      exact Finset.single_le_sum (fun j _ => sq_nonneg ‖rows j q‖) (Finset.mem_univ i)
    _ ≤ ∫ q, ∑ i, ‖rows i q‖ ^ 2 ∂μ :=
      setIntegral_le_integral hSum (ae_of_all _ fun q => Finset.sum_nonneg fun i _ => sq_nonneg ‖rows i q‖)
    _ = ∑ i, ∫ q, ‖rows i q‖ ^ 2 ∂μ :=
      integral_finsetSum _ fun i _ => hInt i

private theorem lp_energy_restrict_mono {P V : Type*} [MeasurableSpace P]
    [NormedAddCommGroup V] (μ : Measure P) (a : Lp V 2 μ)
    {S T : Set P} (hST : S ⊆ T) :
    (∫ q in S, ‖a q‖ ^ 2 ∂μ) ≤ ∫ q in T, ‖a q‖ ^ 2 ∂μ :=
  setIntegral_mono_set (integral_norm_sq_lp μ a).integrableOn
    (ae_of_all _ fun q => sq_nonneg ‖a q‖) (ae_of_all _ fun _ hq => hST hq)

private theorem lp_energy_restrict_nonneg {P V : Type*} [MeasurableSpace P]
    [NormedAddCommGroup V] (μ : Measure P) (a : Lp V 2 μ) (S : Set P) :
    0 ≤ ∫ q in S, ‖a q‖ ^ 2 ∂μ :=
  integral_nonneg fun q => sq_nonneg ‖a q‖

private theorem local_cutoff_energy_bound
    {k c D DZ QZ BZ JA JD JZ : ℝ} (hk : 0 ≤ k) (hD : 0 ≤ D) (hBZ : 0 ≤ BZ)
    (hQZ : QZ ≤ BZ) (hDZ : DZ ≤ D)
    (hCell : JA ≤ k * (JD + JZ)) (hCutZ : JZ ≤ QZ)
    (hCutD : JD ≤ 2 * DZ + 8192 * c ^ 2 * QZ) :
    JA ≤ k * (3 + 8192 * c ^ 2) * (D + BZ) := by
  have hc : 0 ≤ 8192 * c ^ 2 := mul_nonneg (by norm_num) (sq_nonneg _)
  have hProduct := mul_le_mul_of_nonneg_left hQZ hc
  calc
    JA ≤ k * (JD + JZ) := hCell
    _ ≤ k * (2 * D + (8192 * c ^ 2 + 1) * BZ) := by
      apply mul_le_mul_of_nonneg_left _ hk
      linarith
    _ ≤ k * ((3 + 8192 * c ^ 2) * (D + BZ)) := by
      apply mul_le_mul_of_nonneg_left _ hk
      have hExtra := mul_nonneg hc hD
      linarith
    _ = _ := by ring

theorem the_same_original_scalar_native_graph_has_its_actual_compact_body_energy :
    ExpectedWholeB2324.{u} := by
  classical
  intro K disk ν omega S G M P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  intro g μ V₂ V₃ H₂ H₃ V₁ H₁ F e Dref tensor hodge readZero readOne Core graph X expand Z A hG hFrames T Bbody
    hCompact hIn
  let drow (β : F) (q : P) (i j k : Fin 4) :=
    CovariantSobolev.jetAt ℝ g Dref (tensor β) 1 q ![e q i, e q j, e q k]
  let formSq (β : Core) (q : P) := ∑ k : Fin 6,
    (β.val q ![e q (ASDGeometry.pairFirst k), e q (ASDGeometry.pairSecond k)]) ^ 2
  let jetSq (β : Core) (q : P) := ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, (drow β.val q i j k) ^ 2
  let traceSq (β : Core) (q : P) := ∑ i : Fin 4, (-(∑ j : Fin 4, drow β.val q j j i)) ^ 2
  let Cell (W : Set M) (k : ℝ) :=
    ∀ (β : Core) (Q : Set M), IsCompact Q → Q ⊆ W →
      (∀ q : P, q.val ∉ Q → β.val q = 0) →
      (∫ q, jetSq β q ∂μ) ≤ k * ((∫ q, traceSq β q ∂μ) + ∫ q, formSq β q ∂μ)
  let Body := originalCompletionCompactBody disk T
  have hEmbed : Topology.IsOpenEmbedding (Subtype.val : P → M) :=
    G.complementOpen.isOpen.isOpenEmbedding_subtypeVal
  have hCells (y : Bbody) :
      ∃ (W : Set M) (k : ℝ), IsOpen W ∧ y.val ∈ W ∧ W ⊆ Body ∧ 0 < k ∧ Cell W k := by
    by_cases hAxisPt : y.val ∈ range (Completion.surfaceMap disk)
    · obtain ⟨s, hs⟩ := hAxisPt
      obtain ⟨V, k, hV, hsV, _, hk, hEnergy⟩ := OriginalScalarSingularPhysicalCellsControlTheirActualFirstJet.the_same_original_scalar_singular_physical_cells_control_their_actual_first_jet
        S hG s
      let W := V ∩ interior Body
      refine ⟨W, k, hV.inter isOpen_interior, ⟨hs ▸ hsV, hIn y.property⟩,
        inter_subset_right.trans interior_subset, hk, ?_⟩
      intro β Q hQ hQV hSupp
      obtain ⟨lift, hLift, hRead, _⟩ := β.property.2.2.2.1 s
      exact (hEnergy β.val Q lift β.property.2.1 β.property.1 hQ
        (hQV.trans inter_subset_left) hSupp β.property.2.2.2.2.1 β.property.2.2.2.2.2 hLift hRead).2.2.2
    · let p : P := ⟨y.val, hAxisPt⟩
      obtain ⟨V, k, hV, hpV, _, _, hk, hEnergy⟩ :=
        OriginalScalarRegularPhysicalCellsControlTheirActualFirstJet.the_original_scalar_regular_physical_cells_control_their_actual_first_jet
          S hG hFrames p
      let W := (Subtype.val : P → M) '' V ∩ interior Body
      refine ⟨W, k, (hEmbed.isOpenMap V hV).inter isOpen_interior,
        ⟨⟨p, hpV, rfl⟩, hIn y.property⟩, inter_subset_right.trans interior_subset, hk, ?_⟩
      intro β Q hQ hQV hSupp
      obtain ⟨hCompactQ, hSubQ⟩ :=
        compact_preimage_of_openEmbedding hEmbed V Q hQ (hQV.trans inter_subset_left)
      exact (hEnergy β.val ((Subtype.val : P → M) ⁻¹' Q) β.property.2.1 β.property.1
        hCompactQ hSubQ hSupp).2.2.2
  choose W k hW hyW hWBody hk hCell using hCells
  obtain ⟨indices, O, Q, χ, c, Cut, hCover, hCut⟩ :=
    OriginalScalarNativeGraphHasItsActualFiniteLocalCutoffs.the_same_original_scalar_native_graph_has_its_actual_finite_local_cutoffs
      S hG hFrames T Bbody W hCompact (fun y => ⟨hW y, hyW y, hWBody y⟩)
  let I := ↥indices
  obtain ⟨δ, hδ, hNorm, hTraceCut⟩ := OriginalScalarNativeGraphCutoffEnergyUsesItsActualTrace.the_same_original_scalar_native_graph_cutoff_energy_uses_its_actual_trace
    S
  obtain ⟨_, _, _, hDense⟩ := OriginalScalarNativeGraphUsesItsActualSmoothCoreSequences.the_same_original_scalar_native_graph_uses_its_actual_smooth_core_sequences
    S
  have hCoreNorms (β : Core) (x : X) (hx : x.val = graph β) :
      ‖Z x‖ ^ 2 = (∫ q, formSq β q ∂μ) ∧
      ‖A x‖ ^ 2 = (∫ q, jetSq β q ∂μ) ∧
      ‖δ x‖ ^ 2 = (∫ q, traceSq β q ∂μ) := by
    have hZeroRep : (fun q : P => Z x q) =ᵐ[μ] readZero β.val := by
      change (fun q : P => (WithLp.ofLp x.val).1 q) =ᵐ[μ] readZero β.val
      rw [hx]
      exact β.property.2.2.2.2.1.coeFn_toLp
    have hOneRep : (fun q : P => A x q) =ᵐ[μ] readOne β.val := by
      change (fun q : P => (WithLp.ofLp x.val).2 q) =ᵐ[μ] readOne β.val
      rw [hx]
      exact β.property.2.2.2.2.2.coeFn_toLp
    refine ⟨(hNorm x).1.symm.trans ?_, (hNorm x).2.1.symm.trans ?_, (hNorm x).2.2.symm.trans ?_⟩
    · apply integral_congr_ae
      filter_upwards [hZeroRep] with q hq
      rw [hq, EuclideanSpace.real_norm_sq_eq]
    · apply integral_congr_ae
      filter_upwards [hOneRep] with q hq
      rw [hq, EuclideanSpace.real_norm_sq_eq]
      simp only [Fintype.sum_prod_type]
      rfl
    · apply integral_congr_ae
      filter_upwards [hδ x, hOneRep] with q hq hRep
      rw [EuclideanSpace.real_norm_sq_eq]
      apply Finset.sum_congr rfl
      intro i _
      have hRow (j : Fin 4) : A x q (j, j, i) = drow β.val q j j i :=
        congrArg (fun v : V₃ => v (j, j, i)) hRep
      rw [hq i]
      change (-(∑ j : Fin 4, A x q (j, j, i))) ^ 2 = (-(∑ j : Fin 4, drow β.val q j j i)) ^ 2
      simp only [hRow]
  have hQA (i : I) : IsCompact (Q i) ∧ Q i ⊆ W i.val :=
    ⟨(hCut i).2.2.2.1, (hCut i).2.2.2.2.1⟩
  have hCellOnCore (i : I) (β : Core) (x : X) (hx : x.val = graph β) :
      ‖A (Cut i x)‖ ^ 2 ≤ k i.val * (‖δ (Cut i x)‖ ^ 2 + ‖Z (Cut i x)‖ ^ 2) := by
    obtain ⟨_, _, _, _, _, _, _, hχZero, _, _, _, _, _, _, _, hCutCore, _, _⟩ := hCut i
    obtain ⟨βcut, hβcut, hGraphCut⟩ := hCutCore β x hx
    have hSupp (q : P) (hq : q.val ∉ Q i) : βcut.val q = 0 := by
      calc
        βcut.val q = χ i q.val • β.val q := hβcut q
        _ = 0 := by rw [hχZero q.val hq, zero_smul]
    obtain ⟨hz, ha, hd⟩ := hCoreNorms βcut (Cut i x) hGraphCut
    rw [hz, ha, hd]
    exact hCell i.val βcut (Q i) (hQA i).1 (hQA i).2 hSupp
  have hVal : Continuous (Subtype.val : X → WithLp 2 (H₂ × H₃)) := continuous_subtype_val
  have hZA : Continuous Z ∧ Continuous A :=
    ⟨(WithLp.continuous_fst 2 H₂ H₃).comp hVal, (WithLp.continuous_snd 2 H₂ H₃).comp hVal⟩
  have hEachCell (i : I) (x : X) :
      ‖A (Cut i x)‖ ^ 2 ≤ k i.val * (‖δ (Cut i x)‖ ^ 2 + ‖Z (Cut i x)‖ ^ 2) := by
    obtain ⟨β, xₙ, hGraph, ht, _, _⟩ := hDense x
    have hLeft : Continuous (fun y : X => ‖A (Cut i y)‖ ^ 2) :=
      ((hZA.2.comp (Cut i).continuous).norm).pow 2
    have hRight : Continuous (fun y : X => k i.val * (‖δ (Cut i y)‖ ^ 2 + ‖Z (Cut i y)‖ ^ 2)) :=
      (((δ.continuous.comp (Cut i).continuous).norm.pow 2).add
        ((hZA.1.comp (Cut i).continuous).norm.pow 2)).const_mul _
    apply le_of_tendsto_of_tendsto (hLeft.continuousAt.tendsto.comp ht) (hRight.continuousAt.tendsto.comp ht)
    exact Eventually.of_forall fun n => hCellOnCore i (β n) (xₙ n) (hGraph n)

  let Blarge := Bbody ∪ ⋃ i : I, Q i
  have hBlarge : IsCompact Blarge := hCompact.union (isCompact_iUnion fun i => (hQA i).1)
  have hQLarge (i : I) : Q i ⊆ Blarge := fun _ hq => Or.inr (mem_iUnion.mpr ⟨i, hq⟩)
  have hLargeBody : Blarge ⊆ Body := by
    rintro y (hy | hy)
    · exact interior_subset (hIn hy)
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hy
      exact hWBody i.val ((hQA i).2 hi)
  let weight (i : I) := k i.val * (3 + 8192 * c i ^ 2)
  have hWeight (i : I) : 0 ≤ weight i :=
    mul_nonneg (hk i.val).le (by positivity)
  let C := 1 + ∑ i : I, weight i
  have hC : 0 < C := add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun i _ => hWeight i)
  refine ⟨Blarge, C, δ, hBlarge, subset_union_left, hLargeBody, hC, hδ, ?_⟩
  intro x
  let B := {q : P | q.val ∈ Bbody}
  let L := {q : P | q.val ∈ Blarge}
  let _ : BorelSpace P := ⟨rfl⟩
  have hClosedB : IsClosed B := hCompact.isClosed.preimage hEmbed.continuous
  have hB : MeasurableSet B := hClosedB.measurableSet
  have hCutA (i : I) : ∀ᵐ q ∂μ, q.val ∈ O i → A (Cut i x) q = A x q := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hPlateau⟩ := hCut i
    exact (hPlateau x).mono fun _ h hO => (h hO).2
  have hPlateauAll : ∀ᵐ q ∂μ, ∀ i : I, q.val ∈ O i → A (Cut i x) q = A x q :=
    Filter.eventually_all.mpr hCutA
  have hIntCover := integral_lp_square_cover μ B (A x) (fun i : I => A (Cut i x)) (by
    filter_upwards [ae_restrict_of_ae hPlateauAll, ae_restrict_mem hB] with q hAll hq
    obtain ⟨i, hi⟩ := hCover q.val hq
    exact ⟨i, hAll i hi⟩)
  have hIntNonneg : 0 ≤ ∫ q in L, ‖Z x q‖ ^ 2 ∂μ := lp_energy_restrict_nonneg μ (Z x) L
  have hCutFinal (i : I) :
      ‖A (Cut i x)‖ ^ 2 ≤ weight i * (‖δ x‖ ^ 2 + ∫ q in L, ‖Z x q‖ ^ 2 ∂μ) := by
    obtain ⟨_, _, _, hQ, _, hBounds, _, _, _, hc, _, hdχ, hZero, _, hRow, _, hSupport, _⟩ := hCut i
    let dχ (q : P) (j : Fin 4) := mvfderiv (𝓡 4) (fun p : P => χ i p.val) q (e q j)
    obtain ⟨hCutZ, hCutδ⟩ := hTraceCut (Q i) (fun q : P => χ i q.val) dχ (c i)
      (Cut i) hQ (fun q : P => hBounds q.val) hc.le hdχ hZero hRow hSupport x
    have hMonZ := lp_energy_restrict_mono μ (Z x)
      (S := {q : P | q.val ∈ Q i}) (T := L) (fun _ hq => hQLarge i hq)
    have hMonδ :
        (∫ q in {q : P | q.val ∈ Q i}, ‖δ x q‖ ^ 2 ∂μ) ≤ ‖δ x‖ ^ 2 := by
      rw [← (hNorm x).2.2]
      exact setIntegral_le_integral (integral_norm_sq_lp μ (δ x)) (ae_of_all _ fun q => sq_nonneg ‖δ x q‖)
    exact local_cutoff_energy_bound (hk i.val).le (sq_nonneg _) hIntNonneg hMonZ hMonδ
      (hEachCell i x) hCutZ hCutδ
  calc
    (∫ q in B, ‖A x q‖ ^ 2 ∂μ) ≤ ∑ i : I, ∫ q, ‖A (Cut i x) q‖ ^ 2 ∂μ := hIntCover
    _ = ∑ i : I, ‖A (Cut i x)‖ ^ 2 := Finset.sum_congr rfl fun i _ => (hNorm (Cut i x)).2.1
    _ ≤ ∑ i : I, weight i * (‖δ x‖ ^ 2 + ∫ q in L, ‖Z x q‖ ^ 2 ∂μ) :=
      Finset.sum_le_sum fun i _ => hCutFinal i
    _ ≤ C * (‖δ x‖ ^ 2 + ∫ q in L, ‖Z x q‖ ^ 2 ∂μ) := by
      rw [← Finset.sum_mul]
      apply mul_le_mul_of_nonneg_right _ (add_nonneg (sq_nonneg _) hIntNonneg)
      exact le_add_of_nonneg_left zero_le_one

end KnotHolonomy.ProofExecution20261113.OriginalScalarNativeGraphHasItsActualCompactBodyEnergy
