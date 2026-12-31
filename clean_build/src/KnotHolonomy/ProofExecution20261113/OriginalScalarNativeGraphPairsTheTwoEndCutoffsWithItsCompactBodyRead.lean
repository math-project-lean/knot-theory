import KnotHolonomy.ProofExecution20261113.OriginalScalarNativeGraphUsesItsActualTwoEndSquareCutoffs
import KnotHolonomy.ProofExecution20261113.OriginalScalarNativeGraphHasItsActualCompactBodyRestriction

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient KnotHolonomy.ProofExecution20261113 KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.GaugeGeometry
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal NNReal Pointwise Matrix.Norms.Elementwise InnerProductSpace
set_option maxHeartbeats 20000000

namespace KnotHolonomy.ProofExecution20261113.OriginalScalarNativeGraphPairsTheTwoEndCutoffsWithItsCompactBodyRead

universe u

open OriginalScalarHodgeCutoffsHaveTheirSameFullAxisLocalizationData
open OriginalASDRegularSourcePRO002PartitionBounds

open private actual_metric_frame_unit from
  KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002PartitionGeometry
open private actual_inverse_tangent_transition_measurable from
  KnotHolonomy.ProofExecution20261113.OriginalASDActualSourceFramesMeasureTheirSignedHodgeVolume

private theorem sublevel_inside_body {K : Representative} (disk : ImmersedDisk K) :
    {q | actualCompletedHeight disk q ≤ 3} ⊆ interior (originalCompletionCompactBody disk 4) := by
  let U := actualCompletedHeight disk ⁻¹' Iio (4 : ℝ)
  have hU : IsOpen U := isOpen_Iio.preimage (actualCompletedHeight_continuous disk)
  have hBody : U ⊆ originalCompletionCompactBody disk 4 := by
    unfold originalCompletionCompactBody
    intro x
    refine Quotient.inductionOn x ?_
    intro v hv
    rcases v with m | ⟨a,t⟩
    · exact Or.inl ⟨m,rfl⟩
    · change t.val < 4 at hv
      exact Or.inr ⟨(a,t), ⟨mem_univ _,hv.le⟩, rfl⟩
  intro q hq
  exact interior_maximal hBody hU (show actualCompletedHeight disk q < 4 from
    lt_of_le_of_lt hq (by norm_num : (3 : ℝ) < 4))

private theorem trace_identifies_read {P : Type*} [MeasurableSpace P] {μ : Measure P}
    (v : Lp (EuclideanSpace ℝ (Fin 4 × Fin 4 × Fin 4)) 2 μ)
    (f g : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ)
    (hf : ∀ᵐ q ∂μ, ∀ i : Fin 4, f q i = -(∑ j : Fin 4, v q (j,j,i)))
    (hg : ∀ᵐ q ∂μ, ∀ i : Fin 4, g q i = -(∑ j : Fin 4, v q (j,j,i))) :
    f = g := by
  apply Lp.ext
  filter_upwards [hf,hg] with q h₁ h₂
  apply PiLp.ext
  exact fun i => (h₁ i).trans (h₂ i).symm

theorem the_native_graph_pairs_the_two_end_cutoffs_with_its_compact_body_read :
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
  let height := actualCompletedHeight disk;
  let Q : Set M := {q | height q ≤ 3};
  let E := fun side : Bool => ASDGeometry.openEndMap (d := disk) side;
  let angle := fun t : ℝ => (Real.pi / 2) * Real.smoothTransition (t - 2);
  S.GeometryConditions →
  OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
  let B := {q : P | q.val ∈ Q};
  let μB := μ.restrict B;
  IsCompact Q ∧ Q ⊆ interior (originalCompletionCompactBody disk 4) ∧
  ∃ (J : X →L[ℝ] H₂) (R : X →L[ℝ] Lp V₂ 2 μB)
      (body : M → ℝ) (ends : Bool → M → ℝ) (c : ℝ)
      (Cut : Fin 3 → X →L[ℝ] X) (δ : X →L[ℝ] H₁),
    let χ : Fin 3 → M → ℝ := ![body, ends false, ends true];
    let χP := fun (i : Fin 3) (q : P) => χ i q.val;
    let dχ := fun (i : Fin 3) (q : P) (j : Fin 4) => mvfderiv (𝓡 4) (χP i) q (e q j);
    (∀ x : X, J x = Z x) ∧ ‖J‖ ≤ 1 ∧
    (∀ x : X, ‖x‖ ^ 2 = ‖J x‖ ^ 2 + ‖A x‖ ^ 2) ∧
    ‖R‖ ≤ 1 ∧
    (∀ x : X, (fun q : P => R x q) =ᵐ[μB] fun q => Z x q) ∧
    (∀ x : X, ‖R x‖ ^ 2 = ∫ q in B, ‖Z x q‖ ^ 2 ∂μ) ∧
    IsCompactOperator (R : X → Lp V₂ 2 μB) ∧
    0 < c ∧ tsupport body ⊆ Q ∧
    (∀ side, tsupport (ends side) ⊆ actualFarAmbient disk side 2) ∧
    (∀ side (p : UnitS3 × Completion.PositiveTime),
      ends side (E side p) = Real.sin (angle p.2.val) ∧
      ends (!side) (E side p) = 0 ∧
      body (E side p) = Real.cos (angle p.2.val)) ∧
    (∀ (i : Fin 3) (j : Fin 4), Measurable (fun q => dχ i q j)) ∧
    (∀ (i : Fin 3) (j : Fin 4) (q : P), |dχ i q j| ≤ c) ∧
    (∀ q : P, q.val ∉ Q → χP 0 q = 0 ∧ ∀ (i : Fin 3) (j : Fin 4), dχ i q j = 0) ∧
    (∀ x : X, ∀ᵐ q ∂μ, ∀ a : Fin 4, δ x q a = -(∑ j : Fin 4, A x q (j,j,a))) ∧
    (∀ (i : Fin 3) (x : X), (fun q : P => Z (Cut i x) q) =ᵐ[μ] fun q => χP i q • Z x q) ∧
    (∀ (i : Fin 3) (x : X), ∀ᵐ q ∂μ, ∀ a : Fin 4 × Fin 4 × Fin 4,
      A (Cut i x) q a = χP i q * A x q a +
        dχ i q a.1 * expand (Z x q) a.2.1 a.2.2) ∧
    (∀ (i : Fin 3) (β : Core) (x : X), x.val = graph β →
      ∃ βcut : Core, (∀ q : P, βcut.val q = χP i q • β.val q) ∧
        (Cut i x).val = graph βcut) ∧
    (∀ (i : Fin 3) (x : X), ∀ᵐ q ∂μ, χP i q = 0 →
      (∀ j : Fin 4, dχ i q j = 0) → Z (Cut i x) q = 0 ∧ A (Cut i x) q = 0) ∧
    (∀ x : X, ∀ᵐ q ∂μ, q ∉ B →
      (A (Cut 1 x) q = A x q ∨ A (Cut 2 x) q = A x q)) ∧
    (∀ gap : ℝ, 0 < gap →
      (∀ (i : Fin 3) (x : X), i ≠ 0 → gap * ‖Z (Cut i x)‖ ^ 2 ≤ ‖δ (Cut i x)‖ ^ 2) →
      ∀ x : X, gap * ‖J x‖ ^ 2 ≤ ‖δ x‖ ^ 2 +
        (gap + 24576 * c ^ 2) * ‖R x‖ ^ 2) := by
  classical
  intro K disk ν omega S G M P
  let _ := G.ambientT2
  let _ := G.ambientSecondCountable
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  let _ : BorelSpace P := ⟨rfl⟩
  intro g μ V₂ V₃ H₂ H₃ V₁ H₁ F e Dref tensor hodge readZero readOne Core graph X expand Z A
    height Q E angle hGeom hFrames B μB
  obtain ⟨hCompact, _, _, _, _, δ, _, _, _, _, _, _, _, hTrace, _⟩ :=
    OriginalScalarNativeGraphUsesItsActualTwoEndSquareCutoffs.the_same_original_scalar_native_graph_uses_its_actual_two_end_square_cutoffs
      S hGeom hFrames
  have hInside : Q ⊆ interior (originalCompletionCompactBody disk 4) :=
    sublevel_inside_body disk
  obtain ⟨R, hR, hRead, hMass, hCompactR⟩ :=
    OriginalScalarNativeGraphHasItsActualCompactBodyRestriction.the_same_original_scalar_native_graph_has_its_actual_compact_body_restriction
      S hGeom hFrames 4 Q hCompact hInside
  let unpack := WithLp.prodContinuousLinearEquiv 2 ℝ H₂ H₃
  let J : X →L[ℝ] H₂ :=
    (ContinuousLinearMap.fst ℝ H₂ H₃).comp (unpack.toContinuousLinearMap.comp X.subtypeL)
  have hJ : ‖J‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    rw [one_mul]
    exact WithLp.norm_fst_le H₂ x.val
  have hNorm (x : X) : ‖x‖ ^ 2 = ‖J x‖ ^ 2 + ‖A x‖ ^ 2 :=
    WithLp.prod_norm_sq_eq_of_L2 x.val
  -- Keep the first-jet product formula when obtaining the multipliers.
  obtain ⟨_, body, ends, _, _, hSmoothEnd, hSmoothBody, _, hBodySupport,
      hEndSupport, hProfile, _, hInterval, hSquare, hLift⟩ :=
    the_same_actual_full_axis_cutoffs_supply_scalar_hodge_localization S hGeom
  let χ : Fin 3 → M → ℝ := ![body, ends false, ends true]
  let χP (i : Fin 3) (q : P) := χ i q.val
  let dχ (i : Fin 3) (q : P) (j : Fin 4) := mvfderiv (𝓡 4) (χP i) q (e q j)
  have hBodyZero (q : P) (hq : q.val ∉ Q) : χP 0 q = 0 :=
    image_eq_zero_of_notMem_tsupport (f := body) (fun h => hq (hBodySupport h))
  have hEndpoint (q : P) (hq : q.val ∉ Q) (i : Fin 3) :
      χP i q = 0 ∨ χP i q = 1 := by
    obtain ⟨side, z, hzTime, hz⟩ :=
      actual_completed_height_above_core_is_on_an_original_end
        disk 3 (by norm_num) q.val (lt_of_not_ge hq)
    have hSame : ends side q.val = 1 := by
      rw [← hz, (hProfile side z).1]
      change Real.sin ((Real.pi / 2) * Real.smoothTransition (z.2.val - 2)) = 1
      rw [Real.smoothTransition.one_of_one_le (by linarith), mul_one, Real.sin_pi_div_two]
    have hOther : ends (!side) q.val = 0 := by
      rw [← hz]
      exact (hProfile side z).2.1
    cases side
    · fin_cases i
      · exact Or.inl (hBodyZero q hq)
      · exact Or.inr hSame
      · exact Or.inl hOther
    · fin_cases i
      · exact Or.inl (hBodyZero q hq)
      · exact Or.inl hOther
      · exact Or.inr hSame
  have hSmooth (i : Fin 3) : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (χP i) := by
    have hAmbient : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (χ i) := by
      fin_cases i
      · exact hSmoothBody
      · exact hSmoothEnd false
      · exact hSmoothEnd true
    exact hAmbient.comp (contMDiff_subtype_val (I := 𝓡 4) (U := G.complementOpen))
  have hCover (i : Fin 3) (s : Completion.Surface disk) :
      let C := (S.atlas.charts s).chart
      ContDiffOn ℝ ∞ (χ i ∘ ASDGeometry.uniformizingMap G ν C)
        (ASDGeometry.uniformizingSource G ν C) :=
    (hLift s).1 i
  have hOrbifold (i : Fin 3) : ASDDomains.OrbifoldScalar S.bundle S.atlas (χP i) := by
    intro s
    let C := S.atlas.charts s
    let F := ASDGeometry.uniformizingMap G ν C.chart
    exact ⟨χ i ∘ F, hCover i s, fun _ => rfl,
      fun k z hz => congrArg (χ i) (C.deck_base k z hz)⟩
  have hDerivative (i : Fin 3) : ∃ cᵢ : ℝ, 0 < cᵢ ∧
      (∀ (q : P) (j : Fin 4), |dχ i q j| ≤ cᵢ) ∧
      (∀ (q : P), q.val ∉ Q → ∀ j : Fin 4, dχ i q j = 0) := by
    have hOriginalEndpoint (q : P) (hq : q.val ∉ originalCompletionCompactBody disk 3) :
        χP i q = 0 ∨ χP i q = 1 := by
      obtain ⟨side, z, hzTime, hz⟩ :=
        original_completion_outside_compact_body_on_original_open_end G 3 (by norm_num) q hq
      apply hEndpoint q _ i
      change ¬ actualCompletedHeight disk q.val ≤ 3
      rw [← hz, actualCompletedHeight_openEnd disk side z]
      exact not_le.mpr hzTime
    obtain ⟨cᵢ, hcᵢ, hBound, _⟩ :=
      same_orbifold_interval_scalar_has_bounded_original_differential
        S hGeom (χP i) (hSmooth i) (hOrbifold i) (fun q => hInterval q.val i) 3
        hOriginalEndpoint
    refine ⟨cᵢ, hcᵢ, ?_, ?_⟩
    · intro q j
      have hUnit := actual_metric_frame_unit G g q j
      simpa only [Real.norm_eq_abs] using hBound q (e q j) hUnit.le
    · intro q hq j
      change mvfderiv (𝓡 4) (χP i) q (e q j) = 0
      simp only [mvfderiv,
        interval_cutoff_native_differential_zero_at_endpoint
          (χP i) (fun p => hInterval p.val i) q (hEndpoint q hq i),
        ContinuousLinearMap.comp_zero, zero_apply]
  choose constants hPositive hBound hZero using hDerivative
  let c : ℝ := ∑ i : Fin 3, constants i
  have hc : 0 < c := Finset.sum_pos (fun i _ => hPositive i) (Finset.univ_nonempty)
  have hDBound (i : Fin 3) (j : Fin 4) (q : P) : |dχ i q j| ≤ c :=
    (hBound i q j).trans (Finset.single_le_sum (fun k _ => (hPositive k).le) (Finset.mem_univ i))
  have hOutside (q : P) (hq : q.val ∉ Q) :
      χP 0 q = 0 ∧ ∀ (i : Fin 3) (j : Fin 4), dχ i q j = 0 :=
    ⟨hBodyZero q hq, fun i => hZero i q hq⟩
  have hMeas (i : Fin 3) (j : Fin 4) : Measurable (fun q : P => dχ i q j) := by
    let _ : MeasurableSpace (TangentBundle (𝓡 4) P) := borel _
    let _ : BorelSpace (TangentBundle (𝓡 4) P) := ⟨rfl⟩
    have hFrame : Measurable (fun q : P => (⟨q, e q j⟩ : TangentBundle (𝓡 4) P)) :=
      original_actual_preferred_CFC_metric_frame_measurable g
        (actual_inverse_tangent_transition_measurable S hFrames) j
    let D : TangentBundle (𝓡 4) P → ℝ := fun w =>
      (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)
        (tangentMap (𝓡 4) 𝓘(ℝ, ℝ) (χP i) w)).2
    have hD : Continuous D := continuous_snd.comp
      ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)).continuous.comp
        ((hSmooth i).continuous_tangentMap (by simp)))
    exact hD.measurable.comp hFrame
  obtain ⟨Cut, δ₀, hTrace₀, hZeroRead, hOneRead, hCore, hVanish, _, hEstimate⟩ :=
    OriginalScalarNativeGraphSquareCutoffsHaveTheirActualGlobalIMS.the_same_original_scalar_native_graph_square_cutoffs_have_their_actual_global_ims
      S χ Q c hCompact hc.le hSmooth hCover (fun q => hInterval q.val)
      (fun q => hSquare q.val) (fun i j => (hMeas i j).aemeasurable)
      (Eventually.of_forall fun q i j => hDBound i j q) (Eventually.of_forall hOutside)
  have hδ : δ₀ = δ := by
    apply ContinuousLinearMap.ext
    intro x
    exact trace_identifies_read (A x) _ _ (hTrace₀ x) (hTrace x)
  rw [hδ] at hEstimate
  have hOne (q : P) (hq : q ∉ B) : χP 1 q = 1 ∨ χP 2 q = 1 := by
    obtain ⟨side, z, hzTime, hz⟩ :=
      actual_completed_height_above_core_is_on_an_original_end
        disk 3 (by norm_num) q.val (lt_of_not_ge hq)
    have hs : ends side q.val = 1 := by
      rw [← hz, (hProfile side z).1]
      change Real.sin ((Real.pi / 2) * Real.smoothTransition (z.2.val - 2)) = 1
      rw [Real.smoothTransition.one_of_one_le (by linarith), mul_one, Real.sin_pi_div_two]
    cases side
    · exact Or.inl hs
    · exact Or.inr hs
  have hTail (x : X) : ∀ᵐ q ∂μ, q ∉ B →
      (A (Cut 1 x) q = A x q ∨ A (Cut 2 x) q = A x q) := by
    filter_upwards [hOneRead 1 x, hOneRead 2 x] with q h₁ h₂
    intro hq
    rcases hOne q hq with h | h
    · left
      apply PiLp.ext
      intro a
      rw [h₁ a]
      change χP 1 q * A x q a +
        dχ 1 q a.1 * expand (Z x q) a.2.1 a.2.2 = A x q a
      rw [h, (hOutside q hq).2 1 a.1, one_mul, zero_mul, add_zero]
    · right
      apply PiLp.ext
      intro a
      rw [h₂ a]
      change χP 2 q * A x q a +
        dχ 2 q a.1 * expand (Z x q) a.2.1 a.2.2 = A x q a
      rw [h, (hOutside q hq).2 2 a.1, one_mul, zero_mul, add_zero]
  refine ⟨hCompact, hInside, J, R, body, ends, c, Cut, δ, fun _ => rfl, hJ, hNorm,
    hR, hRead, hMass, hCompactR, hc, hBodySupport, hEndSupport, hProfile,
    hMeas, hDBound, hOutside, hTrace, hZeroRead, hOneRead, hCore, hVanish, hTail, ?_⟩
  intro gap hgap hEnds x
  rw [hMass x]
  exact hEstimate gap hgap hEnds x

private theorem checkedExpected :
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
  let height := actualCompletedHeight disk;
  let Q : Set M := {q | height q ≤ 3};
  let E := fun side : Bool => ASDGeometry.openEndMap (d := disk) side;
  let angle := fun t : ℝ => (Real.pi / 2) * Real.smoothTransition (t - 2);
  S.GeometryConditions →
  OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
  let B := {q : P | q.val ∈ Q};
  let μB := μ.restrict B;
  IsCompact Q ∧ Q ⊆ interior (originalCompletionCompactBody disk 4) ∧
  ∃ (J : X →L[ℝ] H₂) (R : X →L[ℝ] Lp V₂ 2 μB)
      (body : M → ℝ) (ends : Bool → M → ℝ) (c : ℝ)
      (Cut : Fin 3 → X →L[ℝ] X) (δ : X →L[ℝ] H₁),
    let χ : Fin 3 → M → ℝ := ![body, ends false, ends true];
    let χP := fun (i : Fin 3) (q : P) => χ i q.val;
    let dχ := fun (i : Fin 3) (q : P) (j : Fin 4) => mvfderiv (𝓡 4) (χP i) q (e q j);
    (∀ x : X, J x = Z x) ∧ ‖J‖ ≤ 1 ∧
    (∀ x : X, ‖x‖ ^ 2 = ‖J x‖ ^ 2 + ‖A x‖ ^ 2) ∧
    ‖R‖ ≤ 1 ∧
    (∀ x : X, (fun q : P => R x q) =ᵐ[μB] fun q => Z x q) ∧
    (∀ x : X, ‖R x‖ ^ 2 = ∫ q in B, ‖Z x q‖ ^ 2 ∂μ) ∧
    IsCompactOperator (R : X → Lp V₂ 2 μB) ∧
    0 < c ∧ tsupport body ⊆ Q ∧
    (∀ side, tsupport (ends side) ⊆ actualFarAmbient disk side 2) ∧
    (∀ side (p : UnitS3 × Completion.PositiveTime),
      ends side (E side p) = Real.sin (angle p.2.val) ∧
      ends (!side) (E side p) = 0 ∧
      body (E side p) = Real.cos (angle p.2.val)) ∧
    (∀ (i : Fin 3) (j : Fin 4), Measurable (fun q => dχ i q j)) ∧
    (∀ (i : Fin 3) (j : Fin 4) (q : P), |dχ i q j| ≤ c) ∧
    (∀ q : P, q.val ∉ Q → χP 0 q = 0 ∧ ∀ (i : Fin 3) (j : Fin 4), dχ i q j = 0) ∧
    (∀ x : X, ∀ᵐ q ∂μ, ∀ a : Fin 4, δ x q a = -(∑ j : Fin 4, A x q (j,j,a))) ∧
    (∀ (i : Fin 3) (x : X), (fun q : P => Z (Cut i x) q) =ᵐ[μ] fun q => χP i q • Z x q) ∧
    (∀ (i : Fin 3) (x : X), ∀ᵐ q ∂μ, ∀ a : Fin 4 × Fin 4 × Fin 4,
      A (Cut i x) q a = χP i q * A x q a +
        dχ i q a.1 * expand (Z x q) a.2.1 a.2.2) ∧
    (∀ (i : Fin 3) (β : Core) (x : X), x.val = graph β →
      ∃ βcut : Core, (∀ q : P, βcut.val q = χP i q • β.val q) ∧
        (Cut i x).val = graph βcut) ∧
    (∀ (i : Fin 3) (x : X), ∀ᵐ q ∂μ, χP i q = 0 →
      (∀ j : Fin 4, dχ i q j = 0) → Z (Cut i x) q = 0 ∧ A (Cut i x) q = 0) ∧
    (∀ x : X, ∀ᵐ q ∂μ, q ∉ B →
      (A (Cut 1 x) q = A x q ∨ A (Cut 2 x) q = A x q)) ∧
    (∀ gap : ℝ, 0 < gap →
      (∀ (i : Fin 3) (x : X), i ≠ 0 → gap * ‖Z (Cut i x)‖ ^ 2 ≤ ‖δ (Cut i x)‖ ^ 2) →
      ∀ x : X, gap * ‖J x‖ ^ 2 ≤ ‖δ x‖ ^ 2 +
        (gap + 24576 * c ^ 2) * ‖R x‖ ^ 2) := the_native_graph_pairs_the_two_end_cutoffs_with_its_compact_body_read.{u}

end KnotHolonomy.ProofExecution20261113.OriginalScalarNativeGraphPairsTheTwoEndCutoffsWithItsCompactBodyRead
