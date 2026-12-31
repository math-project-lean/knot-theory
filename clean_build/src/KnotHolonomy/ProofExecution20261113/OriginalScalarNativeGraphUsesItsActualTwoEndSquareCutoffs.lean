import KnotHolonomy.ProofExecution20261113.OriginalScalarNativeGraphSquareCutoffsHaveTheirActualGlobalIMS
import KnotHolonomy.ProofExecution20261113.OriginalScalarHodgeCutoffsHaveTheirSameFullAxisLocalizationData
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002PartitionGeometry
import KnotHolonomy.ProofExecution20261113.OriginalScalarHodgeLocalCutoffsUseTheirActualAtlas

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

namespace KnotHolonomy.ProofExecution20261113.OriginalScalarNativeGraphUsesItsActualTwoEndSquareCutoffs

universe u

set_option linter.unusedVariables false in
def ExpectedWholeB2334 : Prop :=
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
  IsCompact Q ∧
  ∃ (body : M → ℝ) (ends : Bool → M → ℝ) (c : ℝ)
      (Cut : Fin 3 → X →L[ℝ] X) (δ : X →L[ℝ] H₁),
    let χ : Fin 3 → M → ℝ := ![body, ends false, ends true];
    let χP := fun (i : Fin 3) (q : P) => χ i q.val;
    let dχ := fun (i : Fin 3) (q : P) (j : Fin 4) => mvfderiv (𝓡 4) (χP i) q (e q j);
    let B := {q : P | q.val ∈ Q};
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
    (∀ (i : Fin 3) (β : Core) (x : X), x.val = graph β →
      ∃ βcut : Core, (∀ q : P, βcut.val q = χP i q • β.val q) ∧
        (Cut i x).val = graph βcut) ∧
    (∀ (i : Fin 3) (x : X), ∀ᵐ q ∂μ, χP i q = 0 →
      (∀ j : Fin 4, dχ i q j = 0) → Z (Cut i x) q = 0 ∧ A (Cut i x) q = 0) ∧
    ∀ gap : ℝ, 0 < gap →
      (∀ (i : Fin 3) (x : X), i ≠ 0 → gap * ‖Z (Cut i x)‖ ^ 2 ≤ ‖δ (Cut i x)‖ ^ 2) →
      ∀ x : X, gap * ‖Z x‖ ^ 2 ≤ ‖δ x‖ ^ 2 +
        (gap + 24576 * c ^ 2) * (∫ q in B, ‖Z x q‖ ^ 2 ∂μ)

open OriginalScalarHodgeCutoffsHaveTheirSameFullAxisLocalizationData
open OriginalASDRegularSourcePRO002PartitionBounds

open private actual_metric_frame_unit from
  KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002PartitionGeometry
open private actual_inverse_tangent_transition_measurable from
  KnotHolonomy.ProofExecution20261113.OriginalASDActualSourceFramesMeasureTheirSignedHodgeVolume

set_option linter.style.haveILetI false in
/-- The original body and the two actual end profiles act on the same native graph. -/
theorem the_same_original_scalar_native_graph_uses_its_actual_two_end_square_cutoffs :
    ExpectedWholeB2334.{u} := by
  classical
  intro K disk ν omega S G M P
  let _ := G.ambientT2
  let _ := G.ambientSecondCountable
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  let _ : BorelSpace P := ⟨rfl⟩
  intro g μ V₂ V₃ H₂ H₃ V₁ H₁ F e Dref tensor hodge readZero readOne Core graph X expand Z A
    height Q E angle hGeom hFrames
  obtain ⟨hCompact, body, ends, _, _, hSmoothEnd, hSmoothBody, _, hBodySupport,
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
  obtain ⟨Cut, δ, hTrace, hZeroRead, _, hCore, hVanish, _, hEstimate⟩ :=
    OriginalScalarNativeGraphSquareCutoffsHaveTheirActualGlobalIMS.the_same_original_scalar_native_graph_square_cutoffs_have_their_actual_global_ims
      S χ Q c hCompact hc.le hSmooth hCover (fun q => hInterval q.val)
      (fun q => hSquare q.val) (fun i j => (hMeas i j).aemeasurable)
      (Eventually.of_forall fun q i j => hDBound i j q) (Eventually.of_forall hOutside)
  exact ⟨hCompact, body, ends, c, Cut, δ, hc, hBodySupport, hEndSupport, hProfile,
    hMeas, hDBound, hOutside, hTrace, hZeroRead, hCore, hVanish, hEstimate⟩

end KnotHolonomy.ProofExecution20261113.OriginalScalarNativeGraphUsesItsActualTwoEndSquareCutoffs
