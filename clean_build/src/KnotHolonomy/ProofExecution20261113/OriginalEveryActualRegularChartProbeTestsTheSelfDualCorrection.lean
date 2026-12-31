import KnotHolonomy.ProofExecution20261113.OriginalScalarActualFullSelfDualGraphHasDenseZeroSlot

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 32000000

open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient KnotHolonomy.ProofExecution20261113 KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.GaugeGeometry
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal NNReal Pointwise Matrix.Norms.Elementwise InnerProductSpace

namespace KnotHolonomy.ProofExecution20261113.OriginalEveryActualRegularChartProbeTestsTheSelfDualCorrection

universe u

-- The probe on the right can be replaced by its average on the left.
-- Both uses of the involution concern the same L² isometry.
private theorem move_average
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (star : H ≃ₗᵢ[ℝ] H) (hinv : ∀ z, star (star z) = z) (f w : H) :
    ⟪f, (1 / 2 : ℝ) • (w + star w)⟫_ℝ =
      ⟪(1 / 2 : ℝ) • (f + star f), w⟫_ℝ := by
  have he : ⟪star f, w⟫_ℝ = ⟪f, star w⟫_ℝ := by
    calc
      _ = ⟪star f, star (star w)⟫_ℝ := by rw [hinv]
      _ = _ := star.inner_map_map f (star w)
  rw [real_inner_smul_right, real_inner_smul_left, inner_add_right, inner_add_left, he]

-- In the test equation the second argument is a specified function,
-- whereas the Hilbert space uses a chosen representative of its class.
private theorem pairing_read
    {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f w : Lp E 2 μ) (v : Ω → E) (hw : (fun q => w q) =ᵐ[μ] v) :
    Integrable (fun q => ⟪f q, v q⟫_ℝ) μ ∧
    (∫ q, ⟪f q, v q⟫_ℝ ∂μ) = ⟪f, w⟫_ℝ := by
  have he : (fun q => ⟪f q, w q⟫_ℝ) =ᵐ[μ] fun q => ⟪f q, v q⟫_ℝ := by
    filter_upwards [hw] with q hq
    exact congrArg (fun t : E => ⟪f q, t⟫_ℝ) hq
  refine ⟨(L2.integrable_inner (𝕜 := ℝ) f w).congr he, ?_⟩
  rw [L2.inner_def]
  exact integral_congr_ae he.symm

private theorem average_class
    {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v w b : Ω → E) (hv : MemLp v 2 μ) (hw : MemLp w 2 μ) (hb : MemLp b 2 μ)
    (h : ∀ q, b q = (1 / 2 : ℝ) • (v q + w q)) :
    hb.toLp b = (1 / 2 : ℝ) • (hv.toLp v + hw.toLp w) := by
  apply Lp.ext
  filter_upwards [hb.coeFn_toLp, hv.coeFn_toLp, hw.coeFn_toLp,
    Lp.coeFn_add (hv.toLp v) (hw.toLp w),
    Lp.coeFn_smul (1 / 2 : ℝ) (hv.toLp v + hw.toLp w)]
    with q hβ hγ hstar hadd hsmul
  change (hv.toLp v + hw.toLp w) q = hv.toLp v q + hw.toLp w q at hadd
  change ((1 / 2 : ℝ) • (hv.toLp v + hw.toLp w)) q =
    (1 / 2 : ℝ) • (hv.toLp v + hw.toLp w) q at hsmul
  exact hβ.trans ((h q).trans (by rw [hsmul, hadd, hγ, hstar]))

private theorem fixed_average_of_signed_read
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (ε : Ω → ℝ) (f g : Lp (EuclideanSpace ℝ (Fin 6)) 2 μ)
    (hg : ∀ᵐ q ∂μ, ∀ i : Fin 6, g q i = ε q * f q (ASDGeometry.complementaryPair i))
    (hf : ∀ᵐ q ∂μ, ∀ i : Fin 6, f q i = ε q * f q (ASDGeometry.complementaryPair i)) :
    (1 / 2 : ℝ) • (f + g) = f := by
  have he : g = f := by
    apply Lp.ext
    filter_upwards [hg, hf] with q hq hq'
    apply PiLp.ext
    intro i
    exact (hq i).trans (hq' i).symm
  rw [he, ← two_smul ℝ, smul_smul, one_div,
    inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_smul]

/-- The chart fixes a single compact probe, its self-dual part and its graph
element before the source or the solution is chosen. -/
theorem every_actual_regular_chart_probe_tests_the_self_dual_correction :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (_hS : S.GeometryConditions),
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
  let V₁ := EuclideanSpace ℝ (Fin 4);
  let H₂ := Lp V₂ 2 μ;
  let H₃ := Lp V₃ 2 μ;
  let H₁ := Lp V₁ 2 μ;
  let F := ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ;
  let ε := fun q : P => if 0 < ASDGeometry.orientationForm G q
    (ASDGeometry.tangentFrame G q) then (1 : ℝ) else -1;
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
  let A := fun x : X => (WithLp.ofLp x.val).2;
  let Z := fun x : X => (WithLp.ofLp x.val).1;
  OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
  let traceRead := fun (β : Core) (q : P) =>
    (WithLp.toLp 2 (fun i : Fin 4 => -(∑ j : Fin 4, readOne β.val q (j,j,i))) : V₁);
  let Tests := fun (f : H₂) (y : H₁) => ∀ β : Core,
    (∫ q, ⟪y q, traceRead β q⟫_ℝ ∂μ) = -(∫ q, ⟪f q, readZero β.val q⟫_ℝ ∂μ);
  ∃ star : H₂ ≃ₗᵢ[ℝ] H₂,
    (∀ x, star (star x) = x) ∧
    (∀ x, ∀ᵐ q ∂μ, ∀ i : Fin 6, star x q i = ε q * x q (ASDGeometry.complementaryPair i)) ∧
    let avg := fun f : H₂ => (1 / 2 : ℝ) • (f + star f);
    ∃ δ : X →L[ℝ] H₁,
      (∀ a : X, ∀ᵐ q ∂μ, ∀ i : Fin 4, δ a q i = -(∑ j : Fin 4, A a q (j,j,i))) ∧
      ∀ (p : P) (a : Model 4 → (Model 4 [⋀^Fin 2]→L[ℝ] ℝ)),
        let chart := extChartAt (𝓡 4) p;
        ContDiff ℝ ∞ a → HasCompactSupport a → tsupport a ⊆ chart.target →
        let j := fun q : P => mfderiv (𝓡 4) 𝓘(ℝ,Model 4) (fun x : P => chart x) q;
        let C := chart.symm '' tsupport a;
        ∃ (γ : F) (β : Core) (x : X),
          (∀ q : P, q ∉ C → γ q = 0) ∧
          CovariantSobolev.SmoothTensor ℝ (tensor γ) ∧
          (∀ q : P, q ∈ chart.source → γ q = (a (chart q)).compContinuousLinearMap (j q)) ∧
          (∀ (z : Model 4), z ∈ chart.target → ∀ (i k : Fin 4),
            γ (chart.symm z)
              ![KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.chartFrame p z i,
                KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.chartFrame p z k] =
              a z ![EuclideanSpace.basisFun (Fin 4) ℝ i, EuclideanSpace.basisFun (Fin 4) ℝ k]) ∧
          (∀ q : P, β.val q = (1 / 2 : ℝ) • (γ q + hodge γ q)) ∧
          (∀ q : P, q ∉ C → β.val q = 0) ∧ x.val = graph β ∧
          Z x = β.property.2.2.2.2.1.toLp (readZero β.val) ∧
          (fun q : P => δ x q) =ᵐ[μ] traceRead β ∧
          IsCompact C ∧ C ⊆ chart.source ∧
          MemLp (readZero γ) 2 μ ∧ MemLp (readOne γ) 2 μ ∧
          ∀ (f : H₂) (y : H₁), Tests f y →
            Integrable (fun q => ⟪y q, traceRead β q⟫_ℝ) μ ∧
            Integrable (fun q => ⟪f q, readZero β.val q⟫_ℝ) μ ∧
            Integrable (fun q => ⟪f q, readZero γ q⟫_ℝ) μ ∧
            Integrable (fun q => ⟪(avg f) q, readZero γ q⟫_ℝ) μ ∧
            (∫ q, ⟪y q, traceRead β q⟫_ℝ ∂μ) = -(∫ q, ⟪f q, readZero β.val q⟫_ℝ ∂μ) ∧
            (∫ q, ⟪y q, traceRead β q⟫_ℝ ∂μ) = -(∫ q, ⟪(avg f) q, readZero γ q⟫_ℝ ∂μ) ∧
            ((∀ᵐ q ∂μ, ∀ i : Fin 6, f q i = ε q * f q (ASDGeometry.complementaryPair i)) →
              (∫ q, ⟪y q, traceRead β q⟫_ℝ ∂μ) = -(∫ q, ⟪f q, readZero γ q⟫_ℝ ∂μ)) := by
  classical
  intro K disk ν omega S hS G M P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  intro g μ V₂ V₃ V₁ H₂ H₃ H₁ F ε e Dref tensor hodge readZero readOne
    Core graph X A Z hFrames traceRead Tests
  obtain ⟨star, hinv, hstar, hhodge, _, _, _, _,
    CTrace, Jplus, δ, hCTrace, _, hJ, hδ, _, _, _, _, _, hprobe⟩ :=
    OriginalScalarActualFullSelfDualGraphHasDenseZeroSlot.the_original_scalar_actual_full_self_dual_graph_has_dense_zero_slot
      S hS hFrames
  have htrace (a : X) :
      ∀ᵐ q ∂μ, ∀ i : Fin 4, δ a q i = -(∑ j : Fin 4, A a q (j,j,i)) := by
    have hr : (fun q : P => δ a q) =ᵐ[μ] fun q => CTrace (A a q) := hδ a
    filter_upwards [hr] with q hq
    intro i
    change δ a q = CTrace (A a q) at hq
    rw [hq, hCTrace]
  refine ⟨star, hinv, hstar, ?_⟩
  intro avg
  refine ⟨δ, htrace, ?_⟩
  intro p a chart ha hs ht j C
  have hc : IsCompact C :=
    hs.image_of_continuousOn ((continuousOn_extChartAt_symm (I := 𝓡 4) p).mono ht)
  have hsub : C ⊆ chart.source := by
    rintro q ⟨z, hz, rfl⟩
    exact chart.map_target (ht hz)
  obtain ⟨γ, β, x, hγzero, hγsmooth, hγpull, hγchart,
    hproject, hβzero, hx, hxJ, hxδ⟩ := hprobe p a ha hs ht
  have hZ : Z x = β.property.2.2.2.2.1.toLp (readZero β.val) :=
    (hJ x).symm.trans hxJ
  have hread : (fun q : P => δ x q) =ᵐ[μ] traceRead β := by
    filter_upwards [hxδ] with q hq
    change δ x q = CTrace (readOne β.val q) at hq
    apply PiLp.ext
    intro i
    exact (congrArg (fun v : V₁ => v i) hq).trans (hCTrace _ i)
  -- The unprojected form has compact support in the regular complement.
  -- This supplies its actual L² class without a new integrability assumption.
  obtain ⟨_, _, _, _, _, _, hγ, hγone⟩ :=
    OriginalScalarRegularCompactFormsHaveTheirActualFirstL2Jets.the_original_scalar_regular_compact_forms_have_their_actual_first_l2_jets
      S hS hFrames C γ hc hγsmooth hγzero
  obtain ⟨hh, hstarγ⟩ := hhodge γ hγ
  have hβread (q : P) :
      readZero β.val q = (1 / 2 : ℝ) • (readZero γ q + readZero (hodge γ) q) := by
    apply PiLp.ext
    intro i
    change β.val q ![e q (ASDGeometry.pairFirst i), e q (ASDGeometry.pairSecond i)] = _
    rw [hproject q]
    rfl
  let w : H₂ := hγ.toLp (readZero γ)
  have hβclass : Z x = avg w := by
    change Z x = (1 / 2 : ℝ) • (hγ.toLp (readZero γ) + star (hγ.toLp (readZero γ)))
    rw [hZ, hstarγ]
    exact average_class (readZero γ) (readZero (hodge γ)) (readZero β.val)
      hγ hh β.property.2.2.2.2.1 hβread
  have hzread : (fun q : P => Z x q) =ᵐ[μ] readZero β.val := by
    rw [hZ]
    exact β.property.2.2.2.2.1.coeFn_toLp
  refine ⟨γ, β, x, hγzero, hγsmooth, hγpull, hγchart, hproject, hβzero, hx,
    hZ, hread, hc, hsub, hγ, hγone, ?_⟩
  intro f y htests
  obtain ⟨hint, _⟩ := pairing_read y (δ x) (traceRead β) hread
  obtain ⟨hb, hbval⟩ := pairing_read f (Z x) (readZero β.val) hzread
  obtain ⟨hg, _⟩ := pairing_read f w (readZero γ) hγ.coeFn_toLp
  obtain ⟨hp, hpval⟩ := pairing_read (avg f) w (readZero γ) hγ.coeFn_toLp
  have htransfer :
      (∫ q, ⟪f q, readZero β.val q⟫_ℝ ∂μ) =
      (∫ q, ⟪(avg f) q, readZero γ q⟫_ℝ ∂μ) := by
    rw [hbval, hpval, hβclass]
    exact move_average star hinv f w
  have he :
      (∫ q, ⟪y q, traceRead β q⟫_ℝ ∂μ) = -(∫ q, ⟪(avg f) q, readZero γ q⟫_ℝ ∂μ) :=
    (htests β).trans (congrArg Neg.neg htransfer)
  refine ⟨hint, hb, hg, hp, htests β, he, ?_⟩
  intro hf
  have hfavg : avg f = f := fixed_average_of_signed_read ε f (star f) (hstar f) hf
  rw [hfavg] at he
  exact he

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (_hS : S.GeometryConditions),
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
  let V₁ := EuclideanSpace ℝ (Fin 4);
  let H₂ := Lp V₂ 2 μ;
  let H₃ := Lp V₃ 2 μ;
  let H₁ := Lp V₁ 2 μ;
  let F := ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ;
  let ε := fun q : P => if 0 < ASDGeometry.orientationForm G q
    (ASDGeometry.tangentFrame G q) then (1 : ℝ) else -1;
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
  let A := fun x : X => (WithLp.ofLp x.val).2;
  let Z := fun x : X => (WithLp.ofLp x.val).1;
  OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
  let traceRead := fun (β : Core) (q : P) =>
    (WithLp.toLp 2 (fun i : Fin 4 => -(∑ j : Fin 4, readOne β.val q (j,j,i))) : V₁);
  let Tests := fun (f : H₂) (y : H₁) => ∀ β : Core,
    (∫ q, ⟪y q, traceRead β q⟫_ℝ ∂μ) = -(∫ q, ⟪f q, readZero β.val q⟫_ℝ ∂μ);
  ∃ star : H₂ ≃ₗᵢ[ℝ] H₂,
    (∀ x, star (star x) = x) ∧
    (∀ x, ∀ᵐ q ∂μ, ∀ i : Fin 6, star x q i = ε q * x q (ASDGeometry.complementaryPair i)) ∧
    let avg := fun f : H₂ => (1 / 2 : ℝ) • (f + star f);
    ∃ δ : X →L[ℝ] H₁,
      (∀ a : X, ∀ᵐ q ∂μ, ∀ i : Fin 4, δ a q i = -(∑ j : Fin 4, A a q (j,j,i))) ∧
      ∀ (p : P) (a : Model 4 → (Model 4 [⋀^Fin 2]→L[ℝ] ℝ)),
        let chart := extChartAt (𝓡 4) p;
        ContDiff ℝ ∞ a → HasCompactSupport a → tsupport a ⊆ chart.target →
        let j := fun q : P => mfderiv (𝓡 4) 𝓘(ℝ,Model 4) (fun x : P => chart x) q;
        let C := chart.symm '' tsupport a;
        ∃ (γ : F) (β : Core) (x : X),
          (∀ q : P, q ∉ C → γ q = 0) ∧
          CovariantSobolev.SmoothTensor ℝ (tensor γ) ∧
          (∀ q : P, q ∈ chart.source → γ q = (a (chart q)).compContinuousLinearMap (j q)) ∧
          (∀ (z : Model 4), z ∈ chart.target → ∀ (i k : Fin 4),
            γ (chart.symm z)
              ![KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.chartFrame p z i,
                KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.chartFrame p z k] =
              a z ![EuclideanSpace.basisFun (Fin 4) ℝ i, EuclideanSpace.basisFun (Fin 4) ℝ k]) ∧
          (∀ q : P, β.val q = (1 / 2 : ℝ) • (γ q + hodge γ q)) ∧
          (∀ q : P, q ∉ C → β.val q = 0) ∧ x.val = graph β ∧
          Z x = β.property.2.2.2.2.1.toLp (readZero β.val) ∧
          (fun q : P => δ x q) =ᵐ[μ] traceRead β ∧
          IsCompact C ∧ C ⊆ chart.source ∧
          MemLp (readZero γ) 2 μ ∧ MemLp (readOne γ) 2 μ ∧
          ∀ (f : H₂) (y : H₁), Tests f y →
            Integrable (fun q => ⟪y q, traceRead β q⟫_ℝ) μ ∧
            Integrable (fun q => ⟪f q, readZero β.val q⟫_ℝ) μ ∧
            Integrable (fun q => ⟪f q, readZero γ q⟫_ℝ) μ ∧
            Integrable (fun q => ⟪(avg f) q, readZero γ q⟫_ℝ) μ ∧
            (∫ q, ⟪y q, traceRead β q⟫_ℝ ∂μ) = -(∫ q, ⟪f q, readZero β.val q⟫_ℝ ∂μ) ∧
            (∫ q, ⟪y q, traceRead β q⟫_ℝ ∂μ) = -(∫ q, ⟪(avg f) q, readZero γ q⟫_ℝ ∂μ) ∧
            ((∀ᵐ q ∂μ, ∀ i : Fin 6, f q i = ε q * f q (ASDGeometry.complementaryPair i)) →
              (∫ q, ⟪y q, traceRead β q⟫_ℝ ∂μ) = -(∫ q, ⟪f q, readZero γ q⟫_ℝ ∂μ)) := every_actual_regular_chart_probe_tests_the_self_dual_correction.{u}

end KnotHolonomy.ProofExecution20261113.OriginalEveryActualRegularChartProbeTestsTheSelfDualCorrection
