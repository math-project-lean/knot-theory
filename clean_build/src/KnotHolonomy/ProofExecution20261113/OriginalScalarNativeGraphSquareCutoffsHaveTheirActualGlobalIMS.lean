import KnotHolonomy.ProofExecution20261113.OriginalScalarNativeGraphLocalCutoffsHaveTheirActualCodifferential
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

namespace KnotHolonomy.ProofExecution20261113.OriginalScalarNativeGraphSquareCutoffsHaveTheirActualGlobalIMS

universe u

set_option linter.unusedVariables false in
def ExpectedWholeB2333 : Prop :=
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
  ∀ (χ : Fin 3 → M → ℝ) (Q : Set M) (c : ℝ),
    let χP := fun (i : Fin 3) (q : P) => χ i q.val;
    let dχ := fun (i : Fin 3) (q : P) (j : Fin 4) => mvfderiv (𝓡 4) (χP i) q (e q j);
    let B := {q : P | q.val ∈ Q};
    IsCompact Q → 0 ≤ c →
    (∀ i : Fin 3, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (χP i)) →
    (∀ i : Fin 3, ∀ s : Completion.Surface disk,
      let C := (S.atlas.charts s).chart;
      ContDiffOn ℝ ∞ (χ i ∘ ASDGeometry.uniformizingMap G ν C)
        (ASDGeometry.uniformizingSource G ν C)) →
    (∀ q : P, ∀ i : Fin 3, 0 ≤ χP i q ∧ χP i q ≤ 1) →
    (∀ q : P, (∑ i : Fin 3, (χP i q) ^ 2) = 1) →
    (∀ i : Fin 3, ∀ j : Fin 4, AEMeasurable (fun q : P => dχ i q j) μ) →
    (∀ᵐ q ∂μ, ∀ (i : Fin 3) (j : Fin 4), |dχ i q j| ≤ c) →
    (∀ᵐ q ∂μ, q ∉ B → χP 0 q = 0 ∧ ∀ (i : Fin 3) (j : Fin 4), dχ i q j = 0) →
    ∃ (Cut : Fin 3 → X →L[ℝ] X) (δ : X →L[ℝ] H₁),
      (∀ x : X, ∀ᵐ q ∂μ, ∀ a : Fin 4, δ x q a = -(∑ j : Fin 4, A x q (j,j,a))) ∧
      (∀ (i : Fin 3) (x : X),
        (fun q : P => Z (Cut i x) q) =ᵐ[μ] fun q => χP i q • Z x q) ∧
      (∀ (i : Fin 3) (x : X), ∀ᵐ q ∂μ, ∀ a : Fin 4 × Fin 4 × Fin 4,
        A (Cut i x) q a = χP i q * A x q a +
          dχ i q a.1 * expand (Z x q) a.2.1 a.2.2) ∧
      (∀ (i : Fin 3) (β : Core) (x : X), x.val = graph β →
        ∃ βcut : Core, (∀ q : P, βcut.val q = χP i q • β.val q) ∧
          (Cut i x).val = graph βcut) ∧
      (∀ (i : Fin 3) (x : X), ∀ᵐ q ∂μ,
        χP i q = 0 → (∀ j : Fin 4, dχ i q j = 0) →
          Z (Cut i x) q = 0 ∧ A (Cut i x) q = 0) ∧
      let error := fun (x : X) (q : P) =>
        ∑ i : Fin 3, ∑ a : Fin 4, (∑ j : Fin 4, dχ i q j * expand (Z x q) j a) ^ 2;
      (∀ x : X, Integrable (error x) μ ∧
        (∑ i : Fin 3, ‖Z (Cut i x)‖ ^ 2) = ‖Z x‖ ^ 2 ∧
        (∑ i : Fin 3, ‖δ (Cut i x)‖ ^ 2) = ‖δ x‖ ^ 2 + ∫ q, error x q ∂μ ∧
        (∫ q, error x q ∂μ) ≤ 24576 * c ^ 2 * (∫ q in B, ‖Z x q‖ ^ 2 ∂μ)) ∧
      ∀ gap : ℝ, 0 < gap →
        (∀ (i : Fin 3) (x : X), i ≠ 0 → gap * ‖Z (Cut i x)‖ ^ 2 ≤ ‖δ (Cut i x)‖ ^ 2) →
        ∀ x : X, gap * ‖Z x‖ ^ 2 ≤ ‖δ x‖ ^ 2 +
          (gap + 24576 * c ^ 2) * (∫ q in B, ‖Z x q‖ ^ 2 ∂μ)


open private l2_scalar_multiplier l2_ordered_pair_derivative_multiplier ordered_pair_expands
  from KnotHolonomy.ProofExecution20261113.OriginalScalarNativeGraphBodyCutoffsHaveTheirActualCodifferential

open private cutoff_hodgeAt cutoff_tensor_smooth cutoff_tensor_first_jet
  from KnotHolonomy.ProofExecution20261113.OriginalScalarBodyCutoffsPreserveTheirActualSelfDualJets

set_option linter.style.haveILetI false in
/-- A bounded smooth scalar multiplier preserves the original closed graph and its core support. -/
private theorem bounded_graph_cutoff :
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
  ∀ (χ : M → ℝ) (c : ℝ),
    let χP := fun q : P => χ q.val;
    let dχ := fun (q : P) (j : Fin 4) => mvfderiv (𝓡 4) χP q (e q j);
    (∀ q : P, 0 ≤ χP q ∧ χP q ≤ 1) →
    ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ χP →
    (∀ s : Completion.Surface disk,
      let chart := (S.atlas.charts s).chart;
      ContDiffOn ℝ ∞ (χ ∘ ASDGeometry.uniformizingMap G ν chart)
        (ASDGeometry.uniformizingSource G ν chart)) →
    0 ≤ c →
    (∀ j : Fin 4, AEMeasurable (fun q => dχ q j) μ) →
    (∀ᵐ q ∂μ, ∀ j : Fin 4, |dχ q j| ≤ c) →
    ∃ Cut : X →L[ℝ] X,
      (∀ (x : X), (fun q : P => (WithLp.ofLp (Cut x).val).1 q) =ᵐ[μ]
        fun q => χP q • (WithLp.ofLp x.val).1 q) ∧
      (∀ (x : X), ∀ᵐ q ∂μ, ∀ i : Fin 4 × Fin 4 × Fin 4,
        (WithLp.ofLp (Cut x).val).2 q i =
          χP q * (WithLp.ofLp x.val).2 q i +
          dχ q i.1 * expand ((WithLp.ofLp x.val).1 q) i.2.1 i.2.2) ∧
      (∀ β : Core, ∀ x : X, x.val = graph β →
        ∃ βcut : Core, (∀ q : P, βcut.val q = χP q • β.val q) ∧
          (Cut x).val = graph βcut) ∧
      (∀ x : X, ∀ᵐ q ∂μ,
        χP q = 0 → (∀ j : Fin 4, dχ q j = 0) →
          (WithLp.ofLp (Cut x).val).1 q = 0 ∧ (WithLp.ofLp (Cut x).val).2 q = 0) := by
  classical
  intro K disk ν omega S G M P
  letI := G.ambientT2
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  intro g μ V₂ V₃ H₂ H₃ F e Dref tensor hodge readZero readOne Core graph X expand
    χ c χP dχ hRange hChiSmooth hCoverSmooth hc hD hDBound
  have hChi : Measurable χP := hChiSmooth.continuous.measurable
  obtain ⟨m₂, hm₂⟩ := l2_scalar_multiplier (V := V₂) hChi
    (fun q => (hRange q).1) (fun q => (hRange q).2)
  obtain ⟨m₃, hm₃⟩ := l2_scalar_multiplier (V := V₃) hChi
    (fun q => (hRange q).1) (fun q => (hRange q).2)
  obtain ⟨md, hmd⟩ := l2_ordered_pair_derivative_multiplier dχ c hc hD hDBound
  let Y := WithLp 2 (H₂ × H₃)
  let unpack : Y ≃L[ℝ] H₂ × H₃ := WithLp.prodContinuousLinearEquiv 2 ℝ H₂ H₃
  let first : Y →L[ℝ] H₂ := (ContinuousLinearMap.fst ℝ H₂ H₃).comp unpack.toContinuousLinearMap
  let second : Y →L[ℝ] H₃ := (ContinuousLinearMap.snd ℝ H₂ H₃).comp unpack.toContinuousLinearMap
  let rawCut : Y →L[ℝ] Y := unpack.symm.toContinuousLinearMap.comp
    ((m₂.comp first).prod (m₃.comp second + md.comp first))
  have hRawZero (y : Y) : (fun q => (WithLp.ofLp (rawCut y)).1 q) =ᵐ[μ]
      fun q => χP q • (WithLp.ofLp y).1 q := hm₂ (first y)
  have hRawOne (y : Y) : ∀ᵐ q ∂μ, ∀ i : Fin 4 × Fin 4 × Fin 4,
      (WithLp.ofLp (rawCut y)).2 q i = χP q * (WithLp.ofLp y).2 q i +
        dχ q i.1 * expand ((WithLp.ofLp y).1 q) i.2.1 i.2.2 := by
    filter_upwards [hm₃ (second y), hmd (first y), Lp.coeFn_add (m₃ (second y)) (md (first y))]
      with q hscalar hcross hadd
    intro i
    change (m₃ (second y) + md (first y)) q i = _
    change (m₃ (second y) + md (first y)) q = m₃ (second y) q + md (first y) q at hadd
    rw [hadd, hscalar, hcross]
    rfl
  have hExpand (β : F) (q : P) (i j : Fin 4) :
      expand (readZero β q) i j = β q ![e q i,e q j] :=
    (ordered_pair_expands (β q) (e q) i j).symm
  have hGraph (β : Core) : ∃ βcut : Core,
      (∀ q : P, βcut.val q = χP q • β.val q) ∧ rawCut (graph β) = graph βcut := by
    let βraw : F := fun q => χP q • β.val q
    have hSelf (q : P) : hodge βraw q = βraw q := by
      change ASDGeometry.hodgeAt G g q (χP q • β.val q) = χP q • β.val q
      rw [cutoff_hodgeAt G g q]
      exact congrArg (χP q • ·) (β.property.1 q)
    have hTensor : tensor βraw = (fun q => χP q • tensor β.val q) := rfl
    have hSmooth : CovariantSobolev.SmoothTensor ℝ (tensor βraw) := by
      rw [hTensor]
      exact cutoff_tensor_smooth (tensor β.val) β.property.2.1 χP hChiSmooth
    have hCutSupport : ∃ Q : Set M, IsCompact Q ∧ ∀ q : P, q.val ∉ Q → βraw q = 0 := by
      obtain ⟨Q, hCompact, hSupport⟩ := β.property.2.2.1
      refine ⟨Q, hCompact, ?_⟩
      intro q hq
      change χP q • β.val q = 0
      rw [hSupport q hq, smul_zero]
    have hOrb : ∀ s : Completion.Surface disk,
        let chart := (S.atlas.charts s).chart
        let U := ASDGeometry.uniformizingSource G ν chart
        ∃ lift : Model 4 → (Model 4 [⋀^Fin 2]→L[ℝ] ℝ),
          ContDiffOn ℝ ∞ lift U ∧
          (∀ z : ASDAdjoint.OffAxisSource ν chart, ∀ v : Fin 2 → Model 4,
            lift z.val v = βraw (ASDAdjoint.coverPoint ν chart z)
              (fun i => ASDAdjoint.coverTangent ν chart z (v i))) ∧
          ∀ (a : ℤ) (z : Model 4), z ∈ U → ∀ v : Fin 2 → Model 4,
            lift (ASDAdjoint.deckCoordinates ν a z)
              (fun i => fderiv ℝ (ASDAdjoint.deckCoordinates ν a) z (v i)) = lift z v := by
      intro s chart U
      obtain ⟨B, hBs, hBo, hBd⟩ := β.property.2.2.2.1 s
      let scale : Model 4 → ℝ := χ ∘ ASDGeometry.uniformizingMap G ν chart
      refine ⟨fun z => scale z • B z, (hCoverSmooth s).smul hBs, ?_, ?_⟩
      · intro z v
        simp only [ContinuousAlternatingMap.smul_apply, hBo z v]
        rfl
      · intro a z hz v
        have hs : scale (ASDAdjoint.deckCoordinates ν a z) = scale z :=
          congrArg χ ((S.atlas.charts s).deck_base a z hz)
        simp only [ContinuousAlternatingMap.smul_apply, hs, hBd a z hz v]
    have hLeibniz (q : P) (a b d : Fin 4) :
        readOne βraw q (a,b,d) = χP q * readOne β.val q (a,b,d) +
          dχ q a * β.val q ![e q b,e q d] := by
      have hJet := cutoff_tensor_first_jet g (tensor β.val) β.property.2.1
        χP hChiSmooth q ![e q a, e q b, e q d]
      have ht : (fun i : Fin 2 =>
          (![e q a, e q b, e q d] : Fin 3 → TangentSpace (𝓡 4) q) i.succ)
          = ![e q b, e q d] := by
        funext i
        fin_cases i <;> rfl
      rw [ht, ← hTensor] at hJet
      exact hJet
    have hZeroRead : (fun q => (WithLp.ofLp (rawCut (graph β))).1 q) =ᵐ[μ] readZero βraw := by
      filter_upwards [hRawZero (graph β), β.property.2.2.2.2.1.coeFn_toLp] with q hq hOld
      change (WithLp.ofLp (graph β)).1 q = readZero β.val q at hOld
      rw [hq, hOld]
      apply PiLp.ext
      intro i
      rfl
    have hOneRead : (fun q => (WithLp.ofLp (rawCut (graph β))).2 q) =ᵐ[μ] readOne βraw := by
      filter_upwards
        [hRawOne (graph β), β.property.2.2.2.2.1.coeFn_toLp, β.property.2.2.2.2.2.coeFn_toLp]
        with q hq hOldZero hOldOne
      change (WithLp.ofLp (graph β)).1 q = readZero β.val q at hOldZero
      change (WithLp.ofLp (graph β)).2 q = readOne β.val q at hOldOne
      apply PiLp.ext
      intro i
      obtain ⟨a, b, d⟩ := i
      rw [hq, hOldZero, hOldOne, hExpand]
      exact (hLeibniz q a b d).symm
    have hMemZero : MemLp (readZero βraw) 2 μ :=
      MemLp.ae_eq hZeroRead (Lp.memLp (WithLp.ofLp (rawCut (graph β))).1)
    have hMemOne : MemLp (readOne βraw) 2 μ :=
      MemLp.ae_eq hOneRead (Lp.memLp (WithLp.ofLp (rawCut (graph β))).2)
    let βcut : Core := ⟨βraw, hSelf, hSmooth, hCutSupport, hOrb, hMemZero, hMemOne⟩
    refine ⟨βcut, fun _ => rfl, WithLp.ofLp_injective 2 ?_⟩
    exact Prod.ext (Lp.ext (hZeroRead.trans hMemZero.coeFn_toLp.symm))
      (Lp.ext (hOneRead.trans hMemOne.coeFn_toLp.symm))
  have hPreserve (x : X) : rawCut x.val ∈ X := by
    have hSpan : Submodule.span ℝ (range graph) ≤ X.comap rawCut.toLinearMap := by
      apply Submodule.span_le.mpr
      rintro _ ⟨β, rfl⟩
      obtain ⟨βcut, _, heq⟩ := hGraph β
      change rawCut (graph β) ∈ X
      rw [heq]
      exact subset_closure (Submodule.subset_span ⟨βcut, rfl⟩)
    have hClosed : IsClosed {y : Y | rawCut y ∈ X} :=
      (Submodule.isClosed_topologicalClosure _).preimage rawCut.continuous
    exact closure_minimal hSpan hClosed x.property
  let Cut : X →L[ℝ] X := (rawCut.comp X.subtypeL).codRestrict X hPreserve
  refine ⟨Cut, fun x => hRawZero x.val, fun x => hRawOne x.val, ?_, ?_⟩
  · intro β x hx
    obtain ⟨βcut, hPoint, hEq⟩ := hGraph β
    refine ⟨βcut, hPoint, ?_⟩
    change rawCut x.val = graph βcut
    rw [hx, hEq]
  · intro x
    filter_upwards [hRawZero x.val, hRawOne x.val] with q hZero hOne
    intro hχ hd
    change (WithLp.ofLp (rawCut x.val)).1 q = 0 ∧ (WithLp.ofLp (rawCut x.val)).2 q = 0
    constructor
    · rw [hZero, hχ, zero_smul]
    · apply PiLp.ext
      intro i
      change (WithLp.ofLp (rawCut x.val)).2 q i = 0
      simpa only [hχ, hd i.1, zero_mul, add_zero] using hOne i

open private lp_norm_sq_integrable signed_pair_expansion_abs_le from
  KnotHolonomy.ProofExecution20261113.OriginalScalarNativeGraphCutoffEnergyUsesItsActualTrace

private theorem square_partition_derivative {P : Type*} [TopologicalSpace P]
    [ChartedSpace (Model 4) P] [IsManifold (𝓡 4) ∞ P]
    (χ : Fin 3 → P → ℝ)
    (hSmooth : ∀ i, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (χ i))
    (hSum : ∀ q, (∑ i : Fin 3, (χ i q) ^ 2) = 1)
    (q : P) (v : TangentSpace (𝓡 4) q) :
    (∑ i : Fin 3, χ i q * mvfderiv (𝓡 4) (χ i) q v) = 0 := by
  have hDiff (i : Fin 3) : MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℝ) (χ i) q :=
    (hSmooth i).mdifferentiableAt (by simp)
  have hProd (i : Fin 3) : MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℝ) (χ i * χ i) q :=
    (hDiff i).mul (hDiff i)
  have hOne : χ 0 * χ 0 + χ 1 * χ 1 + χ 2 * χ 2 = (fun _ : P => (1 : ℝ)) := by
    funext y
    change χ 0 y * χ 0 y + χ 1 y * χ 1 y + χ 2 y * χ 2 y = 1
    simpa only [Fin.sum_univ_three, pow_two] using hSum y
  have hDerivative := congrArg (fun f : P → ℝ => mvfderiv (𝓡 4) f q v) hOne
  rw [mvfderiv_add ((hProd 0).add (hProd 1)) (hProd 2), mvfderiv_add (hProd 0) (hProd 1),
    mvfderiv_mul (hDiff 0) (hDiff 0), mvfderiv_mul (hDiff 1) (hDiff 1),
    mvfderiv_mul (hDiff 2) (hDiff 2), mvfderiv_const] at hDerivative
  simp only [add_apply, smul_apply, smul_eq_mul,
    zero_apply] at hDerivative
  rw [Fin.sum_univ_three]
  linarith only [hDerivative]

private theorem finite_ims_rows
    (χ : Fin 3 → ℝ) (v : Fin 4 → ℝ) (r : Fin 3 → Fin 4 → ℝ)
    (hPart : (∑ i : Fin 3, (χ i) ^ 2) = 1)
    (hCross : ∀ a : Fin 4, (∑ i : Fin 3, χ i * r i a) = 0) :
    (∑ i : Fin 3, ∑ a : Fin 4, (χ i * v a - r i a) ^ 2) =
      (∑ a : Fin 4, (v a) ^ 2) + ∑ i : Fin 3, ∑ a : Fin 4, (r i a) ^ 2 := by
  have hEach (a : Fin 4) :
      (∑ i : Fin 3, (χ i * v a - r i a) ^ 2) = (v a) ^ 2 + ∑ i : Fin 3, (r i a) ^ 2 := by
    have hExpand :
        (∑ i : Fin 3, (χ i * v a - r i a) ^ 2) =
          (∑ i : Fin 3, (χ i) ^ 2) * (v a) ^ 2 - 2 * v a * (∑ i : Fin 3, χ i * r i a) +
            ∑ i : Fin 3, (r i a) ^ 2 := by
      simp only [Fin.sum_univ_three]
      ring
    rw [hExpand, hPart, hCross, one_mul, mul_zero, sub_zero]
  calc
    _ = ∑ a : Fin 4, ∑ i : Fin 3, (χ i * v a - r i a) ^ 2 := Finset.sum_comm
    _ = ∑ a : Fin 4, ((v a) ^ 2 + ∑ i : Fin 3, (r i a) ^ 2) :=
      Finset.sum_congr rfl fun a _ => hEach a
    _ = _ := by
      rw [Finset.sum_add_distrib]
      exact congrArg (fun z : ℝ => (∑ a : Fin 4, (v a) ^ 2) + z) Finset.sum_comm

private theorem cutoff_trace_commutator_sq_bound
    (d : Fin 3 → Fin 4 → ℝ) (v : EuclideanSpace ℝ (Fin 6))
    (a : Fin 4 → Fin 4 → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (hd : ∀ i j, |d i j| ≤ c) (ha : ∀ j k, |a j k| ≤ 6 * ‖v‖) :
    (∑ i : Fin 3, ∑ k : Fin 4, (∑ j : Fin 4, d i j * a j k) ^ 2) ≤
      24576 * c ^ 2 * ‖v‖ ^ 2 := by
  have hr (i : Fin 3) (k : Fin 4) : |∑ j : Fin 4, d i j * a j k| ≤ 24 * c * ‖v‖ := by
    calc
      _ ≤ ∑ j : Fin 4, |d i j * a j k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin 4, c * (6 * ‖v‖) := by
        apply Finset.sum_le_sum
        intro j _
        rw [abs_mul]
        exact mul_le_mul (hd i j) (ha j k) (abs_nonneg _) hc
      _ = _ := by simp [nsmul_eq_mul]; ring
  have hsq (i : Fin 3) (k : Fin 4) :
      (∑ j : Fin 4, d i j * a j k) ^ 2 ≤ (24 * c * ‖v‖) ^ 2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr (hr i k)
  calc
    _ ≤ ∑ _i : Fin 3, ∑ _k : Fin 4, (24 * c * ‖v‖) ^ 2 :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => hsq i k
    _ = 6912 * c ^ 2 * ‖v‖ ^ 2 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
      ring
    _ ≤ _ := by gcongr; norm_num

/-- A square partition on the same physical scalar graph has its exact IMS identity. -/
theorem the_same_original_scalar_native_graph_square_cutoffs_have_their_actual_global_ims :
    ExpectedWholeB2333.{u} := by
  classical
  intro K disk ν omega S G M P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  let _ : BorelSpace P := ⟨rfl⟩
  intro g μ V₂ V₃ H₂ H₃ V₁ H₁ F e Dref tensor hodge readZero readOne Core graph X expand Z A
    χ Q c χP dχ B hQ hc hSmooth hCover hRange hPartition hD hDBound hOutside
  have hCutoff (i : Fin 3) :=
    bounded_graph_cutoff S (χ i) c (fun q => hRange q i) (hSmooth i) (hCover i)
      hc (hD i) (hDBound.mono fun _ hq j => hq i j)
  choose Cut hZero hOne hCore hVanish using hCutoff
  obtain ⟨δ, hTrace, hNorm, _⟩ :=
    OriginalScalarNativeGraphCutoffEnergyUsesItsActualTrace.the_same_original_scalar_native_graph_cutoff_energy_uses_its_actual_trace S
  let r (x : X) (q : P) (i : Fin 3) (a : Fin 4) :=
    ∑ j : Fin 4, dχ i q j * expand (Z x q) j a
  let error (x : X) (q : P) := ∑ i : Fin 3, ∑ a : Fin 4, (r x q i a) ^ 2
  have hPartDerivative (q : P) (j : Fin 4) :
      (∑ i : Fin 3, χP i q * dχ i q j) = 0 :=
    square_partition_derivative χP hSmooth hPartition q (e q j)
  have hCross (x : X) (q : P) (a : Fin 4) :
      (∑ i : Fin 3, χP i q * r x q i a) = 0 := by
    calc
      _ = ∑ i : Fin 3, ∑ j : Fin 4, (χP i q * dχ i q j) * expand (Z x q) j a := by
        apply Finset.sum_congr rfl
        intro i _
        unfold r
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => (mul_assoc _ _ _).symm
      _ = ∑ j : Fin 4, ∑ i : Fin 3, (χP i q * dχ i q j) * expand (Z x q) j a :=
        Finset.sum_comm
      _ = ∑ j : Fin 4, (∑ i : Fin 3, χP i q * dχ i q j) * expand (Z x q) j a :=
        Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm
      _ = _ := by simp only [hPartDerivative, zero_mul, Finset.sum_const_zero]
  have hDeltaRow (i : Fin 3) (x : X) :
      ∀ᵐ q ∂μ, ∀ a : Fin 4, δ (Cut i x) q a = χP i q * δ x q a - r x q i a := by
    filter_upwards [hTrace (Cut i x), hTrace x, hOne i x] with q hCut hOriginal hJet
    intro a
    rw [hCut a, hOriginal a]
    have hsum : (∑ j : Fin 4, A (Cut i x) q (j,j,a)) =
        ∑ j : Fin 4, (χP i q * A x q (j,j,a) + dχ i q j * expand (Z x q) j a) :=
      Finset.sum_congr rfl fun j _ => hJet (j,j,a)
    rw [hsum, Finset.sum_add_distrib, ← Finset.mul_sum]
    unfold r
    ring
  have hMassPoint (x : X) : ∀ᵐ q ∂μ, (∑ i : Fin 3, ‖Z (Cut i x) q‖ ^ 2) = ‖Z x q‖ ^ 2 := by
    have hAll : ∀ᵐ q ∂μ, ∀ i : Fin 3, Z (Cut i x) q = χP i q • Z x q :=
      Filter.eventually_all.mpr fun i => hZero i x
    filter_upwards [hAll] with q hq
    calc
      _ = ∑ i : Fin 3, (χP i q) ^ 2 * ‖Z x q‖ ^ 2 := by
        apply Finset.sum_congr rfl
        intro i _
        rw [hq i, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      _ = _ := by rw [← Finset.sum_mul, hPartition q, one_mul]
  have hDeltaPoint (x : X) : ∀ᵐ q ∂μ,
      (∑ i : Fin 3, ‖δ (Cut i x) q‖ ^ 2) = ‖δ x q‖ ^ 2 + error x q := by
    have hAll : ∀ᵐ q ∂μ, ∀ i : Fin 3, ∀ a : Fin 4,
        δ (Cut i x) q a = χP i q * δ x q a - r x q i a :=
      Filter.eventually_all.mpr fun i => hDeltaRow i x
    filter_upwards [hAll] with q hq
    simp only [EuclideanSpace.real_norm_sq_eq]
    calc
      _ = ∑ i : Fin 3, ∑ a : Fin 4, (χP i q * δ x q a - r x q i a) ^ 2 := by
        apply Finset.sum_congr rfl
        intro i _
        exact Finset.sum_congr rfl fun a _ => congrArg (fun t : ℝ => t ^ 2) (hq i a)
      _ = _ := finite_ims_rows (fun i => χP i q) (δ x q) (r x q) (hPartition q) (hCross x q)
  have hErrorAE (x : X) : AEMeasurable (error x) μ := by
    have hExp (j a : Fin 4) : AEMeasurable (fun q : P => expand (Z x q) j a) μ := by
      apply Finset.aemeasurable_fun_sum
      intro k _
      exact aemeasurable_const.mul ((PiLp.continuous_apply 2 (fun _ : Fin 6 => ℝ) k).measurable.comp_aemeasurable
        (Lp.aestronglyMeasurable (Z x)).aemeasurable)
    have hR (i : Fin 3) (a : Fin 4) : AEMeasurable (fun q => r x q i a) μ := by
      apply Finset.aemeasurable_fun_sum
      intro j _
      exact (hD i j).mul (hExp j a)
    apply Finset.aemeasurable_fun_sum
    intro i _
    apply Finset.aemeasurable_fun_sum
    intro a _
    exact (hR i a).pow_const 2
  have hErrorNonneg (x : X) (q : P) : 0 ≤ error x q :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun a _ => sq_nonneg (r x q i a)
  have hBound (x : X) : ∀ᵐ q ∂μ, error x q ≤ 24576 * c ^ 2 * ‖Z x q‖ ^ 2 := by
    filter_upwards [hDBound] with q hq
    exact cutoff_trace_commutator_sq_bound (fun i j => dχ i q j) (Z x q)
      (expand (Z x q)) c hc hq (signed_pair_expansion_abs_le (Z x q))
  have hErrInt (x : X) : Integrable (error x) μ := by
    apply ((lp_norm_sq_integrable (Z x)).const_mul (24576 * c ^ 2)).mono'
      (hErrorAE x).aestronglyMeasurable
    filter_upwards [hBound x] with q hq
    change error x q ≤ 24576 * c ^ 2 * ‖Z x q‖ ^ 2 at hq
    rw [Real.norm_eq_abs, abs_of_nonneg (hErrorNonneg x q)]
    exact hq
  have hOffError (x : X) : ∀ᵐ q ∂μ, q ∉ B → error x q = 0 := by
    filter_upwards [hOutside] with q hq hNot
    simp only [error, r, (hq hNot).2, zero_mul, Finset.sum_const_zero,
      zero_pow (by norm_num : (2 : ℕ) ≠ 0)]
  have hVal : Continuous (Subtype.val : P → M) := continuous_subtype_val
  have hClosedB : IsClosed B := hQ.isClosed.preimage hVal
  have hB : MeasurableSet B := hClosedB.measurableSet
  have hErrorIntegral (x : X) :
      (∫ q, error x q ∂μ) ≤ 24576 * c ^ 2 * (∫ q in B, ‖Z x q‖ ^ 2 ∂μ) := by
    calc
      (∫ q, error x q ∂μ) = ∫ q in B, error x q ∂μ :=
        (setIntegral_eq_integral_of_ae_compl_eq_zero (hOffError x)).symm
      _ ≤ ∫ q in B, 24576 * c ^ 2 * ‖Z x q‖ ^ 2 ∂μ :=
        integral_mono_ae (hErrInt x).restrict ((lp_norm_sq_integrable (Z x)).const_mul _).restrict
          ((ae_restrict_iff' hB).2 ((hBound x).mono fun _ hq _ => hq))
      _ = _ := integral_const_mul _ _

  have hMass (x : X) : (∑ i : Fin 3, ‖Z (Cut i x)‖ ^ 2) = ‖Z x‖ ^ 2 := by
    calc
      _ = ∑ i : Fin 3, ∫ q, ‖Z (Cut i x) q‖ ^ 2 ∂μ :=
        Finset.sum_congr rfl fun i _ => (hNorm (Cut i x)).1.symm
      _ = ∫ q, ∑ i : Fin 3, ‖Z (Cut i x) q‖ ^ 2 ∂μ :=
        (integral_finsetSum _ fun i _ => lp_norm_sq_integrable (Z (Cut i x))).symm
      _ = ∫ q, ‖Z x q‖ ^ 2 ∂μ := integral_congr_ae (hMassPoint x)
      _ = _ := (hNorm x).1
  have hDeltaEnergy (x : X) :
      (∑ i : Fin 3, ‖δ (Cut i x)‖ ^ 2) = ‖δ x‖ ^ 2 + ∫ q, error x q ∂μ := by
    calc
      _ = ∑ i : Fin 3, ∫ q, ‖δ (Cut i x) q‖ ^ 2 ∂μ :=
        Finset.sum_congr rfl fun i _ => (hNorm (Cut i x)).2.2.symm
      _ = ∫ q, ∑ i : Fin 3, ‖δ (Cut i x) q‖ ^ 2 ∂μ :=
        (integral_finsetSum _ fun i _ => lp_norm_sq_integrable (δ (Cut i x))).symm
      _ = ∫ q, (‖δ x q‖ ^ 2 + error x q) ∂μ := integral_congr_ae (hDeltaPoint x)
      _ = _ := by rw [integral_add (lp_norm_sq_integrable (δ x)) (hErrInt x), (hNorm x).2.2]
  have hBodyMass (x : X) : ‖Z (Cut 0 x)‖ ^ 2 ≤ ∫ q in B, ‖Z x q‖ ^ 2 ∂μ := by
    have hOff : ∀ᵐ q ∂μ, q ∉ B → ‖Z (Cut 0 x) q‖ ^ 2 = 0 := by
      filter_upwards [hZero 0 x, hOutside] with q hz hq hNot
      have hZeroRow : Z (Cut 0 x) q = 0 := by rw [show Z (Cut 0 x) q = χP 0 q • Z x q from hz,
        (hq hNot).1, zero_smul]
      rw [hZeroRow, norm_zero, zero_pow (by norm_num)]
    have hPoint : ∀ᵐ q ∂μ, ‖Z (Cut 0 x) q‖ ^ 2 ≤ ‖Z x q‖ ^ 2 := by
      filter_upwards [hZero 0 x] with q hz
      rw [show Z (Cut 0 x) q = χP 0 q • Z x q from hz, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (hRange q 0).1]
      apply (sq_le_sq₀ (mul_nonneg (hRange q 0).1 (norm_nonneg _)) (norm_nonneg _)).mpr
      exact mul_le_of_le_one_left (norm_nonneg _) (hRange q 0).2
    calc
      _ = ∫ q, ‖Z (Cut 0 x) q‖ ^ 2 ∂μ := (hNorm (Cut 0 x)).1.symm
      _ = ∫ q in B, ‖Z (Cut 0 x) q‖ ^ 2 ∂μ := (setIntegral_eq_integral_of_ae_compl_eq_zero hOff).symm
      _ ≤ _ := integral_mono_ae (lp_norm_sq_integrable (Z (Cut 0 x))).restrict
        (lp_norm_sq_integrable (Z x)).restrict ((ae_restrict_iff' hB).2 (hPoint.mono fun _ hq _ => hq))
  refine ⟨Cut, δ, hTrace, hZero, hOne, hCore, hVanish,
    fun x => ⟨hErrInt x, hMass x, hDeltaEnergy x, hErrorIntegral x⟩, ?_⟩
  intro gap hGap hTail x
  have hTailSum :
      gap * (∑ i : Fin 3, ‖Z (Cut i x)‖ ^ 2) ≤
        gap * ‖Z (Cut 0 x)‖ ^ 2 + ∑ i : Fin 3, ‖δ (Cut i x)‖ ^ 2 := by
    rw [Fin.sum_univ_three, Fin.sum_univ_three]
    have hOneTail := hTail 1 x (by decide)
    have hTwoTail := hTail 2 x (by decide)
    linarith only [hOneTail, hTwoTail, sq_nonneg ‖δ (Cut 0 x)‖]
  rw [hMass x, hDeltaEnergy x] at hTailSum
  have hBody := mul_le_mul_of_nonneg_left (hBodyMass x) hGap.le
  calc
    _ ≤ gap * ‖Z (Cut 0 x)‖ ^ 2 + (‖δ x‖ ^ 2 + ∫ q, error x q ∂μ) := hTailSum
    _ ≤ _ := by linarith only [hBody, hErrorIntegral x]

end KnotHolonomy.ProofExecution20261113.OriginalScalarNativeGraphSquareCutoffsHaveTheirActualGlobalIMS
