import KnotHolonomy.ProofExecution20261113.OriginalScalarNativeGraphBodyCutoffsHaveTheirActualCodifferential
import KnotHolonomy.ProofExecution20261113.OriginalScalarBodyCutoffsPreserveTheirActualSelfDualJets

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

namespace KnotHolonomy.ProofExecution20261113.OriginalScalarNativeGraphLocalCutoffsHaveTheirActualCodifferential

universe u

def ExpectedWholeB2312 : Prop :=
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
  let δ := fun (x : X) (q : P) (i : Fin 4) =>
    -(∑ j : Fin 4, (WithLp.ofLp x.val).2 q (j,j,i));
  ∀ (χ : M → ℝ) (Q : Set M) (c : ℝ),
    let χP := fun q : P => χ q.val;
    let dχ := fun (q : P) (j : Fin 4) => mvfderiv (𝓡 4) χP q (e q j);
    IsCompact Q →
    (∀ q : P, q.val ∉ Q → χP q = 0) →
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
      (∀ (x : X), ∀ᵐ q ∂μ, ∀ i : Fin 4,
        δ (Cut x) q i = χP q * δ x q i -
          ∑ j : Fin 4, dχ q j * expand ((WithLp.ofLp x.val).1 q) j i) ∧
      (∀ β : Core, ∀ x : X, x.val = graph β →
        ∃ βcut : Core, (∀ q : P, βcut.val q = χP q • β.val q) ∧
          (Cut x).val = graph βcut) ∧
      (∀ x : X, ∀ᵐ q ∂μ,
        χP q = 0 → (∀ j : Fin 4, dχ q j = 0) →
          (WithLp.ofLp (Cut x).val).1 q = 0 ∧ (WithLp.ofLp (Cut x).val).2 q = 0) ∧
      (∀ x : X, ∀ᵐ q ∂μ,
        χP q = 1 → (∀ j : Fin 4, dχ q j = 0) →
          (WithLp.ofLp (Cut x).val).1 q = (WithLp.ofLp x.val).1 q ∧
          (WithLp.ofLp (Cut x).val).2 q = (WithLp.ofLp x.val).2 q)


open private l2_scalar_multiplier l2_ordered_pair_derivative_multiplier ordered_pair_expands
  from KnotHolonomy.ProofExecution20261113.OriginalScalarNativeGraphBodyCutoffsHaveTheirActualCodifferential

open private cutoff_hodgeAt cutoff_tensor_smooth cutoff_tensor_first_jet
  from KnotHolonomy.ProofExecution20261113.OriginalScalarBodyCutoffsPreserveTheirActualSelfDualJets

set_option linter.style.haveILetI false in
/-- The actual compact scalar multiplier on the closed self-dual first-jet graph,
with its physical jet and codifferential formulas and its zero and unit loci. -/
theorem the_same_original_scalar_native_graph_local_cutoffs_have_their_actual_codifferential :
    ExpectedWholeB2312.{u} := by
  classical
  intro K disk ν omega S G M P
  letI := G.ambientT2
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  intro g μ V₂ V₃ H₂ H₃ F e Dref tensor hodge readZero readOne Core graph X expand δ
    χ Q c χP dχ hCompact hSupport hRange hChiSmooth hCoverSmooth hc hD hDBound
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
    have hCutSupport (q : P) (hq : q.val ∉ Q) : βraw q = 0 := by
      change χP q • β.val q = 0
      rw [hSupport q hq, zero_smul]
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
    let βcut : Core := ⟨βraw, hSelf, hSmooth, ⟨Q, hCompact, hCutSupport⟩, hOrb, hMemZero, hMemOne⟩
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
  refine ⟨Cut, fun x => hRawZero x.val, fun x => hRawOne x.val, ?_, ?_, ?_, ?_⟩
  · intro x
    filter_upwards [hRawOne x.val] with q hq
    intro i
    unfold δ
    change -(∑ j : Fin 4, (WithLp.ofLp (rawCut x.val)).2 q (j,j,i)) = _
    have hsum : (∑ j : Fin 4, (WithLp.ofLp (rawCut x.val)).2 q (j,j,i)) =
        ∑ j : Fin 4, (χP q * (WithLp.ofLp x.val).2 q (j,j,i) +
          dχ q j * expand ((WithLp.ofLp x.val).1 q) j i) :=
      Finset.sum_congr rfl fun j _ => hq (j,j,i)
    rw [hsum, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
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
  · intro x
    filter_upwards [hRawZero x.val, hRawOne x.val] with q hZero hOne
    intro hχ hd
    change (WithLp.ofLp (rawCut x.val)).1 q = (WithLp.ofLp x.val).1 q ∧
      (WithLp.ofLp (rawCut x.val)).2 q = (WithLp.ofLp x.val).2 q
    constructor
    · rw [hZero, hχ, one_smul]
    · apply PiLp.ext
      intro i
      simpa only [hχ, hd i.1, one_mul, zero_mul, add_zero] using hOne i

end KnotHolonomy.ProofExecution20261113.OriginalScalarNativeGraphLocalCutoffsHaveTheirActualCodifferential
