import KnotHolonomy.ProofExecution20261113.OriginalScalarNativeGraphLocalCutoffsHaveTheirActualCodifferential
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

namespace KnotHolonomy.ProofExecution20261113.OriginalScalarNativeGraphHasItsActualFiniteLocalCutoffs

universe u

def ExpectedWholeB2316 : Prop :=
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
  S.GeometryConditions →
  OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
  ∀ (T : ℝ) (Bbody : Set M) (W : Bbody → Set M),
    IsCompact Bbody →
    (∀ y : Bbody, IsOpen (W y) ∧ y.val ∈ W y ∧ W y ⊆ originalCompletionCompactBody disk T) →
    ∃ (I : Finset Bbody) (O Q : I → Set M)
      (χ : I → M → ℝ) (c : I → ℝ) (Cut : I → X →L[ℝ] X),
      (∀ y ∈ Bbody, ∃ i : I, y ∈ O i) ∧
      ∀ i : I,
        let χP := fun q : P => χ i q.val;
        let dχ := fun (q : P) (j : Fin 4) => mvfderiv (𝓡 4) χP q (e q j);
        IsOpen (O i) ∧ i.val.val ∈ O i ∧ O i ⊆ Q i ∧ IsCompact (Q i) ∧ Q i ⊆ W i.val ∧
        (∀ q : M, 0 ≤ χ i q ∧ χ i q ≤ 1) ∧
        EqOn (χ i) (fun _ => 1) (O i) ∧
        (∀ q : M, q ∉ Q i → χ i q = 0) ∧
        (∀ s : Completion.Surface disk,
          let chart := (S.atlas.charts s).chart;
          ContDiffOn ℝ ∞ (χ i ∘ ASDGeometry.uniformizingMap G ν chart)
            (ASDGeometry.uniformizingSource G ν chart)) ∧
        0 < c i ∧
        (∀ j : Fin 4, Measurable (fun q => dχ q j)) ∧
        (∀ q : P, ∀ j : Fin 4, |dχ q j| ≤ c i) ∧
        (∀ x : X, (fun q : P => (WithLp.ofLp (Cut i x).val).1 q) =ᵐ[μ]
          fun q => χP q • (WithLp.ofLp x.val).1 q) ∧
        (∀ x : X, ∀ᵐ q ∂μ, ∀ a : Fin 4 × Fin 4 × Fin 4,
          (WithLp.ofLp (Cut i x).val).2 q a =
            χP q * (WithLp.ofLp x.val).2 q a +
            dχ q a.1 * expand ((WithLp.ofLp x.val).1 q) a.2.1 a.2.2) ∧
        (∀ x : X, ∀ᵐ q ∂μ, ∀ a : Fin 4,
          δ (Cut i x) q a = χP q * δ x q a -
            ∑ j : Fin 4, dχ q j * expand ((WithLp.ofLp x.val).1 q) j a) ∧
        (∀ β : Core, ∀ x : X, x.val = graph β →
          ∃ βcut : Core, (∀ q : P, βcut.val q = χP q • β.val q) ∧
            (Cut i x).val = graph βcut) ∧
        (∀ x : X, ∀ᵐ q ∂μ, q.val ∉ Q i →
          (WithLp.ofLp (Cut i x).val).1 q = 0 ∧ (WithLp.ofLp (Cut i x).val).2 q = 0) ∧
        ∀ x : X, ∀ᵐ q ∂μ, q.val ∈ O i →
          (WithLp.ofLp (Cut i x).val).1 q = (WithLp.ofLp x.val).1 q ∧
          (WithLp.ofLp (Cut i x).val).2 q = (WithLp.ofLp x.val).2 q


set_option linter.style.haveILetI false in
/-- The genuine local cutoffs over a compact body give a finite open cover and
act on the same closed scalar value and first-jet graph. -/
theorem the_same_original_scalar_native_graph_has_its_actual_finite_local_cutoffs :
    ExpectedWholeB2316.{u} := by
  classical
  intro K disk ν omega S G M P
  letI := G.ambientT2
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : MeasurableSpace P := borel P
  intro g μ V₂ V₃ H₂ H₃ F e Dref tensor hodge readZero readOne Core graph X expand δ
    hGeom hReads T Bbody W hBody hWindows
  have hPoint (y : Bbody) :=
    OriginalScalarHodgeLocalCutoffsUseTheirActualAtlas.the_same_original_scalar_hodge_local_cutoffs_use_their_actual_atlas
      S hGeom hReads T (W y) y.val (hWindows y).1 (hWindows y).2.1 (hWindows y).2.2
  choose O Q χ c hOpen hCenter hOQ hQ hQW hRange hPlateau hSupport
    _ hLift hSmooth hPos hMeas hBound hDZero using hPoint
  have hCover : Bbody ⊆ ⋃ y : Bbody, O y := by
    intro y hy
    exact mem_iUnion.mpr ⟨⟨y, hy⟩, hCenter ⟨y, hy⟩⟩
  obtain ⟨I, hFinite⟩ := hBody.elim_finite_subcover O hOpen hCover
  have hEach (i : I) :=
    OriginalScalarNativeGraphLocalCutoffsHaveTheirActualCodifferential.the_same_original_scalar_native_graph_local_cutoffs_have_their_actual_codifferential
      S (χ i.val) (Q i.val) (c i.val) (hQ i.val) (fun q => hSupport i.val q.val)
      (fun q => hRange i.val q.val) (hSmooth i.val) (hLift i.val) (hPos i.val).le
      (fun j => (hMeas i.val j).aemeasurable) (Filter.Eventually.of_forall (hBound i.val))
  choose Cut hValue hJet hCodiff hCore hZero hOne using hEach
  refine ⟨I, fun i => O i.val, fun i => Q i.val, fun i => χ i.val, fun i => c i.val, Cut, ?_, ?_⟩
  · intro y hy
    obtain ⟨z, hzI, hyO⟩ := mem_iUnion₂.mp (hFinite hy)
    exact ⟨⟨z, hzI⟩, hyO⟩
  · intro i
    refine ⟨hOpen i.val, hCenter i.val, hOQ i.val, hQ i.val, hQW i.val,
      hRange i.val, hPlateau i.val, hSupport i.val, hLift i.val, hPos i.val, hMeas i.val,
      hBound i.val, hValue i, hJet i, hCodiff i, hCore i, ?_, ?_⟩
    · intro x
      filter_upwards [hZero i x] with q hAt
      intro hq
      exact hAt (hSupport i.val q.val hq) (hDZero i.val q (Or.inr hq))
    · intro x
      filter_upwards [hOne i x] with q hAt
      intro hq
      exact hAt (hPlateau i.val hq) (hDZero i.val q (Or.inl hq))

end KnotHolonomy.ProofExecution20261113.OriginalScalarNativeGraphHasItsActualFiniteLocalCutoffs
