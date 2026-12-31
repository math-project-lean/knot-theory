import KnotHolonomy.ProofExecution20261113.OriginalScalarAxisGraphCutoffsHaveTheirActualCompactReadouts
import KnotHolonomy.ProofExecution20261113.OriginalScalarNativeGraphUsesItsActualSmoothCoreSequences
import KnotHolonomy.ProofExecution20261113.OriginalScalarAxisCutoffCoordinatesHaveTheirActualL2Bounds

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

open OriginalScalarHodgeHasItsActualCompactRestriction

namespace KnotHolonomy.ProofExecution20261113.OriginalScalarAxisGraphReadsHaveTheirActualFullWeakDerivatives

universe u

open private tensorJet_add tensorJet_smul toLp_eq_of_eq from
  KnotHolonomy.ProofExecution20261113.OriginalScalarNativeGraphUsesItsActualSmoothCoreSequences
open private lpLinear eq_of_controlled_graph sectionRead eq_of_supported_eqOn compact_scalar_ibp from
  KnotHolonomy.ProofExecution20261113.OriginalScalarAxisGraphCutoffsHaveTheirActualCompactReadouts
open private cutoffTransport cutoffTransport_toLp continuousLinearMap_eq_of_seq integral_mul_pair from
  KnotHolonomy.ProofExecution20261113.ScalarChartReadsRetainTheirActualWeakLimitsAndCompactness
open private memLp_withDensity_restrict_of_memLp eLpNorm_withDensity_restrict_le from
  KnotHolonomy.ProofExecution20261113.OriginalFullAxisOverlapRellich

private abbrev ChartE := Model 4

/- Transport an existing scalar L² representative along an exact class equality.
    Keep this coercion proof separate from the dependent graph witnesses. -/
set_option maxHeartbeats 100000 in
private theorem scalar_read_of_equal_lp {T : Type*} [MeasurableSpace T]
    {m : Measure T} {q r : Lp ℝ 2 m} {f : T → ℝ}
    (hqr : q = r) (hr : (fun z : T => r z) =ᵐ[m] f) :
    (fun z : T => q z) =ᵐ[m] f := by
  cases hqr
  exact hr

def ExpectedWholeB4427M : Prop :=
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
  let V₁ := EuclideanSpace ℝ (Fin 4);
  let H₂ := Lp V₂ 2 μ;
  let H₃ := Lp V₃ 2 μ;
  let _H₁ := Lp V₁ 2 μ;
  let F := ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ;
  let _ε := fun q : P => if 0 < ASDGeometry.orientationForm G q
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
  ∀ (_hG : S.GeometryConditions) (s : Completion.Surface disk),
    let C := (S.atlas.charts s).chart;
    let U := ASDGeometry.uniformizingSource G ν C;
    let D := ASDAdjoint.OffAxisSource (G := G) ν C;
    let φ := ASDAdjoint.coverPoint ν C;
    let j := ASDAdjoint.coverTangent ν C;
    let coverMap := ASDGeometry.uniformizingMap G ν C;
    let ρ := actualNormalizedCoverDensity ν (S.metricData.surfaceMetrics s)
      (S.metricData.normalConnections s);
    let μc := chartMeasure U ρ;
    let V := (volume : Measure (Model 4));
    let b := EuclideanSpace.basisFun (Fin 4) ℝ;
    let Z := fun (x : X) => (WithLp.ofLp x.val).1;
    ∃ O : Set M, IsOpen O ∧ Completion.surfaceMap disk s ∈ O ∧ O ⊆ C.chart.target ∧
      ∀ (Q : Set M), IsCompact Q → Q ⊆ O →
      let L := U ∩ coverMap ⁻¹' Q;
      IsCompact L ∧ L ⊆ U ∧
      ∀ (χ : M → ℝ) (Cut : X →L[ℝ] X),
        (∀ q : M, q ∉ Q → χ q = 0) →
        ContDiffOn ℝ ∞ (χ ∘ coverMap) U →
        (∀ x : X, ∀ᵐ q ∂μ, q.val ∉ Q → Z (Cut x) q = 0) →
        (∀ (β : Core) (x : X), x.val = graph β →
          ∃ γ : Core, (∀ q : P, γ.val q = χ q.val • β.val q) ∧
            (Cut x).val = graph γ) →
        ∃ (J : Fin 6 → X →L[ℝ] Lp ℝ 2 μc)
          (E0 : Fin 6 → X →L[ℝ] Lp ℝ 2 V)
          (E1 : Fin 6 → Fin 4 → X →L[ℝ] Lp ℝ 2 V),
          (∀ (β : Core) (x : X), x.val = graph β →
            ∀ lift : Model 4 → (Model 4 [⋀^Fin 2]→L[ℝ] ℝ),
              ContDiffOn ℝ ∞ lift U →
              (∀ z : D, ∀ v : Fin 2 → Model 4,
                lift z.val v = β.val (φ z) (fun i => j z (v i))) →
              (∀ (k : ℤ) (z : Model 4), z ∈ U → ∀ v : Fin 2 → Model 4,
                lift (ASDAdjoint.deckCoordinates ν k z)
                  (fun i => fderiv ℝ (ASDAdjoint.deckCoordinates ν k) z (v i)) = lift z v) →
              ∀ i : Fin 6, ∃ f : Model 4 → ℝ, ContDiff ℝ ∞ f ∧ tsupport f ⊆ L ∧
                (∀ z ∈ U, f z = χ (coverMap z) *
                  lift z ![b (ASDGeometry.pairFirst i), b (ASDGeometry.pairSecond i)]) ∧
                ((fun z => J i x z) =ᵐ[μc] f) ∧
                ((fun z => E0 i x z) =ᵐ[V] f) ∧
                (∀ k : Fin 4, (fun z => E1 i k x z) =ᵐ[V] fun z => fderiv ℝ f z (b k))) ∧
          (∀ (x : X) (i : Fin 6), (fun z => J i x z) =ᵐ[μc] fun z => E0 i x z) ∧
          ∀ (x : X) (i : Fin 6) (k : Fin 4) (ψ : Model 4 → ℝ),
            ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
            Integrable (fun z => ψ z * E1 i k x z) V ∧
            Integrable (fun z => fderiv ℝ ψ z (b k) * E0 i x z) V ∧
            (∫ z, ψ z * E1 i k x z ∂V) = -(∫ z, fderiv ℝ ψ z (b k) * E0 i x z ∂V)

/-- The actual cut graph supplies weak partials against all smooth compact tests, including on the axis. -/
theorem the_same_original_scalar_axis_graph_reads_have_their_actual_full_weak_derivatives
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega)
    (hG : S.GeometryConditions) (s : Completion.Surface disk) :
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
  let _H₁ := Lp V₁ 2 μ;
  let F := ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ;
  let _ε := fun q : P => if 0 < ASDGeometry.orientationForm G q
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
    let C := (S.atlas.charts s).chart;
    let U := ASDGeometry.uniformizingSource G ν C;
    let D := ASDAdjoint.OffAxisSource (G := G) ν C;
    let φ := ASDAdjoint.coverPoint ν C;
    let j := ASDAdjoint.coverTangent ν C;
    let coverMap := ASDGeometry.uniformizingMap G ν C;
    let ρ := actualNormalizedCoverDensity ν (S.metricData.surfaceMetrics s)
      (S.metricData.normalConnections s);
    let μc := chartMeasure U ρ;
    let V := (volume : Measure (Model 4));
    let b := EuclideanSpace.basisFun (Fin 4) ℝ;
    let Z := fun (x : X) => (WithLp.ofLp x.val).1;
    ∃ O : Set M, IsOpen O ∧ Completion.surfaceMap disk s ∈ O ∧ O ⊆ C.chart.target ∧
      ∀ (Q : Set M), IsCompact Q → Q ⊆ O →
      let L := U ∩ coverMap ⁻¹' Q;
      IsCompact L ∧ L ⊆ U ∧
      ∀ (χ : M → ℝ) (Cut : X →L[ℝ] X),
        (∀ q : M, q ∉ Q → χ q = 0) →
        ContDiffOn ℝ ∞ (χ ∘ coverMap) U →
        (∀ x : X, ∀ᵐ q ∂μ, q.val ∉ Q → Z (Cut x) q = 0) →
        (∀ (β : Core) (x : X), x.val = graph β →
          ∃ γ : Core, (∀ q : P, γ.val q = χ q.val • β.val q) ∧
            (Cut x).val = graph γ) →
        ∃ (J : Fin 6 → X →L[ℝ] Lp ℝ 2 μc)
          (E0 : Fin 6 → X →L[ℝ] Lp ℝ 2 V)
          (E1 : Fin 6 → Fin 4 → X →L[ℝ] Lp ℝ 2 V),
          (∀ (β : Core) (x : X), x.val = graph β →
            ∀ lift : Model 4 → (Model 4 [⋀^Fin 2]→L[ℝ] ℝ),
              ContDiffOn ℝ ∞ lift U →
              (∀ z : D, ∀ v : Fin 2 → Model 4,
                lift z.val v = β.val (φ z) (fun i => j z (v i))) →
              (∀ (k : ℤ) (z : Model 4), z ∈ U → ∀ v : Fin 2 → Model 4,
                lift (ASDAdjoint.deckCoordinates ν k z)
                  (fun i => fderiv ℝ (ASDAdjoint.deckCoordinates ν k) z (v i)) = lift z v) →
              ∀ i : Fin 6, ∃ f : Model 4 → ℝ, ContDiff ℝ ∞ f ∧ tsupport f ⊆ L ∧
                (∀ z ∈ U, f z = χ (coverMap z) *
                  lift z ![b (ASDGeometry.pairFirst i), b (ASDGeometry.pairSecond i)]) ∧
                ((fun z => J i x z) =ᵐ[μc] f) ∧
                ((fun z => E0 i x z) =ᵐ[V] f) ∧
                (∀ k : Fin 4, (fun z => E1 i k x z) =ᵐ[V] fun z => fderiv ℝ f z (b k))) ∧
          (∀ (x : X) (i : Fin 6), (fun z => J i x z) =ᵐ[μc] fun z => E0 i x z) ∧
          ∀ (x : X) (i : Fin 6) (k : Fin 4) (ψ : Model 4 → ℝ),
            ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
            Integrable (fun z => ψ z * E1 i k x z) V ∧
            Integrable (fun z => fderiv ℝ ψ z (b k) * E0 i x z) V ∧
            (∫ z, ψ z * E1 i k x z ∂V) = -(∫ z, fderiv ℝ ψ z (b k) * E0 i x z ∂V) := by
  classical
  intro G M P g μ V₂ V₃ V₁ H₂ H₃ _H₁ F _ε e Dref tensor hodge
    readZero readOne Core graph X C U D φ j coverMap ρ μc V b _Z
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  let W := WithLp 2 (H₂ × H₃)
  obtain ⟨Y₀, hRange, hClosure, hSeq⟩ :=
    OriginalScalarNativeGraphUsesItsActualSmoothCoreSequences.the_same_original_scalar_native_graph_uses_its_actual_smooth_core_sequences S
  have hClosureEq : Y₀.topologicalClosure = X := hClosure
  have hYX : Y₀ ≤ X := by
    rw [← hClosureEq]
    exact Y₀.le_topologicalClosure
  let incl : Y₀ →ₗ[ℝ] X := Submodule.inclusion hYX
  have graph_mem (β : Core) : graph β ∈ Y₀ := by
    change graph β ∈ (Y₀ : Set W)
    rw [hRange]
    exact ⟨β, rfl⟩
  have hCoreSeq (x : X) :
      ∃ (β : ℕ → Core) (y : ℕ → Y₀), (∀ n, (y n).val = graph (β n)) ∧
        Tendsto (fun n => incl (y n)) atTop (𝓝 x) := by
    obtain ⟨β, xₙ, hβ, hLim, _, _⟩ := hSeq x
    let y (n : ℕ) : Y₀ := ⟨graph (β n), graph_mem (β n)⟩
    refine ⟨β, y, fun _ => rfl, hLim.congr fun n => ?_⟩
    exact Subtype.ext (hβ n)
  have hDense : DenseRange incl := by
    intro x
    obtain ⟨β, y, _, hy⟩ := hCoreSeq x
    exact mem_closure_of_tendsto hy (Filter.Eventually.of_forall fun n => ⟨y n, rfl⟩)
  obtain ⟨hρSmooth, hρMeas, _⟩ := actual_raw_positive_smooth_physical_cover_density S hG s
  have hU : IsOpen U := ASDGeometry.uniformizingSource_isOpen G ν C
  obtain ⟨O, hO, hsO, hOTarget, hForward⟩ :=
    OriginalScalarAxisCutoffCoordinatesHaveTheirActualL2Bounds.the_same_original_scalar_axis_cutoff_coordinates_have_their_actual_l2_bounds S hG s
  refine ⟨O, hO, hsO, hOTarget, ?_⟩
  intro Q hQ hQO L
  obtain ⟨hL, hLU, cF, hcF, hRows⟩ := hForward Q hQ hQO
  refine ⟨hL, hLU, ?_⟩
  intro χ Cut hχzero hχSmooth _hCutSupport hCutCore

  let Lift := ChartE → (ChartE [⋀^Fin 2]→L[ℝ] ℝ)
  let cutForm (β : F) : F := fun q => χ q.val • β q
  let reads (β : F) (f : Lift) : Prop :=
    ∀ z : D, ∀ v : Fin 2 → ChartE, f z.val v = β (φ z) (fun i => j z (v i))
  let deck (f : Lift) : Prop :=
    ∀ (k : ℤ) (z : ChartE), z ∈ U → ∀ v : Fin 2 → ChartE,
      f (ASDAdjoint.deckCoordinates ν k z)
        (fun i => fderiv ℝ (ASDAdjoint.deckCoordinates ν k) z (v i)) = f z v
  let Smooth := TrivialTensorChartSmoothness.smoothNativeTensor (n := 4) (M := P) (p := 2) ℝ
  have hCutZero : cutForm (0 : F) = 0 := funext fun q => smul_zero (χ q.val)
  have hCutAdd (β γ : F) : cutForm (β + γ) = cutForm β + cutForm γ :=
    funext fun q => smul_add (χ q.val) (β q) (γ q)
  have hCutSmul (c : ℝ) (β : F) : cutForm (c • β) = c • cutForm β :=
    funext fun q => smul_comm (χ q.val) c (β q)
  have hZeroSmooth : CovariantSobolev.SmoothTensor ℝ (tensor (0 : F)) := Smooth.zero_mem
  have hTensorAdd (β γ : F) : tensor (β + γ) = tensor β + tensor γ := rfl
  have hTensorSmul (c : ℝ) (β : F) : tensor (c • β) = c • tensor β := rfl
  have hZeroRead0 : readZero (0 : F) = 0 := rfl
  have hRead0Add (β γ : F) : readZero (β + γ) = readZero β + readZero γ := rfl
  have hRead0Smul (c : ℝ) (β : F) : readZero (c • β) = c • readZero β := rfl
  have hZeroRead1 : readOne (0 : F) = 0 := by
    funext q
    apply WithLp.ofLp_injective 2
    funext i
    change CovariantSobolev.jetAt ℝ g Dref
      (0 : CovariantSobolev.Tensor (n := 4) (V := Bundle.Trivial P ℝ) 2) 1 q
        ![e q i.1,e q i.2.1,e q i.2.2] = 0
    simpa only [zero_smul, zero_mul] using
      tensorJet_smul g (tensor (0 : F)) hZeroSmooth 0 q ![e q i.1,e q i.2.1,e q i.2.2]
  have hRead1Add (β γ : F) (hb : CovariantSobolev.SmoothTensor ℝ (tensor β))
      (hg : CovariantSobolev.SmoothTensor ℝ (tensor γ)) :
      readOne (β + γ) = readOne β + readOne γ := by
    funext q
    apply WithLp.ofLp_injective 2
    funext i
    let v := ![e q i.1,e q i.2.1,e q i.2.2]
    change CovariantSobolev.jetAt ℝ g Dref (tensor (β + γ)) 1 q v =
      CovariantSobolev.jetAt ℝ g Dref (tensor β) 1 q v + CovariantSobolev.jetAt ℝ g Dref (tensor γ) 1 q v
    rw [hTensorAdd]
    exact tensorJet_add g (tensor β) (tensor γ) hb hg q v
  have hRead1Smul (c : ℝ) (β : F) (hb : CovariantSobolev.SmoothTensor ℝ (tensor β)) :
      readOne (c • β) = c • readOne β := by
    funext q
    apply WithLp.ofLp_injective 2
    funext i
    let v := ![e q i.1,e q i.2.1,e q i.2.2]
    change CovariantSobolev.jetAt ℝ g Dref (tensor (c • β)) 1 q v =
      c * CovariantSobolev.jetAt ℝ g Dref (tensor β) 1 q v
    rw [hTensorSmul]
    exact tensorJet_smul g (tensor β) hb c q v

  let admissible (a : F × Lift) : Prop :=
    ContDiffOn ℝ ∞ a.2 U ∧ reads a.1 a.2 ∧ deck a.2 ∧
    CovariantSobolev.SmoothTensor ℝ (tensor (cutForm a.1)) ∧
    MemLp (readZero (cutForm a.1)) 2 μ ∧ MemLp (readOne (cutForm a.1)) 2 μ
  let A : Submodule ℝ (F × Lift) :=
    { carrier := {a | admissible a}
      zero_mem' := by
        change admissible (0, 0)
        refine ⟨contDiffOn_const, fun _ _ => rfl, fun _ _ _ _ => rfl, ?_, ?_, ?_⟩
        · rw [hCutZero]; exact hZeroSmooth
        · rw [hCutZero, hZeroRead0]; exact MemLp.zero
        · rw [hCutZero, hZeroRead1]; exact MemLp.zero
      add_mem' := by
        intro a a' ha ha'
        change admissible a at ha
        change admissible a' at ha'
        change admissible (a.1 + a'.1, a.2 + a'.2)
        refine ⟨ha.1.add ha'.1, ?_, ?_, ?_, ?_, ?_⟩
        · intro z v; exact congrArg₂ (· + ·) (ha.2.1 z v) (ha'.2.1 z v)
        · intro k z hz v; exact congrArg₂ (· + ·) (ha.2.2.1 k z hz v) (ha'.2.2.1 k z hz v)
        · rw [hCutAdd, hTensorAdd]
          exact Smooth.add_mem ha.2.2.2.1 ha'.2.2.2.1
        · rw [hCutAdd, hRead0Add]
          exact ha.2.2.2.2.1.add ha'.2.2.2.2.1
        · rw [hCutAdd, hRead1Add _ _ ha.2.2.2.1 ha'.2.2.2.1]
          exact ha.2.2.2.2.2.add ha'.2.2.2.2.2
      smul_mem' := by
        intro c a ha
        change admissible a at ha
        change admissible (c • a.1, c • a.2)
        refine ⟨ha.1.const_smul c, ?_, ?_, ?_, ?_, ?_⟩
        · intro z v; exact congrArg (fun t : ℝ => c • t) (ha.2.1 z v)
        · intro k z hz v; exact congrArg (fun t : ℝ => c • t) (ha.2.2.1 k z hz v)
        · rw [hCutSmul, hTensorSmul]
          exact Smooth.smul_mem c ha.2.2.2.1
        · rw [hCutSmul, hRead0Smul]
          exact ha.2.2.2.2.1.const_smul c
        · rw [hCutSmul, hRead1Smul _ _ ha.2.2.2.1]
          exact ha.2.2.2.2.2.const_smul c }
  have hA (a : A) : admissible a.val := a.property
  let r0 : A →ₗ[ℝ] (P → V₂) :=
    { toFun := fun a => readZero (cutForm a.val.1)
      map_add' a a' := by
        change readZero (cutForm (a.val.1 + a'.val.1)) =
          readZero (cutForm a.val.1) + readZero (cutForm a'.val.1)
        rw [hCutAdd, hRead0Add]
      map_smul' c a := by
        change readZero (cutForm (c • a.val.1)) = c • readZero (cutForm a.val.1)
        rw [hCutSmul, hRead0Smul] }
  let r1 : A →ₗ[ℝ] (P → V₃) :=
    { toFun := fun a => readOne (cutForm a.val.1)
      map_add' a a' := by
        change readOne (cutForm (a.val.1 + a'.val.1)) =
          readOne (cutForm a.val.1) + readOne (cutForm a'.val.1)
        rw [hCutAdd, hRead1Add _ _ (hA a).2.2.2.1 (hA a').2.2.2.1]
      map_smul' c a := by
        change readOne (cutForm (c • a.val.1)) = c • readOne (cutForm a.val.1)
        rw [hCutSmul, hRead1Smul _ _ (hA a).2.2.2.1] }
  let p0 := lpLinear r0 (fun a => (hA a).2.2.2.2.1)
  let p1 := lpLinear r1 (fun a => (hA a).2.2.2.2.2)
  let p : A →ₗ[ℝ] W := (WithLp.linearEquiv 2 ℝ (H₂ × H₃)).symm.toLinearMap.comp (p0.prod p1)

  have hCoreData (β : Core) (x : X) (hx : x.val = graph β)
      (ℓ : Lift) (hℓ : ContDiffOn ℝ ∞ ℓ U) (hRead : reads β.val ℓ) (hDeck : deck ℓ) :
      ∃ a : A, a.val.2 = ℓ ∧ p a = (Cut x).val := by
    obtain ⟨γ, hγ, hCutGraph⟩ := hCutCore β x hx
    have hForm : cutForm β.val = γ.val := funext fun q => (hγ q).symm
    let a : A := ⟨(β.val, ℓ), hℓ, hRead, hDeck,
      hForm.symm ▸ γ.property.2.1, hForm.symm ▸ γ.property.2.2.2.2.1,
      hForm.symm ▸ γ.property.2.2.2.2.2⟩
    refine ⟨a, rfl, hCutGraph.symm ▸ ?_⟩
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · exact toLp_eq_of_eq (hA a).2.2.2.2.1 γ.property.2.2.2.2.1 (congrArg readZero hForm)
    · exact toLp_eq_of_eq (hA a).2.2.2.2.2 γ.property.2.2.2.2.2 (congrArg readOne hForm)
  have hSource (y : Y₀) : ∃ a : A, p a = (Cut (incl y)).val := by
    have hy : y.val ∈ range graph := by rw [← hRange]; exact y.property
    obtain ⟨β, hβ⟩ := hy
    obtain ⟨ℓ, hℓ, hRead, hDeck⟩ := β.property.2.2.2.1 s
    obtain ⟨a, _, ha⟩ := hCoreData β (incl y) hβ.symm ℓ hℓ hRead hDeck
    exact ⟨a, ha⟩
  choose source hSourceEq using hSource
  let r : Y₀ →ₗ[ℝ] W := X.subtype.comp (Cut.toLinearMap.comp incl)
  have hr (y : Y₀) : p (source y) = r y := hSourceEq y

  let coeff (a : A) (i : Fin 6) (z : ChartE) : ℝ :=
    χ (coverMap z) * a.val.2 z ![b (ASDGeometry.pairFirst i), b (ASDGeometry.pairSecond i)]
  let diff (f : ChartE → ℝ) (k : Fin 4) (z : ChartE) : ℝ := fderiv ℝ f z (b k)
  have hOutput (a : A) (i : Fin 6) :
      ∃ f : ChartE → ℝ, ContDiff ℝ ∞ f ∧ tsupport f ⊆ L ∧
        (∀ z ∈ U, f z = coeff a i z) ∧ (∀ k, tsupport (diff f k) ⊆ L) ∧
        ∃ (hf : MemLp f 2 V) (hd : ∀ k, MemLp (diff f k) 2 V) (hw : MemLp f 2 μc),
          ‖hf.toLp f‖ + (∑ k : Fin 4, ‖(hd k).toLp (diff f k)‖) + ‖hw.toLp f‖ ≤
            cF * (‖p0 a‖ + ‖p1 a‖) :=
    hRows a.val.1 χ a.val.2 hχzero hχSmooth (hA a).1 (hA a).2.1 (hA a).2.2.1
      (hA a).2.2.2.1 (hA a).2.2.2.2.1 (hA a).2.2.2.2.2 i
  choose f hf hfs hfU hds hfv hdv hfw hBound using hOutput
  have hSupp (a : A) (i : Fin 6) : Function.support (f a i) ⊆ L :=
    subset_closure.trans (hfs a i)
  have hOutside (a : A) (i : Fin 6) (z : ChartE) (hz : z ∉ L) : f a i z = 0 :=
    Function.notMem_support.mp fun h => hz (hSupp a i h)
  let fLin (i : Fin 6) : A →ₗ[ℝ] (ChartE → ℝ) :=
    { toFun := fun a => f a i
      map_add' a a' := by
        change f (a + a') i = f a i + f a' i
        apply eq_of_supported_eqOn hLU (hSupp (a + a') i)
        · intro z hz
          by_contra hn
          exact hz (by simp [hOutside a i z hn, hOutside a' i z hn])
        · intro z hz
          rw [Pi.add_apply, hfU (a + a') i z hz, hfU a i z hz, hfU a' i z hz]
          change χ (coverMap z) * (a.val.2 z _ + a'.val.2 z _) = _
          exact mul_add _ _ _
      map_smul' c a := by
        change f (c • a) i = c • f a i
        apply eq_of_supported_eqOn hLU (hSupp (c • a) i)
        · intro z hz
          by_contra hn
          exact hz (by simp [hOutside a i z hn])
        · intro z hz
          rw [Pi.smul_apply, hfU (c • a) i z hz, hfU a i z hz]
          change χ (coverMap z) * (c * a.val.2 z _) = c * (χ (coverMap z) * a.val.2 z _)
          ring }
  let diffLin (i : Fin 6) (k : Fin 4) : A →ₗ[ℝ] (ChartE → ℝ) :=
    { toFun := fun a => diff (f a i) k
      map_add' a a' := by
        funext z
        change fderiv ℝ (fLin i (a + a')) z (b k) =
          fderiv ℝ (fLin i a) z (b k) + fderiv ℝ (fLin i a') z (b k)
        rw [map_add]
        change fderiv ℝ (f a i + f a' i) z (b k) =
          fderiv ℝ (f a i) z (b k) + fderiv ℝ (f a' i) z (b k)
        rw [fderiv_add ((hf a i).differentiable (by simp) z)
          ((hf a' i).differentiable (by simp) z), add_apply]
      map_smul' c a := by
        funext z
        change fderiv ℝ (fLin i (c • a)) z (b k) = c • fderiv ℝ (fLin i a) z (b k)
        rw [map_smul]
        change fderiv ℝ (c • f a i) z (b k) = c • fderiv ℝ (f a i) z (b k)
        rw [fderiv_const_smul ((hf a i).differentiable (by simp) z), smul_apply] }
  let fv (i : Fin 6) := lpLinear (fLin i) (fun a => hfv a i)
  let dv (i : Fin 6) (k : Fin 4) := lpLinear (diffLin i k) (fun a => hdv a i k)
  let fw (i : Fin 6) := lpLinear (fLin i) (fun a => hfw a i)
  have hTotal (a : A) (i : Fin 6) :
      ‖fv i a‖ + (∑ k : Fin 4, ‖dv i k a‖) + ‖fw i a‖ ≤ (2 * cF) * ‖p a‖ := by
    have hp0 : ‖p0 a‖ ≤ ‖p a‖ := WithLp.norm_fst_le H₂ (p a)
    have hp1 : ‖p1 a‖ ≤ ‖p a‖ := WithLp.norm_snd_le H₂ (p a)
    calc
      _ ≤ cF * (‖p0 a‖ + ‖p1 a‖) := hBound a i
      _ ≤ cF * (‖p a‖ + ‖p a‖) := mul_le_mul_of_nonneg_left (add_le_add hp0 hp1) hcF.le
      _ = (2 * cF) * ‖p a‖ := by ring
  have hFV (i : Fin 6) (a : A) : ‖fv i a‖ ≤ (2 * cF) * ‖p a‖ := by
    have hSum : 0 ≤ ∑ k : Fin 4, ‖dv i k a‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    linarith only [hTotal a i, hSum, norm_nonneg (fw i a)]
  have hDV (i : Fin 6) (k : Fin 4) (a : A) : ‖dv i k a‖ ≤ (2 * cF) * ‖p a‖ := by
    have hSummand : ‖dv i k a‖ ≤ ∑ j : Fin 4, ‖dv i j a‖ :=
      Finset.single_le_sum (f := fun j => ‖dv i j a‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ k)
    linarith only [hTotal a i, hSummand, norm_nonneg (fv i a), norm_nonneg (fw i a)]
  have hFW (i : Fin 6) (a : A) : ‖fw i a‖ ≤ (2 * cF) * ‖p a‖ := by
    have hSum : 0 ≤ ∑ k : Fin 4, ‖dv i k a‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    linarith only [hTotal a i, hSum, norm_nonneg (fv i a)]

  let fy (i : Fin 6) := sectionRead p (fv i) (hFV i) r source hr
  let dy (i : Fin 6) (k : Fin 4) := sectionRead p (dv i k) (hDV i k) r source hr
  let wy (i : Fin 6) := sectionRead p (fw i) (hFW i) r source hr
  have hExtendBound {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
      (q : A →ₗ[ℝ] H) (hq : ∀ a, ‖q a‖ ≤ (2 * cF) * ‖p a‖) :
      ∃ C : ℝ, ∀ y : Y₀, ‖sectionRead p q hq r source hr y‖ ≤ C * ‖incl y‖ := by
    refine ⟨(2 * cF) * ‖Cut‖, fun y => ?_⟩
    change ‖q (source y)‖ ≤ ((2 * cF) * ‖Cut‖) * ‖incl y‖
    calc
      _ ≤ (2 * cF) * ‖p (source y)‖ := hq _
      _ ≤ (2 * cF) * (‖Cut‖ * ‖incl y‖) := by
        rw [hSourceEq]
        exact mul_le_mul_of_nonneg_left (Cut.le_opNorm _) (mul_nonneg (by norm_num) hcF.le)
      _ = _ := by ring
  let E0 (i : Fin 6) := (fy i).extendOfNorm incl
  let E1 (i : Fin 6) (k : Fin 4) := (dy i k).extendOfNorm incl
  let J (i : Fin 6) := (wy i).extendOfNorm incl
  have hE0 (i : Fin 6) (y : Y₀) : E0 i (incl y) = fv i (source y) := by
    change (fy i).extendOfNorm incl (incl y) = (fy i) y
    exact LinearMap.extendOfNorm_eq (f := fy i) hDense (hExtendBound (fv i) (hFV i)) y
  have hE1 (i : Fin 6) (k : Fin 4) (y : Y₀) : E1 i k (incl y) = dv i k (source y) := by
    change (dy i k).extendOfNorm incl (incl y) = (dy i k) y
    exact LinearMap.extendOfNorm_eq (f := dy i k) hDense (hExtendBound (dv i k) (hDV i k)) y
  have hJ (i : Fin 6) (y : Y₀) : J i (incl y) = fw i (source y) := by
    change (wy i).extendOfNorm incl (incl y) = (wy i) y
    exact LinearMap.extendOfNorm_eq (f := wy i) hDense (hExtendBound (fw i) (hFW i)) y

  refine ⟨J, E0, E1, ?_, ?_, ?_⟩
  · intro β x hx ℓ hℓ hRead hDeck i
    let y : Y₀ := ⟨graph β, graph_mem β⟩
    have hy : incl y = x := Subtype.ext hx.symm
    obtain ⟨a, haLift, ha⟩ := hCoreData β x hx ℓ hℓ hRead hDeck
    have hp : p (source y) = p a :=
      (hSourceEq y).trans (congrArg (fun z : X => (Cut z).val) hy |>.trans ha.symm)
    have hClass {m : Measure ChartE} (q : A →ₗ[ℝ] Lp ℝ 2 m)
        (hq : ∀ a, ‖q a‖ ≤ (2 * cF) * ‖p a‖) : q (source y) = q a := by
      set_option synthInstance.maxHeartbeats 80000 in
        exact eq_of_controlled_graph p q hq (a := source y) (b := a) hp
    refine ⟨f a i, hf a i, hfs a i, ?_, ?_, ?_, ?_⟩
    · intro z hz
      simpa only [coeff, haLift] using hfU a i z hz
    · have hwEq : J i x = fw i a := by
        calc
          J i x = J i (incl y) := congrArg (J i) hy.symm
          _ = fw i (source y) := hJ i y
          _ = fw i a := hClass (fw i) (hFW i)
      exact scalar_read_of_equal_lp hwEq (hfw a i).coeFn_toLp
    · have hvEq : E0 i x = fv i a := by
        calc
          E0 i x = E0 i (incl y) := congrArg (E0 i) hy.symm
          _ = fv i (source y) := hE0 i y
          _ = fv i a := hClass (fv i) (hFV i)
      exact scalar_read_of_equal_lp hvEq (hfv a i).coeFn_toLp
    · intro k
      have hdEq : E1 i k x = dv i k a := by
        calc
          E1 i k x = E1 i k (incl y) := congrArg (E1 i k) hy.symm
          _ = dv i k (source y) := hE1 i k y
          _ = dv i k a := hClass (dv i k) (hDV i k)
      exact scalar_read_of_equal_lp hdEq (hdv a i k).coeFn_toLp
  · intro x i
    have hKm : MeasurableSet L := hL.isClosed.measurableSet
    have hContL : ContinuousOn ρ L := hρSmooth.continuous.continuousOn
    obtain ⟨R, hR⟩ := (hL.image_of_continuousOn hContL).bddAbove
    have hUpper (z : ChartE) (hz : z ∈ L) : ρ z ≤ R := hR ⟨z, hz, rfl⟩
    have hAC : μc ≪ V := Measure.absolutelyContinuous_restrict.trans
      (withDensity_absolutelyContinuous V _)
    have hMem (q : Lp ℝ 2 V) : MemLp (L.indicator q) 2 μc :=
      memLp_withDensity_restrict_of_memLp hU hρMeas hUpper ((Lp.memLp q).indicator hKm)
        (fun z hz => indicator_of_notMem hz (⇑q))
    let C₁ := ((ENNReal.ofReal R) ^ (1 / 2 : ℝ)).toReal
    have hBoundW (q : Lp ℝ 2 V) : ‖(hMem q).toLp (L.indicator q)‖ ≤ C₁ * ‖q‖ := by
      have hq : MemLp (L.indicator q) 2 V := (Lp.memLp q).indicator hKm
      have hWeighted : eLpNorm (L.indicator q) 2 μc ≤
          (ENNReal.ofReal R) ^ (1 / 2 : ℝ) * eLpNorm (L.indicator q) 2 V := by
        have hm : μc = (V.withDensity fun z : ChartE => ENNReal.ofReal (ρ z)).restrict U := rfl
        rw [hm]
        exact eLpNorm_withDensity_restrict_le hU hρMeas hUpper
          hq.aestronglyMeasurable (fun z hz => indicator_of_notMem hz (⇑q))
      have hFinite : (ENNReal.ofReal R) ^ (1 / 2 : ℝ) *
          eLpNorm (L.indicator q) 2 V ≠ (⊤ : ℝ≥0∞) :=
        (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)
          hq.eLpNorm_lt_top).ne
      calc
        _ ≤ C₁ * (eLpNorm (L.indicator q) 2 V).toReal := by
          simpa only [Lp.norm_toLp, ENNReal.toReal_mul, C₁] using ENNReal.toReal_mono hFinite hWeighted
        _ ≤ C₁ * ‖q‖ := by
          rw [Lp.norm_def]
          exact mul_le_mul_of_nonneg_left
            (ENNReal.toReal_mono (Lp.eLpNorm_ne_top q) (eLpNorm_indicator_le _ hKm))
            ENNReal.toReal_nonneg
    have hMemV (q : Lp ℝ 2 V) : MemLp (L.indicator q) 2 V := (Lp.memLp q).indicator hKm
    have hBoundV (q : Lp ℝ 2 V) : ‖(hMemV q).toLp (L.indicator q)‖ ≤ 1 * ‖q‖ := by
      rw [one_mul, Lp.norm_toLp, Lp.norm_def]
      exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top q) (eLpNorm_indicator_le _ hKm)
    let TV : Lp ℝ 2 V →L[ℝ] Lp ℝ 2 V :=
      cutoffTransport L Measure.AbsolutelyContinuous.rfl hMemV 1 hBoundV
    let TW : Lp ℝ 2 V →L[ℝ] Lp ℝ 2 μc := cutoffTransport L hAC hMem C₁ hBoundW
    obtain ⟨_, y, _, hy⟩ := hCoreSeq x
    have hWeighted (n : ℕ) : (TW.comp (E0 i)) (incl (y n)) = J i (incl (y n)) := by
      change TW (E0 i (incl (y n))) = J i (incl (y n))
      rw [hE0, hJ]
      exact cutoffTransport_toLp L hAC hMem C₁ hBoundW (hfv _ i) (hSupp _ i) (hfw _ i)
    have hUnweighted (n : ℕ) : (TV.comp (E0 i)) (incl (y n)) = E0 i (incl (y n)) := by
      change TV (E0 i (incl (y n))) = E0 i (incl (y n))
      rw [hE0]
      exact cutoffTransport_toLp L Measure.AbsolutelyContinuous.rfl hMemV 1 hBoundV
        (hfv _ i) (hSupp _ i) (hfv _ i)
    have hVeq := continuousLinearMap_eq_of_seq (TV.comp (E0 i)) (E0 i) hy hUnweighted
    have hWeq := continuousLinearMap_eq_of_seq (TW.comp (E0 i)) (J i) hy hWeighted
    have hVae : (fun z => E0 i x z) =ᵐ[V] L.indicator (⇑(E0 i x)) := by
      calc
        _ =ᵐ[V] (fun z => TV (E0 i x) z) := Filter.EventuallyEq.of_eq (congrArg (fun f : Lp ℝ 2 V => (⇑f)) hVeq.symm)
        _ =ᵐ[V] _ := ((Lp.memLp (E0 i x)).indicator hKm).coeFn_toLp
    calc
      _ =ᵐ[μc] (fun z => TW (E0 i x) z) := Filter.EventuallyEq.of_eq
        (congrArg (fun f : Lp ℝ 2 μc => (⇑f)) hWeq.symm)
      _ =ᵐ[μc] L.indicator (⇑(E0 i x)) := (hMem (E0 i x)).coeFn_toLp
      _ =ᵐ[μc] _ := hVae.symm.filter_mono hAC.ae_le
  · intro x i k ψ hψ hψK
    let η : ChartE → ℝ := fun z => fderiv ℝ ψ z (b k)
    have hψV : MemLp ψ 2 V := hψ.continuous.memLp_of_hasCompactSupport hψK
    have hηV : MemLp η 2 V :=
      ((hψ.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
        (hψK.fderiv_apply ℝ (b k))
    obtain ⟨_, y, _, hy⟩ := hCoreSeq x
    have hStep (n : ℕ) : inner ℝ (hψV.toLp ψ) (E1 i k (incl (y n))) =
        -inner ℝ (hηV.toLp η) (E0 i (incl (y n))) := by
      let a := source (y n)
      rw [hE1, hE0]
      change inner ℝ (hψV.toLp ψ) ((hdv a i k).toLp (diff (f a i) k)) =
        -inner ℝ (hηV.toLp η) ((hfv a i).toLp (f a i))
      rw [← (integral_mul_pair hψV (hdv a i k)).2, ← (integral_mul_pair hηV (hfv a i)).2]
      exact compact_scalar_ibp (hf a i) (hL.of_isClosed_subset isClosed_closure (hfs a i)) hψ hψK (b k)
    have hLimG := (tendsto_const_nhds (x := hψV.toLp ψ)).inner (𝕜 := ℝ)
      (((E1 i k).continuous.tendsto x).comp hy)
    have hLimF := ((tendsto_const_nhds (x := hηV.toLp η)).inner (𝕜 := ℝ)
      (((E0 i).continuous.tendsto x).comp hy)).neg
    obtain ⟨hIntG, hPairG⟩ := integral_mul_pair hψV (Lp.memLp (E1 i k x))
    obtain ⟨hIntF, hPairF⟩ := integral_mul_pair hηV (Lp.memLp (E0 i x))
    rw [Lp.toLp_coeFn] at hPairG hPairF
    refine ⟨hIntG, hIntF, ?_⟩
    change (∫ z, ψ z * E1 i k x z ∂V) = -(∫ z, η z * E0 i x z ∂V)
    rw [hPairG, hPairF]
    exact tendsto_nhds_unique hLimG (hLimF.congr fun n => (hStep n).symm)

end KnotHolonomy.ProofExecution20261113.OriginalScalarAxisGraphReadsHaveTheirActualFullWeakDerivatives
