import KnotHolonomy.ProofExecution20261113.OriginalOneFixedRegularChartReadsThePhysicalCyclicJetAtEveryPoint
import KnotHolonomy.ProofExecution20261113.OriginalScalarSelfDualGraphHasItsActualClosedExteriorRows

noncomputable section

open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal NNReal InnerProductSpace Matrix

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 16384
set_option maxHeartbeats 18000000
set_option synthInstance.maxHeartbeats 500000

namespace KnotHolonomy.ProofExecution20261113.OriginalEveryScalarCoreTraceHasTheSamePhysicalChartExteriorRows

universe u

/- A single equality of rows suffices simultaneously for all weights.
   The Euclidean read in the right hand side uses the metric frame. -/
private theorem weighted_rows (r w : Fin 4 → ℝ) (s : ℝ)
    (t : EuclideanSpace ℝ (Fin 4)) (hr : ∀ i, r i = s * t i) :
    (∑ i : Fin 4, w i * r i) =
      s * ⟪(WithLp.toLp 2 w : EuclideanSpace ℝ (Fin 4)), t⟫_ℝ := by
  rw [PiLp.inner_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Real.inner_apply, hr i]
  exact mul_left_comm (w i) s (t i)

/-- For each smooth scalar core the same graph element supplies both its
    physical trace and its oriented exterior rows. On any one fixed chart
    the exceptional set can be chosen independently of the covector. -/
theorem every_scalar_core_trace_has_the_same_physical_chart_exterior_rows :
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
  let a := (![1,0,0,0] : Fin 4 → Fin 4);
  let b := (![2,3,1,2] : Fin 4 → Fin 4);
  let c := (![3,2,3,1] : Fin 4 → Fin 4);
  let W := fun (v : V₃) (i : Fin 4) =>
    v (a i,b i,c i) + v (b i,c i,a i) + v (c i,a i,b i);
  OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
  let traceRead := fun (β : Core) (q : P) =>
    (WithLp.toLp 2 (fun i : Fin 4 => -(∑ j : Fin 4, readOne β.val q (j,j,i))) : V₁);
  ∃ (δ d : X →L[ℝ] H₁),
    (∀ x, ∀ᵐ q ∂μ, ∀ i : Fin 4, δ x q i = -(∑ k : Fin 4, A x q (k,k,i))) ∧
    (∀ x, ∀ᵐ q ∂μ, ∀ i : Fin 4, d x q i = W (A x q) i ∧ d x q i = ε q * δ x q i) ∧
    ∀ β : Core, ∃ hβ : graph β ∈ X,
      let x : X := ⟨graph β,hβ⟩;
      Z x = β.property.2.2.2.2.1.toLp (readZero β.val) ∧
      (fun q : P => A x q) =ᵐ[μ] readOne β.val ∧
      (fun q : P => δ x q) =ᵐ[μ] traceRead β ∧
      ∀ p : P,
        let chart := extChartAt (𝓡 4) p;
        let E : ∀ z : Model 4, Model 4 →L[ℝ] TangentSpace (𝓡 4) (chart.symm z) :=
          fun z => mfderivWithin (𝓡 4) (𝓡 4) chart.symm chart.target z;
        let Achart : Model 4 → Model 4 [⋀^Fin 2]→L[ℝ] ℝ :=
          fun z => (β.val (chart.symm z)).compContinuousLinearMap (E z);
        ContDiffOn ℝ ∞ Achart chart.target ∧
        ∀ᵐ q ∂μ, q ∈ chart.source →
          let j := mfderiv (𝓡 4) (𝓡 4) chart q;
          let row := fun i : Fin 4 => extDeriv Achart (chart q)
            ![j (e q (a i)),j (e q (b i)),j (e q (c i))];
          (∀ i, row i = ε q * traceRead β q i) ∧
          ∀ l : Model 4 →L[ℝ] ℝ,
            let dl := (WithLp.toLp 2 (fun i : Fin 4 => l (j (e q i))) : V₁);
            (∑ i : Fin 4, l (j (e q i)) * row i) = ε q * ⟪dl, traceRead β q⟫_ℝ := by
  classical
  intro K disk ν omega S G M P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  intro g μ V₂ V₃ V₁ H₂ H₃ H₁ F ε e Dref tensor hodge readZero readOne Core graph X A Z
    a b c W hFrames traceRead
  obtain ⟨_, _, δ, d, _, hδ, _, hd, _, _, _⟩ :=
    OriginalScalarSelfDualGraphHasItsActualClosedExteriorRows.the_original_scalar_self_dual_graph_has_its_actual_closed_exterior_rows
      S hFrames
  have hδread (x : X) :
      ∀ᵐ q ∂μ, ∀ i : Fin 4, δ x q i = -(∑ k : Fin 4, A x q (k,k,i)) := hδ x
  have hdread (x : X) :
      ∀ᵐ q ∂μ, ∀ i : Fin 4, d x q i = W (A x q) i ∧ d x q i = ε q * δ x q i := hd x
  refine ⟨δ, d, hδread, hdread, ?_⟩
  intro β
  have hβ : graph β ∈ X :=
    (Submodule.span ℝ (range graph)).le_topologicalClosure (Submodule.subset_span ⟨β, rfl⟩)
  refine ⟨hβ, ?_⟩
  intro x
  have hA : (fun q : P => A x q) =ᵐ[μ] readOne β.val :=
    β.property.2.2.2.2.2.coeFn_toLp
  have ht : (fun q : P => δ x q) =ᵐ[μ] traceRead β := by
    filter_upwards [hA, hδread x] with q haq hδq
    change A x q = readOne β.val q at haq
    change δ x q = traceRead β q
    apply PiLp.ext
    intro i
    change δ x q i = -(∑ k : Fin 4, readOne β.val q (k,k,i))
    rw [hδq i, haq]
  refine ⟨rfl, hA, ht, ?_⟩
  intro p chart E Achart
  have hchart :=
    OriginalOneFixedRegularChartReadsThePhysicalCyclicJetAtEveryPoint.one_fixed_regular_chart_reads_the_physical_cyclic_jet_at_every_point
      G g β.val β.property.2.1 p
  refine ⟨hchart.1, ?_⟩
  filter_upwards [hA, ht, hdread x] with q haq htq hdq
  change A x q = readOne β.val q at haq
  change δ x q = traceRead β q at htq
  intro hq j row
  have hcyclic := (hchart.2 q hq).2.2.2
  have hrow (i : Fin 4) : row i = ε q * traceRead β q i := by
    calc
      row i = W (readOne β.val q) i := hcyclic (e q (a i)) (e q (b i)) (e q (c i))
      _ = W (A x q) i := by rw [haq]
      _ = d x q i := (hdq i).1.symm
      _ = ε q * δ x q i := (hdq i).2
      _ = ε q * traceRead β q i := by rw [htq]
  refine ⟨hrow, ?_⟩
  intro l dl
  exact weighted_rows row (fun i => l (j (e q i))) (ε q) (traceRead β q) hrow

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
  let a := (![1,0,0,0] : Fin 4 → Fin 4);
  let b := (![2,3,1,2] : Fin 4 → Fin 4);
  let c := (![3,2,3,1] : Fin 4 → Fin 4);
  let W := fun (v : V₃) (i : Fin 4) =>
    v (a i,b i,c i) + v (b i,c i,a i) + v (c i,a i,b i);
  OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
  let traceRead := fun (β : Core) (q : P) =>
    (WithLp.toLp 2 (fun i : Fin 4 => -(∑ j : Fin 4, readOne β.val q (j,j,i))) : V₁);
  ∃ (δ d : X →L[ℝ] H₁),
    (∀ x, ∀ᵐ q ∂μ, ∀ i : Fin 4, δ x q i = -(∑ k : Fin 4, A x q (k,k,i))) ∧
    (∀ x, ∀ᵐ q ∂μ, ∀ i : Fin 4, d x q i = W (A x q) i ∧ d x q i = ε q * δ x q i) ∧
    ∀ β : Core, ∃ hβ : graph β ∈ X,
      let x : X := ⟨graph β,hβ⟩;
      Z x = β.property.2.2.2.2.1.toLp (readZero β.val) ∧
      (fun q : P => A x q) =ᵐ[μ] readOne β.val ∧
      (fun q : P => δ x q) =ᵐ[μ] traceRead β ∧
      ∀ p : P,
        let chart := extChartAt (𝓡 4) p;
        let E : ∀ z : Model 4, Model 4 →L[ℝ] TangentSpace (𝓡 4) (chart.symm z) :=
          fun z => mfderivWithin (𝓡 4) (𝓡 4) chart.symm chart.target z;
        let Achart : Model 4 → Model 4 [⋀^Fin 2]→L[ℝ] ℝ :=
          fun z => (β.val (chart.symm z)).compContinuousLinearMap (E z);
        ContDiffOn ℝ ∞ Achart chart.target ∧
        ∀ᵐ q ∂μ, q ∈ chart.source →
          let j := mfderiv (𝓡 4) (𝓡 4) chart q;
          let row := fun i : Fin 4 => extDeriv Achart (chart q)
            ![j (e q (a i)),j (e q (b i)),j (e q (c i))];
          (∀ i, row i = ε q * traceRead β q i) ∧
          ∀ l : Model 4 →L[ℝ] ℝ,
            let dl := (WithLp.toLp 2 (fun i : Fin 4 => l (j (e q i))) : V₁);
            (∑ i : Fin 4, l (j (e q i)) * row i) = ε q * ⟪dl, traceRead β q⟫_ℝ := every_scalar_core_trace_has_the_same_physical_chart_exterior_rows.{u}

end KnotHolonomy.ProofExecution20261113.OriginalEveryScalarCoreTraceHasTheSamePhysicalChartExteriorRows
