import KnotHolonomy.ProofExecution20261113.OriginalThePhysicalTraceSolutionGainsItsLocalJetsInTheChosenReflectedChart
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFixedReadWeakJets

noncomputable section

open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open scoped Classical _root_.Topology ContDiff Manifold BigOperators ENNReal NNReal InnerProductSpace Matrix

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 32768
set_option maxHeartbeats 48000000
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 8100

open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisSignedPrincipal
open scoped Matrix.Norms.Elementwise

open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFixedReadWeakJets (OrderedWeakJets)
open KnotHolonomy.ProofExecution20261113.OriginalThePhysicalTraceSolutionGainsItsLocalJetsInTheChosenReflectedChart
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFixedReadWeakJets (same_fixed_linear_read_preserves_every_actual_ordered_weak_jet)

namespace KnotHolonomy.ProofExecution20261113.OriginalTheFourTrueCovectorComponentsRetainTheirLocalFirstWeakJets

universe u

private theorem reflected_covector_read (R : Fin 4 → ℝ) :
    ∃ T : C →L[ℝ] V, ∀ v : C, ∀ i : Fin 4, (T v).ofLp i = R i * v.ofLp (0,i) := by
  let T : C →ₗ[ℝ] V :=
    { toFun := fun v => WithLp.toLp 2 (fun i : Fin 4 => R i * v.ofLp (0,i))
      map_add' := by
        intro v w
        apply PiLp.ext
        intro i
        exact mul_add (R i) (v.ofLp (0,i)) (w.ofLp (0,i))
      map_smul' := by
        intro a v
        apply PiLp.ext
        intro i
        exact mul_left_comm (R i) a (v.ofLp (0,i)) }
  exact ⟨T.toContinuousLinearMap, fun _ _ => rfl⟩

theorem four_true_covector_components_retain_local_first_weak_jets :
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
  let Forms := ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ;
  let _ε := fun q : P => if 0 < ASDGeometry.orientationForm G q
    (ASDGeometry.tangentFrame G q) then (1 : ℝ) else -1;
  let e := fun q (i : Fin 4) => CovariantSobolev.metricFrame g q i;
  let Dref := trivialNativeCovariantDerivative (M := P) (𝓡 4) ℝ;
  let tensor := fun (β : Forms) (q : P) => (β q).toContinuousMultilinearMap;
  let hodge := fun (β : Forms) (q : P) => ASDGeometry.hodgeAt G g q (β q);
  let readZero := fun (β : Forms) (q : P) =>
    (WithLp.toLp 2 (fun i : Fin 6 => β q ![e q (ASDGeometry.pairFirst i),
      e q (ASDGeometry.pairSecond i)]) : V₂);
  let readOne := fun (β : Forms) (q : P) =>
    (WithLp.toLp 2 (fun i : Fin 4 × Fin 4 × Fin 4 =>
      CovariantSobolev.jetAt ℝ g Dref (tensor β) 1 q
        ![e q i.1,e q i.2.1,e q i.2.2]) : V₃);
  let Core := {β : Forms //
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
  let _Z := fun x : X => (WithLp.ofLp x.val).1;
  OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
  let traceRead := fun (β : Core) (q : P) =>
    (WithLp.toLp 2 (fun i : Fin 4 => -(∑ j : Fin 4, readOne β.val q (j,j,i))) : V₁);
  let Tests := fun (f : H₂) (y : H₁) => ∀ β : Core,
    (∫ q, ⟪y q, traceRead β q⟫_ℝ ∂μ) = -(∫ q, ⟪f q, readZero β.val q⟫_ℝ ∂μ);
  ∀ δ : X →L[ℝ] H₁,
    (∀ x, ∀ᵐ q ∂μ, ∀ i : Fin 4, δ x q i = -(∑ k : Fin 4, A x q (k,k,i))) →
    ∀ p : P,
      let c := extChartAt (𝓡 4) p;
      let j : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] Model 4 :=
        fun q => mfderiv (𝓡 4) (𝓡 4) c q;
      let F : Model 4 → Fin 4 → Model 4 := fun z i => j (c.symm z) (e (c.symm z) i);
      let mat : (Fin 4 → Model 4) → Matrix (Fin 4) (Fin 4) ℝ :=
        fun V i k => (V k).ofLp i;
      let _ρ := fun z => Real.sqrt (ASDGeometry.chartMetricGram G g p z).det;
      let _E : ∀ z : Model 4, Model 4 →L[ℝ] TangentSpace (𝓡 4) (c.symm z) :=
        fun z => mfderivWithin (𝓡 4) (𝓡 4) c.symm c.target z;
      ∀ x ∈ c.target,
        let b := EuclideanSpace.basisFun (Fin 4) ℝ;
        ∃ (J : V ≃L[ℝ] V) (_β : Fin 3 → Core) (s₁ : ℝ),
          (s₁ = 1 ∨ s₁ = -1) ∧ (∀ i, J (b i) = F x i) ∧
          (∀ i k, (J.symm (b k)).ofLp i = (mat (F x))⁻¹ i k) ∧
          ∀ (f : H₂) (y : H₁), y ∈ range δ → Tests f y →
            let D := mat (F x);
            let y' := fun w : Model 4 => y (c.symm w);
            let Y := fun (w : Model 4) (i : Fin 4) =>
              ∑ k : Fin 4, (mat (F w))⁻¹ k i * y' w k;
            let Z := fun (w : Model 4) (i : Fin 4) => ∑ k : Fin 4, D k i * Y w k;
            let φ := fun z : V => x + J z;
            ∃ r : ℝ, 0 < r ∧
              let O := Metric.ball (0 : V) (3 * r)
              let L := Metric.closedBall (0 : V) r
              let μ₁ := (volume : Measure V).restrict O
              ∃ jets : List (Fin 4) → Lp V 2 μ₁, OrderedWeakJets O 1 jets ∧
                ∀ᵐ z ∂μ₁.restrict L, ∀ i : Fin 4, (jets [] z).ofLp i = Z (φ z) i := by
  intro K₀ disk ν omega S hS G M P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  intro g μ V₂ V₃ V₁ H₂ H₃ H₁ Forms ε e Dref tensor hodge readZero readOne
    Core graph X A _Z hFrames traceRead Tests δ hδ p c j F mat ρ E x hx b
  obtain ⟨J, β, s₁, hs₁, hJ, hInv, hsol⟩ :=
    physical_trace_solution_gains_local_jets_in_chosen_reflected_chart
      S hS hFrames δ hδ p x hx
  refine ⟨J, β, s₁, hs₁, hJ, hInv, ?_⟩
  intro f y hy htest D y' Y Z φ
  let R := fun i : Fin 4 => if i = 0 then (1 : ℝ) else -1
  let Y' := fun z : V => (WithLp.toLp 2
    (fun p : I => if p.1 = 0 then R p.2 * Z (φ z) p.2 else 0) : C)
  obtain ⟨r, hr, hZ, _hh, _u, _g, _hu, _hg, ⟨jets, hweak, hread⟩, _hgain⟩ :=
    hsol f y hy htest
  refine ⟨r, hr, ?_⟩
  intro O L μ₁
  obtain ⟨T, hT⟩ := reflected_covector_read R
  refine ⟨fun word => T.compLpL 2 μ₁ (jets word),
    same_fixed_linear_read_preserves_every_actual_ordered_weak_jet T O 1 jets hweak, ?_⟩
  have hcomp : (fun z => T.compLpL 2 μ₁ (jets []) z) =ᵐ[μ₁.restrict L]
      fun z => T (jets [] z) := ae_restrict_of_ae (T.coeFn_compLpL (jets []))
  have hbase : (fun z => jets [] z) =ᵐ[μ₁.restrict L] Y' := hread
  filter_upwards [hcomp, hbase] with z hz hb
  intro i
  change (T.compLpL 2 μ₁ (jets []) z).ofLp i = Z (φ z) i
  rw [hz, hb, hT]
  exact hZ z i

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
  let Forms := ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ;
  let _ε := fun q : P => if 0 < ASDGeometry.orientationForm G q
    (ASDGeometry.tangentFrame G q) then (1 : ℝ) else -1;
  let e := fun q (i : Fin 4) => CovariantSobolev.metricFrame g q i;
  let Dref := trivialNativeCovariantDerivative (M := P) (𝓡 4) ℝ;
  let tensor := fun (β : Forms) (q : P) => (β q).toContinuousMultilinearMap;
  let hodge := fun (β : Forms) (q : P) => ASDGeometry.hodgeAt G g q (β q);
  let readZero := fun (β : Forms) (q : P) =>
    (WithLp.toLp 2 (fun i : Fin 6 => β q ![e q (ASDGeometry.pairFirst i),
      e q (ASDGeometry.pairSecond i)]) : V₂);
  let readOne := fun (β : Forms) (q : P) =>
    (WithLp.toLp 2 (fun i : Fin 4 × Fin 4 × Fin 4 =>
      CovariantSobolev.jetAt ℝ g Dref (tensor β) 1 q
        ![e q i.1,e q i.2.1,e q i.2.2]) : V₃);
  let Core := {β : Forms //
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
  let _Z := fun x : X => (WithLp.ofLp x.val).1;
  OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
  let traceRead := fun (β : Core) (q : P) =>
    (WithLp.toLp 2 (fun i : Fin 4 => -(∑ j : Fin 4, readOne β.val q (j,j,i))) : V₁);
  let Tests := fun (f : H₂) (y : H₁) => ∀ β : Core,
    (∫ q, ⟪y q, traceRead β q⟫_ℝ ∂μ) = -(∫ q, ⟪f q, readZero β.val q⟫_ℝ ∂μ);
  ∀ δ : X →L[ℝ] H₁,
    (∀ x, ∀ᵐ q ∂μ, ∀ i : Fin 4, δ x q i = -(∑ k : Fin 4, A x q (k,k,i))) →
    ∀ p : P,
      let c := extChartAt (𝓡 4) p;
      let j : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] Model 4 :=
        fun q => mfderiv (𝓡 4) (𝓡 4) c q;
      let F : Model 4 → Fin 4 → Model 4 := fun z i => j (c.symm z) (e (c.symm z) i);
      let mat : (Fin 4 → Model 4) → Matrix (Fin 4) (Fin 4) ℝ :=
        fun V i k => (V k).ofLp i;
      let _ρ := fun z => Real.sqrt (ASDGeometry.chartMetricGram G g p z).det;
      let _E : ∀ z : Model 4, Model 4 →L[ℝ] TangentSpace (𝓡 4) (c.symm z) :=
        fun z => mfderivWithin (𝓡 4) (𝓡 4) c.symm c.target z;
      ∀ x ∈ c.target,
        let b := EuclideanSpace.basisFun (Fin 4) ℝ;
        ∃ (J : V ≃L[ℝ] V) (_β : Fin 3 → Core) (s₁ : ℝ),
          (s₁ = 1 ∨ s₁ = -1) ∧ (∀ i, J (b i) = F x i) ∧
          (∀ i k, (J.symm (b k)).ofLp i = (mat (F x))⁻¹ i k) ∧
          ∀ (f : H₂) (y : H₁), y ∈ range δ → Tests f y →
            let D := mat (F x);
            let y' := fun w : Model 4 => y (c.symm w);
            let Y := fun (w : Model 4) (i : Fin 4) =>
              ∑ k : Fin 4, (mat (F w))⁻¹ k i * y' w k;
            let Z := fun (w : Model 4) (i : Fin 4) => ∑ k : Fin 4, D k i * Y w k;
            let φ := fun z : V => x + J z;
            ∃ r : ℝ, 0 < r ∧
              let O := Metric.ball (0 : V) (3 * r)
              let L := Metric.closedBall (0 : V) r
              let μ₁ := (volume : Measure V).restrict O
              ∃ jets : List (Fin 4) → Lp V 2 μ₁, OrderedWeakJets O 1 jets ∧
                ∀ᵐ z ∂μ₁.restrict L, ∀ i : Fin 4, (jets [] z).ofLp i = Z (φ z) i := four_true_covector_components_retain_local_first_weak_jets.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheFourTrueCovectorComponentsRetainTheirLocalFirstWeakJets
