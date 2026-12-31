import KnotHolonomy.ProofExecution20261113.OriginalOneSignedChartTransfersACompactZeroMomentToThePhysicalSource
import KnotHolonomy.ProofExecution20261113.OriginalEveryScalarCoreTraceHasTheSamePhysicalChartExteriorRows
import KnotHolonomy.ProofExecution20261113.OriginalOnlyOneFrameDeterminantEntersTheRegularScalarMoment

noncomputable section

open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open scoped Classical _root_.Topology ContDiff Manifold BigOperators NNReal InnerProductSpace Matrix

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 16384
set_option maxHeartbeats 18000000
set_option synthInstance.maxHeartbeats 500000

namespace KnotHolonomy.ProofExecution20261113.OriginalEverySmoothSelfDualCoreTraceKillsTheActualCompactScalarProbe

universe u

/- Vanishing of the test derivative controls the full weighted expression,
   even with no continuity assumptions on the frame and weight. -/
private theorem support_of_weighted_test
    (ψ w : Model 4 → ℝ) (f : Model 4 → Fin 4 → Model 4)
    (row : Model 4 → Fin 4 → ℝ) :
    support (fun z => w z * ∑ i : Fin 4, fderiv ℝ ψ z (f z i) * row z i) ⊆
      tsupport ψ := by
  intro z hz
  by_contra hn
  have hzero := fderiv_of_notMem_tsupport ℝ hn
  apply hz
  change w z * (∑ i : Fin 4, fderiv ℝ ψ z (f z i) * row z i) = 0
  rw [hzero]
  simp

private theorem cancel_orientation (ε ρ m : ℝ) (h : ε = 1 ∨ ε = -1) :
    (ε * ρ) * (ε * m) = ρ * m := by
  rcases h with rfl | rfl <;> simp

theorem every_smooth_self_dual_core_trace_kills_the_actual_compact_scalar_probe :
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
  S.GeometryConditions →
  OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
  let traceRead := fun (β : Core) (q : P) =>
    (WithLp.toLp 2 (fun i : Fin 4 => -(∑ j : Fin 4, readOne β.val q (j,j,i))) : V₁);
  ∃ δ : X →L[ℝ] H₁,
    (∀ x, ∀ᵐ q ∂μ, ∀ i : Fin 4, δ x q i = -(∑ k : Fin 4, A x q (k,k,i))) ∧
    ∀ p : P,
      let c := extChartAt (𝓡 4) p;
      let j : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] Model 4 :=
        fun q => mfderiv (𝓡 4) (𝓡 4) c q;
      ∀ z ∈ c.target, ∃ r : ℝ, 0 < r ∧
        let K := Metric.closedBall z r;
        let C := c.symm '' K;
        K ⊆ c.target ∧ IsCompact C ∧ C ⊆ c.source ∧ μ C < (⊤ : ENNReal) ∧
        ∀ ψ : Model 4 → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ K →
          let Dψ := fun q : P => if q ∈ c.source then
            (WithLp.toLp 2 (fun i : Fin 4 => fderiv ℝ ψ (c q) (j q (e q i))) : V₁) else 0;
          ∀ β : Core, ∃ hβ : graph β ∈ X,
            let a : X := ⟨graph β,hβ⟩;
            (fun q : P => δ a q) =ᵐ[μ] traceRead β ∧
            Integrable (fun q => ⟪Dψ q, δ a q⟫_ℝ) μ ∧ (∫ q, ⟪Dψ q, δ a q⟫_ℝ ∂μ) = 0 := by
  classical
  intro K₀ disk ν omega S G M P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  intro g μ V₂ V₃ V₁ H₂ H₃ H₁ F ε e Dref tensor hodge readZero readOne Core graph X A hS hFrames traceRead
  obtain ⟨δ, _, hδ, _, hcore⟩ :=
    OriginalEveryScalarCoreTraceHasTheSamePhysicalChartExteriorRows.every_scalar_core_trace_has_the_same_physical_chart_exterior_rows
      S hFrames
  refine ⟨δ, hδ, ?_⟩
  intro p c j z hz
  obtain ⟨r, hr, hKt, hC, hCs, hfin, s, _, hsign, htransfer⟩ :=
    OriginalOneSignedChartTransfersACompactZeroMomentToThePhysicalSource.one_signed_chart_transfers_a_compact_zero_moment_to_the_physical_source
      S hS hFrames p z hz
  refine ⟨r, hr, ?_⟩
  intro K C
  refine ⟨hKt, hC, hCs, hfin, ?_⟩
  intro ψ hψ hcompact hsupp Dψ β
  obtain ⟨hβ, _, _, htrace, hcharts⟩ := hcore β
  refine ⟨hβ, ?_⟩
  intro a
  refine ⟨htrace, ?_⟩
  let E : ∀ y : Model 4, Model 4 →L[ℝ] TangentSpace (𝓡 4) (c.symm y) :=
    fun y => mfderivWithin (𝓡 4) (𝓡 4) c.symm c.target y
  let B : Model 4 → Model 4 [⋀^Fin 2]→L[ℝ] ℝ :=
    fun y => (β.val (c.symm y)).compContinuousLinearMap (E y)
  let basis := fun (q : P) (i : Fin 4) => j q (e q i)
  let f := fun y : Model 4 => basis (c.symm y)
  let ρ := fun y => Real.sqrt (ASDGeometry.chartMetricGram G g p y).det
  let w := fun y => ε (c.symm y) * ρ y
  let t₁ : Fin 4 → Fin 4 := ![1,0,0,0]
  let t₂ : Fin 4 → Fin 4 := ![2,3,1,2]
  let t₃ : Fin 4 → Fin 4 := ![3,2,3,1]
  let row := fun (y : Model 4) (v : Fin 4 → Model 4) (i : Fin 4) =>
    extDeriv B y ![v (t₁ i), v (t₂ i), v (t₃ i)]
  let moment := fun (y : Model 4) (v : Fin 4 → Model 4) =>
    ∑ i : Fin 4, fderiv ℝ ψ y (v i) * row y v i
  let H := fun y => w y * moment y (f y)
  let Y := fun q : P => ⟪Dψ q, δ a q⟫_ℝ
  have hdet (y : Model 4) (hy : y ∈ tsupport ψ) :
      w y * Matrix.det (fun i k : Fin 4 => (f y k).ofLp i) = s :=
    (hsign y (hsupp hy)).2
  have hmoment :=
    OriginalOnlyOneFrameDeterminantEntersTheRegularScalarMoment.only_one_frame_determinant_enters_the_regular_scalar_moment
      G g β.val β.property.2.1 p ψ hψ hcompact (hsupp.trans hKt)
  have hnorm := hmoment.2 f w s hdet
  have hInt : Integrable H volume := hnorm.2.1
  have hzero : (∫ y, H y) = 0 := hnorm.2.2
  have hsupport : support H ⊆ K :=
    (support_of_weighted_test ψ w f (fun y => row y (f y))).trans hsupp
  have hEq : ∀ᵐ q ∂μ, (q ∈ c.source → H (c q) = ρ (c q) * Y q) ∧
      (q ∉ c.source → Y q = 0) := by
    filter_upwards [htrace, (hcharts p).2] with q ht hrow
    change δ a q = traceRead β q at ht
    constructor
    · intro hq
      have hf : f (c q) = basis q := congrArg basis (c.left_inv hq)
      have hw : w (c q) = ε q * ρ (c q) := by
        change ε (c.symm (c q)) * ρ (c q) = _
        rw [c.left_inv hq]
      have hD : Dψ q = (WithLp.toLp 2
          (fun i : Fin 4 => fderiv ℝ ψ (c q) (basis q i)) : V₁) := by
        dsimp only [Dψ]
        rw [ite_eq_left hq]
      have hread : moment (c q) (basis q) = ε q * Y q := by
        change moment (c q) (basis q) = ε q * ⟪Dψ q, δ a q⟫_ℝ
        rw [hD, ht]
        exact (hrow hq).2 (fderiv ℝ ψ (c q))
      have hε : ε q = 1 ∨ ε q = -1 := by
        dsimp only [ε]
        split
        · exact Or.inl rfl
        · exact Or.inr rfl
      change w (c q) * moment (c q) (f (c q)) = ρ (c q) * Y q
      rw [hf, hw, hread]
      exact cancel_orientation _ _ _ hε
    · intro hq
      have hD : Dψ q = 0 := by
        dsimp only [Dψ]
        rw [ite_eq_right hq]
      change ⟪Dψ q, δ a q⟫_ℝ = 0
      rw [hD, inner_zero_left]
  obtain ⟨hint, heq⟩ := htransfer H Y hInt hsupport hEq
  exact ⟨hint, heq.trans hzero⟩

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
  S.GeometryConditions →
  OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
  let traceRead := fun (β : Core) (q : P) =>
    (WithLp.toLp 2 (fun i : Fin 4 => -(∑ j : Fin 4, readOne β.val q (j,j,i))) : V₁);
  ∃ δ : X →L[ℝ] H₁,
    (∀ x, ∀ᵐ q ∂μ, ∀ i : Fin 4, δ x q i = -(∑ k : Fin 4, A x q (k,k,i))) ∧
    ∀ p : P,
      let c := extChartAt (𝓡 4) p;
      let j : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] Model 4 :=
        fun q => mfderiv (𝓡 4) (𝓡 4) c q;
      ∀ z ∈ c.target, ∃ r : ℝ, 0 < r ∧
        let K := Metric.closedBall z r;
        let C := c.symm '' K;
        K ⊆ c.target ∧ IsCompact C ∧ C ⊆ c.source ∧ μ C < (⊤ : ENNReal) ∧
        ∀ ψ : Model 4 → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ K →
          let Dψ := fun q : P => if q ∈ c.source then
            (WithLp.toLp 2 (fun i : Fin 4 => fderiv ℝ ψ (c q) (j q (e q i))) : V₁) else 0;
          ∀ β : Core, ∃ hβ : graph β ∈ X,
            let a : X := ⟨graph β,hβ⟩;
            (fun q : P => δ a q) =ᵐ[μ] traceRead β ∧
            Integrable (fun q => ⟪Dψ q, δ a q⟫_ℝ) μ ∧ (∫ q, ⟪Dψ q, δ a q⟫_ℝ ∂μ) = 0 := every_smooth_self_dual_core_trace_kills_the_actual_compact_scalar_probe.{u}

end KnotHolonomy.ProofExecution20261113.OriginalEverySmoothSelfDualCoreTraceKillsTheActualCompactScalarProbe
