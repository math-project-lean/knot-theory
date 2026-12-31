import KnotHolonomy.ProofExecution20261113.OriginalFourActualCoreMultipliersHaveOnePhysicalLeibnizDifference
import KnotHolonomy.ProofExecution20261113.OriginalEverySmoothSelfDualCoreTraceKillsTheActualCompactScalarProbe
import KnotHolonomy.ProofExecution20261113.OriginalFourCompactScalarProbesRecoverTheActualSquareIntegrableCovector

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
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 8100

namespace KnotHolonomy.ProofExecution20261113.OriginalOneRegularBallHasAllFourVanishingGradientTraceTests

universe u

open private make_probes plateau from
  KnotHolonomy.ProofExecution20261113.OriginalFourCompactScalarProbesRecoverTheActualSquareIntegrableCovector

private theorem replace_representative
    {P : Type u} [MeasurableSpace P] (μ : Measure P)
    (D f g : P → EuclideanSpace ℝ (Fin 4))
    (heq : f =ᵐ[μ] g)
    (hint : Integrable (fun q => ⟪D q, f q⟫_ℝ) μ)
    (hzero : (∫ q, ⟪D q, f q⟫_ℝ ∂μ) = 0) :
    Integrable (fun q => ⟪D q, g q⟫_ℝ) μ ∧
      (∫ q, ⟪D q, g q⟫_ℝ ∂μ) = 0 := by
  have hpair : (fun q => ⟪D q, f q⟫_ℝ) =ᵐ[μ] (fun q => ⟪D q, g q⟫_ℝ) := by
    filter_upwards [heq] with q hq
    exact congrArg (fun v => ⟪D q, v⟫_ℝ) hq
  exact ⟨hint.congr hpair, (integral_congr_ae hpair.symm).trans hzero⟩

theorem one_regular_ball_has_all_four_vanishing_gradient_trace_tests :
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
  OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
  let traceRead := fun (β : Core) (q : P) =>
    (WithLp.toLp 2 (fun i : Fin 4 => -(∑ j : Fin 4, readOne β.val q (j,j,i))) : V₁);
  ∀ p : P,
    let c := extChartAt (𝓡 4) p;
    let j : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] Model 4 :=
      fun q => mfderiv (𝓡 4) (𝓡 4) c q;
    ∀ z ∈ c.target, ∃ R : ℝ, 0 < R ∧
      let K := Metric.closedBall z (R / 2);
      K ⊆ c.target ∧ ∃ (χ : Model 4 → ℝ) (D : Fin 4 → P → V₁),
      ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ K ∧ χ z = 1 ∧
      (∀ i q, q ∈ c.source → c q ∈ K → ∀ l, D i q l = j q (e q l) i) ∧
      ∀ (Y : Fin 4 → Model 4 → ℝ), (∀ i, ContDiffOn ℝ ∞ (Y i) c.target) →
      ∀ β : Core, ∃ (Γ : Core) (H : Fin 4 → Core),
        (∀ q : P, Γ.val q = (if q ∈ c.source then χ (c q) else 0) • β.val q) ∧
        (∀ i q, (H i).val q = Y i (c q) • Γ.val q) ∧
        (∀ q : P, q ∈ c.source → c q ∈ K → ∀ i l : Fin 4,
          traceRead (H i) q l = Y i (c q) * traceRead Γ q l -
            ∑ k : Fin 4, fderiv ℝ (Y i) (c q) (j q (e q k)) * Γ.val q ![e q k,e q l]) ∧
        (∀ q : P, (q ∉ c.source ∨ c q ∉ K) →
          Γ.val q = 0 ∧ traceRead Γ q = 0 ∧ ∀ i, traceRead (H i) q = 0) ∧
        ∀ i, Integrable (fun q => ⟪D i q, traceRead (H i) q⟫_ℝ) μ ∧
          (∫ q, ⟪D i q, traceRead (H i) q⟫_ℝ ∂μ) = 0 := by
  classical
  intro K₀ disk ν omega S hS G M P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  intro g μ V₂ V₃ V₁ F e Dref tensor hodge readZero readOne Core hFrames traceRead p c j z hz
  obtain ⟨_δ, _, htests⟩ :=
    OriginalEverySmoothSelfDualCoreTraceKillsTheActualCompactScalarProbe.every_smooth_self_dual_core_trace_kills_the_actual_compact_scalar_probe
      S hS hFrames
  obtain ⟨R, hR, htarget, _, _, _, htest⟩ := htests p z hz
  obtain ⟨ψ, hψ⟩ := make_probes z R hR
  have hr : 0 < R / 2 := half_pos hR
  obtain ⟨χ, hχ, hc, hs, hnear⟩ := plateau z (R / 2) hr
  have hz₀ : z ∈ Metric.closedBall z (R / 2 / 2) :=
    Metric.mem_closedBall_self (half_pos hr).le
  have hone : χ z = 1 := (hnear z hz₀).self_of_nhds
  let D := fun (i : Fin 4) (q : P) => if q ∈ c.source then
    (WithLp.toLp 2 (fun l : Fin 4 => fderiv ℝ (ψ i) (c q) (j q (e q l))) : V₁) else 0

  -- The tests use the outer ball. The coefficient and all core products
  -- will be supported on the same inner ball where the tests are linear.
  refine ⟨R, hR, ?_⟩
  intro K
  have hsub : K ⊆ Metric.closedBall z R := Metric.closedBall_subset_closedBall (by linarith)
  have hK : K ⊆ c.target := hsub.trans htarget
  refine ⟨hK, χ, D, hχ, hc, hs.subset, hone, ?_, ?_⟩
  · intro i q hq hw l
    have hd : fderiv ℝ (ψ i) (c q) = EuclideanSpace.proj i :=
      (hψ i).2.2.2 (c q) hw
    unfold D
    rw [ite_eq_left hq, hd]
    rfl
  · intro Y hY β
    obtain ⟨Γ, H, hΓ, hH, hdiff, hoff⟩ :=
      OriginalFourActualCoreMultipliersHaveOnePhysicalLeibnizDifference.four_actual_core_multipliers_have_one_physical_leibniz_difference
        S hS hFrames p z R hR hK χ hχ hc hs.subset Y hY β
    refine ⟨Γ, H, hΓ, hH, hdiff, hoff, ?_⟩
    intro i
    obtain ⟨hd, hcompact, hsup, _⟩ := hψ i
    obtain ⟨_hmem, heq, hint, hzero⟩ := htest (ψ i) hd hcompact hsup (H i)
    exact replace_representative μ (D i) _ (traceRead (H i)) heq hint hzero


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
  OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
  let traceRead := fun (β : Core) (q : P) =>
    (WithLp.toLp 2 (fun i : Fin 4 => -(∑ j : Fin 4, readOne β.val q (j,j,i))) : V₁);
  ∀ p : P,
    let c := extChartAt (𝓡 4) p;
    let j : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] Model 4 :=
      fun q => mfderiv (𝓡 4) (𝓡 4) c q;
    ∀ z ∈ c.target, ∃ R : ℝ, 0 < R ∧
      let K := Metric.closedBall z (R / 2);
      K ⊆ c.target ∧ ∃ (χ : Model 4 → ℝ) (D : Fin 4 → P → V₁),
      ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ K ∧ χ z = 1 ∧
      (∀ i q, q ∈ c.source → c q ∈ K → ∀ l, D i q l = j q (e q l) i) ∧
      ∀ (Y : Fin 4 → Model 4 → ℝ), (∀ i, ContDiffOn ℝ ∞ (Y i) c.target) →
      ∀ β : Core, ∃ (Γ : Core) (H : Fin 4 → Core),
        (∀ q : P, Γ.val q = (if q ∈ c.source then χ (c q) else 0) • β.val q) ∧
        (∀ i q, (H i).val q = Y i (c q) • Γ.val q) ∧
        (∀ q : P, q ∈ c.source → c q ∈ K → ∀ i l : Fin 4,
          traceRead (H i) q l = Y i (c q) * traceRead Γ q l -
            ∑ k : Fin 4, fderiv ℝ (Y i) (c q) (j q (e q k)) * Γ.val q ![e q k,e q l]) ∧
        (∀ q : P, (q ∉ c.source ∨ c q ∉ K) →
          Γ.val q = 0 ∧ traceRead Γ q = 0 ∧ ∀ i, traceRead (H i) q = 0) ∧
        ∀ i, Integrable (fun q => ⟪D i q, traceRead (H i) q⟫_ℝ) μ ∧
          (∫ q, ⟪D i q, traceRead (H i) q⟫_ℝ ∂μ) = 0 := one_regular_ball_has_all_four_vanishing_gradient_trace_tests.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneRegularBallHasAllFourVanishingGradientTraceTests
