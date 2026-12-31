import KnotHolonomy.ProofExecution20261113.OriginalOneMinimumCorrectionSatisfiesAllThePhysicalChartEquations
import KnotHolonomy.ProofExecution20261113.OriginalThePhysicalCodifferentialRangeAnnihilatesEveryLocalScalarProbe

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
open scoped _root_.Topology ContDiff Manifold BigOperators NNReal Pointwise Matrix.Norms.Elementwise InnerProductSpace

open scoped Classical

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSelectedPhysicalCorrectionSolvesBothActualRegularRows

universe u

-- The graph equation determines the component of any solution in the
-- range. In particular this argument does not assume injectivity of δ.
private theorem equality_in_the_range
    {D V : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (δ : D →L[ℝ] V) (y v : V)
    (hy : y ∈ Set.range δ) (hv : v ∈ Set.range δ)
    (he : ∀ a : D, ⟪y, δ a⟫_ℝ = ⟪v, δ a⟫_ℝ) :
    y = v := by
  obtain ⟨a, ha⟩ := hy
  obtain ⟨b, hb⟩ := hv
  have h : ⟪y - v, δ (a - b)⟫_ℝ = 0 := by
    rw [inner_sub_left, he (a - b), sub_self]
  rw [map_sub, ha, hb] at h
  exact sub_eq_zero.mp (inner_self_eq_zero.mp h)

-- Only the source, the inverse on that source, and the derivatives in
-- the chosen four directions matter for this support calculation.
private theorem scalar_support
    {Ω : Type*} [TopologicalSpace Ω]
    (U : Set Ω) (c : Ω → Model 4) (s : Model 4 → Ω)
    (v : Ω → Fin 4 → Model 4)
    (K : Set (Model 4)) (ψ : Model 4 → ℝ)
    (hinv : ∀ q ∈ U, s (c q) = q)
    (hC : IsClosed (s '' K)) (hψ : tsupport ψ ⊆ K) :
    let D := fun q : Ω => if q ∈ U then
      (WithLp.toLp 2 (fun i : Fin 4 => fderiv ℝ ψ (c q) (v q i)) :
        EuclideanSpace ℝ (Fin 4)) else 0;
    tsupport D ⊆ s '' K := by
  intro D
  have hsupp : Function.support D ⊆ s '' K := by
    intro q hq
    by_contra hout
    apply hq
    by_cases hs : q ∈ U
    · have hn : c q ∉ tsupport ψ :=
        fun h => hout ⟨c q, hψ h, hinv q hs⟩
      have hd : fderiv ℝ ψ (c q) = 0 := fderiv_of_notMem_tsupport ℝ hn
      dsimp only [D]
      rw [ite_eq_left hs]
      apply PiLp.ext
      intro i
      change fderiv ℝ ψ (c q) (v q i) = 0
      rw [hd, _root_.zero_apply]
    · dsimp only [D]
      exact ite_eq_right hs
  exact closure_minimal hsupp hC

section Pairings

variable {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]

-- The unprojected probe has an actual L² reading. The resulting
-- integrability holds even for incompatible right hand sides.
private theorem integrable_unprojected
    (f : Lp E 2 μ) (v : Ω → E) (hv : MemLp v 2 μ) :
    Integrable (fun q => ⟪f q, v q⟫_ℝ) μ := by
  refine (L2.integrable_inner (𝕜 := ℝ) f (hv.toLp v)).congr ?_
  filter_upwards [hv.coeFn_toLp] with q hq
  exact congrArg (fun w : E => ⟪f q, w⟫_ℝ) hq

-- The scalar lemma uses the opposite order of the arguments. Reverse
-- it on the nose, without choosing a different representative of y.
private theorem scalar_pairing
    (y D : Ω → E)
    (h : Integrable (fun q => ⟪D q, y q⟫_ℝ) μ ∧ (∫ q, ⟪D q, y q⟫_ℝ ∂μ) = 0) :
    Integrable (fun q => ⟪y q, D q⟫_ℝ) μ ∧ (∫ q, ⟪y q, D q⟫_ℝ ∂μ) = 0 := by
  have he : (fun q => ⟪y q, D q⟫_ℝ) = (fun q => ⟪D q, y q⟫_ℝ) :=
    funext fun q => real_inner_comm (D q) (y q)
  rw [he]
  exact h

-- Integrability of both summands is essential for the Bochner integral.
-- The resulting equality still holds before testing compatibility.
private theorem combined_pairing
    (y D T : Ω → E)
    (hD : Integrable (fun q => ⟪y q, D q⟫_ℝ) μ)
    (hz : (∫ q, ⟪y q, D q⟫_ℝ ∂μ) = 0)
    (hT : Integrable (fun q => ⟪y q, T q⟫_ℝ) μ) :
    Integrable (fun q => ⟪y q, D q + T q⟫_ℝ) μ ∧
    (∫ q, ⟪y q, D q + T q⟫_ℝ ∂μ) = (∫ q, ⟪y q, T q⟫_ℝ ∂μ) := by
  have he : (fun q => ⟪y q, D q + T q⟫_ℝ) =
      (fun q => ⟪y q, D q⟫_ℝ + ⟪y q, T q⟫_ℝ) := by
    funext q
    rw [inner_add_right]
  rw [he]
  refine ⟨hD.add hT, ?_⟩
  rw [integral_add hD hT, hz, zero_add]

-- Carry out the integral calculation on the specified representatives,
-- independently of the choice of chart and test tensors.
private theorem tested_pair
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (f : Lp V 2 μ) (y D T : Ω → E) (b g : Ω → V)
    (Compatible SelfDual : Prop)
    (hscalar : Integrable (fun q => ⟪D q, y q⟫_ℝ) μ ∧
      (∫ q, ⟪D q, y q⟫_ℝ ∂μ) = 0)
    (hread : Integrable (fun q => ⟪y q, T q⟫_ℝ) μ ∧
      Integrable (fun q => ⟪f q, b q⟫_ℝ) μ)
    (hg : MemLp g 2 μ)
    (hforce : Compatible →
      (∫ q, ⟪y q, T q⟫_ℝ ∂μ) = -(∫ q, ⟪f q, b q⟫_ℝ ∂μ) ∧
      (SelfDual → (∫ q, ⟪y q, T q⟫_ℝ ∂μ) = -(∫ q, ⟪f q, g q⟫_ℝ ∂μ))) :
    Integrable (fun q => ⟪y q, D q⟫_ℝ) μ ∧
    (∫ q, ⟪y q, D q⟫_ℝ ∂μ) = 0 ∧
    Integrable (fun q => ⟪y q, T q⟫_ℝ) μ ∧
    Integrable (fun q => ⟪y q, D q + T q⟫_ℝ) μ ∧
    Integrable (fun q => ⟪f q, b q⟫_ℝ) μ ∧
    Integrable (fun q => ⟪f q, g q⟫_ℝ) μ ∧
    (∫ q, ⟪y q, D q + T q⟫_ℝ ∂μ) =
      (∫ q, ⟪y q, T q⟫_ℝ ∂μ) ∧
    (Compatible →
      (∫ q, ⟪y q, T q⟫_ℝ ∂μ) = -(∫ q, ⟪f q, b q⟫_ℝ ∂μ) ∧
      (∫ q, ⟪y q, D q + T q⟫_ℝ ∂μ) =
        -(∫ q, ⟪f q, b q⟫_ℝ ∂μ) ∧
      (SelfDual →
        (∫ q, ⟪y q, T q⟫_ℝ ∂μ) = -(∫ q, ⟪f q, g q⟫_ℝ ∂μ) ∧
        (∫ q, ⟪y q, D q + T q⟫_ℝ ∂μ) =
          -(∫ q, ⟪f q, g q⟫_ℝ ∂μ))) := by
  have hD := scalar_pairing (Ω := Ω) (E := E) (μ := μ) y D hscalar
  have hsum := combined_pairing (Ω := Ω) (E := E) (μ := μ) y D T hD.1 hD.2 hread.1
  have hraw := integrable_unprojected (Ω := Ω) (E := V) (μ := μ) f g hg
  refine ⟨hD.1, hD.2, hread.1, hsum.1, hread.2, hraw, hsum.2, ?_⟩
  intro hf
  have h := hforce hf
  exact ⟨h.1, hsum.2.trans h.1, fun hs => ⟨h.2 hs, hsum.2.trans (h.2 hs)⟩⟩

end Pairings

/-- A single correction and a single ball for both regular weak equations.
The scalar equation, and elimination of its contribution in the combined
test, hold on the entire source space. The forcing equation requires
compatibility, and removal of the test projection uses actual self-duality. -/
theorem the_selected_physical_correction_solves_both_actual_regular_rows :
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
  let ZeroTrace := fun a : X => ∀ᵐ q ∂μ, ∀ i : Fin 4, (∑ j : Fin 4, A a q (j,j,i)) = 0;
  let Compatible := fun f : H₂ => ∀ a : X, ZeroTrace a → ⟪f, Z a⟫_ℝ = 0;
  ∃ (δ : X →L[ℝ] H₁) (c₀ : ℝ) (correct : H₂ →L[ℝ] H₁),
    (∀ x : X, ∀ᵐ q ∂μ, ∀ i : Fin 4, δ x q i = -(∑ j : Fin 4, A x q (j,j,i))) ∧
    0 < c₀ ∧
    (∀ f, correct f ∈ Set.range δ) ∧
    (∀ f, ‖correct f‖ ^ 2 ≤ ‖f‖ ^ 2 / c₀) ∧
    (∀ f, Tests f (correct f) ↔ Compatible f) ∧
    (∀ f y, Tests f y → y ∈ Set.range δ → y = correct f) ∧
    ∀ p : P,
      let chart := extChartAt (𝓡 4) p;
      let j : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] Model 4 :=
        fun q => mfderiv (𝓡 4) (𝓡 4) chart q;
      ∀ z ∈ chart.target, ∃ r : ℝ, 0 < r ∧
        let K := Metric.closedBall z r;
        let C := chart.symm '' K;
        IsCompact K ∧ K ⊆ chart.target ∧ IsCompact C ∧ C ⊆ chart.source ∧ μ C < (⊤ : ENNReal) ∧
        ∀ (ψ : Model 4 → ℝ) (a : Model 4 → (Model 4 [⋀^Fin 2]→L[ℝ] ℝ)),
          ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ K →
          ContDiff ℝ ∞ a → HasCompactSupport a → tsupport a ⊆ K →
          let Dψ := fun q : P => if q ∈ chart.source then
            (WithLp.toLp 2 (fun i : Fin 4 => fderiv ℝ ψ (chart q) (j q (e q i))) : V₁) else 0;
          tsupport Dψ ⊆ C ∧
          ∃ (γ : F) (β : Core) (x : X),
            (∀ q : P, q ∉ C → γ q = 0) ∧
            CovariantSobolev.SmoothTensor ℝ (tensor γ) ∧
            (∀ q : P, q ∈ chart.source → γ q = (a (chart q)).compContinuousLinearMap (j q)) ∧
            (∀ w ∈ chart.target, ∀ (i k : Fin 4),
              γ (chart.symm w)
                ![KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.chartFrame p w i,
                  KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.chartFrame p w k] =
                a w ![EuclideanSpace.basisFun (Fin 4) ℝ i, EuclideanSpace.basisFun (Fin 4) ℝ k]) ∧
            (∀ q : P, β.val q = (1 / 2 : ℝ) • (γ q + hodge γ q)) ∧
            (∀ q : P, q ∉ C → β.val q = 0) ∧
            x.val = graph β ∧ Z x = β.property.2.2.2.2.1.toLp (readZero β.val) ∧
            (fun q : P => δ x q) =ᵐ[μ] traceRead β ∧
            MemLp (readZero γ) 2 μ ∧ MemLp (readOne γ) 2 μ ∧
            ∀ f : H₂,
              let y := correct f;
              Integrable (fun q => ⟪y q, Dψ q⟫_ℝ) μ ∧
              (∫ q, ⟪y q, Dψ q⟫_ℝ ∂μ) = 0 ∧
              Integrable (fun q => ⟪y q, traceRead β q⟫_ℝ) μ ∧
              Integrable (fun q => ⟪y q, Dψ q + traceRead β q⟫_ℝ) μ ∧
              Integrable (fun q => ⟪f q, readZero β.val q⟫_ℝ) μ ∧
              Integrable (fun q => ⟪f q, readZero γ q⟫_ℝ) μ ∧
              (∫ q, ⟪y q, Dψ q + traceRead β q⟫_ℝ ∂μ) =
                (∫ q, ⟪y q, traceRead β q⟫_ℝ ∂μ) ∧
              (Compatible f →
                (∫ q, ⟪y q, traceRead β q⟫_ℝ ∂μ) = -(∫ q, ⟪f q, readZero β.val q⟫_ℝ ∂μ) ∧
                (∫ q, ⟪y q, Dψ q + traceRead β q⟫_ℝ ∂μ) =
                  -(∫ q, ⟪f q, readZero β.val q⟫_ℝ ∂μ) ∧
                ((∀ᵐ q ∂μ, ∀ i : Fin 6, f q i = ε q * f q (ASDGeometry.complementaryPair i)) →
                  (∫ q, ⟪y q, traceRead β q⟫_ℝ ∂μ) = -(∫ q, ⟪f q, readZero γ q⟫_ℝ ∂μ) ∧
                  (∫ q, ⟪y q, Dψ q + traceRead β q⟫_ℝ ∂μ) =
                    -(∫ q, ⟪f q, readZero γ q⟫_ℝ ∂μ))) := by
  classical
  intro K₀ disk ν omega S hS G M P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  intro g μ V₂ V₃ V₁ H₂ H₃ H₁ F ε e Dref tensor hodge readZero readOne
    Core graph X A Z hFrames traceRead Tests ZeroTrace Compatible
  obtain ⟨star, hStarData⟩ :=
    OriginalOneMinimumCorrectionSatisfiesAllThePhysicalChartEquations.one_minimum_correction_satisfies_all_the_physical_chart_equations
      S hS hFrames
  -- Keep the original conjunctions intact. Group projections by the
  -- adjoint graph, the coercive estimate, and the physical tests.
  obtain ⟨Jplus, δ, Pplus, Gplus, J, proj, c, solve, correct, hData⟩ :=
    hStarData.2.2.2.2.2.2.2
  have htrace := hData.2.2.1
  have hGraphData := hData.2.2.2.2.2.2.2.2.2.2
  have hmem := hGraphData.1
  have hKerData := hGraphData.2.2.2.2.2.2.2
  have hGapData := hKerData.2.2.2.2.2.2.2
  have hc := hGapData.1
  have hRangeData := hGapData.2.2.2.2.2
  have hRange := hRangeData.1
  have hCbound := hRangeData.2.1
  have hInt := hRangeData.2.2.1
  have hTestGraph := hRangeData.2.2.2.1
  have hEx := hRangeData.2.2.2.2.1
  have hPairData := hRangeData.2.2.2.2.2.2.2.2
  have hPairMem := hPairData.1
  have hCharts := hPairData.2.2.2.2.2.2.2.2.2

  -- Compare the graph fibers directly. The witness of compatibility
  -- for an arbitrary solution is that same solution.
  have hiff (f : H₂) : Tests f (correct f) ↔ Compatible f :=
    (hTestGraph f (correct f)).trans (hPairMem f)
  have hunique (f : H₂) (y : H₁) (ht : Tests f y) (hy : y ∈ Set.range δ) :
      y = correct f := by
    have hf : Compatible f := (hEx f).mp ⟨y, ht⟩
    have hleft := (hmem y (-Pplus f)).mp ((hTestGraph f y).mp ht)
    have hright := (hmem (correct f) (-Pplus f)).mp ((hPairMem f).mpr hf)
    exact equality_in_the_range (D := X) (V := H₁) δ y (correct f) hy
      (hRange f) (fun a => (hleft a).trans (hright a).symm)
  refine ⟨δ, c, correct, htrace, hc, hRange, hCbound, hiff, hunique, ?_⟩

  obtain ⟨_δ₀, hScalarData⟩ :=
    OriginalThePhysicalCodifferentialRangeAnnihilatesEveryLocalScalarProbe.the_physical_codifferential_range_annihilates_every_local_scalar_probe
      S hS hFrames
  intro p chart j z hz
  obtain ⟨r, hr, hBall⟩ := hScalarData.2 p z hz
  refine ⟨r, hr, ?_⟩
  intro K C
  have hK : K ⊆ chart.target := hBall.1
  have hC : IsCompact C := hBall.2.1
  refine ⟨isCompact_closedBall z r, hK, hC, hBall.2.2.1, hBall.2.2.2.1, ?_⟩
  intro ψ a hψ hψc hψK ha hac haK Dψ
  have hDt : tsupport Dψ ⊆ C :=
    scalar_support (Ω := P) chart.source chart chart.symm
      (fun q i => j q (e q i)) K ψ (fun _ h => chart.left_inv h) hC.isClosed hψK
  refine ⟨hDt, ?_⟩
  have hlocal := hBall.2.2.2.2 ψ hψ hψc hψK
  have hδD := (hlocal.2 δ htrace).2
  have haT : tsupport a ⊆ chart.target := haK.trans hK
  obtain ⟨γ, β, x, hProbe⟩ := hCharts p a ha hac haT

  -- Preserve the physical graph lift. Only enlarge the set outside
  -- which the two fields are known to vanish.
  have himage : chart.symm '' tsupport a ⊆ C := Set.image_mono haK
  have hProjected := hProbe.2.2.2.2
  have hLift := hProjected.2.2
  have hRead := hLift.2.2.2.2.2
  have hγC (q : P) (hq : q ∉ C) : γ q = 0 :=
    hProbe.1 q (fun h => hq (himage h))
  have hβC (q : P) (hq : q ∉ C) : β.val q = 0 :=
    hProjected.2.1 q (fun h => hq (himage h))
  refine ⟨γ, β, x, hγC, hProbe.2.1, hProbe.2.2.1, hProbe.2.2.2.1,
    hProjected.1, hβC, hLift.1, hLift.2.1, hLift.2.2.1, hRead.1, hRead.2.1, ?_⟩
  intro f y
  refine tested_pair (Ω := P) (E := V₁) (V := V₂) (μ := μ)
    f (fun q => y q) Dψ (traceRead β) (readZero β.val) (readZero γ)
    (Compatible f) (∀ᵐ q ∂μ, ∀ i : Fin 6, f q i = ε q * f q (ASDGeometry.complementaryPair i))
    (hδD y (hRange f)) (hInt f y β) hRead.1 ?_
  intro hf
  have hforcing := (hRead.2.2 f hf).2.2.2.2
  exact ⟨hforcing.1, hforcing.2.2⟩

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
  let ZeroTrace := fun a : X => ∀ᵐ q ∂μ, ∀ i : Fin 4, (∑ j : Fin 4, A a q (j,j,i)) = 0;
  let Compatible := fun f : H₂ => ∀ a : X, ZeroTrace a → ⟪f, Z a⟫_ℝ = 0;
  ∃ (δ : X →L[ℝ] H₁) (c₀ : ℝ) (correct : H₂ →L[ℝ] H₁),
    (∀ x : X, ∀ᵐ q ∂μ, ∀ i : Fin 4, δ x q i = -(∑ j : Fin 4, A x q (j,j,i))) ∧
    0 < c₀ ∧
    (∀ f, correct f ∈ Set.range δ) ∧
    (∀ f, ‖correct f‖ ^ 2 ≤ ‖f‖ ^ 2 / c₀) ∧
    (∀ f, Tests f (correct f) ↔ Compatible f) ∧
    (∀ f y, Tests f y → y ∈ Set.range δ → y = correct f) ∧
    ∀ p : P,
      let chart := extChartAt (𝓡 4) p;
      let j : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] Model 4 :=
        fun q => mfderiv (𝓡 4) (𝓡 4) chart q;
      ∀ z ∈ chart.target, ∃ r : ℝ, 0 < r ∧
        let K := Metric.closedBall z r;
        let C := chart.symm '' K;
        IsCompact K ∧ K ⊆ chart.target ∧ IsCompact C ∧ C ⊆ chart.source ∧ μ C < (⊤ : ENNReal) ∧
        ∀ (ψ : Model 4 → ℝ) (a : Model 4 → (Model 4 [⋀^Fin 2]→L[ℝ] ℝ)),
          ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ K →
          ContDiff ℝ ∞ a → HasCompactSupport a → tsupport a ⊆ K →
          let Dψ := fun q : P => if q ∈ chart.source then
            (WithLp.toLp 2 (fun i : Fin 4 => fderiv ℝ ψ (chart q) (j q (e q i))) : V₁) else 0;
          tsupport Dψ ⊆ C ∧
          ∃ (γ : F) (β : Core) (x : X),
            (∀ q : P, q ∉ C → γ q = 0) ∧
            CovariantSobolev.SmoothTensor ℝ (tensor γ) ∧
            (∀ q : P, q ∈ chart.source → γ q = (a (chart q)).compContinuousLinearMap (j q)) ∧
            (∀ w ∈ chart.target, ∀ (i k : Fin 4),
              γ (chart.symm w)
                ![KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.chartFrame p w i,
                  KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.chartFrame p w k] =
                a w ![EuclideanSpace.basisFun (Fin 4) ℝ i, EuclideanSpace.basisFun (Fin 4) ℝ k]) ∧
            (∀ q : P, β.val q = (1 / 2 : ℝ) • (γ q + hodge γ q)) ∧
            (∀ q : P, q ∉ C → β.val q = 0) ∧
            x.val = graph β ∧ Z x = β.property.2.2.2.2.1.toLp (readZero β.val) ∧
            (fun q : P => δ x q) =ᵐ[μ] traceRead β ∧
            MemLp (readZero γ) 2 μ ∧ MemLp (readOne γ) 2 μ ∧
            ∀ f : H₂,
              let y := correct f;
              Integrable (fun q => ⟪y q, Dψ q⟫_ℝ) μ ∧
              (∫ q, ⟪y q, Dψ q⟫_ℝ ∂μ) = 0 ∧
              Integrable (fun q => ⟪y q, traceRead β q⟫_ℝ) μ ∧
              Integrable (fun q => ⟪y q, Dψ q + traceRead β q⟫_ℝ) μ ∧
              Integrable (fun q => ⟪f q, readZero β.val q⟫_ℝ) μ ∧
              Integrable (fun q => ⟪f q, readZero γ q⟫_ℝ) μ ∧
              (∫ q, ⟪y q, Dψ q + traceRead β q⟫_ℝ ∂μ) =
                (∫ q, ⟪y q, traceRead β q⟫_ℝ ∂μ) ∧
              (Compatible f →
                (∫ q, ⟪y q, traceRead β q⟫_ℝ ∂μ) = -(∫ q, ⟪f q, readZero β.val q⟫_ℝ ∂μ) ∧
                (∫ q, ⟪y q, Dψ q + traceRead β q⟫_ℝ ∂μ) =
                  -(∫ q, ⟪f q, readZero β.val q⟫_ℝ ∂μ) ∧
                ((∀ᵐ q ∂μ, ∀ i : Fin 6, f q i = ε q * f q (ASDGeometry.complementaryPair i)) →
                  (∫ q, ⟪y q, traceRead β q⟫_ℝ ∂μ) = -(∫ q, ⟪f q, readZero γ q⟫_ℝ ∂μ) ∧
                  (∫ q, ⟪y q, Dψ q + traceRead β q⟫_ℝ ∂μ) =
                    -(∫ q, ⟪f q, readZero γ q⟫_ℝ ∂μ))) := the_selected_physical_correction_solves_both_actual_regular_rows.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheSelectedPhysicalCorrectionSolvesBothActualRegularRows
