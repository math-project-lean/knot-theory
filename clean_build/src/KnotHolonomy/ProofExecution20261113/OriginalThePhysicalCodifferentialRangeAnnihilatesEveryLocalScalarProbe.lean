import KnotHolonomy.ProofExecution20261113.OriginalARegularScalarProbePassesToOneActualSquareIntegrableLimit
import KnotHolonomy.ProofExecution20261113.OriginalEverySmoothSelfDualCoreTraceKillsTheActualCompactScalarProbe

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

namespace KnotHolonomy.ProofExecution20261113.OriginalThePhysicalCodifferentialRangeAnnihilatesEveryLocalScalarProbe

universe u

section Test

variable {Ω : Type*} [MeasurableSpace Ω]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/- Include integrability in the submodule itself.  No evaluation on a
nonintegrable pair is used to prove additivity of the zero moment. -/
private def tested (D : Ω → V) (μ : Measure Ω) : Submodule ℝ (Lp V 2 μ) where
  carrier := {y | Integrable (fun q => ⟪D q, y q⟫_ℝ) μ ∧ (∫ q, ⟪D q, y q⟫_ℝ ∂μ) = 0}
  zero_mem' := by
    have he : (fun q => ⟪D q, (0 : Lp V 2 μ) q⟫_ℝ) =ᵐ[μ] (0 : Ω → ℝ) := by
      filter_upwards [Lp.coeFn_zero V 2 μ] with q hq
      change (0 : Lp V 2 μ) q = 0 at hq
      change ⟪D q, (0 : Lp V 2 μ) q⟫_ℝ = 0
      rw [hq, inner_zero_right]
    exact ⟨(integrable_zero Ω ℝ μ).congr he.symm, (integral_congr_ae he).trans (by simp)⟩
  add_mem' := by
    rintro x y ⟨hx, h₁⟩ ⟨hy, h₂⟩
    have he : (fun q => ⟪D q, (x + y) q⟫_ℝ) =ᵐ[μ]
        (fun q => ⟪D q, x q⟫_ℝ + ⟪D q, y q⟫_ℝ) := by
      filter_upwards [Lp.coeFn_add x y] with q hq
      change (x + y) q = x q + y q at hq
      rw [hq, inner_add_right]
    refine ⟨(hx.add hy).congr he.symm, (integral_congr_ae he).trans ?_⟩
    rw [integral_add hx hy, h₁, h₂, add_zero]
  smul_mem' := by
    rintro t x ⟨hx, h₁⟩
    have he : (fun q => ⟪D q, (t • x) q⟫_ℝ) =ᵐ[μ] (fun q => t * ⟪D q, x q⟫_ℝ) := by
      filter_upwards [Lp.coeFn_smul t x] with q hq
      change (t • x) q = t • x q at hq
      rw [hq, real_inner_smul_right]
    refine ⟨(hx.const_mul t).congr he.symm, (integral_congr_ae he).trans ?_⟩
    rw [integral_const_mul, h₁, mul_zero]

end Test

/- Work in the actual graph domain.  First lift elements of the algebraic
span to its closure, then use the same inclusion on the approximating
sequence.  The map is used only on this domain. -/
private theorem from_generators {E H : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    {ι : Type*} (graph : ι → E) (W : Submodule ℝ H)
    (δ : (Submodule.span ℝ (range graph)).topologicalClosure →L[ℝ] H)
    (hgen : ∀ i, ∃ hi : graph i ∈ (Submodule.span ℝ (range graph)).topologicalClosure,
      δ ⟨graph i, hi⟩ ∈ W)
    (hlim : ∀ (Y : ℕ → H) (y : H), Tendsto Y atTop (𝓝 y) →
      (∀ n, Y n ∈ W) → y ∈ W) :
    ∀ x, δ x ∈ W := by
  let S := Submodule.span ℝ (range graph)
  let X := S.topologicalClosure
  let lift : ∀ x : E, x ∈ S → X := fun x hx => ⟨x, S.le_topologicalClosure hx⟩
  have hspan : ∀ x : E, ∀ hx : x ∈ S, δ (lift x hx) ∈ W := by
    intro x hx
    refine Submodule.span_induction (R := ℝ) (s := range graph)
      (p := fun z hz => δ (lift z hz) ∈ W) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨i, rfl⟩
      obtain ⟨_, hi⟩ := hgen i
      exact hi
    · change δ 0 ∈ W
      rw [map_zero]
      exact W.zero_mem
    · intro a b ha hb ha' hb'
      change δ (lift a ha + lift b hb) ∈ W
      rw [map_add]
      exact W.add_mem ha' hb'
    · intro t a ha ha'
      change δ (t • lift a ha) ∈ W
      rw [map_smul]
      exact W.smul_mem t ha'
  intro x
  have hx : x.val ∈ closure (S : Set E) := by
    rw [← Submodule.topologicalClosure_coe]
    exact x.property
  obtain ⟨u, hu, ht⟩ := mem_closure_iff_seq_limit.mp hx
  let a : ℕ → X := fun n => lift (u n) (hu n)
  have ha : Tendsto a atTop (𝓝 x) := tendsto_subtype_rng.mpr ht
  exact hlim (fun n => δ (a n)) (δ x) ((δ.continuous.tendsto x).comp ha)
    (fun n => hspan (u n) (hu n))

theorem the_physical_codifferential_range_annihilates_every_local_scalar_probe :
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
          (∀ a : X, Integrable (fun q => ⟪Dψ q, δ a q⟫_ℝ) μ ∧
            (∫ q, ⟪Dψ q, δ a q⟫_ℝ ∂μ) = 0) ∧
          ∀ δ' : X →L[ℝ] H₁,
            (∀ x, ∀ᵐ q ∂μ, ∀ i : Fin 4, δ' x q i = -(∑ k : Fin 4, A x q (k,k,i))) →
            δ' = δ ∧ ∀ y ∈ range δ',
              Integrable (fun q => ⟪Dψ q, y q⟫_ℝ) μ ∧ (∫ q, ⟪Dψ q, y q⟫_ℝ ∂μ) = 0 := by
  intro K₀ disk ν omega S G M P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  intro g μ V₂ V₃ V₁ H₂ H₃ H₁ F ε e Dref tensor hodge readZero readOne Core graph X A hS hFrames
  obtain ⟨δ, hδ, hlocal⟩ :=
    OriginalEverySmoothSelfDualCoreTraceKillsTheActualCompactScalarProbe.every_smooth_self_dual_core_trace_kills_the_actual_compact_scalar_probe
      S hS hFrames
  refine ⟨δ, hδ, ?_⟩
  intro p c j z hz
  obtain ⟨r, hr, hK, hC, hCs, hμ, htests⟩ := hlocal p z hz
  refine ⟨r, hr, ?_⟩
  intro K C
  refine ⟨hK, hC, hCs, hμ, ?_⟩
  intro ψ hψ hc hs Dψ
  obtain ⟨_, _, _, _, hpass⟩ :=
    OriginalARegularScalarProbePassesToOneActualSquareIntegrableLimit.a_regular_scalar_probe_passes_to_one_actual_square_integrable_limit
      S hS hFrames p K (isCompact_closedBall z r) hK hC hCs hμ ψ hψ hc hs
  have htotal : ∀ a : X, δ a ∈ tested Dψ μ := by
    refine from_generators graph (tested Dψ μ) δ ?_ hpass
    intro β
    obtain ⟨hβ, _, hi, hz'⟩ := htests ψ hψ hc hs β
    exact ⟨hβ, hi, hz'⟩
  refine ⟨htotal, ?_⟩
  intro δ' hδ'
  have he : δ' = δ := by
    apply ContinuousLinearMap.ext
    intro x
    apply Lp.ext
    filter_upwards [hδ' x, hδ x] with q hq hq'
    apply PiLp.ext
    intro i
    exact (hq i).trans (hq' i).symm
  refine ⟨he, ?_⟩
  rintro _ ⟨a, rfl⟩
  rw [he]
  exact htotal a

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
          (∀ a : X, Integrable (fun q => ⟪Dψ q, δ a q⟫_ℝ) μ ∧
            (∫ q, ⟪Dψ q, δ a q⟫_ℝ ∂μ) = 0) ∧
          ∀ δ' : X →L[ℝ] H₁,
            (∀ x, ∀ᵐ q ∂μ, ∀ i : Fin 4, δ' x q i = -(∑ k : Fin 4, A x q (k,k,i))) →
            δ' = δ ∧ ∀ y ∈ range δ',
              Integrable (fun q => ⟪Dψ q, y q⟫_ℝ) μ ∧ (∫ q, ⟪Dψ q, y q⟫_ℝ ∂μ) = 0 := the_physical_codifferential_range_annihilates_every_local_scalar_probe.{u}

end KnotHolonomy.ProofExecution20261113.OriginalThePhysicalCodifferentialRangeAnnihilatesEveryLocalScalarProbe
