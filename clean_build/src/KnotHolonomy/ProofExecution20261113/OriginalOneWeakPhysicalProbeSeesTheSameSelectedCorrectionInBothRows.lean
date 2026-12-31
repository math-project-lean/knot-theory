import KnotHolonomy.ProofExecution20261113.OriginalMultiplyingTheSamePhysicalCoreByOneRegularScalarTest
import KnotHolonomy.ProofExecution20261113.OriginalThePhysicalCodifferentialRangeAnnihilatesEveryLocalScalarProbe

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

namespace KnotHolonomy.ProofExecution20261113.OriginalOneWeakPhysicalProbeSeesTheSameSelectedCorrectionInBothRows

universe u

-- The scalar row comes with the opposite order of the real pairing.
private theorem scalar_pair
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (y : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ) (D : Ω → EuclideanSpace ℝ (Fin 4))
    (h : Integrable (fun q => ⟪D q, y q⟫_ℝ) μ ∧ (∫ q, ⟪D q, y q⟫_ℝ ∂μ) = 0) :
    Integrable (fun q => ⟪y q, D q⟫_ℝ) μ ∧ (∫ q, ⟪y q, D q⟫_ℝ ∂μ) = 0 := by
  have he : (fun q => ⟪y q, D q⟫_ℝ) = (fun q => ⟪D q, y q⟫_ℝ) :=
    funext fun q => real_inner_comm (D q) (y q)
  rw [he]
  exact h

-- Pass from the graph representative to the pointwise product.
private theorem pair_integrable
    {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f w : Lp E 2 μ) (v : Ω → E) (hw : (fun q => w q) =ᵐ[μ] v) :
    Integrable (fun q => ⟪f q, v q⟫_ℝ) μ := by
  refine (L2.integrable_inner (𝕜 := ℝ) f w).congr ?_
  filter_upwards [hw] with q hq
  exact congrArg (fun t : E => ⟪f q, t⟫_ℝ) hq

/-- Both rows use one graph trace and one compact test. In particular,
the second row is tested only on the core, even for a weak solution. -/
theorem one_weak_physical_probe_sees_the_same_selected_correction_in_both_rows :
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
  let A := fun x : X => (WithLp.ofLp x.val).2;
  let _Z := fun x : X => (WithLp.ofLp x.val).1;
  OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
  let traceRead := fun (β : Core) (q : P) =>
    (WithLp.toLp 2 (fun i : Fin 4 => -(∑ j : Fin 4, readOne β.val q (j,j,i))) : V₁);
  let Tests := fun (f : H₂) (y : H₁) => ∀ β : Core,
    (∫ q, ⟪y q, traceRead β q⟫_ℝ ∂μ) = -(∫ q, ⟪f q, readZero β.val q⟫_ℝ ∂μ);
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
          let χ := fun q : P => if q ∈ c.source then ψ (c q) else 0;
          let Dψ := fun q : P => if q ∈ c.source then
            (WithLp.toLp 2 (fun i : Fin 4 => fderiv ℝ ψ (c q) (j q (e q i))) : V₁) else 0;
          ∀ β : Core,
            let L := fun q : P => (WithLp.toLp 2 (fun i : Fin 4 =>
              χ q * traceRead β q i - ∑ k : Fin 4, Dψ q k * β.val q ![e q k, e q i]) : V₁);
            ∀ (f : H₂) (y : H₁), y ∈ range δ → Tests f y →
              Integrable (fun q => ⟪y q, Dψ q⟫_ℝ) μ ∧
              (∫ q, ⟪y q, Dψ q⟫_ℝ ∂μ) = 0 ∧
              Integrable (fun q => ⟪y q, L q⟫_ℝ) μ ∧
              Integrable (fun q => ⟪f q, χ q • readZero β.val q⟫_ℝ) μ ∧
              (∫ q, ⟪y q, L q⟫_ℝ ∂μ) = -(∫ q, ⟪f q, χ q • readZero β.val q⟫_ℝ ∂μ) := by
  classical
  intro K disk ν omega S hS G M P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  intro g μ V₂ V₃ V₁ H₂ H₃ H₁ F _ε e Dref tensor hodge readZero readOne
    Core graph X A Z hFrames traceRead Tests
  obtain ⟨δ, hδ, hlocal⟩ :=
    OriginalThePhysicalCodifferentialRangeAnnihilatesEveryLocalScalarProbe.the_physical_codifferential_range_annihilates_every_local_scalar_probe
      S hS hFrames
  refine ⟨δ, hδ, ?_⟩
  intro p c j z hz
  obtain ⟨r, hr, hK, hC, hCs, hμ, htests⟩ := hlocal p z hz
  refine ⟨r, hr, ?_⟩
  intro K C
  refine ⟨hK, hC, hCs, hμ, ?_⟩
  intro ψ hd hc hs χ Dψ β L
  obtain ⟨_, _, hmul⟩ :=
    OriginalMultiplyingTheSamePhysicalCoreByOneRegularScalarTest.multiplying_the_same_physical_core_by_one_regular_scalar_test
      S hS hFrames p ψ hd hc (hs.trans hK)
  obtain ⟨β', _, hzread, htrace⟩ := hmul β
  have hD (q : P) (k : Fin 4) :
      Dψ q k = if q ∈ c.source then fderiv ℝ ψ (c q) (j q (e q k)) else 0 := by
    unfold Dψ
    split_ifs <;> rfl
  have hL : traceRead β' = L := by
    funext q
    apply PiLp.ext
    intro i
    change traceRead β' q i =
      χ q * traceRead β q i - ∑ k : Fin 4, Dψ q k * β.val q ![e q k, e q i]
    simp only [hD]
    exact htrace q i
  have hZ : readZero β'.val = fun q => χ q • readZero β.val q := funext hzread
  -- Both L² representatives are obtained from the graph of β' itself.
  have hmem : graph β' ∈ X :=
    (Submodule.span ℝ (range graph)).le_topologicalClosure (Submodule.subset_span ⟨β', rfl⟩)
  let x : X := ⟨graph β', hmem⟩
  have hA : (fun q : P => A x q) =ᵐ[μ] readOne β'.val :=
    β'.property.2.2.2.2.2.coeFn_toLp
  have hδx : (fun q : P => δ x q) =ᵐ[μ] traceRead β' := by
    filter_upwards [hA, hδ x] with q haq hδq
    change A x q = readOne β'.val q at haq
    change δ x q = traceRead β' q
    apply PiLp.ext
    intro i
    change δ x q i = -(∑ k : Fin 4, readOne β'.val q (k,k,i))
    rw [hδq i, haq]
  have hZx : (fun q : P => Z x q) =ᵐ[μ] readZero β'.val :=
    β'.property.2.2.2.2.1.coeFn_toLp
  intro f y hy ht
  obtain ⟨hscalar, hzero⟩ :=
    scalar_pair y Dψ (((htests ψ hd hc hs).2 δ hδ).2 y hy)
  have hl := pair_integrable y (δ x) (traceRead β') hδx
  have hz' := pair_integrable f (Z x) (readZero β'.val) hZx
  have he := ht β'
  rw [hL] at hl he
  rw [hZ] at hz' he
  exact ⟨hscalar, hzero, hl, hz', he⟩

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
  let A := fun x : X => (WithLp.ofLp x.val).2;
  let _Z := fun x : X => (WithLp.ofLp x.val).1;
  OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
  let traceRead := fun (β : Core) (q : P) =>
    (WithLp.toLp 2 (fun i : Fin 4 => -(∑ j : Fin 4, readOne β.val q (j,j,i))) : V₁);
  let Tests := fun (f : H₂) (y : H₁) => ∀ β : Core,
    (∫ q, ⟪y q, traceRead β q⟫_ℝ ∂μ) = -(∫ q, ⟪f q, readZero β.val q⟫_ℝ ∂μ);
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
          let χ := fun q : P => if q ∈ c.source then ψ (c q) else 0;
          let Dψ := fun q : P => if q ∈ c.source then
            (WithLp.toLp 2 (fun i : Fin 4 => fderiv ℝ ψ (c q) (j q (e q i))) : V₁) else 0;
          ∀ β : Core,
            let L := fun q : P => (WithLp.toLp 2 (fun i : Fin 4 =>
              χ q * traceRead β q i - ∑ k : Fin 4, Dψ q k * β.val q ![e q k, e q i]) : V₁);
            ∀ (f : H₂) (y : H₁), y ∈ range δ → Tests f y →
              Integrable (fun q => ⟪y q, Dψ q⟫_ℝ) μ ∧
              (∫ q, ⟪y q, Dψ q⟫_ℝ ∂μ) = 0 ∧
              Integrable (fun q => ⟪y q, L q⟫_ℝ) μ ∧
              Integrable (fun q => ⟪f q, χ q • readZero β.val q⟫_ℝ) μ ∧
              (∫ q, ⟪y q, L q⟫_ℝ ∂μ) = -(∫ q, ⟪f q, χ q • readZero β.val q⟫_ℝ ∂μ) := one_weak_physical_probe_sees_the_same_selected_correction_in_both_rows.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneWeakPhysicalProbeSeesTheSameSelectedCorrectionInBothRows
