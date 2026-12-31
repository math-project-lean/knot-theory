import KnotHolonomy.ProofExecution20261113.OriginalTheSameCodifferentialRangeKillsActualLocalSmoothFunctions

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

namespace KnotHolonomy.ProofExecution20261113.OriginalEveryActualSmoothRepresentativeInThisRangePassesTheSameTraceTest

universe u

/- The real Euclidean inner product reads its second argument on the
   left of each scalar product. This is the order used by the trace. -/
private theorem read_scalar_sum (d : Fin 4 → ℝ)
    (y : EuclideanSpace ℝ (Fin 4)) (a : Fin 4 → ℝ) (ha : ∀ i, a i = y i) :
    ⟪(WithLp.toLp 2 d : EuclideanSpace ℝ (Fin 4)), y⟫_ℝ =
      ∑ i : Fin 4, a i * d i := by
  rw [PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro i _
  change y i * d i = a i * d i
  exact congrArg (fun x : ℝ => x * d i) (ha i).symm

theorem every_actual_smooth_representative_in_this_range_passes_the_same_trace_test :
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
  S.GeometryConditions →
  OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
  ∀ p : P, ∃ U : Set P, IsOpen U ∧ p ∈ U ∧ IsCompact (closure U) ∧
    ∀ δ' : X →L[ℝ] H₁,
      (∀ x, ∀ᵐ q ∂μ, ∀ i : Fin 4, δ' x q i = -(∑ k : Fin 4, A x q (k,k,i))) →
      ∀ y ∈ range δ', ∀ α : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] ℝ,
        (∀ᵐ q ∂μ, ∀ i : Fin 4, α q (e q i) = y q i) →
        ∀ s : P → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ s → Function.support s ⊆ U →
          let t := fun q : P => ∑ i : Fin 4, α q (e q i) * mvfderiv (𝓡 4) s q (e q i);
          Integrable t μ ∧ (∫ q, t q ∂μ) = 0 := by
  intro K₀ disk ν omega S G M P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  intro g μ V₂ V₃ V₁ H₂ H₃ H₁ F _ε e Dref tensor hodge readZero readOne Core graph X A hS hFrames p
  obtain ⟨U, hU, hp, hc, htest⟩ :=
    OriginalTheSameCodifferentialRangeKillsActualLocalSmoothFunctions.the_same_codifferential_range_kills_actual_local_smooth_functions
      S hS hFrames p
  refine ⟨U, hU, hp, hc, ?_⟩
  intro δ' hδ' y hy α hα s hs hsupp t
  obtain ⟨hi, hz⟩ := htest s hs hsupp δ' hδ' y hy
  let d := fun q : P => (WithLp.toLp 2 (fun i : Fin 4 =>
    mvfderiv (𝓡 4) s q (e q i)) : V₁)
  have he : (fun q => ⟪d q, y q⟫_ℝ) =ᵐ[μ] t := by
    filter_upwards [hα] with q hq
    exact read_scalar_sum (fun i => mvfderiv (𝓡 4) s q (e q i)) (y q)
      (fun i => α q (e q i)) hq
  exact ⟨hi.congr he, (integral_congr_ae he.symm).trans hz⟩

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
  S.GeometryConditions →
  OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
  ∀ p : P, ∃ U : Set P, IsOpen U ∧ p ∈ U ∧ IsCompact (closure U) ∧
    ∀ δ' : X →L[ℝ] H₁,
      (∀ x, ∀ᵐ q ∂μ, ∀ i : Fin 4, δ' x q i = -(∑ k : Fin 4, A x q (k,k,i))) →
      ∀ y ∈ range δ', ∀ α : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] ℝ,
        (∀ᵐ q ∂μ, ∀ i : Fin 4, α q (e q i) = y q i) →
        ∀ s : P → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ s → Function.support s ⊆ U →
          let t := fun q : P => ∑ i : Fin 4, α q (e q i) * mvfderiv (𝓡 4) s q (e q i);
          Integrable t μ ∧ (∫ q, t q ∂μ) = 0 := every_actual_smooth_representative_in_this_range_passes_the_same_trace_test.{u}

end KnotHolonomy.ProofExecution20261113.OriginalEveryActualSmoothRepresentativeInThisRangePassesTheSameTraceTest
