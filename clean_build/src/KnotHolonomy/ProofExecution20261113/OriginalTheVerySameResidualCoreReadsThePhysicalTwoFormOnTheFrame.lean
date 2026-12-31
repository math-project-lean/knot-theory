import KnotHolonomy.ProofExecution20261113.OriginalTheChosenChartResidualItselfHasOneProjectedPhysicalCore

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
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal NNReal Pointwise Matrix.Norms.Elementwise InnerProductSpace

namespace KnotHolonomy.ProofExecution20261113.OriginalTheVerySameResidualCoreReadsThePhysicalTwoFormOnTheFrame

universe u

-- Regard both tangent fibres as the model when comparing maps whose
-- base points are only propositionally equal.
private theorem inverse_on_actual_vectors
    {P : Type*} [TopologicalSpace P] [ChartedSpace (Model 4) P]
    [IsManifold (𝓡 4) ∞ P]
    (p q : P) (hq : q ∈ (extChartAt (𝓡 4) p).source) :
    let c := extChartAt (𝓡 4) p
    let E : Model 4 →L[ℝ] Model 4 := mfderivWithin (𝓡 4) (𝓡 4) c.symm c.target (c q)
    let J : Model 4 →L[ℝ] Model 4 := mfderiv (𝓡 4) (𝓡 4) c q
    ∀ v : Model 4, E (J v) = v := by
  intro c E J v
  let L : Model 4 →L[ℝ] Model 4 :=
    mfderivWithin (𝓡 4) (𝓡 4) c.symm (Set.range (⇑(𝓡 4))) (c q)
  have hcomp : L.comp J = ContinuousLinearMap.id ℝ (Model 4) :=
    mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' (I := 𝓡 4) (x := p) hq
  have hopen : IsOpen c.target := isOpen_extChartAt_target (I := 𝓡 4) p
  have heq : E = L := by
    unfold E L
    rw [mfderivWithin_of_mem_nhds (hopen.mem_nhds (c.map_source hq)),
      ModelWithCorners.range_eq_univ, mfderivWithin_univ]
  rw [heq]
  exact congrArg (fun T : Model 4 →L[ℝ] Model 4 => T v) hcomp

private theorem two_slots
    (E J : Model 4 →L[ℝ] Model 4) (h : ∀ v : Model 4, E (J v) = v)
    (u v : Model 4) :
    E ∘ ![J u,J v] = ![u,v] := by
  funext i
  fin_cases i
  · exact h u
  · exact h v

theorem the_very_same_residual_core_reads_the_physical_two_form_on_the_frame :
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
  let _V₁ := EuclideanSpace ℝ (Fin 4);
  let _H₂ := Lp V₂ 2 μ;
  let _H₃ := Lp V₃ 2 μ;
  let _H₁ := Lp _V₁ 2 μ;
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
  OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
  ∀ p : P,
    let c := extChartAt (𝓡 4) p;
    let j := fun q : P => mfderiv (𝓡 4) (𝓡 4) c q;
    let E : ∀ w : Model 4, Model 4 →L[ℝ] TangentSpace (𝓡 4) (c.symm w) :=
      fun w => mfderivWithin (𝓡 4) (𝓡 4) c.symm c.target w;
    ∀ (α : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] ℝ) (γ : F),
    let Y := fun w : Model 4 => (α (c.symm w)).comp (E w);
    let g' := fun w : Model 4 => (γ (c.symm w)).compContinuousLinearMap (E w);
    ∀ χ : Model 4 → ℝ,
    ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ c.target →
    ContDiffOn ℝ ∞ Y c.target → ContDiffOn ℝ ∞ g' c.target →
    ∃ (A : F) (β : Core),
      (∀ q : P, q ∉ c.symm '' tsupport χ → A q = 0) ∧
      (∀ q ∈ c.source, ∀ u v : TangentSpace (𝓡 4) q,
        A q ![u,v] = χ (c q) *
          (fderiv ℝ Y (c q) (j q u) (j q v) -
            fderiv ℝ Y (c q) (j q v) (j q u) + γ q ![u,v])) ∧
      (∀ q, β.val q = (1 / 2 : ℝ) • (A q + hodge A q)) ∧
      MemLp (readZero A) 2 μ ∧
      (∀ᵐ q ∂μ, ∀ i : Fin 6,
        readZero β.val q i = (1 / 2 : ℝ) *
          (readZero A q i + ε q * readZero A q (ASDGeometry.complementaryPair i))) ∧
      (∀ q ∈ c.source, ∀ u : TangentSpace (𝓡 4) q, Y (c q) (j q u) = α q u) := by
  classical
  intro K disk ν omega S hS G M P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  intro g μ V₂ V₃ _V₁ _H₂ _H₃ _H₁ F ε e Dref tensor hodge readZero readOne
    Core hFrames p c j E α γ Y g' χ hχ hk ht hY hg
  obtain ⟨A, β, hout, hread, hproject, hA, hs⟩ :=
    OriginalTheChosenChartResidualItselfHasOneProjectedPhysicalCore.the_chosen_chart_residual_itself_has_one_projected_physical_core
      S hS hFrames p χ Y g' hχ hk ht hY hg
  have hinv (q : P) (hq : q ∈ c.source) (v : Model 4) :
      E (c q) (j q v) = v :=
    inverse_on_actual_vectors p q hq v
  have hγ (q : P) (hq : q ∈ c.source) (u v : Model 4) :
      g' (c q) ![j q u,j q v] = γ q ![u,v] := by
    have hslots := two_slots (E (c q)) (j q) (hinv q hq) u v
    change γ (c.symm (c q)) (E (c q) ∘ ![j q u,j q v]) = _
    exact (congrArg (fun t : Fin 2 → Model 4 => γ (c.symm (c q)) t) hslots).trans
      (congrArg (fun y : P => γ y ![u,v]) (c.left_inv hq))
  refine ⟨A, β, hout, ?_, hproject, hA, hs, ?_⟩
  · intro q hq u v
    rw [hread q hq u v, hγ q hq u v]
  · intro q hq u
    change α (c.symm (c q)) (E (c q) (j q u)) = _
    exact (congrArg (fun t : Model 4 => α (c.symm (c q)) t) (hinv q hq u)).trans
      (congrArg (fun y : P => α y u) (c.left_inv hq))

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
  let _V₁ := EuclideanSpace ℝ (Fin 4);
  let _H₂ := Lp V₂ 2 μ;
  let _H₃ := Lp V₃ 2 μ;
  let _H₁ := Lp _V₁ 2 μ;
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
  OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
  ∀ p : P,
    let c := extChartAt (𝓡 4) p;
    let j := fun q : P => mfderiv (𝓡 4) (𝓡 4) c q;
    let E : ∀ w : Model 4, Model 4 →L[ℝ] TangentSpace (𝓡 4) (c.symm w) :=
      fun w => mfderivWithin (𝓡 4) (𝓡 4) c.symm c.target w;
    ∀ (α : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] ℝ) (γ : F),
    let Y := fun w : Model 4 => (α (c.symm w)).comp (E w);
    let g' := fun w : Model 4 => (γ (c.symm w)).compContinuousLinearMap (E w);
    ∀ χ : Model 4 → ℝ,
    ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ c.target →
    ContDiffOn ℝ ∞ Y c.target → ContDiffOn ℝ ∞ g' c.target →
    ∃ (A : F) (β : Core),
      (∀ q : P, q ∉ c.symm '' tsupport χ → A q = 0) ∧
      (∀ q ∈ c.source, ∀ u v : TangentSpace (𝓡 4) q,
        A q ![u,v] = χ (c q) *
          (fderiv ℝ Y (c q) (j q u) (j q v) -
            fderiv ℝ Y (c q) (j q v) (j q u) + γ q ![u,v])) ∧
      (∀ q, β.val q = (1 / 2 : ℝ) • (A q + hodge A q)) ∧
      MemLp (readZero A) 2 μ ∧
      (∀ᵐ q ∂μ, ∀ i : Fin 6,
        readZero β.val q i = (1 / 2 : ℝ) *
          (readZero A q i + ε q * readZero A q (ASDGeometry.complementaryPair i))) ∧
      (∀ q ∈ c.source, ∀ u : TangentSpace (𝓡 4) q, Y (c q) (j q u) = α q u) := the_very_same_residual_core_reads_the_physical_two_form_on_the_frame.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheVerySameResidualCoreReadsThePhysicalTwoFormOnTheFrame
