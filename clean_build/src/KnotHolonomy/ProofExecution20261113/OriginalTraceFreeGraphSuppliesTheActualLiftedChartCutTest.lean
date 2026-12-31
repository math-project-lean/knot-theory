import KnotHolonomy.ProofExecution20261113.OriginalLiftedCutLimitsAdmitOneSignedChartEstimate
import KnotHolonomy.ProofExecution20261113.OriginalTraceFreeGraphRealizesItsCutLimitsByOneLiftedSequence

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 16000000

open Set Filter Function MeasureTheory Manifold Bundle
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal NNReal Pointwise InnerProductSpace Matrix

open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.CovariantSobolev
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Family.KnotComplement
open KnotHolonomy.ProofExecution20261113
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
open OriginalScalarMixedEndHasItsActualWeakTimeCells
open OriginalEndGraphPrimitiveRecoversItsPhysicalCurl (closedGraph)
open OriginalEndGraphPrimitiveRecoversItsPhysicalCurl (valueRead jetRead)
open OriginalBothClosedEndProfilesPreserveTheirActualSquareIntegrals
open OriginalTwoCutEndsPreserveTheActualSelfDualPairing
open OriginalTwoUncutEndsGlueToTheirActualBody

open KnotHolonomy.Dots.Development
open OriginalASDLinearizationToNativeFredholm
open OriginalASDRegularSourcePRO002ActualComplementInclusionDerivative
open OriginalFiniteEndCorrectionsGiveTheActualLocalChartCutBound (LocalChartCutBound)

namespace KnotHolonomy.ProofExecution20261113.OriginalTraceFreeGraphSuppliesTheActualLiftedChartCutTest

universe u

/-- Pass from the glued estimate to an evaluation in the chosen chart.
The source of the two-form can be represented by any agreeing coordinate
germ. The frame used for exterior derivatives is retained in both cases. -/
private theorem read_coordinate_germ :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientT2;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI : MeasurableSpace P := borel P;
  let V₂ := EuclideanSpace ℝ (Fin 6);
  let F := ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ;
  ∀ (q : P) (Γ : F) (Y : Fin 4 → TangentSpace (𝓡 4) q)
    (u x : V₂) (D : ℝ),
    LocalChartCutBound S q Γ Y u D →
    x = u →
  let α := fun p => Complex.ofRealCLM.compContinuousAlternatingMap (Γ p)
  let c := chartAt (Model 4) q
  let t := extChartAt (𝓡 4) q
  let L : ∀ y : Model 4, Model 4 →L[ℝ] TangentSpace (𝓡 4) (t.symm y) :=
    fun y => mfderivWithin (𝓡 4) (𝓡 4) t.symm (Set.range (⇑(𝓡 4))) y
  let a₀ : Model 4 → Model 4 [⋀^Fin 2]→L[ℝ] ℂ :=
    fun y => (α (t.symm y)).compContinuousLinearMap (L y)
  ∀ aRead : Model 4 → Model 4 [⋀^Fin 2]→L[ℝ] ℂ,
    aRead =ᶠ[𝓝 (c q)] a₀ →
  let f := fun j => (mfderiv (𝓡 4) (𝓡 4) c q (Y j) : Model 4)
  ∃ E₀ : Fin 4 → TangentSpace (𝓡 4) q,
  (∀ i j, S.metricData.metric.tensor q (E₀ i) (E₀ j) = if i = j then 1 else 0) ∧
  let e₀ := fun j => (mfderiv (𝓡 4) (𝓡 4) c q (E₀ j) : Model 4)
  let z := c q
  let V := EuclideanSpace ℝ (Fin 3)
  let six : V → V → EuclideanSpace ℝ (Fin 6) := fun u v =>
    WithLp.toLp 2 ![u 0,u 1,u 2,v 0,v 1,v 2]
  (∃ (U : Set (Model 4)) (l : (Model 4) → ℝ) (Z : (Model 4) → (Model 4) [⋀^Fin 2]→L[ℝ] ℂ)
    (B : (Model 4) → (Model 4) [⋀^Fin 1]→L[ℝ] ℂ)
    (d ρ σ : ℝ) (A B₀ C : V) (W : Fin 4 → ℝ),
  IsOpen U ∧ z ∈ U ∧
  ContDiffOn ℝ ∞ l U ∧ ContDiffOn ℝ ∞ Z U ∧ ContDiffOn ℝ ∞ B U ∧
  let a := (fun y => l y • (Z y - extDeriv B y)) + extDeriv (fun y => l y • B y)
  aRead =ᶠ[𝓝 z] a ∧
  l z = d ∧
  fderiv ℝ l z (f 0) = -(σ * ρ) ∧
  (∀ i : Fin 3, fderiv ℝ l z (f i.succ) = 0) ∧
  (∀ i : Fin 3, Z z ![f 0,f i.succ] = (A i : ℂ)) ∧
  (∀ i : Fin 3,
    ![Z z ![f 2,f 3],Z z ![f 3,f 1],Z z ![f 1,f 2]] i = (A i : ℂ)) ∧
  (∀ i : Fin 3, B z ![f i.succ] = (B₀ i : ℂ)) ∧
  (∀ i : Fin 3,
    ![extDeriv B z ![f 2,f 3],extDeriv B z ![f 3,f 1],
      extDeriv B z ![f 1,f 2]] i = (C i : ℂ)) ∧
  (∀ j : Fin 4,
    ![extDeriv Z z ![e₀ 1,e₀ 2,e₀ 3],extDeriv Z z ![e₀ 0,e₀ 3,e₀ 2],
      extDeriv Z z ![e₀ 0,e₀ 1,e₀ 3],extDeriv Z z ![e₀ 0,e₀ 2,e₀ 1]] j = (W j : ℂ)) ∧
  σ ^ 2 = 1 ∧
  x = six (d • A - (σ * ρ) • B₀) (d • A) ∧
  2 * (d ^ 2 * (∑ j : Fin 4, (W j) ^ 2) + ‖ρ • (A - C)‖ ^ 2) ≤ D) ∨
  (∃ (U : Set (Model 4)) (Z : (Model 4) → (Model 4) [⋀^Fin 2]→L[ℝ] ℂ)
    (A : V) (W : Fin 4 → ℝ),
  IsOpen U ∧ z ∈ U ∧ ContDiffOn ℝ ∞ Z U ∧ aRead =ᶠ[𝓝 z] Z ∧
  (∀ i : Fin 3, Z z ![f 0,f i.succ] = (A i : ℂ)) ∧
  (∀ i : Fin 3,
    ![Z z ![f 2,f 3],Z z ![f 3,f 1],Z z ![f 1,f 2]] i = (A i : ℂ)) ∧
  (∀ j : Fin 4,
    ![extDeriv Z z ![e₀ 1,e₀ 2,e₀ 3],extDeriv Z z ![e₀ 0,e₀ 3,e₀ 2],
      extDeriv Z z ![e₀ 0,e₀ 1,e₀ 3],extDeriv Z z ![e₀ 0,e₀ 2,e₀ 1]] j = (W j : ℂ)) ∧
  x = six A A ∧
  2 * (∑ j : Fin 4, (W j) ^ 2) ≤ D) := by
  intro K disk ν omega S G P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  intro V₂ F q Γ Y u x D hb hx α c t L a₀ aRead ha f
  unfold LocalChartCutBound at hb
  obtain ⟨E₀, hmetric, hcases⟩ := hb
  refine ⟨E₀, hmetric, ?_⟩
  intro e₀ z V six
  rcases hcases with hcorrection | hcore
  · obtain ⟨U, l, Z, B, d, ρ, σ, A, B₀, C, W,
      hopen, hmem, hl, hZ, hB, hdata⟩ := hcorrection
    obtain ⟨hgerm, hd, htime, hspace, hA, hdual, hvalue, hcurl,
      hW, hσ, hrow, hbound⟩ := hdata
    left
    refine ⟨U, l, Z, B, d, ρ, σ, A, B₀, C, W,
      hopen, hmem, hl, hZ, hB, ?_⟩
    intro corrected
    exact ⟨ha.trans hgerm, hd, htime, hspace, hA, hdual, hvalue, hcurl,
      hW, hσ, hx.trans hrow, hbound⟩
  · obtain ⟨U, Z, A, W, hopen, hmem, hZ, hgerm, hA, hdual, hW, hrow, hbound⟩ :=
      hcore
    right
    exact ⟨U, Z, A, W, hopen, hmem, hZ, ha.trans hgerm, hA, hdual, hW,
      hx.trans hrow, hbound⟩

theorem trace_free_graph_supplies_the_actual_lifted_chart_cut_test :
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
  let τ := fun q : P => if 0 < ASDGeometry.orientationForm G q (e q) then (1 : ℝ) else -1;
  let perm := Function.Involutive.toPerm ASDGeometry.complementaryPair (by intro i; fin_cases i <;> rfl);
  let J : V₂ ≃ₗᵢ[ℝ] V₂ := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ perm;
  let W := fun (v : V₃) (i : Fin 4) =>
    let a := (![1,0,0,0] : Fin 4 → Fin 4) i;
    let b := (![2,3,1,2] : Fin 4 → Fin 4) i;
    let c := (![3,2,3,1] : Fin 4 → Fin 4) i;
    v (a,b,c) + v (b,c,a) + v (c,a,b);
  let ε := fun (q : P) (i : Fin 4) => if i = 0 then τ q else 1;
  let e' := fun (q : P) (i : Fin 4) => ε q i • e q i;
  let readPositive := fun (β : F) (q : P) =>
    (WithLp.toLp 2 (fun i : Fin 6 => β q ![e' q (ASDGeometry.pairFirst i),
      e' q (ASDGeometry.pairSecond i)]) : V₂);
  OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
  S.GeometryConditions →
  ∀ x₀ : X, (∀ᵐ q ∂μ, ∀ i : Fin 4, (∑ k : Fin 4, A x₀ q (k,k,i)) = 0) →
  let H := actualCompletedHeight disk
  ∃ (Γ : ℕ → F)
    (liftΓ : ℕ → Completion.Surface disk → Model 4 → Model 4 [⋀^Fin 2]→L[ℝ] ℝ)
    (h : P → V₂)
    (Y : ∀ q : P, Fin 4 → TangentSpace (𝓡 4) q)
    (u : ℕ → P → V₂)
    (D : ℕ → P → ℝ),
    (∀ n, CovariantSobolev.SmoothTensor ℝ (tensor (Γ n))) ∧
    (∀ n s, ContDiffOn ℝ ∞ (liftΓ n s)
      (ASDGeometry.uniformizingSource G ν (S.atlas.charts s).chart)) ∧
    (∀ n s, let C := (S.atlas.charts s).chart
      ∀ y : ASDAdjoint.OffAxisSource ν C, ∀ v : Fin 2 → Model 4,
        liftΓ n s y.val v = Γ n (ASDAdjoint.coverPoint ν C y)
          (fun j => ASDAdjoint.coverTangent ν C y (v j))) ∧
    (∀ n (q : P), 7 / 4 < H q.val → Γ n q = 0) ∧
    (∀ n s, let C := (S.atlas.charts s).chart
      ∀ z ∈ ASDGeometry.uniformizingSource G ν C,
        7 / 4 < H (ASDGeometry.uniformizingMap G ν C z) → liftΓ n s z = 0) ∧
    (∀ q i j, g.tensor q (Y q i) (Y q j) = if i = j then 1 else 0) ∧
    (∀ q, 0 < ASDGeometry.orientationForm G q (Y q)) ∧
    (∀ n, MemLp (u n) 2 μ) ∧
    MemLp h 2 μ ∧
    Tendsto (fun n => ∫ q, ‖u n q - h q‖ ^ 2 ∂μ) atTop (𝓝 0) ∧
    Tendsto (fun n => ∫ q, inner ℝ (u n q) (J (u n q)) ∂μ)
      atTop (𝓝 (‖Z x₀‖ ^ 2)) ∧
    (∀ n, ∀ᵐ q ∂μ,
      let α := fun p => Complex.ofRealCLM.compContinuousAlternatingMap (Γ n p)
      let c := chartAt (Model 4) q
      let t := extChartAt (𝓡 4) q
      let L : ∀ y : Model 4, Model 4 →L[ℝ] TangentSpace (𝓡 4) (t.symm y) :=
        fun y => mfderivWithin (𝓡 4) (𝓡 4) t.symm (Set.range (⇑(𝓡 4))) y
      let a₀ : Model 4 → Model 4 [⋀^Fin 2]→L[ℝ] ℂ :=
        fun y => (α (t.symm y)).compContinuousLinearMap (L y)
      let f := fun j => (mfderiv (𝓡 4) (𝓡 4) c q (Y q j) : Model 4)
      ∃ E₀ : Fin 4 → TangentSpace (𝓡 4) q,
      (∀ i j, S.metricData.metric.tensor q (E₀ i) (E₀ j) = if i = j then 1 else 0) ∧
      let e₀ := fun j => (mfderiv (𝓡 4) (𝓡 4) c q (E₀ j) : Model 4)
      let z := c q
      let V := EuclideanSpace ℝ (Fin 3)
      let six : V → V → EuclideanSpace ℝ (Fin 6) := fun u v =>
        WithLp.toLp 2 ![u 0,u 1,u 2,v 0,v 1,v 2]
      (∃ (U : Set (Model 4)) (l : (Model 4) → ℝ) (Z : (Model 4) → (Model 4) [⋀^Fin 2]→L[ℝ] ℂ)
        (B : (Model 4) → (Model 4) [⋀^Fin 1]→L[ℝ] ℂ)
        (d ρ σ : ℝ) (A B₀ C : V) (W : Fin 4 → ℝ),
      IsOpen U ∧ z ∈ U ∧
      ContDiffOn ℝ ∞ l U ∧ ContDiffOn ℝ ∞ Z U ∧ ContDiffOn ℝ ∞ B U ∧
      let a := (fun y => l y • (Z y - extDeriv B y)) + extDeriv (fun y => l y • B y)
      a₀ =ᶠ[𝓝 z] a ∧
      l z = d ∧
      fderiv ℝ l z (f 0) = -(σ * ρ) ∧
      (∀ i : Fin 3, fderiv ℝ l z (f i.succ) = 0) ∧
      (∀ i : Fin 3, Z z ![f 0,f i.succ] = (A i : ℂ)) ∧
      (∀ i : Fin 3,
        ![Z z ![f 2,f 3],Z z ![f 3,f 1],Z z ![f 1,f 2]] i = (A i : ℂ)) ∧
      (∀ i : Fin 3, B z ![f i.succ] = (B₀ i : ℂ)) ∧
      (∀ i : Fin 3,
        ![extDeriv B z ![f 2,f 3],extDeriv B z ![f 3,f 1],
          extDeriv B z ![f 1,f 2]] i = (C i : ℂ)) ∧
      (∀ j : Fin 4,
        ![extDeriv Z z ![e₀ 1,e₀ 2,e₀ 3],extDeriv Z z ![e₀ 0,e₀ 3,e₀ 2],
          extDeriv Z z ![e₀ 0,e₀ 1,e₀ 3],extDeriv Z z ![e₀ 0,e₀ 2,e₀ 1]] j = (W j : ℂ)) ∧
      σ ^ 2 = 1 ∧
      u n q = six (d • A - (σ * ρ) • B₀) (d • A) ∧
      2 * (d ^ 2 * (∑ j : Fin 4, (W j) ^ 2) + ‖ρ • (A - C)‖ ^ 2) ≤ D n q) ∨
      (∃ (U : Set (Model 4)) (Z : (Model 4) → (Model 4) [⋀^Fin 2]→L[ℝ] ℂ)
        (A : V) (W : Fin 4 → ℝ),
      IsOpen U ∧ z ∈ U ∧ ContDiffOn ℝ ∞ Z U ∧ a₀ =ᶠ[𝓝 z] Z ∧
      (∀ i : Fin 3, Z z ![f 0,f i.succ] = (A i : ℂ)) ∧
      (∀ i : Fin 3,
        ![Z z ![f 2,f 3],Z z ![f 3,f 1],Z z ![f 1,f 2]] i = (A i : ℂ)) ∧
      (∀ j : Fin 4,
        ![extDeriv Z z ![e₀ 1,e₀ 2,e₀ 3],extDeriv Z z ![e₀ 0,e₀ 3,e₀ 2],
          extDeriv Z z ![e₀ 0,e₀ 1,e₀ 3],extDeriv Z z ![e₀ 0,e₀ 2,e₀ 1]] j = (W j : ℂ)) ∧
      u n q = six A A ∧
      2 * (∑ j : Fin 4, (W j) ^ 2) ≤ D n q)) ∧
    (∀ n, Integrable (D n) μ) ∧
    Tendsto (fun n => ∫ q, D n q ∂μ) atTop (𝓝 0) := by
  classical
  intro K disk ν omega S G M P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  intro g μ V₂ V₃ V₁ H₂ H₃ _H₁ F e Dref tensor hodge readZero readOne
    Core graph X A Z τ perm J W ε e' readPositive hFrames hG x₀ htrace H
  have hLifted :=
    OriginalTraceFreeGraphRealizesItsCutLimitsByOneLiftedSequence.trace_free_graph_realizes_its_cut_limits_by_one_lifted_sequence
      S hFrames hG x₀ htrace
  obtain ⟨Γ, liftΓ, h, Y, u, D, hsmooth, hlift, hcover, hzero, hliftzero,
      hgram, hpos, _, hh, _, _, _, hjoint, hRead, hDi, hDlim⟩ :=
    OriginalLiftedCutLimitsAdmitOneSignedChartEstimate.lifted_cut_limits_admit_one_signed_chart_estimate
      S hG x₀ hLifted
  let actual := fun n (q : P) =>
    (WithLp.toLp 2 (fun i : Fin 6 =>
      Γ n q ![Y q (ASDGeometry.pairFirst i),Y q (ASDGeometry.pairSecond i)]) : V₂)
  obtain ⟨hmem, _, hdist, hpair⟩ := hRead
  refine ⟨Γ, liftΓ, h, Y, actual, D, hsmooth, hlift, hcover, hzero, hliftzero,
    hgram, hpos, hmem, hh, hdist, hpair, ?_, hDi, hDlim⟩
  intro n
  filter_upwards [hjoint] with q hq
  obtain ⟨hbound, heval⟩ := hq n
  have hread : actual n q = u n q := heval.symm
  intro α c t L a₀ f
  exact read_coordinate_germ S q (Γ n) (Y q) (u n q) (actual n q) (D n q)
    hbound hread a₀ (Filter.Eventually.of_forall fun _ => rfl)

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
  let _H₁ := Lp V₁ 2 μ;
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
  let graph := fun β : Core => (WithLp.toLp 2
    (β.property.2.2.2.2.1.toLp (readZero β.val), β.property.2.2.2.2.2.toLp (readOne β.val)) :
      WithLp 2 (H₂ × H₃));
  let X := (Submodule.span ℝ (range graph)).topologicalClosure;
  let A := fun x : X => (WithLp.ofLp x.val).2;
  let Z := fun x : X => (WithLp.ofLp x.val).1;
  let τ := fun q : P => if 0 < ASDGeometry.orientationForm G q (e q) then (1 : ℝ) else -1;
  let perm := Function.Involutive.toPerm ASDGeometry.complementaryPair (by intro i; fin_cases i <;> rfl);
  let J : V₂ ≃ₗᵢ[ℝ] V₂ := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ perm;
  let W := fun (v : V₃) (i : Fin 4) =>
    let a := (![1,0,0,0] : Fin 4 → Fin 4) i;
    let b := (![2,3,1,2] : Fin 4 → Fin 4) i;
    let c := (![3,2,3,1] : Fin 4 → Fin 4) i;
    v (a,b,c) + v (b,c,a) + v (c,a,b);
  let ε := fun (q : P) (i : Fin 4) => if i = 0 then τ q else 1;
  let e' := fun (q : P) (i : Fin 4) => ε q i • e q i;
  let readPositive := fun (β : F) (q : P) =>
    (WithLp.toLp 2 (fun i : Fin 6 => β q ![e' q (ASDGeometry.pairFirst i),
      e' q (ASDGeometry.pairSecond i)]) : V₂);
  OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
  S.GeometryConditions →
  ∀ x₀ : X, (∀ᵐ q ∂μ, ∀ i : Fin 4, (∑ k : Fin 4, A x₀ q (k,k,i)) = 0) →
  let H := actualCompletedHeight disk
  ∃ (Γ : ℕ → F)
    (liftΓ : ℕ → Completion.Surface disk → Model 4 → Model 4 [⋀^Fin 2]→L[ℝ] ℝ)
    (h : P → V₂)
    (Y : ∀ q : P, Fin 4 → TangentSpace (𝓡 4) q)
    (u : ℕ → P → V₂)
    (D : ℕ → P → ℝ),
    (∀ n, CovariantSobolev.SmoothTensor ℝ (tensor (Γ n))) ∧
    (∀ n s, ContDiffOn ℝ ∞ (liftΓ n s)
      (ASDGeometry.uniformizingSource G ν (S.atlas.charts s).chart)) ∧
    (∀ n s, let C := (S.atlas.charts s).chart
      ∀ y : ASDAdjoint.OffAxisSource ν C, ∀ v : Fin 2 → Model 4,
        liftΓ n s y.val v = Γ n (ASDAdjoint.coverPoint ν C y)
          (fun j => ASDAdjoint.coverTangent ν C y (v j))) ∧
    (∀ n (q : P), 7 / 4 < H q.val → Γ n q = 0) ∧
    (∀ n s, let C := (S.atlas.charts s).chart
      ∀ z ∈ ASDGeometry.uniformizingSource G ν C,
        7 / 4 < H (ASDGeometry.uniformizingMap G ν C z) → liftΓ n s z = 0) ∧
    (∀ q i j, g.tensor q (Y q i) (Y q j) = if i = j then 1 else 0) ∧
    (∀ q, 0 < ASDGeometry.orientationForm G q (Y q)) ∧
    (∀ n, MemLp (u n) 2 μ) ∧
    MemLp h 2 μ ∧
    Tendsto (fun n => ∫ q, ‖u n q - h q‖ ^ 2 ∂μ) atTop (𝓝 0) ∧
    Tendsto (fun n => ∫ q, inner ℝ (u n q) (J (u n q)) ∂μ)
      atTop (𝓝 (‖Z x₀‖ ^ 2)) ∧
    (∀ n, ∀ᵐ q ∂μ,
      let α := fun p => Complex.ofRealCLM.compContinuousAlternatingMap (Γ n p)
      let c := chartAt (Model 4) q
      let t := extChartAt (𝓡 4) q
      let L : ∀ y : Model 4, Model 4 →L[ℝ] TangentSpace (𝓡 4) (t.symm y) :=
        fun y => mfderivWithin (𝓡 4) (𝓡 4) t.symm (Set.range (⇑(𝓡 4))) y
      let a₀ : Model 4 → Model 4 [⋀^Fin 2]→L[ℝ] ℂ :=
        fun y => (α (t.symm y)).compContinuousLinearMap (L y)
      let f := fun j => (mfderiv (𝓡 4) (𝓡 4) c q (Y q j) : Model 4)
      ∃ E₀ : Fin 4 → TangentSpace (𝓡 4) q,
      (∀ i j, S.metricData.metric.tensor q (E₀ i) (E₀ j) = if i = j then 1 else 0) ∧
      let e₀ := fun j => (mfderiv (𝓡 4) (𝓡 4) c q (E₀ j) : Model 4)
      let z := c q
      let V := EuclideanSpace ℝ (Fin 3)
      let six : V → V → EuclideanSpace ℝ (Fin 6) := fun u v =>
        WithLp.toLp 2 ![u 0,u 1,u 2,v 0,v 1,v 2]
      (∃ (U : Set (Model 4)) (l : (Model 4) → ℝ) (Z : (Model 4) → (Model 4) [⋀^Fin 2]→L[ℝ] ℂ)
        (B : (Model 4) → (Model 4) [⋀^Fin 1]→L[ℝ] ℂ)
        (d ρ σ : ℝ) (A B₀ C : V) (W : Fin 4 → ℝ),
      IsOpen U ∧ z ∈ U ∧
      ContDiffOn ℝ ∞ l U ∧ ContDiffOn ℝ ∞ Z U ∧ ContDiffOn ℝ ∞ B U ∧
      let a := (fun y => l y • (Z y - extDeriv B y)) + extDeriv (fun y => l y • B y)
      a₀ =ᶠ[𝓝 z] a ∧
      l z = d ∧
      fderiv ℝ l z (f 0) = -(σ * ρ) ∧
      (∀ i : Fin 3, fderiv ℝ l z (f i.succ) = 0) ∧
      (∀ i : Fin 3, Z z ![f 0,f i.succ] = (A i : ℂ)) ∧
      (∀ i : Fin 3,
        ![Z z ![f 2,f 3],Z z ![f 3,f 1],Z z ![f 1,f 2]] i = (A i : ℂ)) ∧
      (∀ i : Fin 3, B z ![f i.succ] = (B₀ i : ℂ)) ∧
      (∀ i : Fin 3,
        ![extDeriv B z ![f 2,f 3],extDeriv B z ![f 3,f 1],
          extDeriv B z ![f 1,f 2]] i = (C i : ℂ)) ∧
      (∀ j : Fin 4,
        ![extDeriv Z z ![e₀ 1,e₀ 2,e₀ 3],extDeriv Z z ![e₀ 0,e₀ 3,e₀ 2],
          extDeriv Z z ![e₀ 0,e₀ 1,e₀ 3],extDeriv Z z ![e₀ 0,e₀ 2,e₀ 1]] j = (W j : ℂ)) ∧
      σ ^ 2 = 1 ∧
      u n q = six (d • A - (σ * ρ) • B₀) (d • A) ∧
      2 * (d ^ 2 * (∑ j : Fin 4, (W j) ^ 2) + ‖ρ • (A - C)‖ ^ 2) ≤ D n q) ∨
      (∃ (U : Set (Model 4)) (Z : (Model 4) → (Model 4) [⋀^Fin 2]→L[ℝ] ℂ)
        (A : V) (W : Fin 4 → ℝ),
      IsOpen U ∧ z ∈ U ∧ ContDiffOn ℝ ∞ Z U ∧ a₀ =ᶠ[𝓝 z] Z ∧
      (∀ i : Fin 3, Z z ![f 0,f i.succ] = (A i : ℂ)) ∧
      (∀ i : Fin 3,
        ![Z z ![f 2,f 3],Z z ![f 3,f 1],Z z ![f 1,f 2]] i = (A i : ℂ)) ∧
      (∀ j : Fin 4,
        ![extDeriv Z z ![e₀ 1,e₀ 2,e₀ 3],extDeriv Z z ![e₀ 0,e₀ 3,e₀ 2],
          extDeriv Z z ![e₀ 0,e₀ 1,e₀ 3],extDeriv Z z ![e₀ 0,e₀ 2,e₀ 1]] j = (W j : ℂ)) ∧
      u n q = six A A ∧
      2 * (∑ j : Fin 4, (W j) ^ 2) ≤ D n q)) ∧
    (∀ n, Integrable (D n) μ) ∧
    Tendsto (fun n => ∫ q, D n q ∂μ) atTop (𝓝 0) := trace_free_graph_supplies_the_actual_lifted_chart_cut_test.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTraceFreeGraphSuppliesTheActualLiftedChartCutTest
