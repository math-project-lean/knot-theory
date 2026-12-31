import KnotHolonomy.ProofExecution20261113.OriginalTheSameThreePhysicalCoreFormsAreNormalizedAtTheChartCenter
import KnotHolonomy.ProofExecution20261113.OriginalOneRegularCyclicPairingUsesTheSamePhysicalTestAndOrientation
import KnotHolonomy.ProofExecution20261113.OriginalOneSmoothMetricBlockComesFromTheSelectedCenterFrame
import KnotHolonomy.ProofExecution20261113.OriginalTheCyclicChartTestSeparatesItsPrincipalAndZerothColumns
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisSignedPrincipal

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 32000000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100

open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofExecution20261113
open scoped _root_.Topology Manifold ContDiff BigOperators Matrix MatrixOrder Matrix.Norms.Elementwise

open KnotHolonomy.Dots.Development.GaugeGeometry

open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisSignedPrincipal

namespace KnotHolonomy.ProofExecution20261113.OriginalThreeActualSelfDualProbesGiveOneSmoothCyclicBlockAtTheCenter

universe u

open private entry entry_smooth exterior_row_smooth from
  KnotHolonomy.ProofExecution20261113.OriginalTheCyclicChartTestSeparatesItsPrincipalAndZerothColumns

/-- The inverse change is needed for the metric, but for evaluation of a
two-form it is the forward change that acts on both arguments. -/
private theorem read_frozen_pair
    (J : V ≃L[ℝ] V) (e : Fin 4 → V)
    (hJ : ∀ i, J (EuclideanSpace.basisFun (Fin 4) ℝ i) = e i)
    (T : V [⋀^Fin 2]→L[ℝ] ℝ) (i j : Fin 4) :
    let b := EuclideanSpace.basisFun (Fin 4) ℝ
    (T.compContinuousLinearMap J.toContinuousLinearMap) ![b i,b j] =
      T ![e i,e j] := by
  intro b
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
  apply congrArg T
  funext k
  fin_cases k
  · exact hJ i
  · exact hJ j

/-- Choose all three inputs after the frame has been fixed. The range
of the choice function is the original space of admissible forms. -/
private theorem select_three_forms
    {X : Type u} (J : V ≃L[ℝ] V) (e : Fin 4 → V)
    (hJ : ∀ i, J (EuclideanSpace.basisFun (Fin 4) ℝ i) = e i)
    (T : X → V [⋀^Fin 2]→L[ℝ] ℝ) (s : ℝ)
    (h : ∀ r : Fin 6 → ℝ, ∃ β : X,
      let b := EuclideanSpace.basisFun (Fin 4) ℝ
      let B := (T β).compContinuousLinearMap J.toContinuousLinearMap
      ∀ l : Fin 6,
        B ![b (ASDGeometry.pairFirst l),b (ASDGeometry.pairSecond l)] =
          r l + s * r (ASDGeometry.complementaryPair l)) :
    ∃ β : Fin 3 → X, ∀ t l,
      T (β t) ![e (ASDGeometry.pairFirst l),e (ASDGeometry.pairSecond l)] =
        (if l = pair3 t then 1 else 0) +
          s * (if ASDGeometry.complementaryPair l = pair3 t then 1 else 0) := by
  let r := fun (t : Fin 3) (l : Fin 6) => if l = pair3 t then (1 : ℝ) else 0
  have realize (t : Fin 3) : ∃ β : X, ∀ l : Fin 6,
      T β ![e (ASDGeometry.pairFirst l),e (ASDGeometry.pairSecond l)] =
        r t l + s * r t (ASDGeometry.complementaryPair l) := by
    obtain ⟨β, hβ⟩ := h (r t)
    refine ⟨β, ?_⟩
    intro l
    exact (read_frozen_pair J e hJ (T β) (ASDGeometry.pairFirst l)
      (ASDGeometry.pairSecond l)).symm.trans (hβ l)
  exact ⟨fun t => (realize t).choose, fun t => (realize t).choose_spec⟩

/-- Differentiate only the chart form. All the vectors in the pair
evaluations and in the three exterior slots are constant in w. -/
private theorem smooth_frozen_rows
    {U : Set V} (hU : IsOpen U)
    (e : Fin 4 → V) (B : Fin 3 → V → V [⋀^Fin 2]→L[ℝ] ℝ)
    (hB : ∀ t, ContDiffOn ℝ ∞ (B t) U)
    (a d u : Fin 4 → Fin 4) :
    (∀ t i j, ContDiffOn ℝ ∞
      (fun w => entry (B t w) e (a i) (d i) (u i) j) U) ∧
    (∀ t i, ContDiffOn ℝ ∞
      (fun w => extDeriv (B t) w ![e (a i),e (d i),e (u i)]) U) := by
  constructor
  · intro t i j
    exact entry_smooth (hB t) e (a i) (d i) (u i) j
  · intro t i
    exact exterior_row_smooth hU (hB t) ![e (a i),e (d i),e (u i)]

/-- One normalized metric ball and one fixed frame serve the three
physical core forms, including the derivatives of their chart lifts. -/
theorem three_actual_self_dual_probes_give_one_smooth_cyclic_block_at_the_center :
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
  let Forms := ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ;
  let ε := fun q : P => if 0 < ASDGeometry.orientationForm G q
    (ASDGeometry.tangentFrame G q) then (1 : ℝ) else -1;
  let frame := fun q (i : Fin 4) => CovariantSobolev.metricFrame g q i;
  let Dref := trivialNativeCovariantDerivative (M := P) (𝓡 4) ℝ;
  let tensor := fun (β : Forms) (q : P) => (β q).toContinuousMultilinearMap;
  let hodge := fun (β : Forms) (q : P) => ASDGeometry.hodgeAt G g q (β q);
  let readZero := fun (β : Forms) (q : P) =>
    (WithLp.toLp 2 (fun i : Fin 6 => β q ![frame q (ASDGeometry.pairFirst i),
      frame q (ASDGeometry.pairSecond i)]) : V₂);
  let readOne := fun (β : Forms) (q : P) =>
    (WithLp.toLp 2 (fun i : Fin 4 × Fin 4 × Fin 4 =>
      CovariantSobolev.jetAt ℝ g Dref (tensor β) 1 q
        ![frame q i.1,frame q i.2.1,frame q i.2.2]) : V₃);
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
  OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
  ∀ p : P,
    let c := extChartAt (𝓡 4) p;
    let j : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] Model 4 :=
      fun q => mfderiv (𝓡 4) (𝓡 4) c q;
    let F : Model 4 → Fin 4 → Model 4 := fun z i => j (c.symm z) (frame (c.symm z) i);
    let mat : (Fin 4 → Model 4) → Matrix (Fin 4) (Fin 4) ℝ :=
      fun V i k => (V k).ofLp i;
    let b := EuclideanSpace.basisFun (Fin 4) ℝ;
    let E := fun w => mfderivWithin (𝓡 4) (𝓡 4) c.symm c.target w;
    ∀ x ∈ c.target,
      let D := mat (F x);
      let Gm := ASDGeometry.chartMetricGram G g p;
      let ρ := fun z => Real.sqrt (Gm z).det;
      let s := ε (c.symm x);
      let H : Model 4 → Matrix (Fin 4) (Fin 4) ℝ := fun z i j =>
        |D.det| * ρ z * (D⁻¹ * (Gm z)⁻¹ * (D⁻¹)ᵀ) j i;
      ∃ r : ℝ, 0 < r ∧ Metric.closedBall x r ⊆ c.target ∧ |D.det| * ρ x = 1 ∧
        (s = 1 ∨ s = -1) ∧ H x = 1 ∧
        (∀ i j, ContDiffOn ℝ ∞ (fun w => H w i j) (Metric.ball x r)) ∧
        ∃ (J : Model 4 ≃L[ℝ] Model 4) (β : Fin 3 → Core),
          (∀ i, J (b i) = F x i) ∧
          (∀ i k, (J.symm (b k)).ofLp i = D⁻¹ i k) ∧
          let B : Fin 3 → Model 4 → Model 4 [⋀^Fin 2]→L[ℝ] ℝ :=
            fun t w => ((β t).val (c.symm w)).compContinuousLinearMap (E w);
          let a : Fin 4 → Fin 4 := ![1,0,0,0];
          let d : Fin 4 → Fin 4 := ![2,3,1,2];
          let u : Fin 4 → Fin 4 := ![3,2,3,1];
          let Q := fun (w : Model 4) (t : Fin 3) (i j : Fin 4) =>
            (if j = a i then B t w ![F x (d i),F x (u i)] else 0) -
            (if j = d i then B t w ![F x (a i),F x (u i)] else 0) +
            (if j = u i then B t w ![F x (a i),F x (d i)] else 0);
          let L := fun (w : Model 4) (t : Fin 3) (i : Fin 4) =>
            extDeriv (B t) w ![F x (a i),F x (d i),F x (u i)];
          (∀ t, ContDiffOn ℝ ∞ (B t) c.target) ∧
          (∀ t i j, ContDiffOn ℝ ∞ (fun w => Q w t i j) c.target) ∧
          (∀ t i, ContDiffOn ℝ ∞ (fun w => L w t i) c.target) ∧
          ∀ t l, B t x ![F x (ASDGeometry.pairFirst l),F x (ASDGeometry.pairSecond l)] =
            (if l = pair3 t then 1 else 0) +
              s * (if ASDGeometry.complementaryPair l = pair3 t then 1 else 0) := by
  intro K disk ν omega S hS G M P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  intro g μ V₂ V₃ Forms ε frame Dref tensor hodge readZero readOne Core
    hFrames p c j F mat b E x hx D Gm ρ s H
  obtain ⟨r, hr, htarget, hnormalize, hH, hcenter, _⟩ :=
    OriginalOneSmoothMetricBlockComesFromTheSelectedCenterFrame.one_smooth_metric_block_comes_from_the_selected_center_frame
      S hS hFrames p x hx
  have hs : s = 1 ∨ s = -1 := by
    unfold s ε
    split
    · exact Or.inl rfl
    · exact Or.inr rfl
  refine ⟨r, hr, htarget, hnormalize, hs, hcenter, hH, ?_⟩
  obtain ⟨J, hJ, hinv, hrealize⟩ :=
    OriginalTheSameThreePhysicalCoreFormsAreNormalizedAtTheChartCenter.the_same_three_physical_core_forms_are_normalized_at_the_chart_center
      S hS hFrames p x hx
  let T : Core → Model 4 [⋀^Fin 2]→L[ℝ] ℝ :=
    fun β => (β.val (c.symm x)).compContinuousLinearMap (E x)
  obtain ⟨β, hβ⟩ := select_three_forms J (F x) hJ T s hrealize
  refine ⟨J, β, hJ, hinv, ?_⟩
  intro B a d u Q L
  -- The auxiliary cutoff is used only to extract smoothness on the
  -- entire target. Its support fits the pairing ball of any radius.
  obtain ⟨δ, _, _, _, _, htest⟩ :=
    OriginalOneRegularCyclicPairingUsesTheSamePhysicalTestAndOrientation.one_regular_cyclic_pairing_uses_the_same_physical_test_and_orientation
      S hS hFrames p x hx
  have hzero : tsupport (fun _ : Model 4 => (0 : ℝ)) ⊆ Metric.closedBall x δ := by
    change tsupport (0 : Model 4 → ℝ) ⊆ _
    rw [tsupport_zero]
    exact empty_subset _
  have hB (t : Fin 3) : ContDiffOn ℝ ∞ (B t) c.target :=
    (htest (fun _ => (0 : ℝ)) contDiff_const HasCompactSupport.zero hzero (β t)).1
  have hopen : IsOpen c.target := isOpen_extChartAt_target p
  obtain ⟨hQ, hL⟩ := smooth_frozen_rows hopen (F x) B hB a d u
  exact ⟨hB, hQ, hL, hβ⟩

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
  let Forms := ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ;
  let ε := fun q : P => if 0 < ASDGeometry.orientationForm G q
    (ASDGeometry.tangentFrame G q) then (1 : ℝ) else -1;
  let frame := fun q (i : Fin 4) => CovariantSobolev.metricFrame g q i;
  let Dref := trivialNativeCovariantDerivative (M := P) (𝓡 4) ℝ;
  let tensor := fun (β : Forms) (q : P) => (β q).toContinuousMultilinearMap;
  let hodge := fun (β : Forms) (q : P) => ASDGeometry.hodgeAt G g q (β q);
  let readZero := fun (β : Forms) (q : P) =>
    (WithLp.toLp 2 (fun i : Fin 6 => β q ![frame q (ASDGeometry.pairFirst i),
      frame q (ASDGeometry.pairSecond i)]) : V₂);
  let readOne := fun (β : Forms) (q : P) =>
    (WithLp.toLp 2 (fun i : Fin 4 × Fin 4 × Fin 4 =>
      CovariantSobolev.jetAt ℝ g Dref (tensor β) 1 q
        ![frame q i.1,frame q i.2.1,frame q i.2.2]) : V₃);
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
  OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
  ∀ p : P,
    let c := extChartAt (𝓡 4) p;
    let j : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] Model 4 :=
      fun q => mfderiv (𝓡 4) (𝓡 4) c q;
    let F : Model 4 → Fin 4 → Model 4 := fun z i => j (c.symm z) (frame (c.symm z) i);
    let mat : (Fin 4 → Model 4) → Matrix (Fin 4) (Fin 4) ℝ :=
      fun V i k => (V k).ofLp i;
    let b := EuclideanSpace.basisFun (Fin 4) ℝ;
    let E := fun w => mfderivWithin (𝓡 4) (𝓡 4) c.symm c.target w;
    ∀ x ∈ c.target,
      let D := mat (F x);
      let Gm := ASDGeometry.chartMetricGram G g p;
      let ρ := fun z => Real.sqrt (Gm z).det;
      let s := ε (c.symm x);
      let H : Model 4 → Matrix (Fin 4) (Fin 4) ℝ := fun z i j =>
        |D.det| * ρ z * (D⁻¹ * (Gm z)⁻¹ * (D⁻¹)ᵀ) j i;
      ∃ r : ℝ, 0 < r ∧ Metric.closedBall x r ⊆ c.target ∧ |D.det| * ρ x = 1 ∧
        (s = 1 ∨ s = -1) ∧ H x = 1 ∧
        (∀ i j, ContDiffOn ℝ ∞ (fun w => H w i j) (Metric.ball x r)) ∧
        ∃ (J : Model 4 ≃L[ℝ] Model 4) (β : Fin 3 → Core),
          (∀ i, J (b i) = F x i) ∧
          (∀ i k, (J.symm (b k)).ofLp i = D⁻¹ i k) ∧
          let B : Fin 3 → Model 4 → Model 4 [⋀^Fin 2]→L[ℝ] ℝ :=
            fun t w => ((β t).val (c.symm w)).compContinuousLinearMap (E w);
          let a : Fin 4 → Fin 4 := ![1,0,0,0];
          let d : Fin 4 → Fin 4 := ![2,3,1,2];
          let u : Fin 4 → Fin 4 := ![3,2,3,1];
          let Q := fun (w : Model 4) (t : Fin 3) (i j : Fin 4) =>
            (if j = a i then B t w ![F x (d i),F x (u i)] else 0) -
            (if j = d i then B t w ![F x (a i),F x (u i)] else 0) +
            (if j = u i then B t w ![F x (a i),F x (d i)] else 0);
          let L := fun (w : Model 4) (t : Fin 3) (i : Fin 4) =>
            extDeriv (B t) w ![F x (a i),F x (d i),F x (u i)];
          (∀ t, ContDiffOn ℝ ∞ (B t) c.target) ∧
          (∀ t i j, ContDiffOn ℝ ∞ (fun w => Q w t i j) c.target) ∧
          (∀ t i, ContDiffOn ℝ ∞ (fun w => L w t i) c.target) ∧
          ∀ t l, B t x ![F x (ASDGeometry.pairFirst l),F x (ASDGeometry.pairSecond l)] =
            (if l = pair3 t then 1 else 0) +
              s * (if ASDGeometry.complementaryPair l = pair3 t then 1 else 0) := three_actual_self_dual_probes_give_one_smooth_cyclic_block_at_the_center.{u}

end KnotHolonomy.ProofExecution20261113.OriginalThreeActualSelfDualProbesGiveOneSmoothCyclicBlockAtTheCenter
