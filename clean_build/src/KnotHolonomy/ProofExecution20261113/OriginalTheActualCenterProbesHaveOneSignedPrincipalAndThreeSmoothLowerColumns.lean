import KnotHolonomy.ProofExecution20261113.OriginalThreeActualSelfDualProbesGiveOneSmoothCyclicBlockAtTheCenter
import KnotHolonomy.ProofExecution20261113.OriginalReflectedCyclicPrincipalHasTheSameSignedFourRows
import KnotHolonomy.ProofExecution20261113.OriginalSmoothReflectedColumnsGiveTheActualSignedPrincipalAtOnePoint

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

namespace KnotHolonomy.ProofExecution20261113.OriginalTheActualCenterProbesHaveOneSignedPrincipalAndThreeSmoothLowerColumns

universe u

open private apply_matrix smooth_matrix from
  KnotHolonomy.ProofExecution20261113.OriginalSmoothReflectedColumnsGiveTheActualSignedPrincipalAtOnePoint
open private read_frozen_pair from
  KnotHolonomy.ProofExecution20261113.OriginalThreeActualSelfDualProbesGiveOneSmoothCyclicBlockAtTheCenter

private theorem identify_at_center
    (J : V ≃L[ℝ] V) (e : Fin 4 → V)
    (hJ : ∀ i, J (EuclideanSpace.basisFun (Fin 4) ℝ i) = e i)
    (s : ℝ) (hs : s = 1 ∨ s = -1) (H : G4) (hH : H = 1)
    (T : Fin 3 → V [⋀^Fin 2]→L[ℝ] ℝ)
    (hT : ∀ t l, T t ![e (ASDGeometry.pairFirst l),e (ASDGeometry.pairSecond l)] =
      (if l = pair3 t then 1 else 0) +
        s * (if ASDGeometry.complementaryPair l = pair3 t then 1 else 0)) :
    let a : Fin 4 → Fin 4 := ![1,0,0,0]
    let d : Fin 4 → Fin 4 := ![2,3,1,2]
    let u : Fin 4 → Fin 4 := ![3,2,3,1]
    let Q := fun (t : Fin 3) (i j : Fin 4) =>
      (if j = a i then T t ![e (d i),e (u i)] else 0) -
      (if j = d i then T t ![e (a i),e (u i)] else 0) +
      (if j = u i then T t ![e (a i),e (d i)] else 0)
    let R := fun i : Fin 4 => if i = 0 then (1 : ℝ) else -1
    let P := fun (i j k : Fin 4) => Fin.cases
      (R i * H i j) (fun t => R i * s * Q t i j) k
    ∀ j : Fin 4, Matrix.toEuclideanCLM (n := I) (𝕜 := ℝ)
      (fun h k => if h.1 = k.1 then P h.2 j k.2 else 0) = signedPrincipal 1 (-s) j := by
  intro a d u Q R P j
  let b := EuclideanSpace.basisFun (Fin 4) ℝ
  let T' := fun t => (T t).compContinuousLinearMap J.toContinuousLinearMap
  have hp (t : Fin 3) (i k : Fin 4) :
      T' t ![b i,b k] = T t ![e i,e k] :=
    read_frozen_pair J e hJ (T t) i k
  have ht (t : Fin 3) (l : Fin 6) :
      T' t ![b (ASDGeometry.pairFirst l),b (ASDGeometry.pairSecond l)] =
        (if l = pair3 t then 1 else 0) +
          s * (if ASDGeometry.complementaryPair l = pair3 t then 1 else 0) :=
    (hp t (ASDGeometry.pairFirst l) (ASDGeometry.pairSecond l)).trans (hT t l)
  have hrows :=
    OriginalReflectedCyclicPrincipalHasTheSameSignedFourRows.reflected_cyclic_principal_has_the_same_signed_four_rows
      s hs T' ht
  let Q' := fun (t : Fin 3) (i k : Fin 4) =>
    (if k = a i then T' t ![b (d i),b (u i)] else 0) -
    (if k = d i then T' t ![b (a i),b (u i)] else 0) +
    (if k = u i then T' t ![b (a i),b (d i)] else 0)
  have hQ : Q = Q' := by
    funext t i k
    dsimp only [Q, Q']
    rw [hp, hp, hp]
  let P' : Fin 4 → Fin 4 → Fin 4 → ℝ := fun i l k => Fin.cases
    (R i * (if i = l then 1 else 0)) (fun t => R i * s * Q' t i l) k
  have heq : P = P' := by
    funext i l k
    dsimp only [P, P']
    rw [hH, Matrix.one_apply, hQ]
  apply ContinuousLinearMap.ext
  intro z
  apply PiLp.ext
  rintro ⟨h,i⟩
  have hleft := apply_matrix (fun r k => P r j k) z h i
  have hright : (signedPrincipal 1 (-s) j z).ofLp (h,i) =
      ∑ k : Fin 4, P' i j k * z.ofLp (h,k) := hrows.2 j z h i
  rw [← heq] at hright
  exact hleft.trans hright.symm

/-- The lower columns use the very same chart lifts as the principal.
The scalar column of the lower matrix vanishes identically. -/
theorem the_actual_center_probes_have_one_signed_principal_and_three_smooth_lower_columns :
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
          (∀ t l, B t x ![F x (ASDGeometry.pairFirst l),F x (ASDGeometry.pairSecond l)] =
            (if l = pair3 t then 1 else 0) +
              s * (if ASDGeometry.complementaryPair l = pair3 t then 1 else 0)) ∧
          let R := fun i : Fin 4 => if i = 0 then (1 : ℝ) else -1;
          let P := fun (w : V) (i j k : Fin 4) => Fin.cases
            (R i * H w i j) (fun t => R i * s * Q w t i j) k;
          let A := fun (w : V) (j : Fin 4) => Matrix.toEuclideanCLM (n := I) (𝕜 := ℝ)
            (fun h k => if h.1 = k.1 then P w h.2 j k.2 else 0);
          let D₀ := fun (w : V) (i k : Fin 4) => Fin.cases
            (0 : ℝ) (fun t => R i * s * L w t i) k;
          let B₀ := fun w : V => Matrix.toEuclideanCLM (n := I) (𝕜 := ℝ)
            (fun h k => if h.1 = k.1 then D₀ w h.2 k.2 else 0);
          (∀ j, ContDiffOn ℝ ∞ (fun w => A w j) (Metric.ball x r)) ∧
          ContDiffOn ℝ ∞ B₀ (Metric.ball x r) ∧
          ∀ j, A x j = signedPrincipal 1 (-s) j := by
  intro K disk ν omega S hS G M P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  intro g μ V₂ V₃ Forms ε frame Dref tensor hodge readZero readOne Core
    hFrames p c j F mat b E x hx D Gm ρ s H
  obtain ⟨r, hr, hsub, hn, hs, hHx, hH, J, β, hJ, hinv, hdata⟩ :=
    OriginalThreeActualSelfDualProbesGiveOneSmoothCyclicBlockAtTheCenter.three_actual_self_dual_probes_give_one_smooth_cyclic_block_at_the_center
      S hS hFrames p x hx
  refine ⟨r, hr, hsub, hn, hs, hHx, hH, J, β, hJ, hinv, ?_⟩
  intro B a d u Q L
  obtain ⟨hB, hQ, hL, hread⟩ := hdata
  refine ⟨hB, hQ, hL, hread, ?_⟩
  intro R P₀ A D₀ B₀
  have hball : Metric.ball x r ⊆ c.target := Metric.ball_subset_closedBall.trans hsub
  have hP (i j k : Fin 4) :
      ContDiffOn ℝ ∞ (fun w => P₀ w i j k) (Metric.ball x r) := by
    refine Fin.cases ?_ (fun t => ?_) k
    · exact (contDiffOn_const (c := R i)).mul (hH i j)
    · exact (contDiffOn_const (c := R i * s)).mul ((hQ t i j).mono hball)
  have hD (i k : Fin 4) :
      ContDiffOn ℝ ∞ (fun w => D₀ w i k) (Metric.ball x r) := by
    refine Fin.cases ?_ (fun t => ?_) k
    · exact contDiffOn_const
    · exact (contDiffOn_const (c := R i * s)).mul ((hL t i).mono hball)
  refine ⟨?_, smooth_matrix D₀ hD, ?_⟩
  · intro j
    exact smooth_matrix (fun w i k => P₀ w i j k) (fun i k => hP i j k)
  · exact identify_at_center J (F x) hJ s hs (H x) hHx (fun t => B t x) hread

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
          (∀ t l, B t x ![F x (ASDGeometry.pairFirst l),F x (ASDGeometry.pairSecond l)] =
            (if l = pair3 t then 1 else 0) +
              s * (if ASDGeometry.complementaryPair l = pair3 t then 1 else 0)) ∧
          let R := fun i : Fin 4 => if i = 0 then (1 : ℝ) else -1;
          let P := fun (w : V) (i j k : Fin 4) => Fin.cases
            (R i * H w i j) (fun t => R i * s * Q w t i j) k;
          let A := fun (w : V) (j : Fin 4) => Matrix.toEuclideanCLM (n := I) (𝕜 := ℝ)
            (fun h k => if h.1 = k.1 then P w h.2 j k.2 else 0);
          let D₀ := fun (w : V) (i k : Fin 4) => Fin.cases
            (0 : ℝ) (fun t => R i * s * L w t i) k;
          let B₀ := fun w : V => Matrix.toEuclideanCLM (n := I) (𝕜 := ℝ)
            (fun h k => if h.1 = k.1 then D₀ w h.2 k.2 else 0);
          (∀ j, ContDiffOn ℝ ∞ (fun w => A w j) (Metric.ball x r)) ∧
          ContDiffOn ℝ ∞ B₀ (Metric.ball x r) ∧
          ∀ j, A x j = signedPrincipal 1 (-s) j := the_actual_center_probes_have_one_signed_principal_and_three_smooth_lower_columns.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheActualCenterProbesHaveOneSignedPrincipalAndThreeSmoothLowerColumns
