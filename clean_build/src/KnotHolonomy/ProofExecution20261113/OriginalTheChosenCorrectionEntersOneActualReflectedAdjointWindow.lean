import KnotHolonomy.ProofExecution20261113.OriginalTheFourScalarEquationsPersistOnEverySmallerClosedTestWindow
import KnotHolonomy.ProofExecution20261113.OriginalThreeRegularSourceMomentsAreSquareIntegrableOnEverySmallerBall
import KnotHolonomy.ProofExecution20261113.OriginalTheActualCenterProbesHaveOneSignedPrincipalAndThreeSmoothLowerColumns
import KnotHolonomy.ProofExecution20261113.OriginalTheSameFourTestsFitARegularSmallSignedPrincipalWindow
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisSignedPrincipal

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
set_option backward.isDefEq.respectTransparency.types false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 32768
set_option maxHeartbeats 48000000
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 8100

open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisSignedPrincipal
open scoped Matrix.Norms.Elementwise

namespace KnotHolonomy.ProofExecution20261113.OriginalTheChosenCorrectionEntersOneActualReflectedAdjointWindow

universe u

-- The weak scalar tests initially use the physical frame.  Replace only
-- their four directions before passing to the affine coordinates.
private theorem transportPhysicalTests :
  ∀ (x : V) (J : V ≃L[ℝ] V),
  let b := EuclideanSpace.basisFun (Fin 4) ℝ;
  let E := fun j : Fin 4 => J (b j);
  ∀ F : Fin 4 → V, (∀ j, E j = F j) →
  let φ := fun z : V => x + J z;
  ∀ (U : Set V) (s : ℝ) (H : V → G4)
    (Q : V → Fin 3 → Fin 4 → Fin 4 → ℝ) (L : V → Fin 3 → Fin 4 → ℝ),
  (∀ i j, ContDiffOn ℝ ∞ (fun w => H w i j) U) →
  (∀ t i j, ContDiffOn ℝ ∞ (fun w => Q w t i j) U) →
  (∀ t i, ContDiffOn ℝ ∞ (fun w => L w t i) U) →
  let R := fun i : Fin 4 => if i = 0 then (1 : ℝ) else -1;
  let P := fun (w : V) (i j k : Fin 4) => Fin.cases
    (R i * H w i j) (fun t => R i * s * Q w t i j) k;
  let A := fun (w : V) (j : Fin 4) => Matrix.toEuclideanCLM (n := I) (𝕜 := ℝ)
    (fun h k => if h.1 = k.1 then P w h.2 j k.2 else 0);
  let D := fun (w : V) (i k : Fin 4) => Fin.cases
    (0 : ℝ) (fun t => R i * s * L w t i) k;
  let B := fun w : V => Matrix.toEuclideanCLM (n := I) (𝕜 := ℝ)
    (fun h k => if h.1 = k.1 then D w h.2 k.2 else 0);
  ∀ (Z : V → Fin 4 → ℝ) (h : V → Fin 3 → ℝ), ∀ K : Set V, MeasurableSet K →
  let ν := volume.restrict K;
  let Y := fun w : V => (WithLp.toLp 2
    (fun p : I => if p.1 = 0 then R p.2 * Z w p.2 else 0) : C);
  let f := fun w : V => (WithLp.toLp 2
    (fun p : I => if p.1 = 0 then Fin.cases (0 : ℝ) (h w) p.2 else 0) : C);
  let Jtest := fun (φ : V → ℝ) (w : V) =>
    ∑ i, Z w i * (∑ j, H w i j * fderiv ℝ φ w (F j));
  let T := fun (t : Fin 3) (φ : V → ℝ) (w : V) =>
    s * (∑ i, Z w i * (φ w * L w t i + ∑ j, fderiv ℝ φ w (F j) * Q w t i j));
  (∀ φ : V → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ K →
    Integrable (Jtest φ) ν ∧ (∫ w, Jtest φ w ∂ν) = 0 ∧
    ∀ t, Integrable (T t φ) ν ∧ Integrable (fun w => φ w * h w t) ν ∧
      (∫ w, T t φ w ∂ν) = ∫ w, φ w * h w t ∂ν) →
  IsOpen U → x ∈ U → K ∈ 𝓝 x →
  (∀ i, MemLp (fun w => Z w i) 2 ν) →
  (∀ t, MemLp (fun w => h w t) 2 ν) →
  (∀ j, A x j = signedPrincipal 1 (-s) j) → (s = 1 ∨ s = -1) →
  let A' := fun (z : V) (j : Fin 4) => A (φ z) j;
  let B' := fun z : V => B (φ z);
  let Y' := Y ∘ φ;
  let f' := f ∘ φ;
  ∃ r : ℝ, 0 < r ∧
    (∀ j, ContDiffOn ℝ ∞ (fun z => A' z j) (Metric.ball (0 : V) (4 * r))) ∧
    ContDiffOn ℝ ∞ B' (Metric.ball (0 : V) (4 * r)) ∧
    Metric.closedBall (0 : V) (4 * r) ⊆
      {z : V | ∀ i : Fin 4, z.ofLp i ∈ Set.Ioo (-Real.pi) Real.pi} ∧
    (∀ z ∈ Metric.closedBall (0 : V) (4 * r), ∀ j,
      ‖A' z j - signedPrincipal 1 (-s) j‖ ≤ 1 / 16) ∧
    (∀ j, A' 0 j = signedPrincipal 1 (-s) j) ∧ ((-s) = 1 ∨ (-s) = -1) ∧
    ∀ O : Set V, IsOpen O → O ⊆ Metric.ball (0 : V) (4 * r) →
      let μ := volume.restrict O;
      MemLp Y' 2 μ ∧ MemLp f' 2 μ ∧
      (∀ v : V → C, ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ O →
        let g := fun z : V => ⟪(∑ j, A' z j (fderiv ℝ v z (b j))) + B' z (v z), Y' z⟫_ℝ;
        let a := fun z : V => ⟪v z, f' z⟫_ℝ;
        Integrable g μ ∧ Integrable a μ ∧ (∫ z, g z ∂μ) = ∫ z, a z ∂μ) := by
  intro x J b E F hF φ U s H Q L hH hQ hL R P A D B Z h K hK ν Y f Jtest T
    htest hU hx hKx hZ hh hA hs A' B' Y' f'
  have hframe : F = E := funext fun j => (hF j).symm
  subst F
  obtain ⟨hA', hB', _, _, r, hr, hdomain, hbox, hsmall, hcenter, hsign, hlocal⟩ :=
    OriginalTheSameFourTestsFitARegularSmallSignedPrincipalWindow.the_same_four_tests_fit_a_regular_small_signed_principal_window
      x J U s H Q L hH hQ hL Z h K hK htest hU hx hKx hZ hh hA hs
  have hinside : Metric.ball (0 : V) (4 * r) ⊆ φ ⁻¹' U := by
    intro z hz
    exact (hdomain (Metric.ball_subset_closedBall hz)).2
  exact ⟨r, hr, fun j => (hA' j).mono hinside, hB'.mono hinside,
    hbox, hsmall, hcenter, hsign, hlocal⟩

theorem the_chosen_correction_enters_one_actual_reflected_adjoint_window :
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
  let Forms := ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ;
  let ε := fun q : P => if 0 < ASDGeometry.orientationForm G q
    (ASDGeometry.tangentFrame G q) then (1 : ℝ) else -1;
  let e := fun q (i : Fin 4) => CovariantSobolev.metricFrame g q i;
  let Dref := trivialNativeCovariantDerivative (M := P) (𝓡 4) ℝ;
  let tensor := fun (β : Forms) (q : P) => (β q).toContinuousMultilinearMap;
  let hodge := fun (β : Forms) (q : P) => ASDGeometry.hodgeAt G g q (β q);
  let readZero := fun (β : Forms) (q : P) =>
    (WithLp.toLp 2 (fun i : Fin 6 => β q ![e q (ASDGeometry.pairFirst i),
      e q (ASDGeometry.pairSecond i)]) : V₂);
  let readOne := fun (β : Forms) (q : P) =>
    (WithLp.toLp 2 (fun i : Fin 4 × Fin 4 × Fin 4 =>
      CovariantSobolev.jetAt ℝ g Dref (tensor β) 1 q
        ![e q i.1,e q i.2.1,e q i.2.2]) : V₃);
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
      let F : Model 4 → Fin 4 → Model 4 := fun z i => j (c.symm z) (e (c.symm z) i);
      let mat : (Fin 4 → Model 4) → Matrix (Fin 4) (Fin 4) ℝ :=
        fun V i k => (V k).ofLp i;
      let ρ := fun z => Real.sqrt (ASDGeometry.chartMetricGram G g p z).det;
      let E : ∀ z : Model 4, Model 4 →L[ℝ] TangentSpace (𝓡 4) (c.symm z) :=
        fun z => mfderivWithin (𝓡 4) (𝓡 4) c.symm c.target z;
      ∀ x ∈ c.target,
        let b := EuclideanSpace.basisFun (Fin 4) ℝ;
        ∃ (J : V ≃L[ℝ] V) (β : Fin 3 → Core) (s₁ : ℝ),
          (s₁ = 1 ∨ s₁ = -1) ∧ (∀ i, J (b i) = F x i) ∧
          (∀ i k, (J.symm (b k)).ofLp i = (mat (F x))⁻¹ i k) ∧
          ∀ (f : H₂) (y : H₁), y ∈ range δ → Tests f y →
            let s₀ := ε (c.symm x);
            let D := mat (F x);
            let f' := fun w : Model 4 => f (c.symm w);
            let y' := fun w : Model 4 => y (c.symm w);
            let Gm := ASDGeometry.chartMetricGram G g p;
            let Y := fun (w : Model 4) (i : Fin 4) =>
              ∑ k : Fin 4, (mat (F w))⁻¹ k i * y' w k;
            let Z := fun (w : Model 4) (i : Fin 4) => ∑ k : Fin 4, D k i * Y w k;
            let H := fun (w : Model 4) (i j : Fin 4) =>
              |D.det| * ρ w * (D⁻¹ * (Gm w)⁻¹ * (D⁻¹)ᵀ) j i;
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
            let h := fun (w : Model 4) (t : Fin 3) =>
              -(s₀ * s₁ * D.det) * (ρ w * ⟪f' w, readZero (β t).val (c.symm w)⟫_ℝ);
            let R := fun i : Fin 4 => if i = 0 then (1 : ℝ) else -1;
            let P₀ := fun (w : V) (i j k : Fin 4) => Fin.cases
              (R i * H w i j) (fun t => R i * s₀ * Q w t i j) k;
            let A₀ := fun (w : V) (j : Fin 4) => Matrix.toEuclideanCLM (n := I) (𝕜 := ℝ)
              (fun h k => if h.1 = k.1 then P₀ w h.2 j k.2 else 0);
            let D₀ := fun (w : V) (i k : Fin 4) => Fin.cases
              (0 : ℝ) (fun t => R i * s₀ * L w t i) k;
            let B₀ := fun w : V => Matrix.toEuclideanCLM (n := I) (𝕜 := ℝ)
              (fun h k => if h.1 = k.1 then D₀ w h.2 k.2 else 0);
            let Yc := fun w : V => (WithLp.toLp 2
              (fun p : I => if p.1 = 0 then R p.2 * Z w p.2 else 0) : C);
            let fc := fun w : V => (WithLp.toLp 2
              (fun p : I => if p.1 = 0 then Fin.cases (0 : ℝ) (h w) p.2 else 0) : C);
            let φ := fun z : V => x + J z;
            let A' := fun (z : V) (j : Fin 4) => A₀ (φ z) j;
            let B' := fun z : V => B₀ (φ z);
            let Y' := Yc ∘ φ;
            let f'c := fc ∘ φ;
            ∃ r : ℝ, 0 < r ∧
              (∀ j, ContDiffOn ℝ ∞ (fun z => A' z j) (Metric.ball (0 : V) (4 * r))) ∧
              ContDiffOn ℝ ∞ B' (Metric.ball (0 : V) (4 * r)) ∧
              Metric.closedBall (0 : V) (4 * r) ⊆
                {z : V | ∀ i : Fin 4, z.ofLp i ∈ Set.Ioo (-Real.pi) Real.pi} ∧
              (∀ z ∈ Metric.closedBall (0 : V) (4 * r), ∀ j,
                ‖A' z j - signedPrincipal 1 (-s₀) j‖ ≤ 1 / 16) ∧
              (∀ j, A' 0 j = signedPrincipal 1 (-s₀) j) ∧ ((-s₀) = 1 ∨ (-s₀) = -1) ∧
              ∀ O : Set V, IsOpen O → O ⊆ Metric.ball (0 : V) (4 * r) →
                let μ := volume.restrict O;
                MemLp Y' 2 μ ∧ MemLp f'c 2 μ ∧
                (∀ v : V → C, ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ O →
                  let g := fun z : V => ⟪(∑ j, A' z j (fderiv ℝ v z (b j))) + B' z (v z), Y' z⟫_ℝ;
                  let a := fun z : V => ⟪v z, f'c z⟫_ℝ;
                  Integrable g μ ∧ Integrable a μ ∧ (∫ z, g z ∂μ) = ∫ z, a z ∂μ) := by
  intro K₀ disk ν omega S hS G M P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  intro g μ V₂ V₃ V₁ H₂ H₃ H₁ Forms ε e Dref tensor hodge readZero readOne
    Core graph X A _Z hFrames traceRead Tests
  obtain ⟨δ, hδ, hscalar⟩ :=
    OriginalTheFourScalarEquationsPersistOnEverySmallerClosedTestWindow.the_four_scalar_equations_persist_on_every_smaller_closed_test_window
      S hS hFrames
  refine ⟨δ, hδ, ?_⟩
  intro p c j F mat ρ E x hx b
  obtain ⟨r₀, hr₀, _, s₁, hs₁, htests⟩ := hscalar p x hx
  obtain ⟨r₁, hr₁, htarget, _, hs₀, _, hH, J, β, hJ, hInv,
      _, hQ, hL, _, _, _, hcenter⟩ :=
    OriginalTheActualCenterProbesHaveOneSignedPrincipalAndThreeSmoothLowerColumns.the_actual_center_probes_have_one_signed_principal_and_three_smooth_lower_columns
      S hS hFrames p x hx
  obtain ⟨r₂, hr₂, _, hmoments⟩ :=
    OriginalThreeRegularSourceMomentsAreSquareIntegrableOnEverySmallerBall.three_regular_source_moments_are_square_integrable_on_every_smaller_ball
      S hS hFrames p x hx
  -- The support window is common to the scalar identities and the
  -- square-integrability estimate. Smoothness uses the open r₁-ball.
  let t := min (r₀ / 2) r₂
  have ht : 0 < t := lt_min (half_pos hr₀) hr₂
  have ht₀ : t < r₀ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr₀)
  have ht₂ : t ≤ r₂ := min_le_right _ _
  have hsub : Metric.ball x r₁ ⊆ c.target :=
    Metric.ball_subset_closedBall.trans htarget
  refine ⟨J, β, s₁, hs₁, hJ, hInv, ?_⟩
  intro f y hy htest s₀ D f' y' Gm Y Z H B a d u Q L h
    R P₀ A₀ D₀ B₀ Yc fc φ A' B' Y' f'c
  obtain ⟨hf, _, _, hZ, hB, hmeas, hweak⟩ := htests t ht ht₀ β f y hy htest
  have hh : ∀ i, MemLp (fun w => h w i) 2 (volume.restrict (Metric.closedBall x t)) :=
    (hmoments t ht ht₂ (fun i => (β i).val) f' (-(s₀ * s₁ * D.det))
      hf hB hmeas).1
  exact transportPhysicalTests x J (F x) hJ (Metric.ball x r₁) s₀ H Q L
    hH (fun i k l => (hQ i k l).mono hsub) (fun i k => (hL i k).mono hsub)
    Z h (Metric.closedBall x t) Metric.isClosed_closedBall.measurableSet hweak
    Metric.isOpen_ball (Metric.mem_ball_self hr₁) (Metric.closedBall_mem_nhds x ht)
    hZ hh hcenter hs₀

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
  let Forms := ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ;
  let ε := fun q : P => if 0 < ASDGeometry.orientationForm G q
    (ASDGeometry.tangentFrame G q) then (1 : ℝ) else -1;
  let e := fun q (i : Fin 4) => CovariantSobolev.metricFrame g q i;
  let Dref := trivialNativeCovariantDerivative (M := P) (𝓡 4) ℝ;
  let tensor := fun (β : Forms) (q : P) => (β q).toContinuousMultilinearMap;
  let hodge := fun (β : Forms) (q : P) => ASDGeometry.hodgeAt G g q (β q);
  let readZero := fun (β : Forms) (q : P) =>
    (WithLp.toLp 2 (fun i : Fin 6 => β q ![e q (ASDGeometry.pairFirst i),
      e q (ASDGeometry.pairSecond i)]) : V₂);
  let readOne := fun (β : Forms) (q : P) =>
    (WithLp.toLp 2 (fun i : Fin 4 × Fin 4 × Fin 4 =>
      CovariantSobolev.jetAt ℝ g Dref (tensor β) 1 q
        ![e q i.1,e q i.2.1,e q i.2.2]) : V₃);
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
      let F : Model 4 → Fin 4 → Model 4 := fun z i => j (c.symm z) (e (c.symm z) i);
      let mat : (Fin 4 → Model 4) → Matrix (Fin 4) (Fin 4) ℝ :=
        fun V i k => (V k).ofLp i;
      let ρ := fun z => Real.sqrt (ASDGeometry.chartMetricGram G g p z).det;
      let E : ∀ z : Model 4, Model 4 →L[ℝ] TangentSpace (𝓡 4) (c.symm z) :=
        fun z => mfderivWithin (𝓡 4) (𝓡 4) c.symm c.target z;
      ∀ x ∈ c.target,
        let b := EuclideanSpace.basisFun (Fin 4) ℝ;
        ∃ (J : V ≃L[ℝ] V) (β : Fin 3 → Core) (s₁ : ℝ),
          (s₁ = 1 ∨ s₁ = -1) ∧ (∀ i, J (b i) = F x i) ∧
          (∀ i k, (J.symm (b k)).ofLp i = (mat (F x))⁻¹ i k) ∧
          ∀ (f : H₂) (y : H₁), y ∈ range δ → Tests f y →
            let s₀ := ε (c.symm x);
            let D := mat (F x);
            let f' := fun w : Model 4 => f (c.symm w);
            let y' := fun w : Model 4 => y (c.symm w);
            let Gm := ASDGeometry.chartMetricGram G g p;
            let Y := fun (w : Model 4) (i : Fin 4) =>
              ∑ k : Fin 4, (mat (F w))⁻¹ k i * y' w k;
            let Z := fun (w : Model 4) (i : Fin 4) => ∑ k : Fin 4, D k i * Y w k;
            let H := fun (w : Model 4) (i j : Fin 4) =>
              |D.det| * ρ w * (D⁻¹ * (Gm w)⁻¹ * (D⁻¹)ᵀ) j i;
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
            let h := fun (w : Model 4) (t : Fin 3) =>
              -(s₀ * s₁ * D.det) * (ρ w * ⟪f' w, readZero (β t).val (c.symm w)⟫_ℝ);
            let R := fun i : Fin 4 => if i = 0 then (1 : ℝ) else -1;
            let P₀ := fun (w : V) (i j k : Fin 4) => Fin.cases
              (R i * H w i j) (fun t => R i * s₀ * Q w t i j) k;
            let A₀ := fun (w : V) (j : Fin 4) => Matrix.toEuclideanCLM (n := I) (𝕜 := ℝ)
              (fun h k => if h.1 = k.1 then P₀ w h.2 j k.2 else 0);
            let D₀ := fun (w : V) (i k : Fin 4) => Fin.cases
              (0 : ℝ) (fun t => R i * s₀ * L w t i) k;
            let B₀ := fun w : V => Matrix.toEuclideanCLM (n := I) (𝕜 := ℝ)
              (fun h k => if h.1 = k.1 then D₀ w h.2 k.2 else 0);
            let Yc := fun w : V => (WithLp.toLp 2
              (fun p : I => if p.1 = 0 then R p.2 * Z w p.2 else 0) : C);
            let fc := fun w : V => (WithLp.toLp 2
              (fun p : I => if p.1 = 0 then Fin.cases (0 : ℝ) (h w) p.2 else 0) : C);
            let φ := fun z : V => x + J z;
            let A' := fun (z : V) (j : Fin 4) => A₀ (φ z) j;
            let B' := fun z : V => B₀ (φ z);
            let Y' := Yc ∘ φ;
            let f'c := fc ∘ φ;
            ∃ r : ℝ, 0 < r ∧
              (∀ j, ContDiffOn ℝ ∞ (fun z => A' z j) (Metric.ball (0 : V) (4 * r))) ∧
              ContDiffOn ℝ ∞ B' (Metric.ball (0 : V) (4 * r)) ∧
              Metric.closedBall (0 : V) (4 * r) ⊆
                {z : V | ∀ i : Fin 4, z.ofLp i ∈ Set.Ioo (-Real.pi) Real.pi} ∧
              (∀ z ∈ Metric.closedBall (0 : V) (4 * r), ∀ j,
                ‖A' z j - signedPrincipal 1 (-s₀) j‖ ≤ 1 / 16) ∧
              (∀ j, A' 0 j = signedPrincipal 1 (-s₀) j) ∧ ((-s₀) = 1 ∨ (-s₀) = -1) ∧
              ∀ O : Set V, IsOpen O → O ⊆ Metric.ball (0 : V) (4 * r) →
                let μ := volume.restrict O;
                MemLp Y' 2 μ ∧ MemLp f'c 2 μ ∧
                (∀ v : V → C, ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ O →
                  let g := fun z : V => ⟪(∑ j, A' z j (fderiv ℝ v z (b j))) + B' z (v z), Y' z⟫_ℝ;
                  let a := fun z : V => ⟪v z, f'c z⟫_ℝ;
                  Integrable g μ ∧ Integrable a μ ∧ (∫ z, g z ∂μ) = ∫ z, a z ∂μ) := the_chosen_correction_enters_one_actual_reflected_adjoint_window.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheChosenCorrectionEntersOneActualReflectedAdjointWindow
