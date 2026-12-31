import KnotHolonomy.ProofExecution20261113.OriginalEveryPhysicalTraceWithTheSameValuesUsesTheSameReflectedAdjoint
import KnotHolonomy.ProofExecution20261113.OriginalOneActualSignedAdjointEquationEntersThePeriodicCoefficientWindow
import KnotHolonomy.ProofExecution20261113.OriginalTheActualFlatSignedAdjointGainsEveryLocalOrder
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFixedReadWeakJets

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

open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFixedReadWeakJets (OrderedWeakJets)
open KnotHolonomy.ProofExecution20261113.OriginalEveryPhysicalTraceWithTheSameValuesUsesTheSameReflectedAdjoint
open KnotHolonomy.ProofExecution20261113.OriginalOneActualSignedAdjointEquationEntersThePeriodicCoefficientWindow
open KnotHolonomy.ProofExecution20261113.OriginalTheActualFlatSignedAdjointGainsEveryLocalOrder

namespace KnotHolonomy.ProofExecution20261113.OriginalThePhysicalTraceSolutionGainsItsLocalJetsInTheChosenReflectedChart

universe u

/-- Restrict the physical equation once. Both gains refer to the same
representatives and the same inner closed ball. -/
private theorem local_gain_on_the_reflected_ball
    (r : ℝ) (hr : 0 < r) (s : ℝ) (hs : s = 1 ∨ s = -1)
    (A : V → Fin 4 → End) (B : V → End)
    (Y' f'c : V → C) :
    let O₀ := Metric.ball (0 : V) (4 * r)
    let μ₀ := (volume : Measure V).restrict O₀
    let b := EuclideanSpace.basisFun (Fin 4) ℝ
    (∀ j, ContDiffOn ℝ ∞ (fun z => A z j) O₀) →
    ContDiffOn ℝ ∞ B O₀ →
    Metric.closedBall (0 : V) (4 * r) ⊆
      {z : V | ∀ i : Fin 4, z.ofLp i ∈ Set.Ioo (-Real.pi) Real.pi} →
    (∀ z ∈ Metric.closedBall (0 : V) (4 * r), ∀ j,
      ‖A z j - signedPrincipal 1 s j‖ ≤ 1 / 16) →
    MemLp Y' 2 μ₀ → MemLp f'c 2 μ₀ →
    (∀ v : V → C, ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ O₀ →
      let g := fun z : V => ⟪(∑ j, A z j (fderiv ℝ v z (b j))) + B z (v z), Y' z⟫_ℝ
      let a := fun z : V => ⟪v z, f'c z⟫_ℝ
      Integrable g μ₀ ∧ Integrable a μ₀ ∧ (∫ z, g z ∂μ₀) = ∫ z, a z ∂μ₀) →
    let O := Metric.ball (0 : V) (3 * r)
    let L := Metric.closedBall (0 : V) r
    let μ₁ := (volume : Measure V).restrict O
    let H₀ := Lp C 2 μ₁
    ∃ u g : H₀, (fun z => u z) =ᵐ[μ₁] Y' ∧ (fun z => g z) =ᵐ[μ₁] f'c ∧
      (∃ jets : List (Fin 4) → H₀, OrderedWeakJets O 1 jets ∧
        (fun z => jets [] z) =ᵐ[μ₁.restrict L] Y') ∧
      (∀ n : ℕ, ∀ rhs : List (Fin 4) → H₀, OrderedWeakJets O n rhs → rhs [] = g →
        ∃ jets : List (Fin 4) → H₀, OrderedWeakJets O (n+1) jets ∧
          (fun z => jets [] z) =ᵐ[μ₁.restrict L] Y') := by
  intro O₀ μ₀ b hA hB hbox hsmall hY hf htest O L μ₁ H₀
  let K := Metric.closedBall (0 : V) (2 * r)
  obtain ⟨ho, hoc, hob, hk, hko, hl, hlk,
      Aper, Bper, hAs, hAp, hBs, hBp, hAb, _hmatch,
      χ, hχ, hχc, hχo, hone, _hχrange, hlocal⟩ :=
    actual_signed_adjoint_on_periodic_window r hr s A B hs hA hB hbox hsmall
  have heq : ∀ v : V → C, ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ O₀ →
      (∫ z, ⟪(∑ j, A z j (fderiv ℝ v z (EuclideanSpace.single j (1 : ℝ)))) +
        B z (v z), Y' z⟫_ℝ ∂μ₀) = ∫ z, ⟪v z, f'c z⟫_ℝ ∂μ₀ := by
    intro v hv hc ht
    simpa only [b, EuclideanSpace.basisFun_apply] using (htest v hv hc ht).2.2
  obtain ⟨u, g, hu, hg, hadj⟩ := hlocal Y' f'c hY hf heq
  have hread : (fun z => u z) =ᵐ[μ₁.restrict L] Y' := ae_restrict_of_ae hu
  have hgain : ∀ n : ℕ, ∀ rhs : List (Fin 4) → H₀, OrderedWeakJets O n rhs →
      rhs [] = g → ∃ jets : List (Fin 4) → H₀, OrderedWeakJets O (n+1) jets ∧
        (fun z => jets [] z) =ᵐ[μ₁.restrict L] Y' := by
    intro n rhs hweak hzero
    obtain ⟨_D, _hD, hstep⟩ :=
      flat_signed_adjoint_gains_every_local_order O K ho hoc hk hko hob
        χ hχ hχc hχo hone s hs Aper Bper hAs hAp hBs hBp hAb L hl hlk n
    obtain ⟨jets, hw, hz, _hbound⟩ := hstep u rhs hweak (by rw [hzero]; exact hadj)
    exact ⟨jets, hw, hz.trans hread⟩
  refine ⟨u, g, hu, hg, ?_, hgain⟩
  refine hgain 0 (fun _ => g) ?_ rfl
  intro word _i hlen
  exact (Nat.not_lt_zero word.length hlen).elim

theorem physical_trace_solution_gains_local_jets_in_chosen_reflected_chart :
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
  ∀ δ : X →L[ℝ] H₁,
    (∀ x, ∀ᵐ q ∂μ, ∀ i : Fin 4, δ x q i = -(∑ k : Fin 4, A x q (k,k,i))) →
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
            let _A' := fun (z : V) (j : Fin 4) => A₀ (φ z) j;
            let _B' := fun z : V => B₀ (φ z);
            let Y' := Yc ∘ φ;
            let f'c := fc ∘ φ;
            ∃ r : ℝ, 0 < r ∧
              (∀ z i, R i * (Y' z).ofLp (0,i) = Z (φ z) i) ∧
              (∀ z t, (f'c z).ofLp (0,Fin.succ t) = h (φ z) t) ∧
              let O := Metric.ball (0 : V) (3 * r)
              let L := Metric.closedBall (0 : V) r
              let μ₁ := (volume : Measure V).restrict O
              let H₀ := Lp C 2 μ₁
              ∃ u g : H₀, (fun z => u z) =ᵐ[μ₁] Y' ∧ (fun z => g z) =ᵐ[μ₁] f'c ∧
                (∃ jets : List (Fin 4) → H₀, OrderedWeakJets O 1 jets ∧
                  (fun z => jets [] z) =ᵐ[μ₁.restrict L] Y') ∧
                (∀ n : ℕ, ∀ rhs : List (Fin 4) → H₀, OrderedWeakJets O n rhs → rhs [] = g →
                  ∃ jets : List (Fin 4) → H₀, OrderedWeakJets O (n+1) jets ∧
                    (fun z => jets [] z) =ᵐ[μ₁.restrict L] Y') := by
  intro K₀ disk ν omega S hS G M P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  intro g μ V₂ V₃ V₁ H₂ H₃ H₁ Forms ε e Dref tensor hodge readZero readOne
    Core graph X A _Z hFrames traceRead Tests δ hδ p c j F mat ρ E x hx b
  obtain ⟨J, β, s₁, hs₁, hJ, hInv, hsol⟩ :=
    every_physical_trace_with_the_same_values_uses_the_same_reflected_adjoint
      S hS hFrames δ hδ p x hx
  refine ⟨J, β, s₁, hs₁, hJ, hInv, ?_⟩
  intro f y hy htest s₀ D f' y' Gm Y Z H B a d u Q L h
    R P₀ A₀ D₀ B₀ Yc fc φ A' B' Y' f'c
  obtain ⟨r, hr, hA, hB, hbox, hsmall, _hcenter, hsign, hZ, hh, hY, hf, hlocal⟩ :=
    hsol f y hy htest
  exact ⟨r, hr, hZ, hh, local_gain_on_the_reflected_ball r hr (-s₀) hsign
    A' B' Y' f'c hA hB hbox hsmall hY hf hlocal⟩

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
  ∀ δ : X →L[ℝ] H₁,
    (∀ x, ∀ᵐ q ∂μ, ∀ i : Fin 4, δ x q i = -(∑ k : Fin 4, A x q (k,k,i))) →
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
            let _A' := fun (z : V) (j : Fin 4) => A₀ (φ z) j;
            let _B' := fun z : V => B₀ (φ z);
            let Y' := Yc ∘ φ;
            let f'c := fc ∘ φ;
            ∃ r : ℝ, 0 < r ∧
              (∀ z i, R i * (Y' z).ofLp (0,i) = Z (φ z) i) ∧
              (∀ z t, (f'c z).ofLp (0,Fin.succ t) = h (φ z) t) ∧
              let O := Metric.ball (0 : V) (3 * r)
              let L := Metric.closedBall (0 : V) r
              let μ₁ := (volume : Measure V).restrict O
              let H₀ := Lp C 2 μ₁
              ∃ u g : H₀, (fun z => u z) =ᵐ[μ₁] Y' ∧ (fun z => g z) =ᵐ[μ₁] f'c ∧
                (∃ jets : List (Fin 4) → H₀, OrderedWeakJets O 1 jets ∧
                  (fun z => jets [] z) =ᵐ[μ₁.restrict L] Y') ∧
                (∀ n : ℕ, ∀ rhs : List (Fin 4) → H₀, OrderedWeakJets O n rhs → rhs [] = g →
                  ∃ jets : List (Fin 4) → H₀, OrderedWeakJets O (n+1) jets ∧
                    (fun z => jets [] z) =ᵐ[μ₁.restrict L] Y') := physical_trace_solution_gains_local_jets_in_chosen_reflected_chart.{u}

end KnotHolonomy.ProofExecution20261113.OriginalThePhysicalTraceSolutionGainsItsLocalJetsInTheChosenReflectedChart
