import KnotHolonomy.ProofExecution20261113.OriginalTheSameActualSourceHasCompactAmbientSupportInAllThreeReadouts
import KnotHolonomy.ProofExecution20261113.OriginalOneChosenPhysicalCorrectionIsOrbifoldSmoothAndHasItsTrueWeightedZeroSlot

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 48000000

open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient KnotHolonomy.ProofExecution20261113 KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.GaugeGeometry
open scoped _root_.Topology ContDiff Manifold BigOperators NNReal Pointwise Matrix.Norms.Elementwise InnerProductSpace

open KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Family.KnotComplement
open scoped Matrix

open scoped Classical

open OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces

namespace KnotHolonomy.ProofExecution20261113.OriginalTheActualTwoSourcesNeedNoAdditionalSupportForTheWeightedCorrection

universe u

theorem the_actual_two_sources_need_no_additional_support_for_the_weighted_correction :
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
  let _ε := fun q : P => if 0 < ASDGeometry.orientationForm G q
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
  let Z := fun x : X => (WithLp.ofLp x.val).1;
  OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
  let perm := Function.Involutive.toPerm ASDGeometry.complementaryPair (by intro i; fin_cases i <;> rfl);
  let complement : V₂ ≃ₗᵢ[ℝ] V₂ := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ perm;
  (¬ ∃ (Γ : ℕ → Forms)
    (liftΓ : ℕ → Completion.Surface disk → Model 4 → Model 4 [⋀^Fin 2]→L[ℝ] ℝ)
    (h : P → V₂)
    (Y : ∀ q : P, Fin 4 → TangentSpace (𝓡 4) q)
    (u : ℕ → P → V₂)
    (D : ℕ → P → ℝ),
    (∀ m, CovariantSobolev.SmoothTensor ℝ (tensor (Γ m))) ∧
    (∀ m s, ContDiffOn ℝ ∞ (liftΓ m s)
      (ASDGeometry.uniformizingSource G ν (S.atlas.charts s).chart)) ∧
    (∀ m s, let C := (S.atlas.charts s).chart
      ∀ y : ASDAdjoint.OffAxisSource ν C, ∀ v : Fin 2 → Model 4,
        liftΓ m s y.val v = Γ m (ASDAdjoint.coverPoint ν C y)
          (fun j => ASDAdjoint.coverTangent ν C y (v j))) ∧
    (∀ m (side : Bool) (p : UnitS3 × Completion.PositiveTime),
      7 / 4 < p.2.val → ∀ q : P,
        q.val = ASDGeometry.openEndMap (d := disk) side p → Γ m q = 0) ∧
    (∀ m s (side : Bool) (p : UnitS3 × Completion.PositiveTime),
      7 / 4 < p.2.val →
      let C := (S.atlas.charts s).chart
      ∀ z ∈ ASDGeometry.uniformizingSource G ν C,
        ASDGeometry.uniformizingMap G ν C z = ASDGeometry.openEndMap (d := disk) side p →
          liftΓ m s z = 0) ∧
    (∀ q i j, g.tensor q (Y q i) (Y q j) = if i = j then 1 else 0) ∧
    (∀ q, 0 < ASDGeometry.orientationForm G q (Y q)) ∧
    (∀ m, MemLp (u m) 2 μ) ∧
    MemLp h 2 μ ∧
    Tendsto (fun m => ∫ q, ‖u m q - h q‖ ^ 2 ∂μ) atTop (𝓝 0) ∧
    Tendsto (fun m => ∫ q, inner ℝ (u m q) (complement (u m q)) ∂μ)
      atTop (𝓝 1) ∧
    (∀ m, ∀ᵐ q ∂μ,
      let α := fun p => Complex.ofRealCLM.compContinuousAlternatingMap (Γ m p)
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
      u m q = six (d • A - (σ * ρ) • B₀) (d • A) ∧
      2 * (d ^ 2 * (∑ j : Fin 4, (W j) ^ 2) + ‖ρ • (A - C)‖ ^ 2) ≤ D m q) ∨
      (∃ (U : Set (Model 4)) (Z : (Model 4) → (Model 4) [⋀^Fin 2]→L[ℝ] ℂ)
        (A : V) (W : Fin 4 → ℝ),
      IsOpen U ∧ z ∈ U ∧ ContDiffOn ℝ ∞ Z U ∧ a₀ =ᶠ[𝓝 z] Z ∧
      (∀ i : Fin 3, Z z ![f 0,f i.succ] = (A i : ℂ)) ∧
      (∀ i : Fin 3,
        ![Z z ![f 2,f 3],Z z ![f 3,f 1],Z z ![f 1,f 2]] i = (A i : ℂ)) ∧
      (∀ j : Fin 4,
        ![extDeriv Z z ![e₀ 1,e₀ 2,e₀ 3],extDeriv Z z ![e₀ 0,e₀ 3,e₀ 2],
          extDeriv Z z ![e₀ 0,e₀ 1,e₀ 3],extDeriv Z z ![e₀ 0,e₀ 2,e₀ 1]] j = (W j : ℂ)) ∧
      u m q = six A A ∧
      2 * (∑ j : Fin 4, (W j) ^ 2) ≤ D m q)) ∧
    (∀ m, Integrable (D m) μ) ∧
    Tendsto (fun m => ∫ q, D m q ∂μ) atTop (𝓝 0)) →
  0 < ν → Nonempty P → ActualFlatNormalConvention S → S.BoundaryIsFlat →
  ∀ ε : ℝ, 0 < ε →
  let traceRead := fun (β : Core) (q : P) =>
    (WithLp.toLp 2 (fun i : Fin 4 => -(∑ j : Fin 4, readOne β.val q (j,j,i))) : V₁);
  let Tests := fun (f : H₂) (y : H₁) => ∀ β : Core,
    (∫ q, ⟪y q, traceRead β q⟫_ℝ ∂μ) = -(∫ q, ⟪f q, readZero β.val q⟫_ℝ ∂μ);
    ∃ (δ : X →L[ℝ] H₁) (c₀ : ℝ) (correct : H₂ →L[ℝ] H₁),
      (∀ a : X, ∀ᵐ q ∂μ, ∀ i : Fin 4, δ a q i = -(∑ j : Fin 4, A a q (j,j,i))) ∧
      0 < c₀ ∧
      (∀ f, correct f ∈ Set.range δ) ∧
      (∀ f, ‖correct f‖ ^ 2 ≤ ‖f‖ ^ 2 / c₀) ∧
      (∀ f, Tests f (correct f)) ∧
      (∀ f y, Tests f y → y ∈ Set.range δ → y = correct f) ∧
      ∃ (l : ℝ) (φ : P → ℝ), 0 < l ∧ l < ε ∧
        let S' := EndpointIndexContracts.withWeight S (fun _ => l) φ;
        KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions
          S' (fun _ => True) ∧
        S'.EndWeightConditions (fun _ => True) ∧
        ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (fun q => (φ q)⁻¹) ∧
        Measurable φ ∧ (∀ q, 0 < φ q) ∧
        let c := fun p : P => extChartAt (𝓡 4) p;
        let E : ∀ (p : P) (z : Model 4), Model 4 →L[ℝ] TangentSpace (𝓡 4) ((c p).symm z) :=
          fun p z => mfderivWithin (𝓡 4) (𝓡 4) (c p).symm (c p).target z;
        ∀ (f : H₂) (γ : Forms),
          (∀ p : P, ContDiffOn ℝ ∞ (fun w =>
            (γ ((c p).symm w)).compContinuousLinearMap (E p w)) (c p).target) →
          ((fun q => f q) =ᵐ[μ] readZero γ) →
          letI := S.adjoint.fiberBundle;
          letI := S.adjoint.vectorBundle;
          letI := S.adjoint.smoothBundle;
          letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
            fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q;
          letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
            fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q;
          letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
            fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q;
          letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
            fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q;
          letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
            fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q;
          letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
            fun q => ASDAdjoint.fiberCompleteSpace S.bundle q;
          letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
            fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
          letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
            fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
          letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
            fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
          let ad := ASDAdjoint.AdjointModel;
          let D := S.nativeAdjoint;
          let Tan := TangentSpace (𝓡 4) (M := P);
          ∀ axis : ASDAdjoint.CovariantTensor S.bundle 0,
            CovariantSobolev.SmoothTensor ad axis →
            (∀ᵐ q ∂μ, ∀ v : Tan q, D.val (fun p => axis p 0) q v = 0) →
            ∀ d : ℝ, 0 < d → (∀ᵐ q ∂μ, ‖axis q 0‖ = d) →
            let F : ASDClosedGraph.TwoForm S.bundle := fun q => (γ q).smulRight (axis q 0);
            let H := fun q => (F q).toContinuousMultilinearMap;
            (ASDClosedGraph.CurvatureRepresents S.bundle S.reference.val.val F ∨
              (CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel H ∧
                ∃ L : Set P, IsCompact L ∧ ∀ q ∉ L, H q = 0)) →
            let SD := fun q => (ASDClosedGraph.selfDualPart S.bundle g F q).toContinuousMultilinearMap
            (CovariantSobolev.SmoothTensor ad H ∧
              ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas 2 H ∧
              CovariantSobolev.SmoothTensor ad SD ∧
              ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas 2 SD ∧
              ∃ K : Set M, IsCompact K ∧
                (∀ q : P, q.val ∉ K → F q = 0 ∧ H q = 0 ∧ SD q = 0) ∧
                (∀ᵐ q ∂μ, q.val ∉ K → γ q = 0 ∧ f q = 0)) ∧
            ∃ (α : ∀ q : P, Tan q →L[ℝ] ℝ) (T : ASDAdjoint.CovariantTensor S.bundle 1),
              (∀ᵐ q ∂μ, ∀ i, α q (e q i) = correct f q i) ∧
              CovariantSobolev.SmoothTensor ad T ∧
              (∀ q : P, ∀ v : Fin 1 → Tan q, T q v = α q (v 0) • axis q 0) ∧
              (∀ q : P, -(∑ i : Fin 4,
                CovariantSobolev.jetAt ad g D.val T 1 q ![e q i, e q i]) = 0) ∧
              (∀ q : P, ‖axis q 0‖ = d) ∧
              (∀ᵐ q ∂μ, ∀ i : Fin 4, T q ![e q i] = correct f q i • axis q 0) ∧
              (∀ p : P,
                let Z := CovariantSobolev.jetAt ad g D.val T 1 p;
                ∃ a : Tan p [⋀^Fin 2]→L[ℝ] ℝ,
                  a + ASDGeometry.hodgeAt G g p a = 0 ∧
                  ∀ u v : Tan p,
                    Z ![u,v] - Z ![v,u] + γ p ![u,v] • axis p 0 = a ![u,v] • axis p 0) ∧
              ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas 1 T ∧
              ∃ fbar : H₂, (⇑f =ᵐ[μ] fun q => φ q • fbar q) ∧
              let F := fun q : P => CFCMetricReadout.originalTensorReadout
                (V := ASDAdjoint.Fiber S.bundle) ASDAdjoint.AdjointModel g q ASDDomains.coefficientBasis (T q);
              let w := fun q : P => (φ q)⁻¹ • correct f q;
              MemLp w 2 μ ∧ eLpNorm w 2 μ ≤ ENNReal.ofReal (2 * ‖fbar‖ / Real.sqrt c₀) ∧
              MemLp (fun q => (φ q)⁻¹ • F q) 2 μ ∧
              eLpNorm (fun q => (φ q)⁻¹ • F q) 2 μ ≤
                ENNReal.ofReal (|d| * (2 * ‖fbar‖ / Real.sqrt c₀)) := by
  intro K₀ disk ν omega S hS G M P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  intro g μ V₂ V₃ V₁ H₂ H₃ H₁ Forms _ε e Dref tensor hodge readZero readOne
    Core graph X A Z hFrames perm complement hno
    hν hne hnormal hflat ε hε traceRead Tests
  obtain ⟨δ, c₀, correct, hδ, hc, hRange, hbound, hTests, hunique,
      l, φ, hl, hlt, hreg, hend, hinv, hmeas, hpos, hsolve⟩ :=
    KnotHolonomy.ProofExecution20261113.OriginalOneChosenPhysicalCorrectionIsOrbifoldSmoothAndHasItsTrueWeightedZeroSlot.one_chosen_physical_correction_is_orbifold_smooth_and_has_its_true_weighted_zero_slot
      S hS hFrames hno hν hne hnormal hflat ε hε
  refine ⟨δ, c₀, correct, hδ, hc, hRange, hbound, hTests, hunique, l, φ, hl, hlt, ?_⟩
  intro S'
  refine ⟨hreg, hend, hinv, hmeas, hpos, ?_⟩
  intro c E f γ hchart hread
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  let _ : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  let _ : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  let _ : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  let _ : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  let _ : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  let _ : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  intro ad D Tan axis haxis hpar d hd hnorm F H hsource SD
  have hsupport :=
    KnotHolonomy.ProofExecution20261113.OriginalTheSameActualSourceHasCompactAmbientSupportInAllThreeReadouts.the_same_actual_source_has_compact_ambient_support_in_all_three_readouts
      S hν hS hnormal hflat hFrames axis γ hsource d f hd hnorm hread
  refine ⟨hsupport, ?_⟩
  obtain ⟨K, hK, _, hzero⟩ := hsupport.2.2.2.2
  have hs : ∃ Q : Set M, IsCompact Q ∧ ∀ᵐ q ∂μ, q.val ∉ Q → f q = 0 := by
    refine ⟨K, hK, ?_⟩
    filter_upwards [hzero] with q hq
    exact fun hout => (hq hout).2
  exact hsolve f γ hchart hread hs axis haxis hpar d hnorm hsource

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
  let _ε := fun q : P => if 0 < ASDGeometry.orientationForm G q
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
  let Z := fun x : X => (WithLp.ofLp x.val).1;
  OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
  let perm := Function.Involutive.toPerm ASDGeometry.complementaryPair (by intro i; fin_cases i <;> rfl);
  let complement : V₂ ≃ₗᵢ[ℝ] V₂ := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ perm;
  (¬ ∃ (Γ : ℕ → Forms)
    (liftΓ : ℕ → Completion.Surface disk → Model 4 → Model 4 [⋀^Fin 2]→L[ℝ] ℝ)
    (h : P → V₂)
    (Y : ∀ q : P, Fin 4 → TangentSpace (𝓡 4) q)
    (u : ℕ → P → V₂)
    (D : ℕ → P → ℝ),
    (∀ m, CovariantSobolev.SmoothTensor ℝ (tensor (Γ m))) ∧
    (∀ m s, ContDiffOn ℝ ∞ (liftΓ m s)
      (ASDGeometry.uniformizingSource G ν (S.atlas.charts s).chart)) ∧
    (∀ m s, let C := (S.atlas.charts s).chart
      ∀ y : ASDAdjoint.OffAxisSource ν C, ∀ v : Fin 2 → Model 4,
        liftΓ m s y.val v = Γ m (ASDAdjoint.coverPoint ν C y)
          (fun j => ASDAdjoint.coverTangent ν C y (v j))) ∧
    (∀ m (side : Bool) (p : UnitS3 × Completion.PositiveTime),
      7 / 4 < p.2.val → ∀ q : P,
        q.val = ASDGeometry.openEndMap (d := disk) side p → Γ m q = 0) ∧
    (∀ m s (side : Bool) (p : UnitS3 × Completion.PositiveTime),
      7 / 4 < p.2.val →
      let C := (S.atlas.charts s).chart
      ∀ z ∈ ASDGeometry.uniformizingSource G ν C,
        ASDGeometry.uniformizingMap G ν C z = ASDGeometry.openEndMap (d := disk) side p →
          liftΓ m s z = 0) ∧
    (∀ q i j, g.tensor q (Y q i) (Y q j) = if i = j then 1 else 0) ∧
    (∀ q, 0 < ASDGeometry.orientationForm G q (Y q)) ∧
    (∀ m, MemLp (u m) 2 μ) ∧
    MemLp h 2 μ ∧
    Tendsto (fun m => ∫ q, ‖u m q - h q‖ ^ 2 ∂μ) atTop (𝓝 0) ∧
    Tendsto (fun m => ∫ q, inner ℝ (u m q) (complement (u m q)) ∂μ)
      atTop (𝓝 1) ∧
    (∀ m, ∀ᵐ q ∂μ,
      let α := fun p => Complex.ofRealCLM.compContinuousAlternatingMap (Γ m p)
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
      u m q = six (d • A - (σ * ρ) • B₀) (d • A) ∧
      2 * (d ^ 2 * (∑ j : Fin 4, (W j) ^ 2) + ‖ρ • (A - C)‖ ^ 2) ≤ D m q) ∨
      (∃ (U : Set (Model 4)) (Z : (Model 4) → (Model 4) [⋀^Fin 2]→L[ℝ] ℂ)
        (A : V) (W : Fin 4 → ℝ),
      IsOpen U ∧ z ∈ U ∧ ContDiffOn ℝ ∞ Z U ∧ a₀ =ᶠ[𝓝 z] Z ∧
      (∀ i : Fin 3, Z z ![f 0,f i.succ] = (A i : ℂ)) ∧
      (∀ i : Fin 3,
        ![Z z ![f 2,f 3],Z z ![f 3,f 1],Z z ![f 1,f 2]] i = (A i : ℂ)) ∧
      (∀ j : Fin 4,
        ![extDeriv Z z ![e₀ 1,e₀ 2,e₀ 3],extDeriv Z z ![e₀ 0,e₀ 3,e₀ 2],
          extDeriv Z z ![e₀ 0,e₀ 1,e₀ 3],extDeriv Z z ![e₀ 0,e₀ 2,e₀ 1]] j = (W j : ℂ)) ∧
      u m q = six A A ∧
      2 * (∑ j : Fin 4, (W j) ^ 2) ≤ D m q)) ∧
    (∀ m, Integrable (D m) μ) ∧
    Tendsto (fun m => ∫ q, D m q ∂μ) atTop (𝓝 0)) →
  0 < ν → Nonempty P → ActualFlatNormalConvention S → S.BoundaryIsFlat →
  ∀ ε : ℝ, 0 < ε →
  let traceRead := fun (β : Core) (q : P) =>
    (WithLp.toLp 2 (fun i : Fin 4 => -(∑ j : Fin 4, readOne β.val q (j,j,i))) : V₁);
  let Tests := fun (f : H₂) (y : H₁) => ∀ β : Core,
    (∫ q, ⟪y q, traceRead β q⟫_ℝ ∂μ) = -(∫ q, ⟪f q, readZero β.val q⟫_ℝ ∂μ);
    ∃ (δ : X →L[ℝ] H₁) (c₀ : ℝ) (correct : H₂ →L[ℝ] H₁),
      (∀ a : X, ∀ᵐ q ∂μ, ∀ i : Fin 4, δ a q i = -(∑ j : Fin 4, A a q (j,j,i))) ∧
      0 < c₀ ∧
      (∀ f, correct f ∈ Set.range δ) ∧
      (∀ f, ‖correct f‖ ^ 2 ≤ ‖f‖ ^ 2 / c₀) ∧
      (∀ f, Tests f (correct f)) ∧
      (∀ f y, Tests f y → y ∈ Set.range δ → y = correct f) ∧
      ∃ (l : ℝ) (φ : P → ℝ), 0 < l ∧ l < ε ∧
        let S' := EndpointIndexContracts.withWeight S (fun _ => l) φ;
        KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions
          S' (fun _ => True) ∧
        S'.EndWeightConditions (fun _ => True) ∧
        ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (fun q => (φ q)⁻¹) ∧
        Measurable φ ∧ (∀ q, 0 < φ q) ∧
        let c := fun p : P => extChartAt (𝓡 4) p;
        let E : ∀ (p : P) (z : Model 4), Model 4 →L[ℝ] TangentSpace (𝓡 4) ((c p).symm z) :=
          fun p z => mfderivWithin (𝓡 4) (𝓡 4) (c p).symm (c p).target z;
        ∀ (f : H₂) (γ : Forms),
          (∀ p : P, ContDiffOn ℝ ∞ (fun w =>
            (γ ((c p).symm w)).compContinuousLinearMap (E p w)) (c p).target) →
          ((fun q => f q) =ᵐ[μ] readZero γ) →
          letI := S.adjoint.fiberBundle;
          letI := S.adjoint.vectorBundle;
          letI := S.adjoint.smoothBundle;
          letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
            fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q;
          letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
            fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q;
          letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
            fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q;
          letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
            fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q;
          letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
            fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q;
          letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
            fun q => ASDAdjoint.fiberCompleteSpace S.bundle q;
          letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
            fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
          letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
            fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
          letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
            fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
          let ad := ASDAdjoint.AdjointModel;
          let D := S.nativeAdjoint;
          let Tan := TangentSpace (𝓡 4) (M := P);
          ∀ axis : ASDAdjoint.CovariantTensor S.bundle 0,
            CovariantSobolev.SmoothTensor ad axis →
            (∀ᵐ q ∂μ, ∀ v : Tan q, D.val (fun p => axis p 0) q v = 0) →
            ∀ d : ℝ, 0 < d → (∀ᵐ q ∂μ, ‖axis q 0‖ = d) →
            let F : ASDClosedGraph.TwoForm S.bundle := fun q => (γ q).smulRight (axis q 0);
            let H := fun q => (F q).toContinuousMultilinearMap;
            (ASDClosedGraph.CurvatureRepresents S.bundle S.reference.val.val F ∨
              (CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel H ∧
                ∃ L : Set P, IsCompact L ∧ ∀ q ∉ L, H q = 0)) →
            let SD := fun q => (ASDClosedGraph.selfDualPart S.bundle g F q).toContinuousMultilinearMap
            (CovariantSobolev.SmoothTensor ad H ∧
              ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas 2 H ∧
              CovariantSobolev.SmoothTensor ad SD ∧
              ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas 2 SD ∧
              ∃ K : Set M, IsCompact K ∧
                (∀ q : P, q.val ∉ K → F q = 0 ∧ H q = 0 ∧ SD q = 0) ∧
                (∀ᵐ q ∂μ, q.val ∉ K → γ q = 0 ∧ f q = 0)) ∧
            ∃ (α : ∀ q : P, Tan q →L[ℝ] ℝ) (T : ASDAdjoint.CovariantTensor S.bundle 1),
              (∀ᵐ q ∂μ, ∀ i, α q (e q i) = correct f q i) ∧
              CovariantSobolev.SmoothTensor ad T ∧
              (∀ q : P, ∀ v : Fin 1 → Tan q, T q v = α q (v 0) • axis q 0) ∧
              (∀ q : P, -(∑ i : Fin 4,
                CovariantSobolev.jetAt ad g D.val T 1 q ![e q i, e q i]) = 0) ∧
              (∀ q : P, ‖axis q 0‖ = d) ∧
              (∀ᵐ q ∂μ, ∀ i : Fin 4, T q ![e q i] = correct f q i • axis q 0) ∧
              (∀ p : P,
                let Z := CovariantSobolev.jetAt ad g D.val T 1 p;
                ∃ a : Tan p [⋀^Fin 2]→L[ℝ] ℝ,
                  a + ASDGeometry.hodgeAt G g p a = 0 ∧
                  ∀ u v : Tan p,
                    Z ![u,v] - Z ![v,u] + γ p ![u,v] • axis p 0 = a ![u,v] • axis p 0) ∧
              ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas 1 T ∧
              ∃ fbar : H₂, (⇑f =ᵐ[μ] fun q => φ q • fbar q) ∧
              let F := fun q : P => CFCMetricReadout.originalTensorReadout
                (V := ASDAdjoint.Fiber S.bundle) ASDAdjoint.AdjointModel g q ASDDomains.coefficientBasis (T q);
              let w := fun q : P => (φ q)⁻¹ • correct f q;
              MemLp w 2 μ ∧ eLpNorm w 2 μ ≤ ENNReal.ofReal (2 * ‖fbar‖ / Real.sqrt c₀) ∧
              MemLp (fun q => (φ q)⁻¹ • F q) 2 μ ∧
              eLpNorm (fun q => (φ q)⁻¹ • F q) 2 μ ≤
                ENNReal.ofReal (|d| * (2 * ‖fbar‖ / Real.sqrt c₀)) := the_actual_two_sources_need_no_additional_support_for_the_weighted_correction.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheActualTwoSourcesNeedNoAdditionalSupportForTheWeightedCorrection
