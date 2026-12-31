import KnotHolonomy.ProofExecution20261113.OriginalTheActualPositiveLoadClosesTheNativeTwoPlane

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis
open OriginalASDLinearizationToNativeFredholm
open OriginalASDRegularSourcePRO002RealizationDifferentialRows
open OriginalASDRegularSourcePRO002RealizationNormalizedRowNorm
open scoped Topology ContDiff Manifold BigOperators Classical
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1510000000
set_option maxRecDepth 183000
set_option synthInstance.maxHeartbeats 6700000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
open OriginalASDDataToCoulombQuotient
open KnotHolonomy.Dots.Development.GaugeGeometry
open Pro002V004.OriginalActualCutoffLocalSlot
open OriginalASDSelectedSourceUsesItsActualFrames
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open scoped Matrix Matrix.Norms.Elementwise
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open OriginalASDRegularSourcePRO002HigherOriginalBracketRows
open ASDSectors WithLp
open scoped InnerProductSpace
open KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Family.KnotComplement
open scoped NNReal Pointwise
open OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSamePerturbedPlaneLiesInTheZeroTimeSlice

universe u

private theorem slice_of_fixed_projection {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {P J : X →L[ℝ] X}
    {P' J' : WithLp 2 (X × ℝ) →L[ℝ] WithLp 2 (X × ℝ)}
    (hP : ∀ v, P' v = toLp 2 (P (ofLp v).1, 0))
    (hJ : ∀ v, J' v = toLp 2 (J (ofLp v).1, 0))
    (hsq : ∀ x, J (J x) = -P x)
    (v : WithLp 2 (X × ℝ)) (hv : P' v = v) :
    ((ofLp v).2 = 0 ∧ (ofLp (J' v)).2 = 0) ∧
    J' (J' v) = -v ∧ (v ≠ 0 → J' v ≠ 0) := by
  have hs : J' (J' v) = -v := by
    calc
      J' (J' v) = toLp 2 (J (J (ofLp v).1), 0) := by
        exact (hJ (J' v)).trans (congrArg
          (fun z : WithLp 2 (X × ℝ) => toLp 2 (J (ofLp z).1, (0 : ℝ))) (hJ v))
      _ = toLp 2 (-P (ofLp v).1, -(0 : ℝ)) := by rw [hsq, neg_zero]
      _ = -P' v := congrArg Neg.neg (hP v).symm
      _ = -v := congrArg Neg.neg hv
  refine ⟨⟨?_, ?_⟩, hs, ?_⟩
  · exact congrArg (fun z : WithLp 2 (X × ℝ) => (ofLp z).2) (hv.symm.trans (hP v))
  · exact congrArg (fun z : WithLp 2 (X × ℝ) => (ofLp z).2) (hJ v)
  · intro hne hz
    exact hne (neg_eq_zero.mp (hs.symm.trans ((congrArg J' hz).trans (map_zero J'))))

theorem the_same_perturbed_plane_lies_in_the_zero_time_slice :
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
  ∀ C M : ℝ, 0 < C → 0 < M →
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
      ∃ (l : ℝ) (φ : P → ℝ), 0 < l ∧ 8 * l * C < 1 ∧ 2 * l ^ 2 * M ^ 2 ≤ 1 ∧
        let S' := EndpointIndexContracts.withWeight S (fun _ => l) φ;
        S'.GeometryConditions ∧
        KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions
          S' (fun _ => True) ∧
        S'.EndWeightConditions (fun _ => True) ∧
        ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (fun q => (φ q)⁻¹) ∧
        Measurable φ ∧ (∀ q, 0 < φ q) ∧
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
          ∀ j : ASDAdjoint.CovariantTensor S.bundle 0,
            CovariantSobolev.SmoothTensor ad j →
            (∀ᵐ q ∂μ, ∀ v : Tan q, D.val (fun p => j p 0) q v = 0) →
            (∀ᵐ q ∂μ, ‖j q 0‖ = 1) →
            let good := fun (f : ∀ q : P, ASDAdjoint.Fiber S.bundle q) (q : P) =>
              ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ad)) ∞
                (fun x => (⟨x, f x⟩ : TotalSpace ad (ASDAdjoint.Fiber S.bundle))) q
            (∀ q : P, good (fun x => j x 0) q) ∧
            ∀ β : ASDAdjoint.CovariantTensor S.bundle 1,
            ∀ α : ∀ q : P, Tan q →L[ℝ] ℝ,
            (∀ q : P, ∀ v : Fin 1 → Tan q, β q v = α q (v 0) • j q 0) →
                  let XT := ASDLinearization.SourceSpace μ 1
                  let YT := ASDLinearization.TargetSpace μ 1
                    ∀ (endRegion : Bool → Set P),
                      (∀ e, IsOpen (endRegion e)) →
                      (∀ e p, p ∈ endRegion e ↔
                        ∃ (z : KnotHolonomy.Dots.Development.ImmersedCobordism.UnitS3 × Completion.PositiveTime)
                          (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
                          1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = p) →
                  ∀ (SX : Submodule ℝ XT) (TY : Submodule ℝ YT),
                     (TY : Set YT) = ASDLinearization.TargetSet S.bundle S.adjoint S.atlas
                      S.metricData.metric μ S.reference S.nativeAdjoint 1 →
                  (SX : Set XT) = ASDLinearization.SourceSet S.bundle S.adjoint S.atlas g μ
                    S.reference S.nativeAdjoint 1 →
                  ∀ (Pref : SX →L[ℝ] TY),
                    ASDLinearization.Realizes S.bundle S.adjoint S.atlas S.metricData.metric
                      μ S.reference S.nativeAdjoint 1 φ 0 SX TY Pref →
                    let H := Lp (EuclideanSpace ℝ (Fin 12)) 2 μ
                    let nativeRead : YT → P → NativePointRows := fun y q =>
                      WithLp.toLp 2 ((WithLp.ofLp y).1 0 q, (WithLp.ofLp y).2 0 q)
                    ∀ (IY : H ≃L[ℝ] TY)
                      (targetFrame : P → EuclideanSpace ℝ (Fin 12) →ₗᵢ[ℝ] NativePointRows),
                      (∀ y : H, nativeRead (IY y) =ᵐ[μ] fun q => targetFrame q (y q)) →
                      ∀ sourceIndex : CovariantSobolev.JetIndex
                          (n := 4) (r := ASDDomains.coefficientDimension) 1 0 ≃ Fin 12,
                      let re := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ sourceIndex
                      ∀ value : SX →L[ℝ] H,
                        (∀ x : SX, ⇑(value x) =ᵐ[μ] fun q => re (x.val 0 q)) →
              ∀ (Pa : SX →L[ℝ] TY),
                ASDLinearization.Realizes S.bundle S.adjoint S.atlas g μ
                  S.reference S.nativeAdjoint 1 φ β SX TY Pa →
              let m := S.order
              let Xhi := originalNativeSobolevSubmodule S' 1 m
              let Tensor := ASDAdjoint.CovariantTensor S.bundle 1
              let enc := fun x : Xhi =>
                (⟨x.val, by
                  rw [← originalNativeSobolevSubmodule_has_exactly_the_original_carrier S' 1 m]
                  exact x.property⟩ : ASDDomains.Sobolev S'.bundle S'.adjoint S'.atlas S'.metricData.metric S'.measure
                    S'.reference.val.val S'.nativeAdjoint 1 m)
              let PhysOne := fun (x : Xhi) (U : Tensor) =>
                ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas g μ
                  S.reference.val.val S.nativeAdjoint 1 m (fun _ => 1) (enc x) U
              ∀ R₁ : Xhi →L[ℝ] Xhi,
              let P₁ := (1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ Xhi - R₁.comp R₁)
              let J₁ := R₁.comp P₁
            let E := S.bundle;
              let rot := fun (q : P) (x z : ASDAdjoint.Fiber E q) =>
                let op := ASDAdjoint.AdjointFiber.toEnd (E.Fiber q);
                ∀ t : E.Fiber q, (2 : ℂ) • op z t =
                  (op x t - op x (op (j q 0) t)) +
                    (op (j q 0) (op x t) - op (j q 0) (op x (op (j q 0) t)))
              (∀ x D D', PhysOne x D → PhysOne (R₁ x) D' →
                ∀ᵐ q ∂μ, ∀ v, rot q (D q ![v]) (D' q ![v])) →
            ∀ Y : Submodule ℝ (ASDLinearization.TargetSpace S.measure m),
              (Y : Set (ASDLinearization.TargetSpace S.measure m)) =
                ASDLinearization.TargetSet S.bundle S.adjoint S.atlas S.metricData.metric S.measure
                  S.reference S.nativeAdjoint m →
            let V := originalNativeSobolevSubmodule S' 0 (m-1);
                  ∀ (B : Xhi →L[ℝ] Xhi →L[ℝ] Y)
                  (Aall : Y →L[ℝ] Lp (EuclideanSpace ℝ (Fin 12)) 2 μ),
              (∀ y : Y, ∀ᵐ p ∂S.measure, targetFrame p (Aall y p) =
                WithLp.toLp 2 ((WithLp.ofLp y.val).1 0 p, (WithLp.ofLp y.val).2 0 p)) →
                  (∀ (p z : Xhi) (U V : ASDAdjoint.CovariantTensor E 1), PhysOne p U → PhysOne z V → ∀ᵐ q ∂μ,
                    let op := ASDAdjoint.AdjointFiber.toEnd (E.Fiber q)
                    let isC := fun x y z : ASDAdjoint.Fiber E q => ∀ t : E.Fiber q,
                      op z t = op x (op y t) - op y (op x t)
                    let r := fun W : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber E q =>
                      (WithLp.toLp 2 (0, CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) (p := 2) ad g q
                        ASDDomains.coefficientBasis W.toContinuousMultilinearMap) : NativePointRows)
                    let sd := fun W : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber E q =>
                      (1 / 2 : ℝ) • (W + ASDGeometry.hodgeAt G g q W)
                    ∃ F : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber E q,
                      targetFrame q ((Aall (B p z)) q) = r (sd F) ∧
                      ∀ x w, ∃ u v : ASDAdjoint.Fiber E q,
                        isC (U q ![x]) (V q ![w]) u ∧
                        isC (U q ![w]) (V q ![x]) v ∧
                        F ![x,w] = φ q • (u - v)) →
                  Function.Injective Aall →
                  (∀ x z, B x z = B z x) →
                  ∀ (T : Xhi →L[ℝ] Y) (f : Y),
                  let read := fun (y : Y) (q : P) => targetFrame q ((Aall y) q)
                  let pair := fun (q : P) (a : ASDAdjoint.CovariantTensor E 0)
                      (F : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber E q) =>
                    (WithLp.toLp 2
                      (CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E)
                        (p := 0) ad g q ASDDomains.coefficientBasis (a q),
                       CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E)
                        (p := 2) ad g q ASDDomains.coefficientBasis
                        ((1 / 2 : ℝ) • (F + ASDGeometry.hodgeAt G g q F)).toContinuousMultilinearMap) :
                          NativePointRows)
                  (∀ x, ∀ᵐ q ∂μ, ∃ (a a' : ASDAdjoint.CovariantTensor E 0)
                    (F F' : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber E q),
                    read (T x) q = pair q a F ∧ read (T (R₁ x)) q = pair q a' F' ∧
                    rot q (a q 0) (a' q 0) ∧
                    ∀ v w, rot q (F ![v,w]) (F' ![v,w])) →
                  (∀ᵐ q ∂μ, ∃ (a : ASDAdjoint.CovariantTensor E 0)
                    (F : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber E q),
                    read f q = pair q a F ∧ rot q (a q 0) (a q 0) ∧
                    ∀ v w, rot q (F ![v,w]) (F ![v,w])) →
              let Q₀ := IY.symm.toContinuousLinearMap.comp Pa
              Q₀.IsFredholm → T.range = Q₀.range.comap Aall.toLinearMap →
              T.IsFredholm → T.index = 1 →
            ∀ (Λ : V →L[ℝ] ℝ) (fJ : V), 0 < Λ fJ →
              f.val = WithLp.toLp 2 (fJ.val, 0) →
            ∀ (U₀ : Type) [NormedAddCommGroup U₀] [NormedSpace ℝ U₀]
              (dA : U₀ →L[ℝ] Xhi) (Ehigh : U₀ ≃L[ℝ] ↥Λ.ker),
              (∀ x, P₁ x = 0 → T x = 0 → x = 0) →
              (∀ q : Y →L[ℝ] V, (∀ y : Y, (q y).val = (WithLp.ofLp y.val).1) →
                (∀ w, q (T (dA w)) = -(Ehigh w).val) ∧
                ∀ v : V, Λ v = 0 ↔ ∃ x, q (T x) = v) →
            ∃ q : Y →L[ℝ] V,
              (∀ y : Y, (q y).val = (WithLp.ofLp y.val).1) ∧
                    (∀ x, R₁ (R₁ (R₁ (R₁ x))) = x) ∧
                    (∀ x, R₁ (R₁ x) = x → R₁ x = x) ∧
                    ∃ u : P → NativePointRows →ₗ[ℝ] NativePointRows,
                    let Z := Filter.Germ (ae μ) NativePointRows
                    ∃ (ι : Y →ₗ[ℝ] Z) (U : Z →ₗ[ℝ] Z),
                    let Q : Z →ₗ[ℝ] Z := (1 / 2 : ℝ) • ((LinearMap.id : Z →ₗ[ℝ] Z) - U.comp U)
                    let K := U.comp Q
                    Function.Injective ι ∧
                    (∀ y, ι y = ↑(read y)) ∧
                    (∀ g : P → NativePointRows, U (↑g) = ↑(fun q => u q (g q))) ∧
                    (∀ x, ι (T (R₁ x)) = U (ι (T x))) ∧
                    (∀ x z, ι (B (R₁ x) (R₁ z)) = U (ι (B x z))) ∧
                    (∀ x, P₁ (P₁ x) = P₁ x) ∧
                    (∀ x, P₁ (J₁ x) = J₁ x) ∧
                    (∀ x, J₁ (P₁ x) = J₁ x) ∧
                    (∀ x, J₁ (J₁ x) = -P₁ x) ∧
                    (∀ x, ι (T (P₁ x)) = Q (ι (T x))) ∧
                    (∀ x, ι (T (J₁ x)) = K (ι (T x))) ∧
                    Q (ι f) = 0 ∧ K (ι f) = 0 ∧
                    (∀ p z, P₁ p = 0 → Q (ι (B p z)) = ι (B p (P₁ z)) ∧
                      K (ι (B p z)) = ι (B p (J₁ z))) ∧
              let pairs₀ : Set (Y × Y) :=
                {v | ∃ p z : Xhi, P₁ p = 0 ∧ v = (-B p (J₁ z), B p (P₁ z))}
              let ell := Λ.toLinearMap.comp q.toLinearMap;
              (∀ x, ell (T x) = 0) ∧ 0 < ell f ∧
              let V₁ := WithLp 2 (Xhi × ℝ)
              ∃ D : V₁ →L[ℝ] Y, ∃ P' J' : V₁ →L[ℝ] V₁,
                (∀ v : V₁, D v = T (ofLp v).1 + (ofLp v).2 • f) ∧
                (∀ v : V₁, P' v = toLp 2 (P₁ (ofLp v).1, 0)) ∧
                (∀ v : V₁, J' v = toLp 2 (J₁ (ofLp v).1, 0)) ∧
              ∃ pairs : List (Y × Y), (∀ p ∈ pairs, p ∈ pairs₀) ∧
              D.range ⊔ Submodule.span ℝ {y : Y | ∃ p ∈ pairs, y = p.1} = ⊤ ∧
              let targets := {y : Y | ∃ p ∈ pairs, y = p.1 ∨ y = p.2}
              let H := Submodule.span ℝ targets
              ∃ L : V₁ →L[ℝ] Y,
                (∀ v, L v ∈ H) ∧ IsCompactOperator (L : V₁ → Y) ∧
                (D + L).IsFredholm ∧ (D + L).index = 2 ∧
                (∀ v, P' v = 0 → L v = 0) ∧
                (∀ v, ι (L (P' v)) = Q (ι (L v))) ∧
                (∀ v, ι (L (J' v)) = K (ι (L v))) ∧
                (∀ v, (D + L) v = 0 → P' v = v ∧ (D + L) (J' v) = 0) ∧
                Function.Surjective (D + L) ∧ Module.finrank ℝ (D + L).ker = 2 ∧
                (∀ (v : V₁) (c s : ℝ), ι (L (v - P' v + c • P' v + s • J' v)) =
                  c • ι (L v) + s • K (ι (L v))) ∧
                (∀ v : V₁, L v = L (toLp 2 ((ofLp v).1, 0))) ∧
                (∀ v, ell (L v) = 0) ∧
                (∀ v : V₁, ell ((D + L) v) = 0 → (ofLp v).2 = 0) ∧
                (∀ v, (D + L) v = 0 →
                  (WithLp.ofLp v).2 = 0 ∧ (WithLp.ofLp (J' v)).2 = 0) ∧
                (∀ v, (D + L) v = 0 → J' (J' v) = -v) ∧
                (∀ v, (D + L) v = 0 → v ≠ 0 → J' v ≠ 0) := by
  intro K₀ disk ν omega S hS G M P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  refine fun hFrames hno hν hne hnormal hflat C M₀ hC hM => ?_
  have hselected :=
    OriginalTheActualPositiveLoadClosesTheNativeTwoPlane.the_actual_positive_load_closes_the_native_two_plane
      S hS hFrames hno hν hne hnormal hflat C M₀ hC hM
  refine Exists.elim hselected fun δ hd => ?_
  refine Exists.elim hd fun c₀ hc => ?_
  refine Exists.elim hc fun correct hs => ?_
  refine ⟨δ, c₀, correct, hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1,
    hs.2.2.2.2.1, hs.2.2.2.2.2.1, ?_⟩
  refine Exists.elim hs.2.2.2.2.2.2 fun l hl => ?_
  refine Exists.elim hl fun φ hw => ?_
  refine ⟨l, φ, hw.1, hw.2.1, hw.2.2.1, ?_⟩
  intro S'
  have hdata := hw.2.2.2
  have hG := hdata.1
  have hreg := hdata.2.1
  refine ⟨hG, hreg, hdata.2.2.1, hdata.2.2.2.1,
    hdata.2.2.2.2.1, hdata.2.2.2.2.2.1, ?_⟩
  refine fun j hj hp hnorm => ?_
  have haxis := hdata.2.2.2.2.2.2 j hj hp hnorm
  have hjgood := haxis.1
  refine ⟨hjgood, fun β α hβ => ?_⟩
  refine fun endRegion hOpen hRegion SX TY hTY hSX Pref hPref
    IY targetFrame hframe sourceIndex value hvalue Pa hPa R₁ hrot
    Y hY B Aall hslots hbr hinj hsym T f hT hf hQ₀ hTrange hFred hiT
    Λ fJ hpos hload U₀ => ?_
  intro instAdd instSpace dA Ehigh hfixed hhigh
  have htest := haxis.2 β α hβ endRegion hOpen hRegion SX TY hTY hSX Pref hPref
    IY targetFrame hframe sourceIndex value hvalue Pa hPa R₁ hrot
    Y hY B Aall hslots hbr hinj hsym T f hT hf hQ₀ hTrange hFred hiT
    Λ fJ hpos hload U₀ dA Ehigh hfixed hhigh
  refine Exists.elim htest fun q hq => ?_
  refine ⟨q, hq.1, hq.2.1, hq.2.2.1, ?_⟩
  refine Exists.elim hq.2.2.2 fun u hu => ?_
  refine Exists.elim hu fun ι hi => ?_
  refine Exists.elim hi fun U hU => ?_
  have hproj := hU.2.2.2.2.2
  have hequiv := hproj.2.2.2.2
  refine ⟨u, ι, U, hU.1, hU.2.1, hU.2.2.1, hU.2.2.2.1, hU.2.2.2.2.1,
    hproj.1, hproj.2.1, hproj.2.2.1, hproj.2.2.2.1, hequiv.1, hequiv.2.1,
    hequiv.2.2.1, hequiv.2.2.2.1, hequiv.2.2.2.2.1, ?_⟩
  have hplane := hequiv.2.2.2.2.2
  refine ⟨hplane.1, hplane.2.1, ?_⟩
  refine Exists.elim hplane.2.2 fun D hD => ?_
  refine Exists.elim hD fun P' hP => ?_
  refine Exists.elim hP fun J' hj' => ?_
  refine ⟨D, P', J', hj'.1, hj'.2.1, hj'.2.2.1, ?_⟩
  refine Exists.elim hj'.2.2.2 fun pairs hpairs => ?_
  refine ⟨pairs, hpairs.1, hpairs.2.1, ?_⟩
  refine Exists.elim hpairs.2.2 fun L hL => ?_
  have hrotL := hL.2.2.2.2.2
  have htail := hrotL.2.2.2.2.2
  refine ⟨L, hL.1, hL.2.1, hL.2.2.1, hL.2.2.2.1, hL.2.2.2.2.1,
    hrotL.1, hrotL.2.1, hrotL.2.2.1, hrotL.2.2.2.1, hrotL.2.2.2.2.1,
    htail.1, htail.2.1, htail.2.2.1, htail.2.2.2, ?_⟩
  have hslice := slice_of_fixed_projection hj'.2.1 hj'.2.2.1 hproj.2.2.2.1
  have hk := hrotL.2.2.1
  exact ⟨fun v hv => (hslice v (hk v hv).1).1,
    fun v hv => (hslice v (hk v hv).1).2.1,
    fun v hv => (hslice v (hk v hv).1).2.2⟩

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
  ∀ C M : ℝ, 0 < C → 0 < M →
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
      ∃ (l : ℝ) (φ : P → ℝ), 0 < l ∧ 8 * l * C < 1 ∧ 2 * l ^ 2 * M ^ 2 ≤ 1 ∧
        let S' := EndpointIndexContracts.withWeight S (fun _ => l) φ;
        S'.GeometryConditions ∧
        KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions
          S' (fun _ => True) ∧
        S'.EndWeightConditions (fun _ => True) ∧
        ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (fun q => (φ q)⁻¹) ∧
        Measurable φ ∧ (∀ q, 0 < φ q) ∧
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
          ∀ j : ASDAdjoint.CovariantTensor S.bundle 0,
            CovariantSobolev.SmoothTensor ad j →
            (∀ᵐ q ∂μ, ∀ v : Tan q, D.val (fun p => j p 0) q v = 0) →
            (∀ᵐ q ∂μ, ‖j q 0‖ = 1) →
            let good := fun (f : ∀ q : P, ASDAdjoint.Fiber S.bundle q) (q : P) =>
              ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ad)) ∞
                (fun x => (⟨x, f x⟩ : TotalSpace ad (ASDAdjoint.Fiber S.bundle))) q
            (∀ q : P, good (fun x => j x 0) q) ∧
            ∀ β : ASDAdjoint.CovariantTensor S.bundle 1,
            ∀ α : ∀ q : P, Tan q →L[ℝ] ℝ,
            (∀ q : P, ∀ v : Fin 1 → Tan q, β q v = α q (v 0) • j q 0) →
                  let XT := ASDLinearization.SourceSpace μ 1
                  let YT := ASDLinearization.TargetSpace μ 1
                    ∀ (endRegion : Bool → Set P),
                      (∀ e, IsOpen (endRegion e)) →
                      (∀ e p, p ∈ endRegion e ↔
                        ∃ (z : KnotHolonomy.Dots.Development.ImmersedCobordism.UnitS3 × Completion.PositiveTime)
                          (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
                          1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = p) →
                  ∀ (SX : Submodule ℝ XT) (TY : Submodule ℝ YT),
                     (TY : Set YT) = ASDLinearization.TargetSet S.bundle S.adjoint S.atlas
                      S.metricData.metric μ S.reference S.nativeAdjoint 1 →
                  (SX : Set XT) = ASDLinearization.SourceSet S.bundle S.adjoint S.atlas g μ
                    S.reference S.nativeAdjoint 1 →
                  ∀ (Pref : SX →L[ℝ] TY),
                    ASDLinearization.Realizes S.bundle S.adjoint S.atlas S.metricData.metric
                      μ S.reference S.nativeAdjoint 1 φ 0 SX TY Pref →
                    let H := Lp (EuclideanSpace ℝ (Fin 12)) 2 μ
                    let nativeRead : YT → P → NativePointRows := fun y q =>
                      WithLp.toLp 2 ((WithLp.ofLp y).1 0 q, (WithLp.ofLp y).2 0 q)
                    ∀ (IY : H ≃L[ℝ] TY)
                      (targetFrame : P → EuclideanSpace ℝ (Fin 12) →ₗᵢ[ℝ] NativePointRows),
                      (∀ y : H, nativeRead (IY y) =ᵐ[μ] fun q => targetFrame q (y q)) →
                      ∀ sourceIndex : CovariantSobolev.JetIndex
                          (n := 4) (r := ASDDomains.coefficientDimension) 1 0 ≃ Fin 12,
                      let re := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ sourceIndex
                      ∀ value : SX →L[ℝ] H,
                        (∀ x : SX, ⇑(value x) =ᵐ[μ] fun q => re (x.val 0 q)) →
              ∀ (Pa : SX →L[ℝ] TY),
                ASDLinearization.Realizes S.bundle S.adjoint S.atlas g μ
                  S.reference S.nativeAdjoint 1 φ β SX TY Pa →
              let m := S.order
              let Xhi := originalNativeSobolevSubmodule S' 1 m
              let Tensor := ASDAdjoint.CovariantTensor S.bundle 1
              let enc := fun x : Xhi =>
                (⟨x.val, by
                  rw [← originalNativeSobolevSubmodule_has_exactly_the_original_carrier S' 1 m]
                  exact x.property⟩ : ASDDomains.Sobolev S'.bundle S'.adjoint S'.atlas S'.metricData.metric S'.measure
                    S'.reference.val.val S'.nativeAdjoint 1 m)
              let PhysOne := fun (x : Xhi) (U : Tensor) =>
                ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas g μ
                  S.reference.val.val S.nativeAdjoint 1 m (fun _ => 1) (enc x) U
              ∀ R₁ : Xhi →L[ℝ] Xhi,
              let P₁ := (1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ Xhi - R₁.comp R₁)
              let J₁ := R₁.comp P₁
            let E := S.bundle;
              let rot := fun (q : P) (x z : ASDAdjoint.Fiber E q) =>
                let op := ASDAdjoint.AdjointFiber.toEnd (E.Fiber q);
                ∀ t : E.Fiber q, (2 : ℂ) • op z t =
                  (op x t - op x (op (j q 0) t)) +
                    (op (j q 0) (op x t) - op (j q 0) (op x (op (j q 0) t)))
              (∀ x D D', PhysOne x D → PhysOne (R₁ x) D' →
                ∀ᵐ q ∂μ, ∀ v, rot q (D q ![v]) (D' q ![v])) →
            ∀ Y : Submodule ℝ (ASDLinearization.TargetSpace S.measure m),
              (Y : Set (ASDLinearization.TargetSpace S.measure m)) =
                ASDLinearization.TargetSet S.bundle S.adjoint S.atlas S.metricData.metric S.measure
                  S.reference S.nativeAdjoint m →
            let V := originalNativeSobolevSubmodule S' 0 (m-1);
                  ∀ (B : Xhi →L[ℝ] Xhi →L[ℝ] Y)
                  (Aall : Y →L[ℝ] Lp (EuclideanSpace ℝ (Fin 12)) 2 μ),
              (∀ y : Y, ∀ᵐ p ∂S.measure, targetFrame p (Aall y p) =
                WithLp.toLp 2 ((WithLp.ofLp y.val).1 0 p, (WithLp.ofLp y.val).2 0 p)) →
                  (∀ (p z : Xhi) (U V : ASDAdjoint.CovariantTensor E 1), PhysOne p U → PhysOne z V → ∀ᵐ q ∂μ,
                    let op := ASDAdjoint.AdjointFiber.toEnd (E.Fiber q)
                    let isC := fun x y z : ASDAdjoint.Fiber E q => ∀ t : E.Fiber q,
                      op z t = op x (op y t) - op y (op x t)
                    let r := fun W : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber E q =>
                      (WithLp.toLp 2 (0, CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) (p := 2) ad g q
                        ASDDomains.coefficientBasis W.toContinuousMultilinearMap) : NativePointRows)
                    let sd := fun W : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber E q =>
                      (1 / 2 : ℝ) • (W + ASDGeometry.hodgeAt G g q W)
                    ∃ F : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber E q,
                      targetFrame q ((Aall (B p z)) q) = r (sd F) ∧
                      ∀ x w, ∃ u v : ASDAdjoint.Fiber E q,
                        isC (U q ![x]) (V q ![w]) u ∧
                        isC (U q ![w]) (V q ![x]) v ∧
                        F ![x,w] = φ q • (u - v)) →
                  Function.Injective Aall →
                  (∀ x z, B x z = B z x) →
                  ∀ (T : Xhi →L[ℝ] Y) (f : Y),
                  let read := fun (y : Y) (q : P) => targetFrame q ((Aall y) q)
                  let pair := fun (q : P) (a : ASDAdjoint.CovariantTensor E 0)
                      (F : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber E q) =>
                    (WithLp.toLp 2
                      (CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E)
                        (p := 0) ad g q ASDDomains.coefficientBasis (a q),
                       CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E)
                        (p := 2) ad g q ASDDomains.coefficientBasis
                        ((1 / 2 : ℝ) • (F + ASDGeometry.hodgeAt G g q F)).toContinuousMultilinearMap) :
                          NativePointRows)
                  (∀ x, ∀ᵐ q ∂μ, ∃ (a a' : ASDAdjoint.CovariantTensor E 0)
                    (F F' : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber E q),
                    read (T x) q = pair q a F ∧ read (T (R₁ x)) q = pair q a' F' ∧
                    rot q (a q 0) (a' q 0) ∧
                    ∀ v w, rot q (F ![v,w]) (F' ![v,w])) →
                  (∀ᵐ q ∂μ, ∃ (a : ASDAdjoint.CovariantTensor E 0)
                    (F : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber E q),
                    read f q = pair q a F ∧ rot q (a q 0) (a q 0) ∧
                    ∀ v w, rot q (F ![v,w]) (F ![v,w])) →
              let Q₀ := IY.symm.toContinuousLinearMap.comp Pa
              Q₀.IsFredholm → T.range = Q₀.range.comap Aall.toLinearMap →
              T.IsFredholm → T.index = 1 →
            ∀ (Λ : V →L[ℝ] ℝ) (fJ : V), 0 < Λ fJ →
              f.val = WithLp.toLp 2 (fJ.val, 0) →
            ∀ (U₀ : Type) [NormedAddCommGroup U₀] [NormedSpace ℝ U₀]
              (dA : U₀ →L[ℝ] Xhi) (Ehigh : U₀ ≃L[ℝ] ↥Λ.ker),
              (∀ x, P₁ x = 0 → T x = 0 → x = 0) →
              (∀ q : Y →L[ℝ] V, (∀ y : Y, (q y).val = (WithLp.ofLp y.val).1) →
                (∀ w, q (T (dA w)) = -(Ehigh w).val) ∧
                ∀ v : V, Λ v = 0 ↔ ∃ x, q (T x) = v) →
            ∃ q : Y →L[ℝ] V,
              (∀ y : Y, (q y).val = (WithLp.ofLp y.val).1) ∧
                    (∀ x, R₁ (R₁ (R₁ (R₁ x))) = x) ∧
                    (∀ x, R₁ (R₁ x) = x → R₁ x = x) ∧
                    ∃ u : P → NativePointRows →ₗ[ℝ] NativePointRows,
                    let Z := Filter.Germ (ae μ) NativePointRows
                    ∃ (ι : Y →ₗ[ℝ] Z) (U : Z →ₗ[ℝ] Z),
                    let Q : Z →ₗ[ℝ] Z := (1 / 2 : ℝ) • ((LinearMap.id : Z →ₗ[ℝ] Z) - U.comp U)
                    let K := U.comp Q
                    Function.Injective ι ∧
                    (∀ y, ι y = ↑(read y)) ∧
                    (∀ g : P → NativePointRows, U (↑g) = ↑(fun q => u q (g q))) ∧
                    (∀ x, ι (T (R₁ x)) = U (ι (T x))) ∧
                    (∀ x z, ι (B (R₁ x) (R₁ z)) = U (ι (B x z))) ∧
                    (∀ x, P₁ (P₁ x) = P₁ x) ∧
                    (∀ x, P₁ (J₁ x) = J₁ x) ∧
                    (∀ x, J₁ (P₁ x) = J₁ x) ∧
                    (∀ x, J₁ (J₁ x) = -P₁ x) ∧
                    (∀ x, ι (T (P₁ x)) = Q (ι (T x))) ∧
                    (∀ x, ι (T (J₁ x)) = K (ι (T x))) ∧
                    Q (ι f) = 0 ∧ K (ι f) = 0 ∧
                    (∀ p z, P₁ p = 0 → Q (ι (B p z)) = ι (B p (P₁ z)) ∧
                      K (ι (B p z)) = ι (B p (J₁ z))) ∧
              let pairs₀ : Set (Y × Y) :=
                {v | ∃ p z : Xhi, P₁ p = 0 ∧ v = (-B p (J₁ z), B p (P₁ z))}
              let ell := Λ.toLinearMap.comp q.toLinearMap;
              (∀ x, ell (T x) = 0) ∧ 0 < ell f ∧
              let V₁ := WithLp 2 (Xhi × ℝ)
              ∃ D : V₁ →L[ℝ] Y, ∃ P' J' : V₁ →L[ℝ] V₁,
                (∀ v : V₁, D v = T (ofLp v).1 + (ofLp v).2 • f) ∧
                (∀ v : V₁, P' v = toLp 2 (P₁ (ofLp v).1, 0)) ∧
                (∀ v : V₁, J' v = toLp 2 (J₁ (ofLp v).1, 0)) ∧
              ∃ pairs : List (Y × Y), (∀ p ∈ pairs, p ∈ pairs₀) ∧
              D.range ⊔ Submodule.span ℝ {y : Y | ∃ p ∈ pairs, y = p.1} = ⊤ ∧
              let targets := {y : Y | ∃ p ∈ pairs, y = p.1 ∨ y = p.2}
              let H := Submodule.span ℝ targets
              ∃ L : V₁ →L[ℝ] Y,
                (∀ v, L v ∈ H) ∧ IsCompactOperator (L : V₁ → Y) ∧
                (D + L).IsFredholm ∧ (D + L).index = 2 ∧
                (∀ v, P' v = 0 → L v = 0) ∧
                (∀ v, ι (L (P' v)) = Q (ι (L v))) ∧
                (∀ v, ι (L (J' v)) = K (ι (L v))) ∧
                (∀ v, (D + L) v = 0 → P' v = v ∧ (D + L) (J' v) = 0) ∧
                Function.Surjective (D + L) ∧ Module.finrank ℝ (D + L).ker = 2 ∧
                (∀ (v : V₁) (c s : ℝ), ι (L (v - P' v + c • P' v + s • J' v)) =
                  c • ι (L v) + s • K (ι (L v))) ∧
                (∀ v : V₁, L v = L (toLp 2 ((ofLp v).1, 0))) ∧
                (∀ v, ell (L v) = 0) ∧
                (∀ v : V₁, ell ((D + L) v) = 0 → (ofLp v).2 = 0) ∧
                (∀ v, (D + L) v = 0 →
                  (WithLp.ofLp v).2 = 0 ∧ (WithLp.ofLp (J' v)).2 = 0) ∧
                (∀ v, (D + L) v = 0 → J' (J' v) = -v) ∧
                (∀ v, (D + L) v = 0 → v ≠ 0 → J' v ≠ 0) := the_same_perturbed_plane_lies_in_the_zero_time_slice.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheSamePerturbedPlaneLiesInTheZeroTimeSlice
