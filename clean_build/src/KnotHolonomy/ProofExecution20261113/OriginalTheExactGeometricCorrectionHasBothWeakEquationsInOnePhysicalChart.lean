import KnotHolonomy.ProofExecution20261113.OriginalTheSelectedPhysicalCorrectionSolvesBothActualRegularRows
import KnotHolonomy.ProofExecution20261113.OriginalOneGeometricCutExclusionGivesTheSameSelfDualRightInverseInEveryChart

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
open scoped _root_.Topology ContDiff Manifold BigOperators NNReal Pointwise Matrix.Norms.Elementwise InnerProductSpace

open KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Family.KnotComplement
open scoped Matrix

open scoped Classical

namespace KnotHolonomy.ProofExecution20261113.OriginalTheExactGeometricCorrectionHasBothWeakEquationsInOnePhysicalChart

universe u

-- The first six fields of the geometric data, the chart witnesses,
-- and the six integrability and vanishing claims are unchanged.
private theorem keep_six {A B C D E F P Q : Prop}
    (h : A ∧ B ∧ C ∧ D ∧ E ∧ F ∧ P)
    (finishProof : A → B → C → D → E → F → P → Q) :
    A ∧ B ∧ C ∧ D ∧ E ∧ F ∧ Q := by
  obtain ⟨a, b, c, d, e, f, p⟩ := h
  exact ⟨a, b, c, d, e, f, finishProof a b c d e f p⟩

private theorem after_six {A B C D E F P : Prop}
    (h : A ∧ B ∧ C ∧ D ∧ E ∧ F ∧ P) : P :=
  h.2.2.2.2.2.2

/-- Under the geometric cut exclusion the physical chart equations hold
on the entire source space. The trace is read from the same graph and
the correction is the actual minimum-norm right inverse with the sign
specified by the forcing equation. -/
theorem the_exact_geometric_correction_has_both_weak_equations_in_one_physical_chart :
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
  let graph := fun β : Core => (WithLp.toLp 2
    (β.property.2.2.2.2.1.toLp (readZero β.val), β.property.2.2.2.2.2.toLp (readOne β.val)) :
      WithLp 2 (H₂ × H₃));
  let X := (Submodule.span ℝ (range graph)).topologicalClosure;
  let A := fun x : X => (WithLp.ofLp x.val).2;
  let Z := fun x : X => (WithLp.ofLp x.val).1;
  OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
  let perm := Function.Involutive.toPerm ASDGeometry.complementaryPair (by intro i; fin_cases i <;> rfl);
  let complement : V₂ ≃ₗᵢ[ℝ] V₂ := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ perm;
  (¬ ∃ (Γ : ℕ → F)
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
  let traceRead := fun (β : Core) (q : P) =>
    (WithLp.toLp 2 (fun i : Fin 4 => -(∑ j : Fin 4, readOne β.val q (j,j,i))) : V₁);
  let Tests := fun (f : H₂) (y : H₁) => ∀ β : Core,
    (∫ q, ⟪y q, traceRead β q⟫_ℝ ∂μ) = -(∫ q, ⟪f q, readZero β.val q⟫_ℝ ∂μ);
  let ZeroTrace := fun a : X => ∀ᵐ q ∂μ, ∀ i : Fin 4, (∑ j : Fin 4, A a q (j,j,i)) = 0;
  let Compatible := fun f : H₂ => ∀ a : X, ZeroTrace a → ⟪f, Z a⟫_ℝ = 0;
  ∃ star : H₂ ≃ₗᵢ[ℝ] H₂,
    (∀ x, star (star x) = x) ∧
    (∀ x, ∀ᵐ q ∂μ, ∀ i : Fin 6, star x q i = ε q * x q (ASDGeometry.complementaryPair i)) ∧
    (∀ β (hb : MemLp (readZero β) 2 μ), ∃ hh : MemLp (readZero (hodge β)) 2 μ,
      star (hb.toLp (readZero β)) = hh.toLp (readZero (hodge β))) ∧
    let Self := LinearMap.ker (star.toLinearEquiv.toLinearMap - LinearMap.id);
    IsClosed (Self : Set H₂) ∧ IsClosed (X : Set (WithLp 2 (H₂ × H₃))) ∧
    CompleteSpace X ∧ CompleteSpace Self ∧
    ∃ (Jplus : X →L[ℝ] Self) (δ : X →L[ℝ] H₁) (Pplus : H₂ →L[ℝ] Self)
        (Gplus : Submodule ℝ (WithLp 2 (H₁ × Self)))
        (J : X →L[ℝ] H₂) (c : ℝ)
        (solve : H₂ →L[ℝ] X) (correct : H₂ →L[ℝ] H₁),
      (∀ a : X, (Jplus a).val = Z a) ∧ DenseRange Jplus ∧
      (∀ a : X, ∀ᵐ q ∂μ, ∀ i : Fin 4, δ a q i = -(∑ j : Fin 4, A a q (j,j,i))) ∧
      (∀ f, (Pplus f).val = (1 / 2 : ℝ) • (f + star f)) ∧
      (∀ f : H₂, f ∈ Self ↔ star f = f) ∧
      (∀ f : H₂, (1 / 2 : ℝ) • (f + star f) ∈ Self) ∧
      (∀ f g, ‖Pplus f - Pplus g‖ ≤ ‖f - g‖) ∧ (∀ f, ‖Pplus f‖ ≤ ‖f‖) ∧
      (∀ w : Self, Pplus w.val = w) ∧
      (∀ f (w : Self), ⟪Pplus f, w⟫_ℝ = ⟪f, w.val⟫_ℝ) ∧
      (∀ (y : H₁) (w : Self), WithLp.toLp 2 (y, w) ∈ Gplus ↔
        ∀ a : X, ⟪y, δ a⟫_ℝ = ⟪w, Jplus a⟫_ℝ) ∧
      IsClosed (Gplus : Set (WithLp 2 (H₁ × Self))) ∧
      Function.Injective (fun z : Gplus => z.val.fst) ∧
      CompleteSpace Gplus ∧
      (∀ a : X, J a = Z a) ∧
      Injective δ ∧ IsClosed (δ.range : Set H₁) ∧
      (∀ f, Compatible f) ∧
      0 < c ∧
      (∀ f a, ⟪δ (solve f), δ a⟫_ℝ = ⟪f, J a⟫_ℝ) ∧
      (∀ f (z : X), (∀ a, ⟪δ z, δ a⟫_ℝ = ⟪f, J a⟫_ℝ) → z = solve f) ∧
      correct = -(δ.comp solve) ∧
      (∀ f, correct f ∈ Set.range δ) ∧
      (∀ f, ‖correct f‖ ^ 2 ≤ ‖f‖ ^ 2 / c) ∧
      (∀ f, Tests f (correct f)) ∧
      (∀ f y, Tests f y → y ∈ Set.range δ → y = correct f) ∧
      (∀ f y, (Tests f y ∧ ∀ z, Tests f z → ‖y‖ ≤ ‖z‖) ↔ y = correct f) ∧
      (∀ f y, Tests f y ↔ WithLp.toLp 2 (y, -Pplus f) ∈ Gplus) ∧
      (∀ f, WithLp.toLp 2 (correct f, -Pplus f) ∈ Gplus) ∧
      (∀ w : Self, WithLp.toLp 2 (correct w.val, -w) ∈ Gplus) ∧
      (∀ w : Self, WithLp.toLp 2 (-correct w.val, w) ∈ Gplus) ∧
      ∀ p : P,
        let chart := extChartAt (𝓡 4) p;
        let j : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] Model 4 :=
          fun q => mfderiv (𝓡 4) (𝓡 4) chart q;
        ∀ z ∈ chart.target, ∃ r : ℝ, 0 < r ∧
          let K := Metric.closedBall z r;
          let C := chart.symm '' K;
          IsCompact K ∧ K ⊆ chart.target ∧ IsCompact C ∧ C ⊆ chart.source ∧ μ C < (⊤ : ENNReal) ∧
          ∀ (ψ : Model 4 → ℝ) (a : Model 4 → (Model 4 [⋀^Fin 2]→L[ℝ] ℝ)),
            ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ K →
            ContDiff ℝ ∞ a → HasCompactSupport a → tsupport a ⊆ K →
            let Dψ := fun q : P => if q ∈ chart.source then
              (WithLp.toLp 2 (fun i : Fin 4 => fderiv ℝ ψ (chart q) (j q (e q i))) : V₁) else 0;
            tsupport Dψ ⊆ C ∧
            ∃ (γ : F) (β : Core) (x : X),
              (∀ q : P, q ∉ C → γ q = 0) ∧
              CovariantSobolev.SmoothTensor ℝ (tensor γ) ∧
              (∀ q : P, q ∈ chart.source → γ q = (a (chart q)).compContinuousLinearMap (j q)) ∧
              (∀ w ∈ chart.target, ∀ (i k : Fin 4),
                γ (chart.symm w)
                  ![KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.chartFrame p w i,
                    KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.chartFrame p w k] =
                  a w ![EuclideanSpace.basisFun (Fin 4) ℝ i, EuclideanSpace.basisFun (Fin 4) ℝ k]) ∧
              (∀ q : P, β.val q = (1 / 2 : ℝ) • (γ q + hodge γ q)) ∧
              (∀ q : P, q ∉ C → β.val q = 0) ∧
              x.val = graph β ∧ Z x = β.property.2.2.2.2.1.toLp (readZero β.val) ∧
              (fun q : P => δ x q) =ᵐ[μ] traceRead β ∧
              MemLp (readZero γ) 2 μ ∧ MemLp (readOne γ) 2 μ ∧
              ∀ f : H₂,
                let y := correct f;
                Integrable (fun q => ⟪y q, Dψ q⟫_ℝ) μ ∧
                (∫ q, ⟪y q, Dψ q⟫_ℝ ∂μ) = 0 ∧
                Integrable (fun q => ⟪y q, traceRead β q⟫_ℝ) μ ∧
                Integrable (fun q => ⟪y q, Dψ q + traceRead β q⟫_ℝ) μ ∧
                Integrable (fun q => ⟪f q, readZero β.val q⟫_ℝ) μ ∧
                Integrable (fun q => ⟪f q, readZero γ q⟫_ℝ) μ ∧
                (∫ q, ⟪y q, Dψ q + traceRead β q⟫_ℝ ∂μ) =
                  (∫ q, ⟪y q, traceRead β q⟫_ℝ ∂μ) ∧
                ((∫ q, ⟪y q, traceRead β q⟫_ℝ ∂μ) = -(∫ q, ⟪f q, readZero β.val q⟫_ℝ ∂μ) ∧
                  (∫ q, ⟪y q, Dψ q + traceRead β q⟫_ℝ ∂μ) =
                    -(∫ q, ⟪f q, readZero β.val q⟫_ℝ ∂μ) ∧
                  ((∀ᵐ q ∂μ, ∀ i : Fin 6, f q i = ε q * f q (ASDGeometry.complementaryPair i)) →
                    (∫ q, ⟪y q, traceRead β q⟫_ℝ ∂μ) = -(∫ q, ⟪f q, readZero γ q⟫_ℝ ∂μ) ∧
                    (∫ q, ⟪y q, Dψ q + traceRead β q⟫_ℝ ∂μ) =
                      -(∫ q, ⟪f q, readZero γ q⟫_ℝ ∂μ))) := by
  classical
  intro K₀ disk ν omega S hS G M P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  intro g μ V₂ V₃ V₁ H₂ H₃ H₁ F ε e Dref tensor hodge readZero readOne
    Core graph X A Z hFrames perm complement hno
    traceRead Tests ZeroTrace Compatible
  obtain ⟨star, hinv, hstar, hhodge, hSelfClosed, hXClosed, hXComplete, hSelfComplete,
    Jplus, δ, Pplus, Gplus, J, _proj, c, solve, correct, data⟩ :=
    OriginalOneGeometricCutExclusionGivesTheSameSelfDualRightInverseInEveryChart.one_geometric_cut_exclusion_gives_the_same_self_dual_right_inverse_in_every_chart
      S hS hFrames hno
  refine ⟨star, hinv, hstar, hhodge, hSelfClosed, hXClosed, hXComplete, hSelfComplete,
    Jplus, δ, Pplus, Gplus, J, c, solve, correct, ?_⟩
  refine keep_six data ?_
  intro _ _ htrace _ _ _ d₁
  refine keep_six d₁ ?_
  intro _ _ _ _ _ _ d₂
  have d₃ := after_six d₂
  have d₄ := after_six d₃
  have d₅ := after_six d₄
  have d₆ := after_six d₅
  have d₇ := after_six d₆
  have hRange := d₄.2.2.2.2.2.1
  have hTestGraph := d₅.2.2.1
  have hall : ∀ f, Compatible f := d₆.2.2.2.1
  have hSelfGraph := d₆.1
  have hgraph := d₇.2.1

  obtain ⟨δ₀, _c₀, correct₀, htrace₀, _hc₀, _hrange₀, _hbound₀, _hiff₀, hunique₀, hlocal⟩ :=
    OriginalTheSelectedPhysicalCorrectionSolvesBothActualRegularRows.the_selected_physical_correction_solves_both_actual_regular_rows
      S hS hFrames

  -- Equality of the actual a.e. readings identifies the graph operators.
  have heδ : δ₀ = δ := by
    apply ContinuousLinearMap.ext
    intro x
    apply Lp.ext
    filter_upwards [htrace₀ x, htrace x] with q hq₀ hq
    apply PiLp.ext
    intro i
    exact (hq₀ i).trans (hq i).symm
  subst δ₀

  -- The geometric solution passes the tests for every f and already
  -- lies in that range. Hence it coincides as an operator with the
  -- correction chosen before imposing the cut exclusion.
  have htests (f : H₂) : Tests f (correct f) :=
    (hTestGraph f (correct f)).mpr (hgraph f)
  have hecorrect : correct₀ = correct := by
    apply ContinuousLinearMap.ext
    intro f
    exact (hunique₀ f (correct f) (htests f) (hRange f)).symm
  subst correct₀

  -- The right inverse on the positive graph is obtained by testing
  -- the negative self-dual input in the same geometric theorem.
  refine ⟨d₂.1, d₂.2.1, d₂.2.2.1, d₆.2.2.1, d₃.1, hall, d₄.1,
    d₆.2.2.2.2.1, d₆.2.2.2.2.2.1, d₄.2.2.2.2.1, hRange, d₅.1,
    htests, hunique₀, d₇.1, hTestGraph, hgraph, hSelfGraph, ?_, ?_⟩
  · intro w
    have hw := hSelfGraph (-w)
    change WithLp.toLp 2 (correct (-w.val), - -w) ∈ Gplus at hw
    rw [map_neg, neg_neg] at hw
    exact hw

  -- Keep the original radius, physical tests and graph point. Only
  -- the final forcing implication needs the compatibility theorem.
  intro p chart j z hz
  obtain ⟨r, hr, hBall⟩ := hlocal p z hz
  refine ⟨r, hr, ?_⟩
  intro K C
  refine ⟨hBall.1, hBall.2.1, hBall.2.2.1, hBall.2.2.2.1, hBall.2.2.2.2.1, ?_⟩
  intro ψ a hψ hψc hψK ha hac haK Dψ
  obtain ⟨hD, γ, β, x, hProbe⟩ := hBall.2.2.2.2.2 ψ a hψ hψc hψK ha hac haK
  refine ⟨hD, γ, β, x, ?_⟩
  refine keep_six hProbe ?_
  intro _ _ _ _ _ _ hLift
  refine ⟨hLift.1, hLift.2.1, hLift.2.2.1, hLift.2.2.2.1, hLift.2.2.2.2.1, ?_⟩
  intro f y
  refine keep_six (hLift.2.2.2.2.2 f) ?_
  intro _ _ _ _ _ _ hrows
  exact ⟨hrows.1, hrows.2 (hall f)⟩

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
  let graph := fun β : Core => (WithLp.toLp 2
    (β.property.2.2.2.2.1.toLp (readZero β.val), β.property.2.2.2.2.2.toLp (readOne β.val)) :
      WithLp 2 (H₂ × H₃));
  let X := (Submodule.span ℝ (range graph)).topologicalClosure;
  let A := fun x : X => (WithLp.ofLp x.val).2;
  let Z := fun x : X => (WithLp.ofLp x.val).1;
  OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
  let perm := Function.Involutive.toPerm ASDGeometry.complementaryPair (by intro i; fin_cases i <;> rfl);
  let complement : V₂ ≃ₗᵢ[ℝ] V₂ := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ perm;
  (¬ ∃ (Γ : ℕ → F)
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
  let traceRead := fun (β : Core) (q : P) =>
    (WithLp.toLp 2 (fun i : Fin 4 => -(∑ j : Fin 4, readOne β.val q (j,j,i))) : V₁);
  let Tests := fun (f : H₂) (y : H₁) => ∀ β : Core,
    (∫ q, ⟪y q, traceRead β q⟫_ℝ ∂μ) = -(∫ q, ⟪f q, readZero β.val q⟫_ℝ ∂μ);
  let ZeroTrace := fun a : X => ∀ᵐ q ∂μ, ∀ i : Fin 4, (∑ j : Fin 4, A a q (j,j,i)) = 0;
  let Compatible := fun f : H₂ => ∀ a : X, ZeroTrace a → ⟪f, Z a⟫_ℝ = 0;
  ∃ star : H₂ ≃ₗᵢ[ℝ] H₂,
    (∀ x, star (star x) = x) ∧
    (∀ x, ∀ᵐ q ∂μ, ∀ i : Fin 6, star x q i = ε q * x q (ASDGeometry.complementaryPair i)) ∧
    (∀ β (hb : MemLp (readZero β) 2 μ), ∃ hh : MemLp (readZero (hodge β)) 2 μ,
      star (hb.toLp (readZero β)) = hh.toLp (readZero (hodge β))) ∧
    let Self := LinearMap.ker (star.toLinearEquiv.toLinearMap - LinearMap.id);
    IsClosed (Self : Set H₂) ∧ IsClosed (X : Set (WithLp 2 (H₂ × H₃))) ∧
    CompleteSpace X ∧ CompleteSpace Self ∧
    ∃ (Jplus : X →L[ℝ] Self) (δ : X →L[ℝ] H₁) (Pplus : H₂ →L[ℝ] Self)
        (Gplus : Submodule ℝ (WithLp 2 (H₁ × Self)))
        (J : X →L[ℝ] H₂) (c : ℝ)
        (solve : H₂ →L[ℝ] X) (correct : H₂ →L[ℝ] H₁),
      (∀ a : X, (Jplus a).val = Z a) ∧ DenseRange Jplus ∧
      (∀ a : X, ∀ᵐ q ∂μ, ∀ i : Fin 4, δ a q i = -(∑ j : Fin 4, A a q (j,j,i))) ∧
      (∀ f, (Pplus f).val = (1 / 2 : ℝ) • (f + star f)) ∧
      (∀ f : H₂, f ∈ Self ↔ star f = f) ∧
      (∀ f : H₂, (1 / 2 : ℝ) • (f + star f) ∈ Self) ∧
      (∀ f g, ‖Pplus f - Pplus g‖ ≤ ‖f - g‖) ∧ (∀ f, ‖Pplus f‖ ≤ ‖f‖) ∧
      (∀ w : Self, Pplus w.val = w) ∧
      (∀ f (w : Self), ⟪Pplus f, w⟫_ℝ = ⟪f, w.val⟫_ℝ) ∧
      (∀ (y : H₁) (w : Self), WithLp.toLp 2 (y, w) ∈ Gplus ↔
        ∀ a : X, ⟪y, δ a⟫_ℝ = ⟪w, Jplus a⟫_ℝ) ∧
      IsClosed (Gplus : Set (WithLp 2 (H₁ × Self))) ∧
      Function.Injective (fun z : Gplus => z.val.fst) ∧
      CompleteSpace Gplus ∧
      (∀ a : X, J a = Z a) ∧
      Injective δ ∧ IsClosed (δ.range : Set H₁) ∧
      (∀ f, Compatible f) ∧
      0 < c ∧
      (∀ f a, ⟪δ (solve f), δ a⟫_ℝ = ⟪f, J a⟫_ℝ) ∧
      (∀ f (z : X), (∀ a, ⟪δ z, δ a⟫_ℝ = ⟪f, J a⟫_ℝ) → z = solve f) ∧
      correct = -(δ.comp solve) ∧
      (∀ f, correct f ∈ Set.range δ) ∧
      (∀ f, ‖correct f‖ ^ 2 ≤ ‖f‖ ^ 2 / c) ∧
      (∀ f, Tests f (correct f)) ∧
      (∀ f y, Tests f y → y ∈ Set.range δ → y = correct f) ∧
      (∀ f y, (Tests f y ∧ ∀ z, Tests f z → ‖y‖ ≤ ‖z‖) ↔ y = correct f) ∧
      (∀ f y, Tests f y ↔ WithLp.toLp 2 (y, -Pplus f) ∈ Gplus) ∧
      (∀ f, WithLp.toLp 2 (correct f, -Pplus f) ∈ Gplus) ∧
      (∀ w : Self, WithLp.toLp 2 (correct w.val, -w) ∈ Gplus) ∧
      (∀ w : Self, WithLp.toLp 2 (-correct w.val, w) ∈ Gplus) ∧
      ∀ p : P,
        let chart := extChartAt (𝓡 4) p;
        let j : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] Model 4 :=
          fun q => mfderiv (𝓡 4) (𝓡 4) chart q;
        ∀ z ∈ chart.target, ∃ r : ℝ, 0 < r ∧
          let K := Metric.closedBall z r;
          let C := chart.symm '' K;
          IsCompact K ∧ K ⊆ chart.target ∧ IsCompact C ∧ C ⊆ chart.source ∧ μ C < (⊤ : ENNReal) ∧
          ∀ (ψ : Model 4 → ℝ) (a : Model 4 → (Model 4 [⋀^Fin 2]→L[ℝ] ℝ)),
            ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ K →
            ContDiff ℝ ∞ a → HasCompactSupport a → tsupport a ⊆ K →
            let Dψ := fun q : P => if q ∈ chart.source then
              (WithLp.toLp 2 (fun i : Fin 4 => fderiv ℝ ψ (chart q) (j q (e q i))) : V₁) else 0;
            tsupport Dψ ⊆ C ∧
            ∃ (γ : F) (β : Core) (x : X),
              (∀ q : P, q ∉ C → γ q = 0) ∧
              CovariantSobolev.SmoothTensor ℝ (tensor γ) ∧
              (∀ q : P, q ∈ chart.source → γ q = (a (chart q)).compContinuousLinearMap (j q)) ∧
              (∀ w ∈ chart.target, ∀ (i k : Fin 4),
                γ (chart.symm w)
                  ![KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.chartFrame p w i,
                    KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.chartFrame p w k] =
                  a w ![EuclideanSpace.basisFun (Fin 4) ℝ i, EuclideanSpace.basisFun (Fin 4) ℝ k]) ∧
              (∀ q : P, β.val q = (1 / 2 : ℝ) • (γ q + hodge γ q)) ∧
              (∀ q : P, q ∉ C → β.val q = 0) ∧
              x.val = graph β ∧ Z x = β.property.2.2.2.2.1.toLp (readZero β.val) ∧
              (fun q : P => δ x q) =ᵐ[μ] traceRead β ∧
              MemLp (readZero γ) 2 μ ∧ MemLp (readOne γ) 2 μ ∧
              ∀ f : H₂,
                let y := correct f;
                Integrable (fun q => ⟪y q, Dψ q⟫_ℝ) μ ∧
                (∫ q, ⟪y q, Dψ q⟫_ℝ ∂μ) = 0 ∧
                Integrable (fun q => ⟪y q, traceRead β q⟫_ℝ) μ ∧
                Integrable (fun q => ⟪y q, Dψ q + traceRead β q⟫_ℝ) μ ∧
                Integrable (fun q => ⟪f q, readZero β.val q⟫_ℝ) μ ∧
                Integrable (fun q => ⟪f q, readZero γ q⟫_ℝ) μ ∧
                (∫ q, ⟪y q, Dψ q + traceRead β q⟫_ℝ ∂μ) =
                  (∫ q, ⟪y q, traceRead β q⟫_ℝ ∂μ) ∧
                ((∫ q, ⟪y q, traceRead β q⟫_ℝ ∂μ) = -(∫ q, ⟪f q, readZero β.val q⟫_ℝ ∂μ) ∧
                  (∫ q, ⟪y q, Dψ q + traceRead β q⟫_ℝ ∂μ) =
                    -(∫ q, ⟪f q, readZero β.val q⟫_ℝ ∂μ) ∧
                  ((∀ᵐ q ∂μ, ∀ i : Fin 6, f q i = ε q * f q (ASDGeometry.complementaryPair i)) →
                    (∫ q, ⟪y q, traceRead β q⟫_ℝ ∂μ) = -(∫ q, ⟪f q, readZero γ q⟫_ℝ ∂μ) ∧
                    (∫ q, ⟪y q, Dψ q + traceRead β q⟫_ℝ ∂μ) =
                      -(∫ q, ⟪f q, readZero γ q⟫_ℝ ∂μ))) := the_exact_geometric_correction_has_both_weak_equations_in_one_physical_chart.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheExactGeometricCorrectionHasBothWeakEquationsInOnePhysicalChart
