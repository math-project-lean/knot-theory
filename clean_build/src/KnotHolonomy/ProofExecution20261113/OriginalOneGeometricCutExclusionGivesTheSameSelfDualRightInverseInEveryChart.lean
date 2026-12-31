import KnotHolonomy.ProofExecution20261113.OriginalOneGeometricCutExclusionSuppliesEveryExactMinimalCoreCorrection
import KnotHolonomy.ProofExecution20261113.OriginalOneMinimumCorrectionSatisfiesAllThePhysicalChartEquations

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

open KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Family.KnotComplement
open scoped Matrix

namespace KnotHolonomy.ProofExecution20261113.OriginalOneGeometricCutExclusionGivesTheSameSelfDualRightInverseInEveryChart

universe u

private theorem carry_six {A B C D E F P Q : Prop}
    (h : A ∧ B ∧ C ∧ D ∧ E ∧ F ∧ P)
    (finishProof : A → B → C → D → E → F → P → Q) :
    A ∧ B ∧ C ∧ D ∧ E ∧ F ∧ Q := by
  obtain ⟨a, b, c, d, e, f, p⟩ := h
  exact ⟨a, b, c, d, e, f, finishProof a b c d e f p⟩

private theorem tail_six {A B C D E F P : Prop}
    (h : A ∧ B ∧ C ∧ D ∧ E ∧ F ∧ P) : P :=
  h.2.2.2.2.2.2

-- Transfer only the scalar conclusions. Neither the chart graph nor the
-- measure or pointwise representatives participate in this elimination.
private theorem transfer_scalar_facts
    {D H V : Type*}
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (Tests : H → V → Prop)
    (J₀ J : D →L[ℝ] H) (δ₀ δ : D →L[ℝ] V)
    (solve₀ solve : H →L[ℝ] D) (correct₀ correct : H →L[ℝ] V)
    (hJ : J = J₀) (hδ : δ = δ₀) (hs : solve = solve₀) (hc : correct = correct₀)
    (hi : Injective δ₀)
    (hn : ∀ f a, ⟪δ₀ (solve₀ f), δ₀ a⟫_ℝ = ⟪f, J₀ a⟫_ℝ)
    (hu : ∀ f (z : D), (∀ a, ⟪δ₀ z, δ₀ a⟫_ℝ = ⟪f, J₀ a⟫_ℝ) → z = solve₀ f)
    (hm : ∀ f y, (Tests f y ∧ ∀ z, Tests f z → ‖y‖ ≤ ‖z‖) ↔ y = correct₀ f) :
    Injective δ ∧
    (∀ f a, ⟪δ (solve f), δ a⟫_ℝ = ⟪f, J a⟫_ℝ) ∧
    (∀ f (z : D), (∀ a, ⟪δ z, δ a⟫_ℝ = ⟪f, J a⟫_ℝ) → z = solve f) ∧
    (∀ f y, (Tests f y ∧ ∀ z, Tests f z → ‖y‖ ≤ ‖z‖) ↔ y = correct f) := by
  rw [hJ, hδ, hs, hc]
  exact ⟨hi, hn, hu, hm⟩

theorem one_geometric_cut_exclusion_gives_the_same_self_dual_right_inverse_in_every_chart :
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
        (J : X →L[ℝ] H₂) (proj : X →L[ℝ] X) (c : ℝ)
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
      (∀ a : X, J a = Z a) ∧ (∀ a, J a = (Jplus a).val) ∧
      (∀ a : X, δ a = 0 ↔ ZeroTrace a) ∧
      FiniteDimensional ℝ δ.ker ∧ IsClosed (δ.range : Set H₁) ∧
      FiniteDimensional ℝ (δ.ker.map J.toLinearMap) ∧
      (∀ f, f ∈ (δ.ker.map J.toLinearMap)ᗮ ↔ Compatible f) ∧
      (∀ a, δ (proj a) = 0) ∧ (∀ a, proj a = a ↔ δ a = 0) ∧
      (∀ a k, δ k = 0 → ⟪a - proj a, k⟫_ℝ = 0) ∧
      0 < c ∧ (∀ a, c * ‖a - proj a‖ ^ 2 ≤ ‖δ a‖ ^ 2) ∧
      (∀ f, proj (solve f) = 0) ∧
      (∀ f a, ⟪δ (solve f), δ a⟫_ℝ = ⟪f, J (a - proj a)⟫_ℝ) ∧
      correct = -(δ.comp solve) ∧ (∀ f, correct f ∈ Set.range δ) ∧
      (∀ f, ‖correct f‖ ^ 2 ≤ ‖f‖ ^ 2 / c) ∧
      (∀ (f : H₂) (y : H₁) (β : Core),
        Integrable (fun q => ⟪y q, traceRead β q⟫_ℝ) μ ∧
        Integrable (fun q => ⟪f q, readZero β.val q⟫_ℝ) μ) ∧
      (∀ f y, Tests f y ↔ WithLp.toLp 2 (y, -Pplus f) ∈ Gplus) ∧
      (∀ f, (∃ y, Tests f y) ↔ Compatible f) ∧
      (∀ f, (∃ y : H₁, WithLp.toLp 2 (y, -Pplus f) ∈ Gplus) ↔ Compatible f) ∧
      (∀ f : Self, ∀ y, Tests f.val y ↔ WithLp.toLp 2 (y, -f) ∈ Gplus) ∧
      (∀ f : Self, WithLp.toLp 2 (correct f.val, -f) ∈ Gplus) ∧
      proj = 0 ∧ Injective δ ∧ (∀ f, Compatible f) ∧
      (∀ f a, ⟪δ (solve f), δ a⟫_ℝ = ⟪f, J a⟫_ℝ) ∧
      (∀ f (z : X), (∀ a, ⟪δ z, δ a⟫_ℝ = ⟪f, J a⟫_ℝ) → z = solve f) ∧
      (∀ f y, (Tests f y ∧ ∀ z, Tests f z → ‖y‖ ≤ ‖z‖) ↔ y = correct f) ∧
      (∀ f, WithLp.toLp 2 (correct f, -Pplus f) ∈ Gplus) ∧
      let pair := fun f => (WithLp.toLp 2 (correct f, -Pplus f) : WithLp 2 (H₁ × Self));
      (∀ f, pair f ∈ Gplus ↔ Compatible f) ∧
      (∀ f, ‖pair f‖ ^ 2 = ‖correct f‖ ^ 2 + ‖Pplus f‖ ^ 2) ∧
      (∀ f, ‖pair f‖ ^ 2 ≤ (c⁻¹ + 1) * ‖f‖ ^ 2) ∧
      (∀ f g, pair f - pair g = pair (f - g)) ∧
      (∀ f g, ‖pair f - pair g‖ ^ 2 ≤ (c⁻¹ + 1) * ‖f - g‖ ^ 2) ∧
      (∀ f g, pair f - pair g ∈ Gplus) ∧
      (∀ f g, ‖correct f - correct g‖ ^ 2 ≤ ‖f - g‖ ^ 2 / c) ∧
      (∀ f,
        (∀ a : X, ⟪correct f, δ a⟫_ℝ = -⟪f, Z a⟫_ℝ) ∧
        Tests f (correct f) ∧ pair f ∈ Gplus ∧
        (∀ y, Tests f y →
          ‖y‖ ^ 2 = ‖correct f‖ ^ 2 + ‖y - correct f‖ ^ 2 ∧
          ‖correct f‖ ≤ ‖y‖ ∧ (‖y‖ = ‖correct f‖ ↔ y = correct f)) ∧
        (∀ y, (Tests f y ∧ ∀ z, Tests f z → ‖y‖ ^ 2 ≤ ‖z‖ ^ 2) ↔ y = correct f) ∧
        (∀ y, (WithLp.toLp 2 (y, -Pplus f) ∈ Gplus ∧
          ∀ z, WithLp.toLp 2 (z, -Pplus f) ∈ Gplus → ‖y‖ ≤ ‖z‖) ↔ y = correct f) ∧
        ∃! y, WithLp.toLp 2 (y, -Pplus f) ∈ Gplus ∧
          ∀ z, WithLp.toLp 2 (z, -Pplus f) ∈ Gplus → ‖y‖ ≤ ‖z‖) ∧
      ∀ (p : P) (a : Model 4 → (Model 4 [⋀^Fin 2]→L[ℝ] ℝ)),
        let chart := extChartAt (𝓡 4) p;
        ContDiff ℝ ∞ a → HasCompactSupport a → tsupport a ⊆ chart.target →
        let j := fun q : P => mfderiv (𝓡 4) 𝓘(ℝ,Model 4) (fun x : P => chart x) q;
        let C := chart.symm '' tsupport a;
        ∃ (γ : F) (β : Core) (x : X),
          (∀ q : P, q ∉ C → γ q = 0) ∧
          CovariantSobolev.SmoothTensor ℝ (tensor γ) ∧
          (∀ q : P, q ∈ chart.source → γ q = (a (chart q)).compContinuousLinearMap (j q)) ∧
          (∀ (z : Model 4), z ∈ chart.target → ∀ (i k : Fin 4),
            γ (chart.symm z)
              ![KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.chartFrame p z i,
                KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.chartFrame p z k] =
              a z ![EuclideanSpace.basisFun (Fin 4) ℝ i, EuclideanSpace.basisFun (Fin 4) ℝ k]) ∧
          (∀ q : P, β.val q = (1 / 2 : ℝ) • (γ q + hodge γ q)) ∧
          (∀ q : P, q ∉ C → β.val q = 0) ∧ x.val = graph β ∧
          Z x = β.property.2.2.2.2.1.toLp (readZero β.val) ∧
          (fun q : P => δ x q) =ᵐ[μ] traceRead β ∧
          IsCompact C ∧ C ⊆ chart.source ∧
          MemLp (readZero γ) 2 μ ∧ MemLp (readOne γ) 2 μ ∧
          ∀ f : H₂,
            Integrable (fun q => ⟪correct f q, traceRead β q⟫_ℝ) μ ∧
            Integrable (fun q => ⟪f q, readZero β.val q⟫_ℝ) μ ∧
            Integrable (fun q => ⟪f q, readZero γ q⟫_ℝ) μ ∧
            Integrable (fun q => ⟪(Pplus f).val q, readZero γ q⟫_ℝ) μ ∧
            (∫ q, ⟪correct f q, traceRead β q⟫_ℝ ∂μ) = -(∫ q, ⟪f q, readZero β.val q⟫_ℝ ∂μ) ∧
            (∫ q, ⟪correct f q, traceRead β q⟫_ℝ ∂μ) = -(∫ q, ⟪(Pplus f).val q, readZero γ q⟫_ℝ ∂μ) ∧
            ((∀ᵐ q ∂μ, ∀ i : Fin 6, f q i = ε q * f q (ASDGeometry.complementaryPair i)) →
              (∫ q, ⟪correct f q, traceRead β q⟫_ℝ ∂μ) = -(∫ q, ⟪f q, readZero γ q⟫_ℝ ∂μ)) := by
  classical
  intro K disk ν omega S hS G M P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  intro g μ V₂ V₃ V₁ H₂ H₃ H₁ F ε e Dref tensor hodge readZero readOne
    Core graph X A Z hFrames perm complement hno
    traceRead Tests ZeroTrace Compatible
  obtain ⟨J₀, δ₀, κ, solve₀, correct₀, scalar⟩ :=
    OriginalOneGeometricCutExclusionSuppliesEveryExactMinimalCoreCorrection.one_geometric_cut_exclusion_supplies_every_exact_minimal_core_correction
      S hS hFrames hno
  have normalData := tail_six (tail_six scalar)
  have lastData := tail_six (tail_six normalData)
  have hall : ∀ f, Compatible f := lastData.2.2.1
  obtain ⟨star, hinv, hstar, hhodge, hSelfClosed, hXClosed, hXComplete, hSelfComplete,
    Jplus, δ, Pplus, Gplus, J, proj, c, solve, correct, data⟩ :=
    OriginalOneMinimumCorrectionSatisfiesAllThePhysicalChartEquations.one_minimum_correction_satisfies_all_the_physical_chart_equations
      S hS hFrames
  refine ⟨star, hinv, hstar, hhodge, hSelfClosed, hXClosed, hXComplete, hSelfComplete,
    Jplus, δ, Pplus, Gplus, J, proj, c, solve, correct, ?_⟩
  refine carry_six data ?_
  intro _ _ htrace _ _ _ d₁
  refine carry_six d₁ ?_
  intro _ _ _ _ _ _ d₂
  refine carry_six d₂ ?_
  intro _ _ hJ _ _ _ d₃
  refine carry_six d₃ ?_
  intro _ _ _ hKer _ _ d₄
  refine carry_six d₄ ?_
  intro _ _ _ hSolve hCorr _ d₅
  refine carry_six d₅ ?_
  intro _ _ _ _ _ _ d₆
  have agree := lastData.2.2.2.2.2 J δ proj solve correct hJ htrace hKer hSolve hCorr
  have facts := transfer_scalar_facts (D := X) (H := H₂) (V := H₁)
    Tests J₀ J δ₀ δ solve₀ solve correct₀ correct
    agree.1 agree.2.1 agree.2.2.2.1 agree.2.2.2.2
    scalar.2.2.2.1 normalData.1 lastData.2.2.2.2.1 lastData.2.1
  refine ⟨fun f => d₆.1 f (hall f.val), agree.2.2.1, facts.1, hall,
    facts.2.1, facts.2.2.1, facts.2.2.2, fun f => (d₆.2.1 f).mpr (hall f), ?_⟩
  have tailData := tail_six d₆
  refine ⟨d₆.2.1, d₆.2.2.1, d₆.2.2.2.1, d₆.2.2.2.2.1, d₆.2.2.2.2.2.1,
    fun f g => tailData.1 f g (hall f) (hall g), tailData.2.1,
    fun f => tailData.2.2.1 f (hall f), ?_⟩
  intro p a chart ha hs ht j C
  obtain ⟨γ, β, x, probe⟩ := tailData.2.2.2.2 p a ha hs ht
  refine ⟨γ, β, x, ?_⟩
  refine carry_six probe ?_
  intro _ _ _ _ _ _ rest
  refine carry_six rest ?_
  intro _ _ _ _ _ _ last
  exact ⟨last.1, fun f => last.2 f (hall f)⟩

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
        (J : X →L[ℝ] H₂) (proj : X →L[ℝ] X) (c : ℝ)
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
      (∀ a : X, J a = Z a) ∧ (∀ a, J a = (Jplus a).val) ∧
      (∀ a : X, δ a = 0 ↔ ZeroTrace a) ∧
      FiniteDimensional ℝ δ.ker ∧ IsClosed (δ.range : Set H₁) ∧
      FiniteDimensional ℝ (δ.ker.map J.toLinearMap) ∧
      (∀ f, f ∈ (δ.ker.map J.toLinearMap)ᗮ ↔ Compatible f) ∧
      (∀ a, δ (proj a) = 0) ∧ (∀ a, proj a = a ↔ δ a = 0) ∧
      (∀ a k, δ k = 0 → ⟪a - proj a, k⟫_ℝ = 0) ∧
      0 < c ∧ (∀ a, c * ‖a - proj a‖ ^ 2 ≤ ‖δ a‖ ^ 2) ∧
      (∀ f, proj (solve f) = 0) ∧
      (∀ f a, ⟪δ (solve f), δ a⟫_ℝ = ⟪f, J (a - proj a)⟫_ℝ) ∧
      correct = -(δ.comp solve) ∧ (∀ f, correct f ∈ Set.range δ) ∧
      (∀ f, ‖correct f‖ ^ 2 ≤ ‖f‖ ^ 2 / c) ∧
      (∀ (f : H₂) (y : H₁) (β : Core),
        Integrable (fun q => ⟪y q, traceRead β q⟫_ℝ) μ ∧
        Integrable (fun q => ⟪f q, readZero β.val q⟫_ℝ) μ) ∧
      (∀ f y, Tests f y ↔ WithLp.toLp 2 (y, -Pplus f) ∈ Gplus) ∧
      (∀ f, (∃ y, Tests f y) ↔ Compatible f) ∧
      (∀ f, (∃ y : H₁, WithLp.toLp 2 (y, -Pplus f) ∈ Gplus) ↔ Compatible f) ∧
      (∀ f : Self, ∀ y, Tests f.val y ↔ WithLp.toLp 2 (y, -f) ∈ Gplus) ∧
      (∀ f : Self, WithLp.toLp 2 (correct f.val, -f) ∈ Gplus) ∧
      proj = 0 ∧ Injective δ ∧ (∀ f, Compatible f) ∧
      (∀ f a, ⟪δ (solve f), δ a⟫_ℝ = ⟪f, J a⟫_ℝ) ∧
      (∀ f (z : X), (∀ a, ⟪δ z, δ a⟫_ℝ = ⟪f, J a⟫_ℝ) → z = solve f) ∧
      (∀ f y, (Tests f y ∧ ∀ z, Tests f z → ‖y‖ ≤ ‖z‖) ↔ y = correct f) ∧
      (∀ f, WithLp.toLp 2 (correct f, -Pplus f) ∈ Gplus) ∧
      let pair := fun f => (WithLp.toLp 2 (correct f, -Pplus f) : WithLp 2 (H₁ × Self));
      (∀ f, pair f ∈ Gplus ↔ Compatible f) ∧
      (∀ f, ‖pair f‖ ^ 2 = ‖correct f‖ ^ 2 + ‖Pplus f‖ ^ 2) ∧
      (∀ f, ‖pair f‖ ^ 2 ≤ (c⁻¹ + 1) * ‖f‖ ^ 2) ∧
      (∀ f g, pair f - pair g = pair (f - g)) ∧
      (∀ f g, ‖pair f - pair g‖ ^ 2 ≤ (c⁻¹ + 1) * ‖f - g‖ ^ 2) ∧
      (∀ f g, pair f - pair g ∈ Gplus) ∧
      (∀ f g, ‖correct f - correct g‖ ^ 2 ≤ ‖f - g‖ ^ 2 / c) ∧
      (∀ f,
        (∀ a : X, ⟪correct f, δ a⟫_ℝ = -⟪f, Z a⟫_ℝ) ∧
        Tests f (correct f) ∧ pair f ∈ Gplus ∧
        (∀ y, Tests f y →
          ‖y‖ ^ 2 = ‖correct f‖ ^ 2 + ‖y - correct f‖ ^ 2 ∧
          ‖correct f‖ ≤ ‖y‖ ∧ (‖y‖ = ‖correct f‖ ↔ y = correct f)) ∧
        (∀ y, (Tests f y ∧ ∀ z, Tests f z → ‖y‖ ^ 2 ≤ ‖z‖ ^ 2) ↔ y = correct f) ∧
        (∀ y, (WithLp.toLp 2 (y, -Pplus f) ∈ Gplus ∧
          ∀ z, WithLp.toLp 2 (z, -Pplus f) ∈ Gplus → ‖y‖ ≤ ‖z‖) ↔ y = correct f) ∧
        ∃! y, WithLp.toLp 2 (y, -Pplus f) ∈ Gplus ∧
          ∀ z, WithLp.toLp 2 (z, -Pplus f) ∈ Gplus → ‖y‖ ≤ ‖z‖) ∧
      ∀ (p : P) (a : Model 4 → (Model 4 [⋀^Fin 2]→L[ℝ] ℝ)),
        let chart := extChartAt (𝓡 4) p;
        ContDiff ℝ ∞ a → HasCompactSupport a → tsupport a ⊆ chart.target →
        let j := fun q : P => mfderiv (𝓡 4) 𝓘(ℝ,Model 4) (fun x : P => chart x) q;
        let C := chart.symm '' tsupport a;
        ∃ (γ : F) (β : Core) (x : X),
          (∀ q : P, q ∉ C → γ q = 0) ∧
          CovariantSobolev.SmoothTensor ℝ (tensor γ) ∧
          (∀ q : P, q ∈ chart.source → γ q = (a (chart q)).compContinuousLinearMap (j q)) ∧
          (∀ (z : Model 4), z ∈ chart.target → ∀ (i k : Fin 4),
            γ (chart.symm z)
              ![KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.chartFrame p z i,
                KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.chartFrame p z k] =
              a z ![EuclideanSpace.basisFun (Fin 4) ℝ i, EuclideanSpace.basisFun (Fin 4) ℝ k]) ∧
          (∀ q : P, β.val q = (1 / 2 : ℝ) • (γ q + hodge γ q)) ∧
          (∀ q : P, q ∉ C → β.val q = 0) ∧ x.val = graph β ∧
          Z x = β.property.2.2.2.2.1.toLp (readZero β.val) ∧
          (fun q : P => δ x q) =ᵐ[μ] traceRead β ∧
          IsCompact C ∧ C ⊆ chart.source ∧
          MemLp (readZero γ) 2 μ ∧ MemLp (readOne γ) 2 μ ∧
          ∀ f : H₂,
            Integrable (fun q => ⟪correct f q, traceRead β q⟫_ℝ) μ ∧
            Integrable (fun q => ⟪f q, readZero β.val q⟫_ℝ) μ ∧
            Integrable (fun q => ⟪f q, readZero γ q⟫_ℝ) μ ∧
            Integrable (fun q => ⟪(Pplus f).val q, readZero γ q⟫_ℝ) μ ∧
            (∫ q, ⟪correct f q, traceRead β q⟫_ℝ ∂μ) = -(∫ q, ⟪f q, readZero β.val q⟫_ℝ ∂μ) ∧
            (∫ q, ⟪correct f q, traceRead β q⟫_ℝ ∂μ) = -(∫ q, ⟪(Pplus f).val q, readZero γ q⟫_ℝ ∂μ) ∧
            ((∀ᵐ q ∂μ, ∀ i : Fin 6, f q i = ε q * f q (ASDGeometry.complementaryPair i)) →
              (∫ q, ⟪correct f q, traceRead β q⟫_ℝ ∂μ) = -(∫ q, ⟪f q, readZero γ q⟫_ℝ ∂μ)) := one_geometric_cut_exclusion_gives_the_same_self_dual_right_inverse_in_every_chart.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneGeometricCutExclusionGivesTheSameSelfDualRightInverseInEveryChart
