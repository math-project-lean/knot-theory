import KnotHolonomy.ProofExecution20261113.OriginalTheAbsenceOfAUnitOpenEndCutSufficesForTheWholeTraceGraph
import KnotHolonomy.ProofExecution20261113.OriginalTheScalarCorrectionIsTheUniqueMinimumForPhysicalTests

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

namespace KnotHolonomy.ProofExecution20261113.OriginalOneGeometricCutExclusionSuppliesEveryExactMinimalCoreCorrection

universe u


-- Test the difference of the two proposed solutions against itself.
-- No completeness or choice of inverse for the range is needed here.
private theorem unique_normal_solution
    {D H V : Type*}
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (J : D →L[ℝ] H) (δ : D →L[ℝ] V) (solve : H →L[ℝ] D)
    (hinj : Injective δ)
    (hnormal : ∀ f a, ⟪δ (solve f), δ a⟫_ℝ = ⟪f, J a⟫_ℝ)
    (f : H) (z : D) (hz : ∀ a, ⟪δ z, δ a⟫_ℝ = ⟪f, J a⟫_ℝ) :
    z = solve f := by
  have horth (a : D) : ⟪δ z - δ (solve f), δ a⟫_ℝ = 0 := by
    rw [inner_sub_left, hz a, hnormal f a, sub_self]
  have hself := horth (z - solve f)
  rw [map_sub] at hself
  exact hinj (sub_eq_zero.mp (inner_self_eq_zero.mp hself))

-- A projected normal equation has exactly the same solution once the
-- range of the projection lies in the now trivial trace kernel.
private theorem identify_projected_operators
    {D H V : Type*}
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (J : D →L[ℝ] H) (δ : D →L[ℝ] V)
    (solve : H →L[ℝ] D) (correct : H →L[ℝ] V)
    (hinj : Injective δ)
    (hunique : ∀ f z, (∀ a, ⟪δ z, δ a⟫_ℝ = ⟪f, J a⟫_ℝ) → z = solve f)
    (hcorrect : correct = -(δ.comp solve))
    (proj : D →L[ℝ] D) (t : H →L[ℝ] D) (r : H →L[ℝ] V)
    (hker : ∀ a, δ (proj a) = 0)
    (ht : ∀ f a, ⟪δ (t f), δ a⟫_ℝ = ⟪f, J (a - proj a)⟫_ℝ)
    (hr : r = -(δ.comp t)) :
    proj = 0 ∧ t = solve ∧ r = correct := by
  have hp (a : D) : proj a = 0 :=
    hinj ((hker a).trans (map_zero δ).symm)
  have he : t = solve := by
    apply ContinuousLinearMap.ext
    intro f
    apply hunique f (t f)
    intro a
    rw [ht f a, hp a, sub_zero]
  refine ⟨?_, he, ?_⟩
  · apply ContinuousLinearMap.ext
    intro a
    exact hp a
  · rw [hr, he, hcorrect]


private theorem minimum_in_norm
    {V : Type*} [NormedAddCommGroup V]
    (T : V → Prop) (v : V) (hv : T v)
    (hmin : ∀ y, T y → ‖v‖ ≤ ‖y‖ ∧ (‖y‖ = ‖v‖ ↔ y = v)) :
    ∀ y, (T y ∧ ∀ z, T z → ‖y‖ ≤ ‖z‖) ↔ y = v := by
  intro y
  constructor
  · rintro ⟨hy, hle⟩
    obtain ⟨hlower, heq⟩ := hmin y hy
    exact heq.mp (le_antisymm (hle v hv) hlower)
  · rintro rfl
    exact ⟨hv, fun z hz => (hmin z hz).1⟩

theorem one_geometric_cut_exclusion_supplies_every_exact_minimal_core_correction :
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
  ∃ (J : X →L[ℝ] H₂) (δ : X →L[ℝ] H₁) (κ : ℝ)
      (solve : H₂ →L[ℝ] X) (correct : H₂ →L[ℝ] H₁),
    (∀ a : X, J a = Z a) ∧ ‖J‖ ≤ 1 ∧
    (∀ a : X, ∀ᵐ q ∂μ, ∀ i : Fin 4, δ a q i = -(∑ j : Fin 4, A a q (j,j,i))) ∧
    Injective δ ∧ IsClosed (Set.range δ) ∧
    0 < κ ∧ (∀ a : X, κ * ‖a‖ ^ 2 ≤ ‖δ a‖ ^ 2) ∧
    (∀ a : X, κ * ‖A a‖ ^ 2 ≤ ‖δ a‖ ^ 2) ∧
    ‖solve‖ ≤ ‖J‖ / κ ∧ correct = -(δ.comp solve) ∧
    ‖correct‖ ≤ ‖δ‖ * (‖J‖ / κ) ∧
    (∀ f g : H₂, ‖correct f - correct g‖ ^ 2 ≤ ‖f - g‖ ^ 2 / κ) ∧
    (∀ f a, ⟪δ (solve f), δ a⟫_ℝ = ⟪f, J a⟫_ℝ) ∧
    (∀ f a, ⟪correct f, δ a⟫_ℝ = -⟪f, J a⟫_ℝ) ∧
    (∀ β : Core, ∃ a : X, a.val = graph β ∧
      ((fun q : P => Z a q) =ᵐ[μ] readZero β.val) ∧
      ((fun q : P => δ a q) =ᵐ[μ] traceRead β)) ∧
    (∀ β : Core, MemLp (traceRead β) 2 μ) ∧
    (∀ (f : H₂) (y : H₁) (β : Core),
      Integrable (fun q => ⟪y q, traceRead β q⟫_ℝ) μ ∧
      Integrable (fun q => ⟪f q, readZero β.val q⟫_ℝ) μ) ∧
    (∀ (f : H₂) (β : Core),
      Integrable (fun q => ⟪correct f q, traceRead β q⟫_ℝ) μ ∧
      Integrable (fun q => ⟪f q, readZero β.val q⟫_ℝ) μ ∧
      (∫ q, ⟪correct f q, traceRead β q⟫_ℝ ∂μ) =
        -(∫ q, ⟪f q, readZero β.val q⟫_ℝ ∂μ)) ∧
    (∀ f, correct f ∈ Set.range δ ∧ Tests f (correct f) ∧
      ‖correct f‖ ^ 2 = ⟪f, Z (solve f)⟫_ℝ ∧ ‖correct f‖ ^ 2 ≤ ‖f‖ ^ 2 / κ) ∧
    (∀ f y, Tests f y ↔ ∀ a : X, ⟪y, δ a⟫_ℝ = -⟪f, J a⟫_ℝ) ∧
    (∀ f y, Tests f y ↔
      ∃ y₀ : H₁, y = correct f + y₀ ∧ ∀ a : X, ⟪y₀, δ a⟫_ℝ = 0) ∧
    (∀ f y, y ∈ Set.range δ → (Tests f y ↔ y = correct f)) ∧
    (∀ f y, Tests f y →
      ‖y‖ ^ 2 = ‖correct f‖ ^ 2 + ‖y - correct f‖ ^ 2 ∧
      ‖correct f‖ ^ 2 ≤ ‖y‖ ^ 2 ∧
      (‖y‖ ^ 2 = ‖correct f‖ ^ 2 ↔ y = correct f) ∧
      ‖correct f‖ ≤ ‖y‖ ∧ (‖y‖ = ‖correct f‖ ↔ y = correct f)) ∧
    (∀ f y, (Tests f y ∧ ∀ z, Tests f z → ‖y‖ ^ 2 ≤ ‖z‖ ^ 2) ↔ y = correct f) ∧
    (∀ f, ∃! y, Tests f y ∧ ∀ z, Tests f z → ‖y‖ ^ 2 ≤ ‖z‖ ^ 2) ∧
    (∀ f y, (Tests f y ∧ ∀ z, Tests f z → ‖y‖ ≤ ‖z‖) ↔ y = correct f) ∧
    (∀ f, Compatible f) ∧
    (∀ δ' : X →L[ℝ] H₁,
      (∀ a : X, ∀ᵐ q ∂μ, ∀ i : Fin 4, δ' a q i = -(∑ j : Fin 4, A a q (j,j,i))) →
      δ' = δ) ∧
    (∀ f (z : X), (∀ a, ⟪δ z, δ a⟫_ℝ = ⟪f, J a⟫_ℝ) → z = solve f) ∧
    (∀ (J' : X →L[ℝ] H₂) (δ' : X →L[ℝ] H₁) (proj : X →L[ℝ] X)
       (t : H₂ →L[ℝ] X) (r : H₂ →L[ℝ] H₁),
      (∀ a, J' a = Z a) →
      (∀ a : X, ∀ᵐ q ∂μ, ∀ i : Fin 4, δ' a q i = -(∑ j : Fin 4, A a q (j,j,i))) →
      (∀ a, δ' (proj a) = 0) →
      (∀ f a, ⟪δ' (t f), δ' a⟫_ℝ = ⟪f, J' (a - proj a)⟫_ℝ) →
      r = -(δ'.comp t) →
      J' = J ∧ δ' = δ ∧ proj = 0 ∧ t = solve ∧ r = correct) := by
  classical
  intro K disk ν omega S hS G M P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  intro g μ V₂ V₃ V₁ H₂ H₃ H₁ F e Dref tensor hodge readZero readOne
    Core graph X A Z hFrames perm complement hno
    traceRead Tests ZeroTrace Compatible
  have hzero : ∀ a : X, ZeroTrace a → Z a = 0 :=
    (OriginalTheAbsenceOfAUnitOpenEndCutSufficesForTheWholeTraceGraph.theAbsenceOfAUnitOpenEndCutSufficesForTheWholeTraceGraph
      S hS hFrames hno).1
  have hall (f : H₂) : Compatible f := by
    intro a ha
    rw [hzero a ha, inner_zero_right]

  obtain ⟨J, δ, κ, solve, correct, hJ, hJbound, htrace, hinj, hclosed,
    hk, hgap, hjet, hsolve, hcorrect, hnorm, hstable, hnormal, hweak,
    hgraph, hmem, hint, hphysical, hvalid, hfull, haffine, hrange,
    hpyth, hmin, hex⟩ :=
    (OriginalTheScalarCorrectionIsTheUniqueMinimumForPhysicalTests.the_scalar_correction_is_the_unique_minimum_for_physical_tests
      S hS hFrames).mp hzero

  -- The two null sets may depend on the graph element. Intersect them
  -- after fixing that element, before comparing the four coordinates.
  have hread (δ' : X →L[ℝ] H₁)
      (hδ' : ∀ a : X, ∀ᵐ q ∂μ, ∀ i : Fin 4, δ' a q i = -(∑ j : Fin 4, A a q (j,j,i))) :
      δ' = δ := by
    apply ContinuousLinearMap.ext
    intro a
    apply Lp.ext
    filter_upwards [hδ' a, htrace a] with q hq' hq
    apply PiLp.ext
    intro i
    exact (hq' i).trans (hq i).symm

  have hunique := unique_normal_solution (D := X) (H := H₂) (V := H₁)
    J δ solve hinj hnormal
  have hminNorm (f : H₂) :=
    minimum_in_norm (V := H₁) (Tests f) (correct f) (hvalid f).2.1
      (fun y hy => (hpyth f y hy).2.2.2)
  refine ⟨J, δ, κ, solve, correct, hJ, hJbound, htrace, hinj, hclosed,
    hk, hgap, hjet, hsolve, hcorrect, hnorm, hstable, hnormal, hweak,
    hgraph, hmem, hint, hphysical, hvalid, hfull, haffine, hrange,
    hpyth, hmin, hex, hminNorm, hall, hread, hunique, ?_⟩
  intro J' δ' proj t r hJ' hδ' hker ht hr
  have hJeq : J' = J := by
    apply ContinuousLinearMap.ext
    intro a
    exact (hJ' a).trans (hJ a).symm
  have hδeq : δ' = δ := hread δ' hδ'
  refine ⟨hJeq, hδeq, ?_⟩
  rw [hδeq] at hker hr
  rw [hδeq, hJeq] at ht
  exact identify_projected_operators (D := X) (H := H₂) (V := H₁)
    J δ solve correct hinj hunique hcorrect proj t r hker ht hr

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
  ∃ (J : X →L[ℝ] H₂) (δ : X →L[ℝ] H₁) (κ : ℝ)
      (solve : H₂ →L[ℝ] X) (correct : H₂ →L[ℝ] H₁),
    (∀ a : X, J a = Z a) ∧ ‖J‖ ≤ 1 ∧
    (∀ a : X, ∀ᵐ q ∂μ, ∀ i : Fin 4, δ a q i = -(∑ j : Fin 4, A a q (j,j,i))) ∧
    Injective δ ∧ IsClosed (Set.range δ) ∧
    0 < κ ∧ (∀ a : X, κ * ‖a‖ ^ 2 ≤ ‖δ a‖ ^ 2) ∧
    (∀ a : X, κ * ‖A a‖ ^ 2 ≤ ‖δ a‖ ^ 2) ∧
    ‖solve‖ ≤ ‖J‖ / κ ∧ correct = -(δ.comp solve) ∧
    ‖correct‖ ≤ ‖δ‖ * (‖J‖ / κ) ∧
    (∀ f g : H₂, ‖correct f - correct g‖ ^ 2 ≤ ‖f - g‖ ^ 2 / κ) ∧
    (∀ f a, ⟪δ (solve f), δ a⟫_ℝ = ⟪f, J a⟫_ℝ) ∧
    (∀ f a, ⟪correct f, δ a⟫_ℝ = -⟪f, J a⟫_ℝ) ∧
    (∀ β : Core, ∃ a : X, a.val = graph β ∧
      ((fun q : P => Z a q) =ᵐ[μ] readZero β.val) ∧
      ((fun q : P => δ a q) =ᵐ[μ] traceRead β)) ∧
    (∀ β : Core, MemLp (traceRead β) 2 μ) ∧
    (∀ (f : H₂) (y : H₁) (β : Core),
      Integrable (fun q => ⟪y q, traceRead β q⟫_ℝ) μ ∧
      Integrable (fun q => ⟪f q, readZero β.val q⟫_ℝ) μ) ∧
    (∀ (f : H₂) (β : Core),
      Integrable (fun q => ⟪correct f q, traceRead β q⟫_ℝ) μ ∧
      Integrable (fun q => ⟪f q, readZero β.val q⟫_ℝ) μ ∧
      (∫ q, ⟪correct f q, traceRead β q⟫_ℝ ∂μ) =
        -(∫ q, ⟪f q, readZero β.val q⟫_ℝ ∂μ)) ∧
    (∀ f, correct f ∈ Set.range δ ∧ Tests f (correct f) ∧
      ‖correct f‖ ^ 2 = ⟪f, Z (solve f)⟫_ℝ ∧ ‖correct f‖ ^ 2 ≤ ‖f‖ ^ 2 / κ) ∧
    (∀ f y, Tests f y ↔ ∀ a : X, ⟪y, δ a⟫_ℝ = -⟪f, J a⟫_ℝ) ∧
    (∀ f y, Tests f y ↔
      ∃ y₀ : H₁, y = correct f + y₀ ∧ ∀ a : X, ⟪y₀, δ a⟫_ℝ = 0) ∧
    (∀ f y, y ∈ Set.range δ → (Tests f y ↔ y = correct f)) ∧
    (∀ f y, Tests f y →
      ‖y‖ ^ 2 = ‖correct f‖ ^ 2 + ‖y - correct f‖ ^ 2 ∧
      ‖correct f‖ ^ 2 ≤ ‖y‖ ^ 2 ∧
      (‖y‖ ^ 2 = ‖correct f‖ ^ 2 ↔ y = correct f) ∧
      ‖correct f‖ ≤ ‖y‖ ∧ (‖y‖ = ‖correct f‖ ↔ y = correct f)) ∧
    (∀ f y, (Tests f y ∧ ∀ z, Tests f z → ‖y‖ ^ 2 ≤ ‖z‖ ^ 2) ↔ y = correct f) ∧
    (∀ f, ∃! y, Tests f y ∧ ∀ z, Tests f z → ‖y‖ ^ 2 ≤ ‖z‖ ^ 2) ∧
    (∀ f y, (Tests f y ∧ ∀ z, Tests f z → ‖y‖ ≤ ‖z‖) ↔ y = correct f) ∧
    (∀ f, Compatible f) ∧
    (∀ δ' : X →L[ℝ] H₁,
      (∀ a : X, ∀ᵐ q ∂μ, ∀ i : Fin 4, δ' a q i = -(∑ j : Fin 4, A a q (j,j,i))) →
      δ' = δ) ∧
    (∀ f (z : X), (∀ a, ⟪δ z, δ a⟫_ℝ = ⟪f, J a⟫_ℝ) → z = solve f) ∧
    (∀ (J' : X →L[ℝ] H₂) (δ' : X →L[ℝ] H₁) (proj : X →L[ℝ] X)
       (t : H₂ →L[ℝ] X) (r : H₂ →L[ℝ] H₁),
      (∀ a, J' a = Z a) →
      (∀ a : X, ∀ᵐ q ∂μ, ∀ i : Fin 4, δ' a q i = -(∑ j : Fin 4, A a q (j,j,i))) →
      (∀ a, δ' (proj a) = 0) →
      (∀ f a, ⟪δ' (t f), δ' a⟫_ℝ = ⟪f, J' (a - proj a)⟫_ℝ) →
      r = -(δ'.comp t) →
      J' = J ∧ δ' = δ ∧ proj = 0 ∧ t = solve ∧ r = correct) := one_geometric_cut_exclusion_supplies_every_exact_minimal_core_correction.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneGeometricCutExclusionSuppliesEveryExactMinimalCoreCorrection
