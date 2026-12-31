import KnotHolonomy.ProofExecution20261113.OriginalCorrectedEndFormsSupplyThePointwiseMetricChartEstimate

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
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Family.KnotComplement
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
open OriginalASDRegularSourcePRO002ActualComplementInclusionDerivative
open OriginalScalarMixedEndHasItsActualWeakTimeCells
open KnotHolonomy.Dots.Development
open OriginalEndGraphPrimitiveRecoversItsPhysicalCurl (Core valueRead jetRead)
open OriginalOrdinaryEndPullbackReadsItsActualPhysicalPrimitive
open OriginalSignedEndChartsReadThePhysicalCutoffInEveryDirection
open OriginalOrdinaryEndCutoffReadsItsActualPhysicalGerm
open OriginalPhysicalEndCutoffReadsItsActualCorrectedCoordinates
open OriginalCorrectedEndFormsSupplyThePointwiseMetricChartEstimate

namespace KnotHolonomy.ProofExecution20261113.OriginalFiniteEndCorrectionsGiveTheActualLocalChartCutBound

universe u

/-- The chart test for a corrected form or an unmodified self-dual germ.
The given frame reads the six coefficients. The existential frame is
used only for the four exterior coefficients. -/
def LocalChartCutBound
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega)
    (q : ASDGeometry.Complement S.completion)
    (Γ : letI := S.completion.ambientCharts;
         ∀ p : ASDGeometry.Complement S.completion,
           TangentSpace (𝓡 4) p [⋀^Fin 2]→L[ℝ] ℝ)
    (frame : letI := S.completion.ambientCharts;
             Fin 4 → TangentSpace (𝓡 4) q)
    (u : EuclideanSpace ℝ (Fin 6)) (D : ℝ) : Prop :=
  letI := S.completion.ambientT2
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  let α := fun p => Complex.ofRealCLM.compContinuousAlternatingMap (Γ p)
  let c := chartAt (Model 4) q
  let t := extChartAt (𝓡 4) q
  let L : ∀ y : Model 4, Model 4 →L[ℝ] TangentSpace (𝓡 4) (t.symm y) :=
    fun y => mfderivWithin (𝓡 4) (𝓡 4) t.symm (Set.range (⇑(𝓡 4))) y
  let a₀ : Model 4 → Model 4 [⋀^Fin 2]→L[ℝ] ℂ :=
    fun y => (α (t.symm y)).compContinuousLinearMap (L y)
  let f := fun j => (mfderiv (𝓡 4) (𝓡 4) c q (frame j) : Model 4)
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
  u = six (d • A - (σ * ρ) • B₀) (d • A) ∧
  2 * (d ^ 2 * (∑ j : Fin 4, (W j) ^ 2) + ‖ρ • (A - C)‖ ^ 2) ≤ D) ∨
  (∃ (U : Set (Model 4)) (Z : (Model 4) → (Model 4) [⋀^Fin 2]→L[ℝ] ℂ)
    (A : V) (W : Fin 4 → ℝ),
  IsOpen U ∧ z ∈ U ∧ ContDiffOn ℝ ∞ Z U ∧ a₀ =ᶠ[𝓝 z] Z ∧
  (∀ i : Fin 3, Z z ![f 0,f i.succ] = (A i : ℂ)) ∧
  (∀ i : Fin 3,
    ![Z z ![f 2,f 3],Z z ![f 3,f 1],Z z ![f 1,f 2]] i = (A i : ℂ)) ∧
  (∀ j : Fin 4,
    ![extDeriv Z z ![e₀ 1,e₀ 2,e₀ 3],extDeriv Z z ![e₀ 0,e₀ 3,e₀ 2],
      extDeriv Z z ![e₀ 0,e₀ 1,e₀ 3],extDeriv Z z ![e₀ 0,e₀ 2,e₀ 1]] j = (W j : ℂ)) ∧
  u = six A A ∧
  2 * (∑ j : Fin 4, (W j) ^ 2) ≤ D)

private theorem density_vanishes
    (d : ℝ) (δ : EuclideanSpace ℝ (Fin 4)) (err : EuclideanSpace ℝ (Fin 3))
    (D : ℝ) (h : D = 2 * (d ^ 2 * ‖δ‖ ^ 2 + ‖err‖ ^ 2)) :
    D = 0 ↔ err = 0 ∧ (d = 0 ∨ δ = 0) := by
  have hsum (hz : D = 0) :
      d ^ 2 * ‖δ‖ ^ 2 + ‖err‖ ^ 2 = 0 := by
    rw [h] at hz
    exact (mul_eq_zero.mp hz).resolve_left (by norm_num)
  have hδ : 0 ≤ d ^ 2 * ‖δ‖ ^ 2 :=
    mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have he : 0 ≤ ‖err‖ ^ 2 := sq_nonneg _
  constructor
  · intro hz
    have htotal := hsum hz
    have he' : ‖err‖ ^ 2 = 0 := by linarith only [hδ,he,htotal]
    have hδ' : d ^ 2 * ‖δ‖ ^ 2 = 0 := by linarith only [he',htotal]
    constructor
    · exact norm_eq_zero.mp (sq_eq_zero_iff.mp he')
    · rcases mul_eq_zero.mp hδ' with hd | hv
      · left
        exact sq_eq_zero_iff.mp hd
      · right
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hv)
  · rintro ⟨he₀,hd | hv⟩
    · simpa [he₀,hd] using h
    · simpa [he₀,hv] using h

/-- The time-product row is evaluated at the inverse image of the
actual cylinder point. In addition to the chart test, retain the
signed pairing, norm, and the exact criterion for zero density. -/
theorem finite_end_corrections_give_the_actual_local_chart_cut_bound :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : MeasurableSpace P := borel P
    let g := S.metricData.metric
    let μ := S.measure
    let R := nativeEndRegion G
    let e := fun q (i : Fin 4) => CovariantSobolev.metricFrame g q i
    S.GeometryConditions →
    ∀ (c : ∀ side : Bool, NativeEndCylinder K side ≃ₜ ↥(R side))
      (frame : ∀ (side : Bool) (q : R side), Fin 4 → TangentSpace (𝓡 4) q.val),
    (∀ side, SameSignedEndFrame S side (c side) (frame side)) →
    let z := fun side (x : ℝ × EndBase K side) => c side (endTimeCylinder K side x)
    let endRead := fun side x => (z side x).val
    ∀ (hn : (ν : ℝ) ≠ 0) (m : Bool → ℕ → ℕ)
      (b : ∀ side n, Fin (m side n) → Core (ASDGeometry.endKnot (K := K) side) ν hn)
      (w : ∀ side n, Fin (m side n) → ℝ → ℝ),
    (∀ side n i, ContDiff ℝ ∞ (w side n i)) →
    ∀ (χ χ' : ℝ → ℝ),
    ContDiff ℝ ∞ χ → (∀ t, HasDerivAt χ (χ' t) t) → Continuous χ' →
    (∀ t, χ t ∈ Icc (0 : ℝ) 1) →
    (∀ t ≤ (5 : ℝ) / 4, χ t = 0 ∧ χ' t = 0) →
    (∀ t ≥ (7 : ℝ) / 4, χ t = 1 ∧ χ' t = 0) →
    let V := EuclideanSpace ℝ (Fin 3)
    let V₁ := EuclideanSpace ℝ (Fin 4)
    let V₂ := EuclideanSpace ℝ (Fin 6)
    let V₃ := EuclideanSpace ℝ (Fin 4 × Fin 4 × Fin 4)
    let F := ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ
    let Dref := trivialNativeCovariantDerivative (M := P) (𝓡 4) ℝ
    let tensor := fun (α : F) (q : P) => (α q).toContinuousMultilinearMap
    let readOne := fun (α : F) (q : P) =>
      (WithLp.toLp 2 (fun i : Fin 4 × Fin 4 × Fin 4 =>
        CovariantSobolev.jetAt ℝ g Dref (tensor α) 1 q
          ![e q i.1,e q i.2.1,e q i.2.2]) : V₃)
    let W := fun (v : V₃) (i : Fin 4) =>
      let a := (![1,0,0,0] : Fin 4 → Fin 4) i
      let b := (![2,3,1,2] : Fin 4 → Fin 4) i
      let k := (![3,2,3,1] : Fin 4 → Fin 4) i
      v (a,b,k) + v (b,k,a) + v (k,a,b)
    ∀ (β B : ℕ → F) (δ : ℕ → Lp V₁ 2 μ)
      (u : ℕ → P → V₂) (D : ℕ → P → ℝ),
    (∀ n, CovariantSobolev.SmoothTensor ℝ (tensor (β n))) →
    (∀ n q, ASDGeometry.hodgeAt G g q (β n q) = β n q) →
    let H := actualCompletedHeight disk
    let ℓ := fun y : Completion.Ambient disk => 1 - χ (H y)
    let Γ := fun (n : ℕ) (q : P) => ℓ q.val • β n q + B n q
    let A := fun (n : ℕ) (e : Bool) (t : ℝ) (q : EndBase K e) =>
      ∑ i, w e n i t • (b e n i).val q
    let lift := fun (e : Bool) (a : NativeEndCylinder K e)
        (v : TangentSpace (𝓡 3) a.1) (s : ℝ) =>
      let p : UnitS3 × Completion.PositiveTime :=
        (a.1.val,⟨a.2.val,lt_trans (zero_lt_one : (0 : ℝ) < 1) (show (1 : ℝ) < a.2.val from a.2.property)⟩)
      (mfderiv Completion.ambientEndModel (𝓡 4) (ASDGeometry.openEndMap (d := disk) e) p
        (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : EndBase K e → UnitS3) a.1 v,s) : Model 4)
    (∀ (n : ℕ) (e : Bool) (a : NativeEndCylinder K e)
        (v u : TangentSpace (𝓡 3) a.1) (s r : ℝ),
      B n (c e a).val ![lift e a v s,lift e a u r] =
        -χ' a.2.val * (s * A n e a.2.val a.1 u - r * A n e a.2.val a.1 v)) →
    let six : V → V → V₂ := fun u v =>
      WithLp.toLp 2 ![u 0,u 1,u 2,v 0,v 1,v 2]
    let d := fun t => 1 - χ t
    let row := fun side n (x : ℝ × EndBase K side) =>
      (WithLp.toLp 2 (fun i : Fin 3 => β n (endRead side x)
        ![frame side (z side x) 0,frame side (z side x) i.succ]) : V)
    let value := fun side n (x : ℝ × EndBase K side) =>
      ∑ i, w side n i x.1 •
        valueRead (ASDGeometry.endKnot (K := K) side) ν (b side n i).val x.2
    let curl := fun side n (x : ℝ × EndBase K side) =>
      ∑ i, w side n i x.1 •
        (let T := jetRead (ASDGeometry.endKnot (K := K) side) ν hn (b side n i).val x.2
         (WithLp.toLp 2 ![T (1,2) - T (2,1), T (2,0) - T (0,2),
           T (0,1) - T (1,0)] : V))
    let f := fun e n (x : ℝ × EndBase K e) =>
      six (d x.1 • row e n x - (ASDGeometry.endTimeSign e * χ' x.1) • value e n x)
        (d x.1 • row e n x)
    let E := fun e n (x : ℝ × EndBase K e) => χ' x.1 • (row e n x - curl e n x)
    ∀ (n : ℕ) (side : Bool) (w₀ : NativeEndCylinder K side),
    let x := endTimeProduct K side w₀
    let q := (c side w₀).val
    let Y := frame side (c side w₀)
    u n q = f side n x →
    D n q = 2 * (d x.1 ^ 2 * ‖δ n q‖ ^ 2 + ‖E side n x‖ ^ 2) →
    (∀ j : Fin 4, δ n q j = W (readOne (β n) q) j) →
    let chartBound := fun (q : P) (Γ : F) (frame : Fin 4 → TangentSpace (𝓡 4) q)
        (u : EuclideanSpace ℝ (Fin 6)) (D : ℝ) =>
      let α := fun p => Complex.ofRealCLM.compContinuousAlternatingMap (Γ p)
      let c := chartAt (Model 4) q
      let t := extChartAt (𝓡 4) q
      let L : ∀ y : Model 4, Model 4 →L[ℝ] TangentSpace (𝓡 4) (t.symm y) :=
        fun y => mfderivWithin (𝓡 4) (𝓡 4) t.symm (Set.range (⇑(𝓡 4))) y
      let a₀ : Model 4 → Model 4 [⋀^Fin 2]→L[ℝ] ℂ :=
        fun y => (α (t.symm y)).compContinuousLinearMap (L y)
      let f := fun j => (mfderiv (𝓡 4) (𝓡 4) c q (frame j) : Model 4)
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
      u = six (d • A - (σ * ρ) • B₀) (d • A) ∧
      2 * (d ^ 2 * (∑ j : Fin 4, (W j) ^ 2) + ‖ρ • (A - C)‖ ^ 2) ≤ D) ∨
      (∃ (U : Set (Model 4)) (Z : (Model 4) → (Model 4) [⋀^Fin 2]→L[ℝ] ℂ)
        (A : V) (W : Fin 4 → ℝ),
      IsOpen U ∧ z ∈ U ∧ ContDiffOn ℝ ∞ Z U ∧ a₀ =ᶠ[𝓝 z] Z ∧
      (∀ i : Fin 3, Z z ![f 0,f i.succ] = (A i : ℂ)) ∧
      (∀ i : Fin 3,
        ![Z z ![f 2,f 3],Z z ![f 3,f 1],Z z ![f 1,f 2]] i = (A i : ℂ)) ∧
      (∀ j : Fin 4,
        ![extDeriv Z z ![e₀ 1,e₀ 2,e₀ 3],extDeriv Z z ![e₀ 0,e₀ 3,e₀ 2],
          extDeriv Z z ![e₀ 0,e₀ 1,e₀ 3],extDeriv Z z ![e₀ 0,e₀ 2,e₀ 1]] j = (W j : ℂ)) ∧
      u = six A A ∧
      2 * (∑ j : Fin 4, (W j) ^ 2) ≤ D)
    let read := fun (γ : F) =>
      (WithLp.toLp 2 (fun i : Fin 6 =>
        γ q ![Y (ASDGeometry.pairFirst i),Y (ASDGeometry.pairSecond i)]) : V₂)
    chartBound q (Γ n) Y (u n q) (D n q) ∧
    u n q = read (Γ n) ∧
    0 ≤ D n q ∧
    D n q ≤ 2 * ‖δ n q‖ ^ 2 + 2 * ‖E side n x‖ ^ 2 ∧
    ‖read (β n)‖ ^ 2 = 2 * ‖row side n x‖ ^ 2 ∧
    ‖u n q - d x.1 • read (β n)‖ ^ 2 = ‖χ' x.1 • value side n x‖ ^ 2 ∧
    (x.1 ≤ 5 / 4 → u n q = read (β n) ∧ D n q = 2 * ‖δ n q‖ ^ 2) ∧
    (7 / 4 ≤ x.1 → u n q = 0 ∧ D n q = 0) ∧
    (D n q = 0 ↔ E side n x = 0 ∧ (d x.1 = 0 ∨ δ n q = 0)) ∧
    let perm := Function.Involutive.toPerm ASDGeometry.complementaryPair
      (by intro i; fin_cases i <;> rfl)
    let J : V₂ ≃ₗᵢ[ℝ] V₂ := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ perm
    let space := d x.1 • row side n x
    let mixed := space - (ASDGeometry.endTimeSign side * χ' x.1) • value side n x
    inner ℝ (u n q) (J (u n q)) = 2 * inner ℝ mixed space ∧
    ‖u n q‖ ^ 2 = ‖mixed‖ ^ 2 + ‖space‖ ^ 2 ∧
    let t := extChartAt (𝓡 4) q
    let T : ∀ y : Model 4, Model 4 →L[ℝ] TangentSpace (𝓡 4) (t.symm y) :=
      fun y => mfderivWithin (𝓡 4) (𝓡 4) t.symm (Set.range (⇑(𝓡 4))) y
    let coord : F → Model 4 → Model 4 [⋀^Fin 2]→L[ℝ] ℂ :=
      fun (γ : F) (y : Model 4) =>
        (Complex.ofRealCLM.compContinuousAlternatingMap (γ (t.symm y))).compContinuousLinearMap (T y)
    ∀ (γ : F) (D' : ℝ),
      coord γ =ᶠ[𝓝 (chartAt (Model 4) q q)] coord (Γ n) →
      D n q ≤ D' → chartBound q γ Y (u n q) D' := by
  intro K disk ν omega S G P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  intro g μ R e hG c frame hf z endRead hn m b w hw χ χ'
    hχ hd hc hbox hlo hhi V V₁ V₂ V₃ F Dref tensor readOne W β B δ u D
    hsmooth hself H ℓ Γ A lift hB six d row value curl f E
    n side w₀ x q Y hu hD hδ chartBound read
  let k := ASDGeometry.endKnot (K := K) side
  let σ := ASDGeometry.endTimeSign side
  let t₀ := w₀.2.val
  let a := (WithLp.toLp 2 (fun i : Fin 3 => β n q ![Y 0,Y i.succ]) : V)
  let v := ∑ i, w side n i t₀ • valueRead k ν (b side n i).val w₀.1
  let r := ∑ i, w side n i t₀ •
    (let U := jetRead k ν hn (b side n i).val w₀.1
     (WithLp.toLp 2 ![U (1,2) - U (2,1), U (2,0) - U (0,2), U (0,1) - U (1,0)] : V))
  -- The row is dependent on the cylinder point, including its frame.
  -- Transport this whole evaluation before using either of its blocks.
  let sample := fun p : R side =>
    (WithLp.toLp 2 (fun i : Fin 3 =>
      β n p.val ![frame side p 0,frame side p i.succ]) : V)
  have hz : z side x = c side w₀ :=
    congrArg (c side) (endTimeCylinder_endTimeProduct w₀)
  have hrow : row side n x = a := congrArg sample hz
  have hcut : f side n x =
      six (d t₀ • a - (σ * χ' t₀) • v) (d t₀ • a) := by
    change six (d t₀ • row side n x - (σ * χ' t₀) • v) (d t₀ • row side n x) = _
    rw [hrow]
  have herr : E side n x = χ' t₀ • (a - r) := by
    change χ' t₀ • (row side n x - r) = _
    rw [hrow]
  have hdensity : D n q =
      2 * (d t₀ ^ 2 * ‖δ n q‖ ^ 2 + ‖χ' t₀ • (a - r)‖ ^ 2) := by
    rw [← herr]
    exact hD
  -- In particular, the derivative sign and both primitive evaluations
  -- come from the correction at this same sequence index.
  have hwedge (p : NativeEndCylinder K side)
      (v₁ v₂ : TangentSpace (𝓡 3) p.1) (s₁ s₂ : ℝ) :
      B n (c side p).val ![lift side p v₁ s₁,lift side p v₂ s₂] =
        -χ' p.2.val *
        (s₁ * A n side p.2.val p.1 v₂ - s₂ * A n side p.2.val p.1 v₁) :=
    hB n side p v₁ v₂ s₁ s₂
  obtain ⟨hchart,hread,_,hnonneg,hupper,hpair,hnorm,henergy,hdiff,hlow,hhigh,hchange⟩ :=
    corrected_end_forms_supply_the_pointwise_metric_chart_estimate
      S hG χ χ' hχ hd hc hbox hlo hhi side (c side) (frame side) (hf side)
      w₀ hn (m side n) (b side n) (w side n) (hw side n)
      (B n) hwedge (β n) (hsmooth n) (hself n q)
      (δ n q) hδ (u n q) (D n q) (hu.trans hcut) hdensity
  refine ⟨?_,hread,hnonneg,?_,?_,hdiff,hlow,hhigh,?_,?_⟩
  · obtain ⟨E₀,hgram,hlocal⟩ := hchart
    exact ⟨E₀,hgram,Or.inl hlocal⟩
  · rw [herr]
    exact hupper
  · rw [hrow]
    exact hnorm
  · exact density_vanishes (d x.1) (δ n q) (E side n x) (D n q) hD
  · intro perm J space mixed
    have hspace : space = d t₀ • a :=
      congrArg (fun p : V => d t₀ • p) hrow
    have hmixed : mixed = d t₀ • a - (σ * χ' t₀) • v :=
      congrArg (fun p : V => p - (σ * χ' t₀) • v) hspace
    have hpair' : inner ℝ (u n q) (J (u n q)) = 2 * inner ℝ mixed space := by
      rw [hmixed,hspace]
      exact hpair
    have henergy' : ‖u n q‖ ^ 2 = ‖mixed‖ ^ 2 + ‖space‖ ^ 2 := by
      rw [hmixed,hspace]
      exact henergy
    refine ⟨hpair',henergy',?_⟩
    intro t T coord γ D' hgerm hle
    obtain ⟨E₀,hgram,hlocal⟩ :=
      hchange (coord γ) Y D' hgerm (fun _ => rfl) hle
    exact ⟨E₀,hgram,Or.inl hlocal⟩

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : MeasurableSpace P := borel P
    let g := S.metricData.metric
    let μ := S.measure
    let R := nativeEndRegion G
    let e := fun q (i : Fin 4) => CovariantSobolev.metricFrame g q i
    S.GeometryConditions →
    ∀ (c : ∀ side : Bool, NativeEndCylinder K side ≃ₜ ↥(R side))
      (frame : ∀ (side : Bool) (q : R side), Fin 4 → TangentSpace (𝓡 4) q.val),
    (∀ side, SameSignedEndFrame S side (c side) (frame side)) →
    let z := fun side (x : ℝ × EndBase K side) => c side (endTimeCylinder K side x)
    let endRead := fun side x => (z side x).val
    ∀ (hn : (ν : ℝ) ≠ 0) (m : Bool → ℕ → ℕ)
      (b : ∀ side n, Fin (m side n) → Core (ASDGeometry.endKnot (K := K) side) ν hn)
      (w : ∀ side n, Fin (m side n) → ℝ → ℝ),
    (∀ side n i, ContDiff ℝ ∞ (w side n i)) →
    ∀ (χ χ' : ℝ → ℝ),
    ContDiff ℝ ∞ χ → (∀ t, HasDerivAt χ (χ' t) t) → Continuous χ' →
    (∀ t, χ t ∈ Icc (0 : ℝ) 1) →
    (∀ t ≤ (5 : ℝ) / 4, χ t = 0 ∧ χ' t = 0) →
    (∀ t ≥ (7 : ℝ) / 4, χ t = 1 ∧ χ' t = 0) →
    let V := EuclideanSpace ℝ (Fin 3)
    let V₁ := EuclideanSpace ℝ (Fin 4)
    let V₂ := EuclideanSpace ℝ (Fin 6)
    let V₃ := EuclideanSpace ℝ (Fin 4 × Fin 4 × Fin 4)
    let F := ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ
    let Dref := trivialNativeCovariantDerivative (M := P) (𝓡 4) ℝ
    let tensor := fun (α : F) (q : P) => (α q).toContinuousMultilinearMap
    let readOne := fun (α : F) (q : P) =>
      (WithLp.toLp 2 (fun i : Fin 4 × Fin 4 × Fin 4 =>
        CovariantSobolev.jetAt ℝ g Dref (tensor α) 1 q
          ![e q i.1,e q i.2.1,e q i.2.2]) : V₃)
    let W := fun (v : V₃) (i : Fin 4) =>
      let a := (![1,0,0,0] : Fin 4 → Fin 4) i
      let b := (![2,3,1,2] : Fin 4 → Fin 4) i
      let k := (![3,2,3,1] : Fin 4 → Fin 4) i
      v (a,b,k) + v (b,k,a) + v (k,a,b)
    ∀ (β B : ℕ → F) (δ : ℕ → Lp V₁ 2 μ)
      (u : ℕ → P → V₂) (D : ℕ → P → ℝ),
    (∀ n, CovariantSobolev.SmoothTensor ℝ (tensor (β n))) →
    (∀ n q, ASDGeometry.hodgeAt G g q (β n q) = β n q) →
    let H := actualCompletedHeight disk
    let ℓ := fun y : Completion.Ambient disk => 1 - χ (H y)
    let Γ := fun (n : ℕ) (q : P) => ℓ q.val • β n q + B n q
    let A := fun (n : ℕ) (e : Bool) (t : ℝ) (q : EndBase K e) =>
      ∑ i, w e n i t • (b e n i).val q
    let lift := fun (e : Bool) (a : NativeEndCylinder K e)
        (v : TangentSpace (𝓡 3) a.1) (s : ℝ) =>
      let p : UnitS3 × Completion.PositiveTime :=
        (a.1.val,⟨a.2.val,lt_trans (zero_lt_one : (0 : ℝ) < 1) (show (1 : ℝ) < a.2.val from a.2.property)⟩)
      (mfderiv Completion.ambientEndModel (𝓡 4) (ASDGeometry.openEndMap (d := disk) e) p
        (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : EndBase K e → UnitS3) a.1 v,s) : Model 4)
    (∀ (n : ℕ) (e : Bool) (a : NativeEndCylinder K e)
        (v u : TangentSpace (𝓡 3) a.1) (s r : ℝ),
      B n (c e a).val ![lift e a v s,lift e a u r] =
        -χ' a.2.val * (s * A n e a.2.val a.1 u - r * A n e a.2.val a.1 v)) →
    let six : V → V → V₂ := fun u v =>
      WithLp.toLp 2 ![u 0,u 1,u 2,v 0,v 1,v 2]
    let d := fun t => 1 - χ t
    let row := fun side n (x : ℝ × EndBase K side) =>
      (WithLp.toLp 2 (fun i : Fin 3 => β n (endRead side x)
        ![frame side (z side x) 0,frame side (z side x) i.succ]) : V)
    let value := fun side n (x : ℝ × EndBase K side) =>
      ∑ i, w side n i x.1 •
        valueRead (ASDGeometry.endKnot (K := K) side) ν (b side n i).val x.2
    let curl := fun side n (x : ℝ × EndBase K side) =>
      ∑ i, w side n i x.1 •
        (let T := jetRead (ASDGeometry.endKnot (K := K) side) ν hn (b side n i).val x.2
         (WithLp.toLp 2 ![T (1,2) - T (2,1), T (2,0) - T (0,2),
           T (0,1) - T (1,0)] : V))
    let f := fun e n (x : ℝ × EndBase K e) =>
      six (d x.1 • row e n x - (ASDGeometry.endTimeSign e * χ' x.1) • value e n x)
        (d x.1 • row e n x)
    let E := fun e n (x : ℝ × EndBase K e) => χ' x.1 • (row e n x - curl e n x)
    ∀ (n : ℕ) (side : Bool) (w₀ : NativeEndCylinder K side),
    let x := endTimeProduct K side w₀
    let q := (c side w₀).val
    let Y := frame side (c side w₀)
    u n q = f side n x →
    D n q = 2 * (d x.1 ^ 2 * ‖δ n q‖ ^ 2 + ‖E side n x‖ ^ 2) →
    (∀ j : Fin 4, δ n q j = W (readOne (β n) q) j) →
    let chartBound := fun (q : P) (Γ : F) (frame : Fin 4 → TangentSpace (𝓡 4) q)
        (u : EuclideanSpace ℝ (Fin 6)) (D : ℝ) =>
      let α := fun p => Complex.ofRealCLM.compContinuousAlternatingMap (Γ p)
      let c := chartAt (Model 4) q
      let t := extChartAt (𝓡 4) q
      let L : ∀ y : Model 4, Model 4 →L[ℝ] TangentSpace (𝓡 4) (t.symm y) :=
        fun y => mfderivWithin (𝓡 4) (𝓡 4) t.symm (Set.range (⇑(𝓡 4))) y
      let a₀ : Model 4 → Model 4 [⋀^Fin 2]→L[ℝ] ℂ :=
        fun y => (α (t.symm y)).compContinuousLinearMap (L y)
      let f := fun j => (mfderiv (𝓡 4) (𝓡 4) c q (frame j) : Model 4)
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
      u = six (d • A - (σ * ρ) • B₀) (d • A) ∧
      2 * (d ^ 2 * (∑ j : Fin 4, (W j) ^ 2) + ‖ρ • (A - C)‖ ^ 2) ≤ D) ∨
      (∃ (U : Set (Model 4)) (Z : (Model 4) → (Model 4) [⋀^Fin 2]→L[ℝ] ℂ)
        (A : V) (W : Fin 4 → ℝ),
      IsOpen U ∧ z ∈ U ∧ ContDiffOn ℝ ∞ Z U ∧ a₀ =ᶠ[𝓝 z] Z ∧
      (∀ i : Fin 3, Z z ![f 0,f i.succ] = (A i : ℂ)) ∧
      (∀ i : Fin 3,
        ![Z z ![f 2,f 3],Z z ![f 3,f 1],Z z ![f 1,f 2]] i = (A i : ℂ)) ∧
      (∀ j : Fin 4,
        ![extDeriv Z z ![e₀ 1,e₀ 2,e₀ 3],extDeriv Z z ![e₀ 0,e₀ 3,e₀ 2],
          extDeriv Z z ![e₀ 0,e₀ 1,e₀ 3],extDeriv Z z ![e₀ 0,e₀ 2,e₀ 1]] j = (W j : ℂ)) ∧
      u = six A A ∧
      2 * (∑ j : Fin 4, (W j) ^ 2) ≤ D)
    let read := fun (γ : F) =>
      (WithLp.toLp 2 (fun i : Fin 6 =>
        γ q ![Y (ASDGeometry.pairFirst i),Y (ASDGeometry.pairSecond i)]) : V₂)
    chartBound q (Γ n) Y (u n q) (D n q) ∧
    u n q = read (Γ n) ∧
    0 ≤ D n q ∧
    D n q ≤ 2 * ‖δ n q‖ ^ 2 + 2 * ‖E side n x‖ ^ 2 ∧
    ‖read (β n)‖ ^ 2 = 2 * ‖row side n x‖ ^ 2 ∧
    ‖u n q - d x.1 • read (β n)‖ ^ 2 = ‖χ' x.1 • value side n x‖ ^ 2 ∧
    (x.1 ≤ 5 / 4 → u n q = read (β n) ∧ D n q = 2 * ‖δ n q‖ ^ 2) ∧
    (7 / 4 ≤ x.1 → u n q = 0 ∧ D n q = 0) ∧
    (D n q = 0 ↔ E side n x = 0 ∧ (d x.1 = 0 ∨ δ n q = 0)) ∧
    let perm := Function.Involutive.toPerm ASDGeometry.complementaryPair
      (by intro i; fin_cases i <;> rfl)
    let J : V₂ ≃ₗᵢ[ℝ] V₂ := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ perm
    let space := d x.1 • row side n x
    let mixed := space - (ASDGeometry.endTimeSign side * χ' x.1) • value side n x
    inner ℝ (u n q) (J (u n q)) = 2 * inner ℝ mixed space ∧
    ‖u n q‖ ^ 2 = ‖mixed‖ ^ 2 + ‖space‖ ^ 2 ∧
    let t := extChartAt (𝓡 4) q
    let T : ∀ y : Model 4, Model 4 →L[ℝ] TangentSpace (𝓡 4) (t.symm y) :=
      fun y => mfderivWithin (𝓡 4) (𝓡 4) t.symm (Set.range (⇑(𝓡 4))) y
    let coord : F → Model 4 → Model 4 [⋀^Fin 2]→L[ℝ] ℂ :=
      fun (γ : F) (y : Model 4) =>
        (Complex.ofRealCLM.compContinuousAlternatingMap (γ (t.symm y))).compContinuousLinearMap (T y)
    ∀ (γ : F) (D' : ℝ),
      coord γ =ᶠ[𝓝 (chartAt (Model 4) q q)] coord (Γ n) →
      D n q ≤ D' → chartBound q γ Y (u n q) D' := finite_end_corrections_give_the_actual_local_chart_cut_bound.{u}

end KnotHolonomy.ProofExecution20261113.OriginalFiniteEndCorrectionsGiveTheActualLocalChartCutBound
