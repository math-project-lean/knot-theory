import KnotHolonomy.ProofExecution20261113.OriginalTheSameObservedSharpBodyHasItsUniformInteriorDerivativeUnderOnePreassignedGeometricColumn

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle Module Matrix
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open OriginalNativeCompactInteriorHolonomyEnergy B2853PhysicalInteriorBudget
open B2853NativeDeterminantFrame B2853ActualPhysicalSelfDualAtom
open scoped _root_.Topology ContDiff Manifold Bundle BigOperators NNReal ENNReal Pointwise InnerProductSpace Matrix Matrix.Norms.Elementwise
set_option maxRecDepth 8192
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 350000
set_option backward.isDefEq.respectTransparency false
open OriginalFullPerturbedBodyHasItsActualEnergyControl
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open KnotHolonomy.Dots.Development.BoundaryTransport
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
open OriginalAUniformlyBoundedMovingObservationPreservesTheDividedSeriesAtAlmostEveryPoint
set_option maxRecDepth 34000
set_option maxHeartbeats 37000000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 1000000
open OriginalTheSameDividedColumnSeriesPreservesBothHolderStepsAndTheActualPointwiseLimit

open KnotHolonomy.FullContracts20261013.CobordismPerturbations (coreConnection)
open OriginalBufferedLimitsAcrossTheSupportGiveOneHolderColumnBeforeAllTheActualGauges OriginalOneFurtherColumnControlsTheActualSharpBodySumAndItsHolderDerivativeAfterAllPointwiseObservations
set_option maxHeartbeats 261000000
set_option maxRecDepth 80000
set_option synthInstance.maxHeartbeats 3000000
open OriginalTheSameObservedSharpBodyHasItsUniformInteriorDerivativeUnderOnePreassignedGeometricColumn
open scoped Classical
set_option maxHeartbeats 329000000
set_option maxRecDepth 102000
set_option synthInstance.maxHeartbeats 3520000

namespace KnotHolonomy.ProofExecution20261113.OriginalUniformNeighborhoodsForSequencesOfAllowedPhysicalAtomsSupplyTheSingleSharpBodyColumn

universe u

-- One index simultaneously shrinks the radius and increases the bound.
private theorem simultaneous_scale (r L : ℝ) (hr : 0 < r) :
    ∃ n : ℕ, 1 / ((n : ℝ) + 1) ≤ r ∧ L ≤ (n : ℝ) + 1 := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max (1 / r) L)
  have hstep : (n : ℝ) ≤ (n : ℝ) + 1 :=
    le_add_of_nonneg_right zero_le_one
  have hmax : max (1 / r) L ≤ (n : ℝ) + 1 :=
    hn.le.trans hstep
  have hinv : 1 / r ≤ (n : ℝ) + 1 :=
    (le_max_left _ _).trans hmax
  have hnpos : 0 < (n : ℝ) + 1 :=
    add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one
  refine ⟨n, (div_le_iff₀ hnpos).mpr ?_, (le_max_right _ _).trans hmax⟩
  calc
    (1 : ℝ) ≤ ((n : ℝ) + 1) * r := (div_le_iff₀ hr).mp hinv
    _ = r * ((n : ℝ) + 1) := mul_comm _ _

-- This argument also covers an empty allowed class. An element of the
-- class is selected only after failure at a particular scale is known.
private theorem uniform_pair_of_sequence_pairs
    {α : Type} (allowed : α → Prop) (good : ℝ → ℝ → α → Prop)
    (hrestrict : ∀ r L s M : ℝ, s ≤ r → L ≤ M →
      ∀ Y, good r L Y → good s M Y)
    (hsequence : ∀ Y : ℕ → α, (∀ n, allowed (Y n)) →
      ∃ r L : ℝ, 0 < r ∧ 0 < L ∧ ∀ n, good r L (Y n)) :
    ∃ r L : ℝ, 0 < r ∧ 0 < L ∧ ∀ Y, allowed Y → good r L Y := by
  by_contra hfailure
  have hbad (n : ℕ) :
      ∃ Y, allowed Y ∧ ¬ good (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1) Y := by
    by_contra hnone
    have hn : 0 < (n : ℝ) + 1 :=
      add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one
    apply hfailure
    refine ⟨1 / ((n : ℝ) + 1), (n : ℝ) + 1, one_div_pos.mpr hn, hn, ?_⟩
    intro Y hY
    by_contra hnot
    exact hnone ⟨Y, hY, hnot⟩
  choose Y hallowed hnot using hbad
  obtain ⟨r, L, hr, _, hall⟩ := hsequence Y hallowed
  obtain ⟨n, hs, hM⟩ := simultaneous_scale r L hr
  exact hnot n (hrestrict r L _ _ hs hM (Y n) (hall n))

-- Keep the same limiting function, including its ambient Fréchet
-- derivative. No extension across the smaller ball is needed.
private theorem restrict_observed_limit
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (x : E) (p : ℝ) (nextStep : Prop) :
    let control := fun (W : Set E) (L : ℝ) (f : E → F) =>
      (∀ y ∈ W, ‖f y‖ ≤ L) ∧
      (∀ y ∈ W, ∀ z ∈ W, ‖f y - f z‖ ≤ L * dist y z ^ p) ∧
      (nextStep →
        (∀ y ∈ W, HasFDerivAt f (fderiv ℝ f y) y ∧ ‖fderiv ℝ f y‖ ≤ L) ∧
        ∀ y ∈ W, ∀ z ∈ W, ‖fderiv ℝ f y - fderiv ℝ f z‖ ≤ L * dist y z ^ p)
    let good := fun (r L : ℝ) (Y : ℕ → E → F) =>
      ∃ f : E → F,
        (∀ y ∈ Metric.ball x r, Tendsto (fun m => Y m y) atTop (𝓝 (f y))) ∧
        control (Metric.ball x r) L f
    ∀ r L s M : ℝ, s ≤ r → L ≤ M → ∀ Y, good r L Y → good s M Y := by
  intro control good r L s M hs hM Y hgood
  obtain ⟨f, ht, hv, hinc, hderiv⟩ := hgood
  have hsub : Metric.ball x s ⊆ Metric.ball x r :=
    Metric.ball_subset_ball hs
  have hscale (y z : E) :
      L * dist y z ^ p ≤ M * dist y z ^ p :=
    mul_le_mul_of_nonneg_right hM (Real.rpow_nonneg dist_nonneg _)
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · intro y hy
    exact ht y (hsub hy)
  · intro y hy
    exact (hv y (hsub hy)).trans hM
  · intro y hy z hz
    exact (hinc y (hsub hy) z (hsub hz)).trans (hscale y z)
  · intro hstep
    obtain ⟨hD, hDinc⟩ := hderiv hstep
    constructor
    · intro y hy
      obtain ⟨hd, hnorm⟩ := hD y (hsub hy)
      exact ⟨hd, hnorm.trans hM⟩
    · intro y hy z hz
      exact (hDinc y (hsub hy) z (hsub hz)).trans (hscale y z)

-- The budget is fixed for every atom before any table is supplied.
private theorem choose_observation_budget
    {E F : Type} [NormedAddCommGroup F]
    (K : Set E) (allowed : ℕ → (ℕ → E → F) → Prop)
    (hbound : ∀ i, ∃ B : ℝ, 0 < B ∧
      ∀ Y, allowed i Y → ∀ m, ∀ x ∈ K, ‖Y m x‖ ≤ B) :
    ∃ budget : ℕ → ℝ≥0, ∀ i Y, allowed i Y →
      ∀ m, ∀ x ∈ K, ‖Y m x‖ ≤ (budget i : ℝ) := by
  choose B hpos hB using hbound
  let budget : ℕ → ℝ≥0 := fun i => ⟨B i, (hpos i).le⟩
  refine ⟨budget, ?_⟩
  intro i Y hY m x hx
  exact hB i Y hY m x hx

theorem a_common_local_bound_for_each_allowed_sequence_suffices_before_choosing_the_sharp_body_table :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI : MeasurableSpace (NativeP S) := borel _
    ∀ (Z : ℕ → Atom S)
      {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
      (K : Set E) (support : ℕ → Set E)
      (p : ℝ) (nextStep : Prop) (allowed : ℕ → (ℕ → E → F) → Prop),
    IsCompact K → 0 < p → p ≤ 1 →
    let control := fun (W : Set E) (p : ℝ) (nextStep : Prop) (L : ℝ) (f : E → F) =>
      (∀ x ∈ W, ‖f x‖ ≤ L) ∧
      (∀ x ∈ W, ∀ y ∈ W, ‖f x - f y‖ ≤ L * dist x y ^ p) ∧
      (nextStep →
        (∀ x ∈ W, HasFDerivAt f (fderiv ℝ f x) x ∧ ‖fderiv ℝ f x‖ ≤ L) ∧
        ∀ x ∈ W, ∀ y ∈ W, ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ L * dist x y ^ p)
    (∀ i, ∃ B : ℝ, 0 < B ∧ ∀ Y, allowed i Y → ∀ m, ∀ x ∈ K, ‖Y m x‖ ≤ B) →
    (∀ i, ∀ x ∈ K, x ∉ support i →
      ∃ r : ℝ, 0 < r ∧ ∀ Y, allowed i Y → ∀ y ∈ Metric.ball x r, ∀ m, Y m y = 0) →
    (∀ i, ∀ x ∈ K ∩ support i, ∀ Y : ℕ → ℕ → E → F,
      (∀ n, allowed i (Y n)) →
      ∃ r L : ℝ, 0 < r ∧ 0 < L ∧
        ∀ n, ∃ f : E → F,
          (∀ y ∈ Metric.ball x r, Tendsto (fun m => Y n m y) atTop (𝓝 (f y))) ∧
          control (Metric.ball x r) p nextStep L f) →
    ∃ R : ℕ → ℝ≥0,
    ∀ (value : ℕ → ℝ≥0) (further : ℕ → ℕ → ℝ≥0)
      (B : ℕ → ℝ≥0) (Ω : ActualCore S → Coefficients → PhysicalBodyRead S),
      sharpBodyTable S Z value further B Ω →
      (∃ j₀ : ℕ, ∀ i, R i ≤ further i j₀) →
      ∀ b : Coefficients, ∃ C : ℝ, 0 < C ∧
      ∀ w : ℕ → ℕ → ActualCore S,
        ∃ (A : ℕ → ℕ → ASDConfiguration.SmoothSU2Connection S.bundle)
          (T : ℕ → ℕ → ℕ → ASDClosedGraph.TwoForm S.bundle),
        (∀ n m, (A n m).val.val = coreConnection S (w n m)) ∧
        (∀ n m i, fixedPhysicalAtomRead S (Z i) (A n m) (T n m i)) ∧
        (∀ n m i q, q ∉ tsupport (Z i).ζ → T n m i q = 0) ∧
        ∀ (q : E → NativeP S) (J : ℕ → ℕ → E → ActualReadVector →L[ℝ] F),
          let Y := fun n i m x => J n m x (readOriginalFullCurvature S (T n m i) (q x))
          (∀ n i, allowed i (Y n i)) →
          let c := fixedDivisor value (withActualGeometricValue B further)
          let f := fun n i x => limUnder atTop (fun m => Y n i m x)
          let L := fun n x => ∑' i, (b i / c i) • f n i x
          (∀ n i, ∀ x ∈ K, Tendsto (fun m => Y n i m x) atTop (𝓝 (f n i x))) ∧
          (∀ n, control (interior K) p nextStep C (L n)) ∧
          ∀ᵐ a ∂S.measure, ∀ x ∈ K, q x = a → ∀ n,
            Tendsto (fun m => J n m x (Ω (w n m) b a)) atTop (𝓝 (L n x)) := by
  intro Knot disk ν omega S
  let := S.completion.ambientCharts
  let := S.completion.ambientManifold
  let : MeasurableSpace (NativeP S) := borel _
  intro Z E F _ _ _ _ _ K support p nextStep allowed hK hp hp1
    control hbound hoff hseq
  obtain ⟨budget, hbudget⟩ := choose_observation_budget K allowed hbound
  let staged : ℕ → ℝ → Prop → (ℕ → E → F) → Prop :=
    fun i p' d' Y => p' = p ∧ d' = nextStep ∧ allowed i Y
  have hzero (i : ℕ) (x : E) (hx : x ∈ K) (hout : x ∉ support i) :
      ∃ r : ℝ, 0 < r ∧
        ∀ (p' : ℝ) (d' : Prop) (Y : ℕ → E → F), staged i p' d' Y →
          ∀ y ∈ Metric.ball x r, ∀ m, Y m y = 0 := by
    obtain ⟨r, hr, hvanish⟩ := hoff i x hx hout
    refine ⟨r, hr, ?_⟩
    intro p' d' Y hY
    exact hvanish Y hY.2.2
  have hpatch (i : ℕ) (x : E) (hx : x ∈ K ∩ support i) :
      ∃ r L : ℝ, 0 < r ∧ 0 < L ∧
        ∀ p' : ℝ, 0 < p' → p' ≤ 1 → ∀ (d' : Prop) (Y : ℕ → E → F),
          staged i p' d' Y →
          ∃ f : E → F,
            (∀ y ∈ Metric.ball x r, Tendsto (fun m => Y m y) atTop (𝓝 (f y))) ∧
            control (Metric.ball x r) p' d' L f := by
    let good := fun (r L : ℝ) (Y : ℕ → E → F) =>
      ∃ f : E → F,
        (∀ y ∈ Metric.ball x r, Tendsto (fun m => Y m y) atTop (𝓝 (f y))) ∧
        control (Metric.ball x r) p nextStep L f
    have hrestrict : ∀ r L s M : ℝ, s ≤ r → L ≤ M →
        ∀ Y, good r L Y → good s M Y :=
      restrict_observed_limit (F := F) x p nextStep
    obtain ⟨r, L, hr, hL, hall⟩ :=
      uniform_pair_of_sequence_pairs (allowed i) good hrestrict (hseq i x hx)
    refine ⟨r, L, hr, hL, ?_⟩
    intro p' _ _ d' Y hY
    obtain ⟨heq, hstep, ha⟩ := hY
    subst p'
    subst d'
    exact hall Y ha
  -- The class passed to the parent has only one permitted stage.
  obtain ⟨R, _, htable⟩ :=
    the_buffered_limits_from_the_actual_physical_atoms_give_one_differentiable_representative_for_the_fixed_body
      S Z K support budget staged hK hzero hpatch
  refine ⟨R, ?_⟩
  intro value further B Ω hsharp hslot b
  obtain ⟨C, hC, hrows⟩ := htable value further B Ω hsharp hslot b
  refine ⟨C, hC, ?_⟩
  intro w
  obtain ⟨A, T, hA, hT, hsupp, hread⟩ := hrows w
  refine ⟨A, T, hA, hT, hsupp, ?_⟩
  intro q J Y hallowed
  have hstage (n i : ℕ) : staged i p nextStep (Y n i) :=
    ⟨rfl, rfl, hallowed n i⟩
  have hnorm (n i m : ℕ) (x : E) (hx : x ∈ K) :
      ‖Y n i m x‖ ≤ (budget i : ℝ) :=
    hbudget i (Y n i) (hallowed n i) m x hx
  exact hread p hp hp1 nextStep q J hstage hnorm

end KnotHolonomy.ProofExecution20261113.OriginalUniformNeighborhoodsForSequencesOfAllowedPhysicalAtomsSupplyTheSingleSharpBodyColumn
