import KnotHolonomy.ProofExecution20261113.OriginalUniformCoulombRowsTransferAlongTheSameActualAffineChange
import KnotHolonomy.ProofExecution20261113.OriginalRelativeGaugeFirstRowsConvergeOnTheSameActualWindow
import KnotHolonomy.ProofExecution20261113.OriginalCoulombOverlapHasItsActualRelativeGauge
import KnotHolonomy.ProofExecution20261113.OriginalRelativeCoulombOverlapKeepsItsActualLimit
import KnotHolonomy.ProofExecution20261113.OriginalCoulombOverlapWindowsShareTheirActualSubsequence
import KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory Matrix
open scoped _root_.Topology ContDiff NNReal ENNReal BigOperators Matrix Matrix.Norms.Elementwise Pointwise
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 Ball V)
open OriginalCoulombOverlapHasItsActualRelativeGauge
open OriginalSmoothDilationGaugeHasItsActualUniformMatrixJets (direction)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (matrixRead)
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 900000
set_option maxHeartbeats 15000000
open OriginalUnitBallSecondWeakJetsHaveTheirActualSymmetry (μ)
open OriginalH1GaugeHasItsActualWeakSecondJet (GaugeSecondJet weakMatrixSecond)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 20000000
open scoped BoundedContinuousFunction
open OriginalRelativeCoulombOverlapKeepsItsActualLimit
open OriginalCoulombOverlapWindowsShareTheirActualSubsequence
open OriginalGoodBallCoulombHasItsSameHolderFields (WholeWeakRow)
open OriginalUniformCoulombRowsTransferAlongTheSameActualAffineChange
open OriginalRelativeGaugeFirstRowsConvergeOnTheSameActualWindow

namespace KnotHolonomy.ProofExecution20261113.OriginalUniformAffineFieldsControlTheirActualRelativeGaugeAndOrderedLimit

-- A uniform bound on the closure is available before passing to any
-- subsequence or choosing the smaller test window.
private theorem source_rows_are_bounded
    {J : Set E4} (u : ℕ → Fin 4 → J →ᵇ V) (p : Fin 4 → J →ᵇ V)
    (h : ∀ i, Tendsto (fun n => u n i) atTop (𝓝 (p i))) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ n i (x : J), ‖u n i x‖ ≤ A := by
  have hrow (i : Fin 4) : ∃ c : ℝ, ∀ n, ‖u n i‖ ≤ c := by
    obtain ⟨c, hc⟩ := (h i).norm.bddAbove_range
    exact ⟨c, fun n => hc ⟨n,rfl⟩⟩
  choose c hc using hrow
  obtain ⟨A, hA⟩ := Finite.bddAbove_range c
  have hn (n : ℕ) (i : Fin 4) : ‖u n i‖ ≤ A :=
    (hc i n).trans (hA ⟨i,rfl⟩)
  refine ⟨A, (norm_nonneg _).trans (hn 0 0), ?_⟩
  intro n i x
  exact ((u n i).norm_coe_le_norm x).trans (hn n i)

private theorem source_bound_on_open_overlap
    {O : Set E4} (ho : IsOpen O) (hb : O ⊆ Ball)
    (a : ℕ → Fin 4 → E4 → V)
    (u : ℕ → Fin 4 → (closure O) →ᵇ V)
    (heq : ∀ n i, ∀ᵐ x ∂(volume : Measure E4).restrict (closure O),
      ∀ hx : x ∈ closure O, u n i ⟨x,hx⟩ = a n i x)
    (A : ℝ) (hu : ∀ n i (x : closure O), ‖u n i x‖ ≤ A) :
    ∀ n i, MemLp (a n i) ⊤ ((volume : Measure E4).restrict O) ∧
      ∀ᵐ x ∂(volume : Measure E4).restrict O, ‖a n i x‖ ≤ A := by
  classical
  let ν := (volume : Measure E4).restrict O
  have hbounded : Bornology.IsBounded O :=
    (show Bornology.IsBounded Ball from Metric.isBounded_ball).subset hb
  have hc : IsCompact (closure O) := hbounded.isCompact_closure
  have hvol : (volume : Measure E4) O < ⊤ :=
    (measure_mono subset_closure).trans_lt hc.measure_lt_top
  let : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr hvol.ne
  have hν : ν ≤ (volume : Measure E4).restrict (closure O) :=
    Measure.restrict_mono subset_closure le_rfl
  intro n i
  have hlocal : ∀ᵐ x ∂ν, ∀ hx : x ∈ closure O, u n i ⟨x,hx⟩ = a n i x :=
    ae_mono hν (heq n i)
  let g (x : E4) : V :=
    if hx : x ∈ closure O then u n i ⟨x,hx⟩ else 0
  have hg : ContinuousOn g (closure O) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have hr : (closure O).domRestrict g = ⇑(u n i) := by
      funext x
      change g x = _
      unfold g
      rw [dite_eq_left x.property]
    rw [hr]
    exact (u n i).continuous
  have hm : AEStronglyMeasurable g ν :=
    (hg.mono subset_closure).aestronglyMeasurable ho.measurableSet
  have he : g =ᵐ[ν] a n i := by
    filter_upwards [ae_restrict_mem ho.measurableSet, hlocal] with x hx h
    have hj : x ∈ closure O := subset_closure hx
    unfold g
    rw [dite_eq_left hj]
    exact h hj
  have ha : ∀ᵐ x ∂ν, ‖a n i x‖ ≤ A := by
    filter_upwards [ae_restrict_mem ho.measurableSet, hlocal] with x hx h
    have hj : x ∈ closure O := subset_closure hx
    rw [← h hj]
    exact hu n i ⟨x,hj⟩
  exact ⟨MemLp.of_bound (hm.congr he) A ha, ha⟩

-- Both families have to be evaluated at the same inclusion of K into J.
-- In particular it is the same continuous precomposition for the limit.
private theorem restrict_rows_to_smaller_window
    {K J : Set E4} (hKJ : K ⊆ J)
    (u : ℕ → Fin 4 → J →ᵇ V) (p : Fin 4 → J →ᵇ V)
    (h : ∀ i, Tendsto (fun n => u n i) atTop (𝓝 (p i))) :
    ∃ (U : ℕ → Fin 4 → K →ᵇ V) (P : Fin 4 → K →ᵇ V),
      (∀ n i (x : K), U n i x = u n i ⟨x,hKJ x.property⟩) ∧
      (∀ i (x : K), P i x = p i ⟨x,hKJ x.property⟩) ∧
      ∀ i, Tendsto (fun n => U n i) atTop (𝓝 (P i)) := by
  let X : ContinuousMap K J :=
    ⟨fun x => ⟨x,hKJ x.property⟩,
      continuous_subtype_val.subtype_mk (fun x => hKJ x.property)⟩
  let T (f : J →ᵇ V) := f.compContinuous X
  have hT : Continuous T := BoundedContinuousFunction.continuous_compContinuous X
  refine ⟨fun n i => T (u n i), fun i => T (p i), ?_, ?_, ?_⟩
  · intro n i x
    rfl
  · intro i x
    rfl
  · intro i
    exact (hT.tendsto (p i)).comp (h i)

private theorem combine_bounds_for_the_relative_equation
    (ν : Measure E4) (a y : ℕ → Fin 4 → E4 → V)
    (A B : ℝ)
    (ha : ∀ n i, MemLp (a n i) ⊤ ν ∧ ∀ᵐ x ∂ν, ‖a n i x‖ ≤ A)
    (hy : ∀ n i, MemLp (y n i) ⊤ ν ∧ ∀ᵐ x ∂ν, ‖y n i x‖ ≤ B) :
    ∀ n, ∀ᵐ x ∂ν, ∀ i, ‖a n i x‖ ≤ max A B ∧ ‖y n i x‖ ≤ max A B := by
  intro n
  apply ae_all_iff.mpr
  intro i
  filter_upwards [(ha n i).2, (hy n i).2] with x hx hz
  exact ⟨hx.trans (le_max_left _ _), hz.trans (le_max_right _ _)⟩


theorem the_same_uniform_affine_field_limits_identify_every_ordered_relative_gauge_limit_on_a_smaller_window :
  ∀ (F : OpenPartialHomeomorph E4 E4) (O : Set E4)
    (τ : E4 → V ≃ₗᵢ[ℝ] V) (r : Fin 4 → E4 → V) (b : ℕ → Fin 4 → E4 → V),
    let J := closure O
    let D := F '' J
    let ν := (volume : Measure E4).restrict O
    let P := fun (i j : Fin 4) (x : E4) =>
      (fderiv ℝ (fun z => F z) x (S4StereographicMetric.basis i)).ofLp j
    let y := fun (n : ℕ) (i : Fin 4) (x : E4) =>
      τ x (∑ j : Fin 4, P i j x • b n j (F x)) + r i x
    ContDiffOn ℝ ∞ F F.source → ContDiffOn ℝ ∞ F.symm F.target →
    IsOpen O → O ⊆ Ball → J ⊆ F.source →
    ContinuousOn (fun x => (τ x).toContinuousLinearEquiv.toContinuousLinearMap) J →
    (∀ i, ContinuousOn (r i) J) →
    ∀ (v : ℕ → Fin 4 → (D →ᵇ V)) (q : Fin 4 → (D →ᵇ V)),
      (∀ n j, ∀ᵐ x ∂(volume : Measure E4).restrict D,
        ∀ hx : x ∈ D, v n j ⟨x,hx⟩ = b n j x) →
      (∀ j, Tendsto (fun n => v n j) atTop (𝓝 (q j))) →
      ∀ (a : ℕ → Fin 4 → E4 → V) (u : ℕ → Fin 4 → (J →ᵇ V)) (p : Fin 4 → (J →ᵇ V)),
        (∀ n i, ∀ᵐ x ∂(volume : Measure E4).restrict J,
          ∀ hx : x ∈ J, u n i ⟨x,hx⟩ = a n i x) →
        (∀ i, Tendsto (fun n => u n i) atTop (𝓝 (p i))) →
        (∀ n i, MemLp (a n i) ⊤ ν ∧ MemLp (y n i) ⊤ ν) ∧
        ∀ (K : Set E4) (hKO : K ⊆ O) (h : ℕ → E4 → Matrix2),
          let X := fun x : K => (⟨x.1, subset_closure (hKO x.property)⟩ : J)
          let Z := fun x : K => (⟨F x, Set.mem_image_of_mem F (X x).property⟩ : D)
          let R := fun n => overlapRelativeRow (h n) (a n) (y n)
          IsCompact K →
          (∀ n x, h n x ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) →
          (∀ n, MemLp (h n) ⊤ ν ∧
            ∀ i, MemLp (R n i) ⊤ ν ∧ overlapWeakDerivative O (h n) (R n i) i) →
          ∃ (s : ℕ → ℕ) (L : OverlapWindowLimit K),
            StrictMono s ∧ OverlapWindowLimitOf (h ∘ s) (R ∘ s) L ∧
            (∀ x ∈ interior K, onAmbient L.value x ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) ∧
            (∀ n i x, L.firstRep n i x =
              L.rep n x * matrixRead (τ x (∑ j : Fin 4, P i j x • v (s n) j (Z x)) + r i x) -
              matrixRead (u (s n) i (X x)) * L.rep n x) ∧
            ∀ i x, L.firstValue i x =
              L.value x * matrixRead (τ x (∑ j : Fin 4, P i j x • q j (Z x)) + r i x) -
              matrixRead (p i (X x)) * L.value x := by
  intro F O τ r b J D ν P y hF hInv ho hb hs hτ hr v q hv hq a u p hu hp
  obtain ⟨w, z, hw, hz, hwy, hwz, B, _, hy⟩ :=
    a_uniform_coulomb_field_limit_transfers_with_its_real_shift_and_the_full_coordinate_jacobian
      F O τ r b hF hInv ho hb hs hτ hr v q hv hq
  obtain ⟨A, hA, hub⟩ := source_rows_are_bounded u p hp
  have ha := source_bound_on_open_overlap ho hb a u hu A hub
  refine ⟨fun n i => ⟨(ha n i).1, (hy n i).1⟩, ?_⟩
  intro K hKO h X Z R hc hunit hrow
  have hKJ : K ⊆ J := hKO.trans subset_closure
  obtain ⟨U, U₀, hU, hU₀, hUlim⟩ :=
    restrict_rows_to_smaller_window hKJ u p hp
  obtain ⟨W, W₀, hW, hW₀, hWlim⟩ :=
    restrict_rows_to_smaller_window hKJ w z hwz
  -- Pull the source equality from J and the transported equality from O.
  -- Their exceptional sets may differ before restriction.
  have hμJ : (volume : Measure E4).restrict K ≤ volume.restrict J :=
    Measure.restrict_mono hKJ le_rfl
  have hμO : (volume : Measure E4).restrict K ≤ ν :=
    Measure.restrict_mono hKO le_rfl
  have heq (n : ℕ) (i : Fin 4) :
      ∀ᵐ x ∂(volume : Measure E4).restrict K,
        ∀ hx : x ∈ K, U n i ⟨x,hx⟩ = a n i x ∧ W n i ⟨x,hx⟩ = y n i x := by
    filter_upwards [ae_mono hμJ (hu n i), ae_mono hμO (hwy n i)] with x h1 h2
    intro hx
    exact ⟨(hU n i ⟨x,hx⟩).trans (h1 (hKJ hx)),
      (hW n i ⟨x,hx⟩).trans (h2 (hKJ hx))⟩
  have hM : 0 ≤ max A B := hA.trans (le_max_left _ _)
  have hbnd := combine_bounds_for_the_relative_equation ν a y A B ha hy
  obtain ⟨s, L, hmono, hL, hLunit, hrep, hval⟩ :=
    the_same_relative_equation_and_field_limits_give_the_actual_ordered_first_window_limit_and_its_unitary_value
      O K h a y (max A B) ho hb hc hKO hM hunit hrow hbnd
      U W U₀ W₀ heq (fun i => ⟨hUlim i, hWlim i⟩)
  refine ⟨s, L, hmono, hL, hLunit, ?_, ?_⟩
  · intro n i x
    have hright : W (s n) i x =
        τ x (∑ j, P i j x • v (s n) j (Z x)) + r i x :=
      (hW (s n) i x).trans (hw (s n) i (X x))
    have hleft : U (s n) i x = u (s n) i (X x) := hU (s n) i x
    rw [hrep n i x, hright, hleft]
  · intro i x
    have hright : W₀ i x =
        τ x (∑ j, P i j x • q j (Z x)) + r i x :=
      (hW₀ i x).trans (hz i (X x))
    have hleft : U₀ i x = p i (X x) := hU₀ i x
    rw [hval i x, hright, hleft]

end KnotHolonomy.ProofExecution20261113.OriginalUniformAffineFieldsControlTheirActualRelativeGaugeAndOrderedLimit
