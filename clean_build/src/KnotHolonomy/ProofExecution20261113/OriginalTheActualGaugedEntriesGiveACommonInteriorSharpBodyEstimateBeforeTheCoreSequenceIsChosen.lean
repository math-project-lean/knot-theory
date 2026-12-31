import KnotHolonomy.ProofExecution20261113.OriginalUniformNeighborhoodsForSequencesOfAllowedPhysicalAtomsSupplyTheSingleSharpBodyColumn
import KnotHolonomy.ProofExecution20261113.OriginalTheSameNativeObserversHaveOneCompactSupportAndAGaugeIndependentBudgetForEveryPhysicalAtom

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle Module Matrix
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry hiding E4
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open OriginalNativeCompactInteriorHolonomyEnergy hiding V
open B2853PhysicalInteriorBudget
open B2853NativeDeterminantFrame B2853ActualPhysicalSelfDualAtom
open scoped _root_.Topology ContDiff Manifold Bundle BigOperators NNReal ENNReal Pointwise InnerProductSpace Matrix Matrix.Norms.Elementwise
set_option maxRecDepth 8192
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 350000
set_option backward.isDefEq.respectTransparency false
open KnotHolonomy.Dots.Development.BoundaryTransport
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
open private restrictedFrame from KnotHolonomy.ProofExecution20261113.SmoothSU2ReferenceConstruction

open KnotHolonomy.FullContracts20261013.CobordismPerturbations (ConnectionCore coreConnection)
open B2853ActualLoopImageCutoffs
open private complementFrameDomain complementFrameDomain_open from
  KnotHolonomy.ProofExecution20261113.SmoothSU2ReferenceConstruction

open OriginalUnitBallDilationPreservesItsActualFormFiberNorms (V E4)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (matrixRead)
open OriginalRegularSourceReadsRecoverTheActualSmoothOrdinaryFrameChange

open OriginalAChosenPhysicalLiftChangesSmoothlyToTheActualNormalizedLoopFrame
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (actualAd the_original_adjoint_rows_read_the_same_unitary_matrix)

open OriginalTheAlignedGaugeActionOnAnyActualPairIsABoundedLinearReadOfThePhysicalCurvature
open OriginalPerturbedPhysicalZeroSuppliesItsActualOrientedCurvedProjection (atCover actualOrdered)

open OriginalEachActualGaugedChartPairIsOneBoundedLinearObservationOfTheFullNativeReadout OriginalBothPhysicalChartTypesSupplyTheActualTangentsAndSmoothAtomValuesForEveryTwoFormRead
open B2853CompactTupleTransport

open OriginalUniformNeighborhoodsForSequencesOfAllowedPhysicalAtomsSupplyTheSingleSharpBodyColumn OriginalTheSameNativeObserversHaveOneCompactSupportAndAGaugeIndependentBudgetForEveryPhysicalAtom
open OriginalFullPerturbedBodyHasItsActualEnergyControl
open scoped Classical
set_option maxHeartbeats 653000000
set_option maxRecDepth 142000
set_option synthInstance.maxHeartbeats 5040000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency.types false

namespace KnotHolonomy.ProofExecution20261113.OriginalTheActualGaugedEntriesGiveACommonInteriorSharpBodyEstimateBeforeTheCoreSequenceIsChosen

universe u

-- A single smaller ball works for every row and every physical reading.
private theorem inner_ball_in_domain
    (D : Set E4) (hD : IsOpen D) (y : E4) (hy : y ∈ D)
    (r : ℝ) (hr : 0 < r) :
    ∃ s : ℝ, 0 < s ∧ Metric.ball y s ⊆ D ∧
      Metric.ball y s ⊆ Metric.ball y r := by
  obtain ⟨d, hd, hsub⟩ := Metric.isOpen_iff.mp hD y hy
  refine ⟨min d r, lt_min hd hr, ?_, ?_⟩
  · exact (Metric.ball_subset_ball (min_le_left d r)).trans hsub
  · exact Metric.ball_subset_ball (min_le_right d r)

private theorem restrict_actual_control
    (W U : Set E4) (hsub : U ⊆ W)
    (p : ℝ) (nextStep : Prop) (L : ℝ) (f : E4 → V) :
    let control := fun (X : Set E4) =>
      (∀ x ∈ X, ‖f x‖ ≤ L) ∧
      (∀ x ∈ X, ∀ y ∈ X, ‖f x - f y‖ ≤ L * dist x y ^ p) ∧
      (nextStep →
        (∀ x ∈ X, HasFDerivAt f (fderiv ℝ f x) x ∧ ‖fderiv ℝ f x‖ ≤ L) ∧
        ∀ x ∈ X, ∀ y ∈ X, ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ L * dist x y ^ p)
    control W → control U := by
  intro control hW
  obtain ⟨hval, hinc, hderiv⟩ := hW
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    exact hval x (hsub hx)
  · intro x hx y hy
    exact hinc x (hsub hx) y (hsub hy)
  · intro hstep
    obtain ⟨hD, hDinc⟩ := hderiv hstep
    constructor
    · intro x hx
      exact hD x (hsub hx)
    · intro x hx y hy
      exact hDinc x (hsub hx) y (hsub hy)

-- Equality is needed on the chart only. In particular the observer's
-- arbitrary value at a missing point outside D never enters this limit.
private theorem observed_limit_on_inner_ball
    (D U W : Set E4) (hD : U ⊆ D) (hW : U ⊆ W)
    (Y X : ℕ → E4 → V) (f : E4 → V)
    (heq : ∀ m, ∀ z ∈ D, Y m z = X m z)
    (ht : ∀ z ∈ W, Tendsto (fun m => X m z) atTop (𝓝 (f z))) :
    ∀ z ∈ U, Tendsto (fun m => Y m z) atTop (𝓝 (f z)) := by
  intro z hz
  have he : (fun m => Y m z) = (fun m => X m z) := by
    funext m
    exact heq m z (hD hz)
  rw [he]
  exact ht z (hW hz)

theorem the_actual_gauge_reading_of_the_full_body_limit_has_one_local_holder_bound_for_all_admissible_core_sequences :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let E := S.bundle
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let P := ASDGeometry.Complement G
    letI : MeasurableSpace P := borel _
    let I := P ⊕ Completion.Surface disk
    let C := fun s => S.atlas.charts s
    let χ := fun a : P => extChartAt (𝓡 4) a
    let T := fun a : P => trivializationAt V (ASDAdjoint.Fiber E) a
    let proj := fun i : I => Sum.elim (fun (a : P) (z : Model 4) => ((χ a).symm z).val)
      (fun s => ASDGeometry.uniformizingMap G ν (C s).chart) i
    let obs := fun i : I => Sum.elim
      (fun (a : P) (v : ASDAdjoint.Section E) (z : Model 4) =>
        (T a).continuousLinearMapAt ℝ ((χ a).symm z) (v ((χ a).symm z)))
      (fun (s : Completion.Surface disk) (v : ASDAdjoint.Section E) (z : Model 4) =>
        if h : z ∈ ASDAdjoint.OffAxisSource (G := G) ν (C s).chart then
          (C s).fiberIsometry ⟨z,h⟩ (v (ASDAdjoint.coverPoint ν (C s).chart ⟨z,h⟩)) else 0) i
    let read := fun (i : I) (Y : ASDClosedGraph.TwoForm E) (z : Model 4) (k l : Fin 4) =>
      Sum.elim
        (fun a : P => (T a).continuousLinearMapAt ℝ ((χ a).symm z)
          (Y ((χ a).symm z) ![chartFrame a z k, chartFrame a z l]))
        (fun s => if hz : z ∈ atCover S s then actualOrdered S s Y ⟨z,hz⟩ k l else 0) i
    let valid := fun i : I => Sum.elim (fun a : P => (χ a).target)
      (fun s => ASDGeometry.uniformizingSource G ν (C s).chart) i
    let Frame := fun (i : I) (y : Model 4) (p : P) (A : E.Fiber p ≃ₗᵢ[ℂ] SU2Model) =>
      ∀ (γ : ASDAdjoint.Section E) (v : E.Fiber p),
        ASDAdjoint.AdjointFiber.toEnd SU2Model (obs i γ y) (A v) =
          A (ASDAdjoint.AdjointFiber.toEnd (E.Fiber p) (γ p) v)
    ∀ (i : I) (α : E4 → E4) (D : Set E4),
      let q := proj i ∘ α
      IsOpen D → ContDiffOn ℝ ∞ α D → ContinuousOn q D → MapsTo α D (valid i) →
      (∀ z ∈ D, ∀ p : P, q z = p.val → ∃ B, Frame i (α z) p B) →
      ∀ _fallback : P, ∃ (ρ : E4 → P) (J₀ : E4 → Fin 4 → Fin 4 → SU2 → ActualReadVector →L[ℝ] V),
        (∀ z ∈ D, ∀ p : P, q z = p.val → ρ z = p) ∧
        (∀ z ∈ D, ∀ (k l : Fin 4) (g : SU2) (Y : ASDClosedGraph.TwoForm E),
          J₀ z k l g (readOriginalFullCurvature S Y (ρ z)) = actualAd g (read i Y (α z) k l)) ∧
        ∀ K : Set E4, IsCompact K → K ⊆ D →
        ∀ (Z : ℕ → Atom S) (k l : Fin 4) (p : ℝ), 0 < p → p ≤ 1 →
        ∀ (nextStep : Prop) (ok : (ℕ → ActualCore S) → (E4 → SU2) → Prop),
          let control := fun (W : Set E4) (p : ℝ) (nextStep : Prop) (L : ℝ) (f : E4 → V) =>
            (∀ x ∈ W, ‖f x‖ ≤ L) ∧
            (∀ x ∈ W, ∀ y ∈ W, ‖f x - f y‖ ≤ L * dist x y ^ p) ∧
            (nextStep →
              (∀ x ∈ W, HasFDerivAt f (fderiv ℝ f x) x ∧ ‖fderiv ℝ f x‖ ≤ L) ∧
              ∀ x ∈ W, ∀ y ∈ W, ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ L * dist x y ^ p)
          (∀ j, ∀ y ∈ K, ∀ a ∈ tsupport (Z j).ζ, q y = a.val →
            ∀ (w : ℕ → ℕ → ActualCore S) (g : ℕ → E4 → SU2)
              (A : ℕ → ℕ → ASDConfiguration.SmoothSU2Connection E)
              (T₁ : ℕ → ℕ → ASDClosedGraph.TwoForm E),
            (∀ n, ok (w n) (g n)) →
            (∀ n m, (A n m).val.val = coreConnection S (w n m)) →
            (∀ n m, fixedPhysicalAtomRead S (Z j) (A n m) (T₁ n m)) →
            ∃ r L : ℝ, 0 < r ∧ 0 < L ∧
              ∀ n, ∃ f : E4 → V,
                (∀ z ∈ Metric.ball y r, Tendsto (fun m => actualAd (g n z)
                  (read i (T₁ n m) (α z) k l)) atTop (𝓝 (f z))) ∧
                control (Metric.ball y r) p nextStep L f) →
          ∃ R : ℕ → ℝ≥0,
          ∀ (value : ℕ → ℝ≥0) (further : ℕ → ℕ → ℝ≥0)
            (B : ℕ → ℝ≥0) (Ω : ActualCore S → Coefficients → PhysicalBodyRead S),
            sharpBodyTable S Z value further B Ω →
            (∃ j₀ : ℕ, ∀ j, R j ≤ further j j₀) →
            ∀ b : Coefficients, ∃ C₀ : ℝ, 0 < C₀ ∧
            ∀ (w : ℕ → ℕ → ActualCore S) (g : ℕ → E4 → SU2), (∀ n, ok (w n) (g n)) →
              ∃ L : ℕ → E4 → V, (∀ n, control (interior K) p nextStep C₀ (L n)) ∧
                ∀ᵐ a ∂S.measure, ∀ x ∈ K, q x = a.val → ∀ n,
                  Tendsto (fun m => J₀ x k l (g n x) (Ω (w n m) b a)) atTop (𝓝 (L n x)) := by
  intro Knot disk ν omega S G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro E J
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  intro P
  let _ : MeasurableSpace P := borel _
  intro I C χ T proj obs read valid Frame i α D q hD hα hq hm hf fallback
  obtain ⟨ρ, J₀, hρ, heval, hcompact⟩ :=
    one_family_of_actual_linear_two_form_observers_has_simultaneous_compact_budgets_and_exact_local_zero_off_each_physical_support
      S i α D fallback hD hα hq hm hf
  refine ⟨ρ, J₀, hρ, heval, ?_⟩
  intro K hK hKD Z k l p hp hp1 nextStep ok control hlocal
  let support : ℕ → Set E4 :=
    fun j => q ⁻¹' ((fun a : P => a.val) '' tsupport (Z j).ζ)
  let valueAt := fun (z : E4) (g : SU2) (Y : ASDClosedGraph.TwoForm E) =>
    J₀ z k l g (readOriginalFullCurvature S Y (ρ z))
  have hatom (j : ℕ) := hcompact K hK hKD (Z j) k l
  -- Each allowed row comes from a single gauge and a single core sequence.
  -- Their dependence on the row is retained when selecting witnesses below.
  let allowed := fun (j : ℕ) (Y : ℕ → E4 → V) =>
    ∃ (w₀ : ℕ → ActualCore S) (g₀ : E4 → SU2)
      (A₀ : ℕ → ASDConfiguration.SmoothSU2Connection E)
      (T₀ : ℕ → ASDClosedGraph.TwoForm E),
      ok w₀ g₀ ∧
      (∀ m, (A₀ m).val.val = coreConnection S (w₀ m)) ∧
      (∀ m, fixedPhysicalAtomRead S (Z j) (A₀ m) (T₀ m)) ∧
      ∀ m z, Y m z = valueAt z (g₀ z) (T₀ m)
  have hbound (j : ℕ) :
      ∃ B : ℝ, 0 < B ∧ ∀ Y, allowed j Y →
        ∀ m, ∀ x ∈ K, ‖Y m x‖ ≤ B := by
    obtain ⟨B, hB, hnorm⟩ := (hatom j).2.2.2
    refine ⟨B, hB, ?_⟩
    intro Y hY m x hx
    obtain ⟨_, g₀, A₀, T₀, _, _, hT, he⟩ := hY
    rw [he m x]
    exact hnorm x hx (g₀ x) (A₀ m) (T₀ m) (hT m)
  have hoff (j : ℕ) (y : E4) (hy : y ∈ K) (hout : y ∉ support j) :
      ∃ r : ℝ, 0 < r ∧ ∀ Y, allowed j Y →
        ∀ z ∈ Metric.ball y r, ∀ m, Y m z = 0 := by
    obtain ⟨r, hr, _, hzero⟩ := (hatom j).2.2.1 y hy hout
    refine ⟨r, hr, ?_⟩
    intro Y hY z hz m
    obtain ⟨_, g₀, A₀, T₀, _, _, hT, he⟩ := hY
    exact (he m z).trans (hzero z hz (g₀ z) (A₀ m) (T₀ m) (hT m))
  have hon (j : ℕ) (y : E4) (hy : y ∈ K ∩ support j)
      (Y : ℕ → ℕ → E4 → V) (hY : ∀ n, allowed j (Y n)) :
      ∃ r L : ℝ, 0 < r ∧ 0 < L ∧
        ∀ n, ∃ f : E4 → V,
          (∀ z ∈ Metric.ball y r, Tendsto (fun m => Y n m z) atTop (𝓝 (f z))) ∧
          control (Metric.ball y r) p nextStep L f := by
    obtain ⟨a, ha, hya⟩ := (hatom j).2.1 y hy.2
    unfold allowed at hY
    choose w g A T₁ hok hA hT he using hY
    obtain ⟨r, L, hr, hL, hrows⟩ :=
      hlocal j y hy.1 a ha hya w g A T₁ hok hA hT
    obtain ⟨s, hs, hsD, hsr⟩ := inner_ball_in_domain D hD y (hKD hy.1) r hr
    refine ⟨s, L, hs, hL, ?_⟩
    intro n
    obtain ⟨f, ht, hc⟩ := hrows n
    let X := fun m z => actualAd (g n z) (read i (T₁ n m) (α z) k l)
    have heq (m : ℕ) (z : E4) (hz : z ∈ D) : Y n m z = X m z :=
      (he n m z).trans (heval z hz k l (g n z) (T₁ n m))
    refine ⟨f, ?_, ?_⟩
    · exact observed_limit_on_inner_ball D _ _ hsD hsr (Y n) X f heq ht
    · exact restrict_actual_control _ _ hsr p nextStep L f hc
  obtain ⟨R, htable⟩ :=
    a_common_local_bound_for_each_allowed_sequence_suffices_before_choosing_the_sharp_body_table
      S Z K support p nextStep allowed hK hp hp1 hbound hoff hon
  refine ⟨R, ?_⟩
  intro value further B Ω hsharp hslot b
  obtain ⟨C₀, hC₀, hrows⟩ := htable value further B Ω hsharp hslot b
  refine ⟨C₀, hC₀, ?_⟩
  intro w g hok
  obtain ⟨A, T₁, hA, hT, _, hread⟩ := hrows w
  let J₁ : ℕ → ℕ → E4 → ActualReadVector →L[ℝ] V :=
    fun n _ z => J₀ z k l (g n z)
  let Y := fun n j m z => valueAt z (g n z) (T₁ n m j)
  have ha (n j : ℕ) : allowed j (Y n j) := by
    refine ⟨w n, g n, A n, fun m => T₁ n m j, hok n, hA n, ?_, ?_⟩
    · exact fun m => hT n m j
    · exact fun _ _ => rfl
  obtain ⟨_, hcontrol, hae⟩ := hread ρ J₁ ha
  let c := fixedDivisor value (withActualGeometricValue B further)
  let f := fun n j z => limUnder atTop (fun m => Y n j m z)
  let L := fun n z => ∑' j, (b j / c j) • f n j z
  refine ⟨L, hcontrol, ?_⟩
  filter_upwards [hae] with a hfull
  intro x hx heq n
  exact hfull x hx (hρ x (hKD hx) a heq) n

end KnotHolonomy.ProofExecution20261113.OriginalTheActualGaugedEntriesGiveACommonInteriorSharpBodyEstimateBeforeTheCoreSequenceIsChosen
