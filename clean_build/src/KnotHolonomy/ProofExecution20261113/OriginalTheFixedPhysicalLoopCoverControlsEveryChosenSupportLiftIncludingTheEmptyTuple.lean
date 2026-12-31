import KnotHolonomy.ProofExecution20261113.OriginalEveryAtomHasTheWholeSupportInItsLoopImageOrItsActualTwoFormIsZero
import KnotHolonomy.ProofExecution20261113.OriginalEveryPhysicalLoopLiftInTheCommonAtlasYieldsOneActualLocalEstimateForAllTheGaugedAtomsInTheSequence
import KnotHolonomy.ProofExecution20261113.OriginalRegularAndBranchedGermsTransportTheSamePhysicalRowsAndAllSectionValues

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

open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (bracket)
open OriginalAChosenPhysicalLiftChangesSmoothlyToTheActualNormalizedLoopFrame OriginalTheSameTransportedGaugeOnTheCurveReadsThePhysicalReferenceAndTheActualPerturbationTogether
set_option synthInstance.maxHeartbeats 1750000
set_option maxHeartbeats 59000000
set_option maxRecDepth 58000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency.types false
open OriginalTheSmoothChangeOnAnOrdinaryPatchCarriesTheSamePhysicalReadingsToTheActualLoopVelocity
set_option maxHeartbeats 76000000
open OriginalThePhysicalVelocityInOneOrdinaryPatchGivesTheLoopOperatorAtEveryLiftedDerivative OriginalEveryContinuousLiftVelocityHasItsExactReferenceOnOnePhysicalInverseWindow
open OriginalRegularAndBranchedGermsTransportTheSamePhysicalRowsAndAllSectionValues
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (ClosedBall)
open scoped Classical
set_option maxHeartbeats 125000000
set_option maxRecDepth 69000

open KnotHolonomy.Dots.Development.GaugeGeometry KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Dots.Development.ManifoldConnections
open OriginalTheSamePhysicalVelocityApproximatesAllCutColumnsUniformlyInOneOrdinaryPatch

open OriginalOneSheetOfThePhysicalGaugeHasAnActualFiberActionInEveryCompatibleReadingAndTheSameAtomFrame OriginalEveryPhysicalLiftIntoThePrescribedFrameHasTheSameClassicalEquationWithTheTrueCutColumnLimit OriginalPhysicalChartsRealizeAllSectionReadingsInOneGenuineUnitaryFrame OriginalSectionReadsAreSurjectiveAlmostEverywhereOnEverySelectedPhysicalCore
set_option maxHeartbeats 577000000
set_option maxRecDepth 146000
set_option synthInstance.maxHeartbeats 4800000
open OriginalOnEachInjectivePhysicalWindowTheActualGaugeAndAllCutColumnVelocitiesHaveOneClassicalReading OriginalTheTrueTwoFormOnBothPhysicalChartsIsOneSmoothGaugeObservationOfTheActualAtom
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (actualAd)
open OriginalPerturbedPhysicalZeroSuppliesItsActualOrientedCurvedProjection (atCover actualOrdered)
open scoped Classical
set_option maxHeartbeats 579000000
set_option maxRecDepth 136000
set_option synthInstance.maxHeartbeats 5400000
open OriginalOnePhysicalLiftGivesTheActualLoopEquationAndTheSameGaugeReadingAtEverySupportingPoint OriginalEachActualAtomHasOneLocalGaugeUniformLimitBoundBeforeThePerturbedConnectionIsChosen
set_option maxHeartbeats 703000000
set_option maxRecDepth 154000
set_option synthInstance.maxHeartbeats 5510000
open OriginalEveryAtomHasTheWholeSupportInItsLoopImageOrItsActualTwoFormIsZero OriginalEveryPhysicalLoopLiftInTheCommonAtlasYieldsOneActualLocalEstimateForAllTheGaugedAtomsInTheSequence

namespace KnotHolonomy.ProofExecution20261113.OriginalTheFixedPhysicalLoopCoverControlsEveryChosenSupportLiftIncludingTheEmptyTuple

universe u

/-- Select one window and one lift for each image point. The selection
is indexed by the image itself, so no prior ordering of the atlas is
required. A prescribed lift will be added separately. -/
private theorem select_image_lifts
    {P M : Type} {Λ : Type}
    (K : Set P) (incl : P → M) (X : Λ → Set E4) (q : Λ → E4 → M)
    (h : ∀ a ∈ K, ∃ j, ∃ y ∈ X j, q j y = incl a) :
    ∃ (idx : ↥K → Λ) (point : ↥K → E4),
      ∀ a, point a ∈ X (idx a) ∧ q (idx a) (point a) = incl a.val := by
  have hex : ∀ a : ↥K, ∃ j, ∃ y ∈ X j, q j y = incl a.val :=
    fun a => h a.val a.property
  choose idx hidx using hex
  choose point hmem hproj using hidx
  exact ⟨idx, point, fun a => ⟨hmem a, hproj a⟩⟩

/-- Extension by one distinguished point keeps the chosen section over
the entire image and records the prescribed lift at the new index.
There is no requirement that these two lifts agree over the same base. -/
private theorem marked_lift_properties
    {P M : Type} {Λ : Type}
    (K : Set P) (incl : P → M) (X : Λ → Set E4) (q : Λ → E4 → M)
    (idx : ↥K → Λ) (point : ↥K → E4)
    (hchosen : ∀ a, point a ∈ X (idx a) ∧ q (idx a) (point a) = incl a.val)
    (j₀ : Λ) (y : E4) (a : P)
    (hy : y ∈ X j₀) (ha : a ∈ K) (hq : q j₀ y = incl a) :
    let D := ULift.{u} (Option ↥K)
    let index := fun d : D => d.down.elim j₀ idx
    let centre := fun d : D => d.down.elim y point
    let base := fun d : D => d.down.elim a Subtype.val
    (∀ d, base d ∈ K) ∧
    (∀ b ∈ K, ∃ d, b = base d) ∧
    (∀ d, centre d ∈ X (index d) ∧ q (index d) (centre d) = incl (base d)) := by
  intro D index centre base
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨d⟩
    cases d
    · exact ha
    · rename_i b
      exact b.property
  · intro b hb
    exact ⟨ULift.up (some (⟨b, hb⟩ : ↥K)), rfl⟩
  · rintro ⟨d⟩
    cases d
    · exact ⟨hy, hq⟩
    · rename_i b
      exact hchosen b

/-- The off-axis chart evaluates the given alternating map before
applying the actual fiber isometry. In particular it preserves zero. -/
private theorem zero_ordered_read
    {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega)
    (s : Completion.Surface disk) (w : ↥(atCover S s)) (k l : Fin 4) :
    actualOrdered S s 0 w k l = 0 := by
  exact map_zero ((S.atlas.charts s).fiberIsometry w)

/-- The constant zero function has a single positive bound for the
values, their Hölder quotients, and the optional first derivatives. -/
private theorem zero_limit_control
    (W : Set E4) (p : ℝ) (nextStep : Prop) :
    let f := fun _ : E4 => (0 : V)
    (∀ x ∈ W, ‖f x‖ ≤ (1 : ℝ)) ∧
    (∀ x ∈ W, ∀ y ∈ W, ‖f x - f y‖ ≤ 1 * dist x y ^ p) ∧
    (nextStep →
      (∀ x ∈ W, HasFDerivAt f (fderiv ℝ f x) x ∧ ‖fderiv ℝ f x‖ ≤ 1) ∧
      ∀ x ∈ W, ∀ y ∈ W, ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ 1 * dist x y ^ p) := by
  intro f
  have hder (x : E4) : HasFDerivAt f (0 : E4 →L[ℝ] V) x :=
    hasFDerivAt_const (0 : V) x
  have hd (x : E4) : fderiv ℝ f x = 0 :=
    (hder x).fderiv
  have hnonneg (x y : E4) : 0 ≤ 1 * dist x y ^ p :=
    mul_nonneg zero_le_one (Real.rpow_nonneg dist_nonneg _)
  refine ⟨?_, ?_, ?_⟩
  · intro x _
    change ‖(0 : V)‖ ≤ (1 : ℝ)
    rw [norm_zero]
    exact zero_le_one
  · intro x _ y _
    change ‖(0 : V) - 0‖ ≤ _
    rw [sub_self, norm_zero]
    exact hnonneg x y
  · intro _
    constructor
    · intro x _
      rw [hd x]
      exact ⟨hder x, (norm_zero (E := E4 →L[ℝ] V)).le.trans zero_le_one⟩
    · intro x _ y _
      rw [hd x, hd y, sub_self]
      exact (norm_zero (E := E4 →L[ℝ] V)).le.trans (hnonneg x y)

theorem any_point_of_the_support_in_any_one_of_the_covering_windows_has_a_uniform_local_limit_of_the_actual_approximants :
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
    let ctr := fun i : I => Sum.elim (fun a : P => χ a a)
      (fun s => (C s).chart.chart.symm (Completion.surfaceMap disk s)) i
    let proj := fun i : I => Sum.elim (fun (a : P) (z : Model 4) => ((χ a).symm z).val)
      (fun s => ASDGeometry.uniformizingMap G ν (C s).chart) i
    let read := fun (i : I) (Y : ASDClosedGraph.TwoForm E) (z : Model 4) (k l : Fin 4) =>
      Sum.elim
        (fun a : P => (T a).continuousLinearMapAt ℝ ((χ a).symm z)
          (Y ((χ a).symm z) ![chartFrame a z k, chartFrame a z l]))
        (fun s => if hz : z ∈ atCover S s then actualOrdered S s Y ⟨z,hz⟩ k l else 0) i
    let valid := fun i : I => Sum.elim (fun a : P => (χ a).target)
      (fun s => ASDGeometry.uniformizingSource G ν (C s).chart) i
    let M := Completion.Ambient disk
    S.GeometryConditions →
    ∀ (Z : Atom S) (x : ℕ → S.Configuration) {Λ : Type}
      (i : Λ → I) (R : Λ → ℝ) (A₀ : Λ → ℕ → Fin 4 → E4 → V)
      (L : Λ → E4 ≃L[ℝ] E4) (t : Λ → ℝ) (α : Λ → E4 ≃ₜ E4)
      (O : Λ → Set M) (X : Λ → Set E4)
      (R' : P → ℝ) (A' : P → ℕ → Fin 4 → E4 → V)
      (A : Λ → ℕ → Fin 4 → E4 → V) (u₀ : Λ → ℕ → E4 → SU2)
      (B : Λ → ℕ → E4 → Fin 4 → V),
      let q := fun j => proj (i j) ∘ α j
      let B₂ := Metric.ball (0 : E4) (1 / 8 : ℝ)
      let e := S4StereographicMetric.basis
      (∀ a : P, SameOriginalChartRows S x (.inl a) (R' a) (A' a)) →
      (∀ a ∈ originalWholeLoopImage S Z, ∃ j, ∃ y ∈ X j, q j y = a.val) →
      (∀ j,
        let lifts := fun K : Set M => ((α j) ⁻¹' valid (i j)) ∩ (q j) ⁻¹' K
        let Q := fun n z => (u₀ j n z : Matrix2)
        SameOriginalChartRows S x (i j) (R j) (A₀ j) ∧
        0 < t j ∧ (∀ z, α j z = L j ((L j).symm (ctr (i j)) + t j • z)) ∧
        (α j) '' ClosedBall ⊆ Metric.ball (ctr (i j)) (R j) ∧
        (∀ K : Set M, IsCompact K → K ⊆ closure (O j) →
          lifts K ⊆ B₂ ∧ q j '' lifts K = K) ∧
        IsOpen (X j) ∧ X j ⊆ B₂ ∧
        (∀ n k, ContinuousOn (A j n k) (X j)) ∧
        (∀ᵐ z ∂(volume : Measure E4).restrict (X j),
          ∀ n k, A j n k z = t j • ∑ d : Fin 4, (L j (e k)) d • A₀ j n d (α j z)) ∧
        (∀ n, ContDiffOn ℝ 1 (Q n) (X j) ∧ ∀ z ∈ X j, ∀ k,
          fderiv ℝ (Q n) z (e k) = Q n z * matrixRead (A j n k z) -
            matrixRead (B j n z k) * Q n z)) →
    ∀ (b : ℕ → ℕ → ActualCore S) (A₁ : ℕ → ℕ → ASDConfiguration.SmoothSU2Connection E)
      (T₁ : ℕ → ℕ → ASDClosedGraph.TwoForm E),
      (∀ n m, (A₁ n m).val.val = coreConnection S (b n m)) →
      (∀ n, Tendsto (fun m => dist (actualCoreOf S (b n m)) (x n)) atTop (𝓝 0)) →
      (∀ n m, fixedPhysicalAtomRead S Z (A₁ n m) (T₁ n m)) →
      ∀ (p : ℝ), 0 < p → p ≤ 1 → ∀ (nextStep : Prop) (B₀ : ℝ), 0 ≤ B₀ →
    let control := fun {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
      (W : Set (Model 4)) (L : ℝ) (f : Model 4 → F) =>
        (∀ x ∈ W, ‖f x‖ ≤ L) ∧
        (∀ x ∈ W, ∀ y ∈ W, ‖f x - f y‖ ≤ L * dist x y ^ p) ∧
        (nextStep →
          (∀ x ∈ W, HasFDerivAt f (fderiv ℝ f x) x ∧ ‖fderiv ℝ f x‖ ≤ L) ∧
          ∀ x ∈ W, ∀ y ∈ W, ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ L * dist x y ^ p)
    (∀ j n, control (X j) B₀ (B j n)) →
    ∀ j₀ : Λ, ∀ y ∈ X j₀, ∀ a ∈ tsupport Z.ζ, q j₀ y = a.val → ∀ k l : Fin 4,
      ∃ r C₀ : ℝ, 0 < r ∧ 0 < C₀ ∧
        ∀ n, ∃ f : E4 → V,
          (∀ z ∈ Metric.ball y r, Tendsto (fun m => actualAd (u₀ j₀ n z)
            (read (i j₀) (T₁ n m) (α j₀ z) k l)) atTop (𝓝 (f z))) ∧
          control (Metric.ball y r) C₀ f := by
  intro Knot disk ν omega S G
  let := G.ambientT2
  let := G.ambientCharts
  let := G.ambientManifold
  intro E J
  let := J.fiberBundle
  let := J.vectorBundle
  let := J.smoothBundle
  intro P
  let : MeasurableSpace P := borel _
  intro I C χ T ctr proj read valid M hG Z x Λ i R A₀ L t α O X R' A' A u₀ B
    q B₂ e hrows hcover hlifts b A₁ T₁ hcore hdist hactual
    p hp hp1 nextStep B₀ hB₀ control hfields j₀ y hy a ha hq k l
  rcases
    the_actual_equivariant_atom_either_has_all_its_base_points_on_the_loop_image_or_has_identically_zero_readings
      S Z with ⟨_, hsupport⟩ | ⟨_, _, _, hzero⟩
  · let K : Set P := originalWholeLoopImage S Z
    let incl : P → M := fun v => v.val
    have hain : a ∈ K := hsupport ha
    obtain ⟨idx, point, hchosen⟩ :=
      select_image_lifts K incl X q hcover
    let D := ULift.{u} (Option ↥K)
    let index := fun d : D => d.down.elim j₀ idx
    let centre := fun d : D => d.down.elim y point
    let base := fun d : D => d.down.elim a Subtype.val
    let mark : D := ULift.up none
    have hmark : base mark ∈ tsupport Z.ζ := ha
    obtain ⟨hinside, hall, hpoint⟩ :=
      marked_lift_properties.{u} K incl X q idx point hchosen j₀ y a hy hain hq
    -- Only the window-dependent data are pulled back. The ordinary rows
    -- are evaluated at the base point and the approximants are unchanged.
    obtain ⟨r, C₀, hr, hC₀, _, hlimit⟩ :=
      one_lift_at_each_point_of_the_whole_loop_image_gives_uniform_local_limits_for_every_actual_gauged_entry_in_the_sequence
        S hG Z x (Λ := D)
        (fun d => i (index d))
        (fun d => R (index d))
        (fun d => A₀ (index d))
        (fun d => L (index d))
        (fun d => t (index d))
        (fun d => α (index d))
        (fun d => O (index d))
        (fun d => X (index d))
        centre base
        (fun d => R' (base d))
        (fun d => A' (base d))
        (fun d => A (index d))
        (fun d => u₀ (index d))
        (fun d => B (index d))
        hinside hall
        (by
          intro d
          obtain ⟨hchart, ht, hα, hball, hlift, hopen, hsub, hcont, hae, heqn⟩ :=
            hlifts (index d)
          obtain ⟨hmem, hproj⟩ := hpoint d
          exact ⟨hchart, hrows (base d), ht, hα, hball, hlift, hopen, hsub,
            hmem, hproj, hcont, hae, heqn⟩)
        b A₁ T₁ hcore hdist hactual
        p hp hp1 nextStep B₀ hB₀
        (fun d n => hfields (index d) n)
        mark hmark k l
    exact ⟨r, C₀, hr, hC₀, hlimit⟩
  · have hT (n m : ℕ) : T₁ n m = 0 :=
      hzero (A₁ n m) (T₁ n m) (hactual n m)
    have hread (d : I) (w : Model 4) : read d 0 w k l = 0 := by
      cases d with
      | inl c =>
        change (T c).continuousLinearMapAt ℝ ((χ c).symm w)
          ((0 : ASDClosedGraph.TwoForm E) ((χ c).symm w)
            ![chartFrame c w k, chartFrame c w l]) = 0
        exact map_zero ((T c).continuousLinearMapAt ℝ ((χ c).symm w))
      | inr s =>
        change (if hw : w ∈ atCover S s then
          actualOrdered S s 0 ⟨w, hw⟩ k l else 0) = 0
        split
        · exact zero_ordered_read S s _ k l
        · rfl
    refine ⟨1, 1, zero_lt_one, zero_lt_one, ?_⟩
    intro n
    refine ⟨fun _ => 0, ?_, zero_limit_control (Metric.ball y 1) p nextStep⟩
    intro z _
    have hfun :
        (fun m => actualAd (u₀ j₀ n z)
          (read (i j₀) (T₁ n m) (α j₀ z) k l)) = (fun _ : ℕ => (0 : V)) := by
      funext m
      rw [hT n m, hread, map_zero]
    rw [hfun]
    exact tendsto_const_nhds

end KnotHolonomy.ProofExecution20261113.OriginalTheFixedPhysicalLoopCoverControlsEveryChosenSupportLiftIncludingTheEmptyTuple
