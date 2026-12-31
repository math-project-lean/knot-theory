import KnotHolonomy.ProofExecution20261113.OriginalAllActualEndGaugesHaveOneLocalTimeEstimateForEveryMarkedPhysicalLift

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
open private inverse_change_smooth from
  KnotHolonomy.ProofExecution20261113.OriginalAChosenPhysicalLiftChangesSmoothlyToTheActualNormalizedLoopFrame
set_option maxHeartbeats 234000000
set_option maxRecDepth 92000
set_option synthInstance.maxHeartbeats 2900000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency.types false
open OriginalThePhysicalGaugeReadingOfEveryAdjointValueIsOneSmoothLinearObservationOfTheNormalizedAtom OriginalTheSameInjectiveSheetSuppliesTheActualFrameAndSmoothCoefficientsOnOneSupportedNeighborhood
open OriginalRegularAndBranchedGermsTransportTheSamePhysicalRowsAndAllSectionValues
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (ClosedBall)
open PhysicalTangentMetric PhysicalTangent
set_option maxHeartbeats 499000000
set_option maxRecDepth 118000
set_option synthInstance.maxHeartbeats 4400000
open OriginalBothPhysicalChartTypesSupplyTheActualTangentsAndSmoothAtomValuesForEveryTwoFormRead OriginalOneObservationOnTheActualPhysicalSheetRecoversEveryGaugedFormInItsGenuineFrame OriginalSectionReadsAreSurjectiveAlmostEverywhereOnEverySelectedPhysicalCore
open OriginalPerturbedPhysicalZeroSuppliesItsActualOrientedCurvedProjection (atCover actualOrdered)
open scoped Classical
set_option maxHeartbeats 579000000
set_option maxRecDepth 147000
open OriginalTheTrueVelocityExpansionOnBothKindsOfPhysicalChartsUsesOneSmoothObservation OriginalOnEachInjectivePhysicalWindowTheActualGaugeAndAllCutColumnVelocitiesHaveOneClassicalReading
open KnotHolonomy.Dots.Development.GaugeGeometry KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Dots.Development.ManifoldConnections
set_option maxRecDepth 150000
set_option synthInstance.maxHeartbeats 5400000
set_option maxHeartbeats 761000000
open OriginalOnePhysicalSheetSuppliesTheFullGaugeEquationAndVelocityObservationTogether OriginalEveryProjectedTimedPairIsOneActualThreeVelocityGradientBeforeTheChoiceOfWeights
open KnotHolonomy.Dots.Development.SphereIntegration hiding E4
open KnotHolonomy.Family.KnotComplement (Complement)
open KnotHolonomy.FullContracts20261013.FloerPerturbations (Perturbation)
open KnotHolonomy.FullContracts20261013.CobordismPerturbations (EndRestrictionOutput SmoothGradientOutput)
open OriginalFullPerturbedBodyHasItsActualEnergyControl (FamilyAt actualTimedLift)
open OriginalFullWeakCurvatureDeterminesOnePhysicalWindowAtEveryBasePoint (SameFullPhysicalInput)
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (MetricField)
open private endSlice from KnotHolonomy.ProofExecution20261113.OriginalASDPerturbedCoreHasItsActualEndRestrictions
set_option maxHeartbeats 934000000
set_option maxRecDepth 175000
set_option synthInstance.maxHeartbeats 7000000
set_option synthInstance.maxSize 7500
open OriginalEachPhysicalGaugeOnTheOpenEndHasItsActualProjectedGradientAndTheSameCutEquation OriginalTheTwoTrueProfilesOfEachTimedAtomHaveAllBoundsOnOneNeighborhoodInAClosedSlab
open KnotHolonomy.FullContracts20261013.FloerPerturbations (WeightedFamily IntrinsicGenerator)
open KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
set_option maxHeartbeats 1210000000
set_option maxRecDepth 186000
set_option synthInstance.maxHeartbeats 8400000
set_option synthInstance.maxSize 8000
open OriginalAllActualEndGaugesHaveOneLocalTimeEstimateForEveryMarkedPhysicalLift
open KnotHolonomy.Dots.Development.SingularAnalysis
set_option maxHeartbeats 1210000000
set_option maxRecDepth 185000

namespace KnotHolonomy.ProofExecution20261113.OriginalEveryPhysicalTimedSingletonHasBothRequiredOrdersIncludingAtTheAxisAndCut

universe u

theorem the_true_singletons_on_a_common_closed_time_slab_have_both_local_orders_at_every_mark :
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
    ∀ (hG : S.GeometryConditions), (ν : ℝ) ≠ 0 →
    let M := Completion.Ambient disk
    let Z := fun s => Complement (ASDGeometry.endKnot (K := Knot) s)
    let loc := fun s => endSlice S.completion s
    ∀ (time : M → Bool × ℝ) (H : ℕ → Set M) (P₀ : FamilyAt Knot)
      (cut bump : Bool → ℝ → ℝ),
    (∀ s r, ∀ y : Z s, time (loc s r y).val = (s, r.val)) →
    (∀ i, IsClosed (H i) ∧ ∀ p ∈ H i,
        ∃ (s : Bool) (r : Completion.PositiveTime) (y : Z s),
          1 ≤ r.val ∧ p = (loc s r y).val) →
    (∀ s i, ∃ R₀ : ℝ, 0 < R₀ ∧ R₀ < 1 ∧ ∀ z : ℂ, R₀ ≤ ‖z‖ →
      ((P₀ s).generator i).disk_density.density z = 0) →
    (∀ s, ContDiff ℝ ∞ (cut s) ∧ ContDiff ℝ ∞ (bump s) ∧
      ∀ t ≤ 1, cut s t = 0 ∧ bump s t = 0) →
    let B₂ := Metric.ball (0 : E4) (1 / 8 : ℝ)
    let e := S4StereographicMetric.basis
    ∀ {ι : Type} (i : ι → I) (R : ι → ℝ) (L : ι → E4 ≃L[ℝ] E4) (t : ι → ℝ)
      (α : ι → E4 ≃ₜ E4) (X : ι → Set E4) (x : ℕ → S.Configuration)
      (A₀ A : ι → ℕ → Fin 4 → E4 → V) (u₀ : ι → ℕ → E4 → SU2)
      (B : ι → ℕ → E4 → Fin 4 → V),
    let q := fun j => proj (i j) ∘ α j
    (∀ a : P, ∃ R' A', SameOriginalChartRows S x (.inl a) R' A') →
    (∀ j, (∃ (x' : ℕ → S.Configuration) (F' : ℕ → ASDClosedGraph.TwoForm E)
        (s' : ℝ) (g' : MetricField) (A' : ℕ → Fin 4 → E4 → V)
        (D' : ℕ → Fin 4 → Fin 4 → E4 → V),
        SameFullPhysicalInput S x' F' hG (i j) (R j) s' g' A' D') ∧
      SameOriginalChartRows S x (i j) (R j) (A₀ j) ∧
      0 < t j ∧ (∀ z, α j z = L j ((L j).symm (ctr (i j)) + t j • z)) ∧
      α j '' ClosedBall ⊆ Metric.ball (ctr (i j)) (R j) ∧ ContDiff ℝ ∞ (α j) ∧
      IsOpen (X j) ∧ X j ⊆ B₂ ∧
      (∀ n k, ContinuousOn (A j n k) (X j)) ∧
      (∀ᵐ z ∂(volume : Measure E4).restrict (X j),
        ∀ n k, A j n k z = t j • ∑ s : Fin 4, (L j (e k)) s • A₀ j n s (α j z)) ∧
      ∀ n, let Q := fun z => (u₀ j n z : Matrix2)
           ContDiffOn ℝ 1 Q (X j) ∧ ∀ z ∈ X j, ∀ k,
             fderiv ℝ Q z (e k) = Q z * matrixRead (A j n k z) -
               matrixRead (B j n z k) * Q z) →
    ∀ (p : ℝ), 0 < p → p ≤ 1 →
    ∀ (nextStep lastStep : Prop),
      let control := fun (L : ℝ) (W : Set (Model 4)) (a : Model 4 → (Fin 4 → V)) =>
        (∀ x ∈ W, ‖a x‖ ≤ L) ∧
        (∀ x ∈ W, ∀ y ∈ W, ‖a x - a y‖ ≤ L * dist x y ^ p) ∧
        (nextStep →
          (∀ x ∈ W, HasFDerivAt a (fderiv ℝ a x) x ∧ ‖fderiv ℝ a x‖ ≤ L) ∧
          ∀ x ∈ W, ∀ y ∈ W, ‖fderiv ℝ a x - fderiv ℝ a y‖ ≤ L * dist x y ^ p)
      (∀ j (U : Set (Model 4)), IsCompact U → U ⊆ X j →
        ∀ᶠ L : ℝ in atTop, ∀ n, control L U (B j n)) →
    let controlled := fun {J : Type} [NormedAddCommGroup J] [NormedSpace ℝ J]
        (L : ℝ) (W : Set (Model 4)) (p : ℝ) (a : Model 4 → J) =>
      (∀ x ∈ W, ‖a x‖ ≤ L) ∧
      (∀ x ∈ W, ∀ y ∈ W, ‖a x - a y‖ ≤ L * dist x y ^ p) ∧
      (∀ x ∈ W, HasFDerivAt a (fderiv ℝ a x) x ∧ ‖fderiv ℝ a x‖ ≤ L) ∧
      ∀ x ∈ W, ∀ y ∈ W, ‖fderiv ℝ a x - fderiv ℝ a y‖ ≤ L * dist x y ^ p
    let high := fun (L : ℝ) (W : Set (Model 4)) (a : Model 4 → (Fin 4 → V)) =>
      controlled L W 1 a ∧ controlled L W (1/4) a ∧ controlled L W (1/4) (fderiv ℝ a)
    (lastStep → ∀ j (U : Set (Model 4)), IsCompact U → U ⊆ X j →
        ∀ᶠ L : ℝ in atTop, ∀ n, high L U (B j n)) →
    (lastStep → p = 1 ∧ nextStep) →
    ∀ (a₁ : ℕ → ℕ → ActualCore S)
      (R₁ : ∀ m n, EndRestrictionOutput S (coreConnection S (a₁ m n))),
    (∀ m n, ∃ A₁ : ASDConfiguration.SmoothSU2Connection E,
      A₁.val.val = coreConnection S (a₁ m n)) →
    (∀ m, Tendsto (fun n => dist (actualCoreOf S (a₁ m n)) (x m)) atTop (𝓝 0)) →
    ∀ (K : Set E4) (j : ι) (k l : Fin 4), K ⊆ X j →
      ContinuousOn (q j) (X j) →
    (∃ C₀ : Set M, IsClosed C₀ ∧
      (∀ a : P, a.val ∈ C₀ → ∃ j', ∃ z ∈ X j', q j' z = a.val) ∧
      ∀ s (r : Completion.PositiveTime) (y : Z s), 1 ≤ r.val →
        (loc s r y).val ∈ q j '' K →
        ∀ᶠ t in 𝓝 r, ∀ y' : Z s, (loc s t y').val ∈ C₀) →
    ∀ (i₀ : ℕ) (Q : ℕ → FamilyAt Knot)
      (grad : ∀ m s, SmoothGradientOutput ν (Q m s)) (u v : ℕ → Bool → ℝ)
      (Y : ℕ → ℕ → ASDClosedGraph.TwoForm E),
      (∀ m s, (Q m s).generator i₀ = (P₀ s).generator i₀) →
      (∀ m s, |u m s| ≤ 1 ∧ |v m s| ≤ 1) →
      (∀ m n, actualTimedLift S (Q m) (grad m)
        (fun s _ => lp.single 1 i₀ ((Q m s).weight i₀))
        (coreConnection S (a₁ m n)) (R₁ m n) (Y m n)) →
    let row := fun m n z =>
      let s := (time (q j z)).1
      let τ := (time (q j z)).2
      (cut s τ * u m s + bump s τ * v m s) • actualAd (u₀ j m z)
        (read (i j) (ASDClosedGraph.selfDualPart E S.metricData.metric (Y m n)) (α j z) k l)
    (∀ m n, ∀ z ∈ X j, q j z ∉ H i₀ → row m n z = 0) →
    ∀ z₀ ∈ K,
    let low := fun {F₁ : Type} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
        (W : Set (Model 4)) (L : ℝ) (f : Model 4 → F₁) =>
      (∀ x ∈ W, ‖f x‖ ≤ L) ∧
      (∀ x ∈ W, ∀ y ∈ W, ‖f x - f y‖ ≤ L * dist x y ^ p) ∧
      (nextStep →
        (∀ x ∈ W, HasFDerivAt f (fderiv ℝ f x) x ∧ ‖fderiv ℝ f x‖ ≤ L) ∧
        ∀ x ∈ W, ∀ y ∈ W, ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ L * dist x y ^ p)
    let diff := fun (f : Model 4 → V) (x y h : Model 4) =>
      (f (x+h) - f x) - (f (y+h) - f y)
    let third := fun (K : Set (Model 4)) (C : ℝ) (f : Model 4 → V) =>
      ∀ x ∈ K, ∀ y ∈ K, ∀ h v : Model 4, ‖v‖ ≤ 1 →
        x+h ∈ K → y+h ∈ K → x+v ∈ K → y+v ∈ K →
        x+v+h ∈ K → y+v+h ∈ K →
        ‖diff f (x+v) (y+v) h - diff f x y h‖ ≤
          C * (‖h‖ * dist x y * ‖v‖ ^ (1/4 : ℝ))
    ∃ ρ L : ℝ, 0 < ρ ∧ 0 < L ∧ ∀ m, ∃ f : Model 4 → V,
      (∀ x ∈ Metric.ball z₀ ρ, Tendsto (fun n => row m n x) atTop (𝓝 (f x))) ∧
      low (Metric.ball z₀ ρ) L f ∧ (lastStep → third (Metric.ball z₀ ρ) L f) := by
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
  intro I C χ T ctr proj read hG hν M Z loc time H P₀ cut bump htime hH hdisk hcut
    B₂ e ι i R L t α X x A₀ A u₀ B q hrows hdata p hp hp1 nextStep lastStep
    control hcontrol controlled high hhigh hlast a₁ R₁ hconn hlim K j k l hK hq hslab
    i₀ Q grad u v Y hgen huv hlift row hoff z₀ hz₀ low diff third
  have hx := hK hz₀
  by_cases hmark : q j z₀ ∈ H i₀
  · obtain ⟨s, τ, y₀, hτ, he⟩ := (hH i₀).2 _ hmark
    obtain ⟨C₀, hC, hcover, hnear⟩ := hslab
    let D : Set P := Subtype.val ⁻¹' C₀
    obtain ⟨Ω, r, y, b, J₀, g₁, hΩ, hz, _, hcenter, hproj, hread, estimate⟩ :=
      all_marked_physical_lifts_use_their_actual_projected_gradients_with_joint_low_and_high_bounds
        S hG hν s i R L t α X x A₀ A u₀ B hrows hdata p hp hp1 nextStep lastStep
        hcontrol hhigh hlast a₁ R₁ hconn hlim D (hC.preimage continuous_subtype_val)
        (fun a ha _ => hcover a ha) j z₀ (loc s τ y₀) k l hx he ⟨τ, y₀, rfl⟩
    have hsame : r z₀ = τ := by
      apply Subtype.ext
      have hh : time (loc s (r z₀) (y z₀)).val = time (loc s τ y₀).val :=
        congrArg (fun a : P => time a.val) hcenter
      rw [htime, htime] at hh
      exact congrArg Prod.snd hh
    have hfull : ∀ᶠ t' in 𝓝 (r z₀), ∀ y' : Z s, loc s t' y' ∈ D := by
      rw [hsame]
      exact hnear s τ y₀ hτ ⟨z₀, hz₀, he⟩
    let gen := (P₀ s).generator i₀
    obtain ⟨R₀, hR, hR1, hzero⟩ := hdisk s i₀
    have hsm : ContDiff ℝ ∞ gen.disk_density.density := by
      apply contDiff_iff_contDiffAt.mpr
      intro z
      rcases le_or_gt ‖z‖ 1 with hz' | hz'
      · exact gen.disk_density.smooth_at z hz'
      have hc : ContDiffAt ℝ ∞ (fun _ : ℂ => (0 : ℝ)) z := contDiffAt_const
      apply hc.congr_of_eventuallyEq
      filter_upwards [(show ContinuousAt (fun w : ℂ => ‖w‖) z from continuous_norm.continuousAt).eventually
        (lt_mem_nhds (hR1.trans hz'))] with z' hz''
      exact hzero z' (le_of_lt hz'')
    let w := fun c : Bool => if c then bump s else cut s
    let d := fun (c : Bool) (m : ℕ) => if c then v m s else u m s
    have hw : ∀ c, ContDiff ℝ ∞ (w c) := by
      intro c
      cases c
      · exact (hcut s).1
      · exact (hcut s).2.1
    have hstop : ∀ c, ∀ t' ≤ 1, w c t' = 0 := by
      intro c t' ht
      cases c
      · exact ((hcut s).2.2 t' ht).1
      · exact ((hcut s).2.2 t' ht).2
    have hd : ∀ c m, |d c m| ≤ 1 := by
      intro c m
      cases c
      · exact (huv m s).1
      · exact (huv m s).2
    obtain ⟨ρ, N, hρ, hN, hf⟩ := estimate hfull gen R₀ hR hR1 hsm hzero
      (fun m => Q m s) (fun _ => i₀) (fun m => grad m s) (fun m => hgen m s)
      w d hw hstop hd
    obtain ⟨δ, hδ, hin⟩ := Metric.isOpen_iff.mp hΩ z₀ hz
    have hsmall : Metric.ball z₀ (min δ ρ) ⊆ Metric.ball z₀ ρ :=
      Metric.ball_subset_ball (min_le_right _ _)
    have hinside : Metric.ball z₀ (min δ ρ) ⊆ Ω :=
      (Metric.ball_subset_ball (min_le_left _ _)).trans hin
    refine ⟨min δ ρ, N, lt_min hδ hρ, hN, ?_⟩
    intro m
    obtain ⟨f, hf₀, ⟨hf₁, hf₂, hf₃⟩, hf₄⟩ := hf m
    refine ⟨f, ?_, ⟨fun z hz' => hf₁ z (hsmall hz'),
      fun z hz' z' hz'' => hf₂ z (hsmall hz') z' (hsmall hz''), ?_⟩, ?_⟩
    · intro z hz'
      refine (hf₀ z (hsmall hz')).congr' (Eventually.of_forall ?_)
      intro n
      symm
      have htz : time (q j z) = (s, (r z).val) :=
        (congrArg time (hproj z (hinside hz'))).trans (htime s (r z) (y z))
      dsimp only [row]
      rw [htz, hread m z (hinside hz') (Q m) (grad m)
        (fun s' _ => lp.single 1 i₀ ((Q m s').weight i₀)) (a₁ m n) (R₁ m n) (Y m n)
        (hlift m n)]
      <;> rfl
    · intro h
      exact ⟨fun z hz' => (hf₃ h).1 z (hsmall hz'),
        fun z hz' z' hz'' => (hf₃ h).2 z (hsmall hz') z' (hsmall hz'')⟩
    · intro h z hz' z' hz'' a c hc ha ha' hc₁ hc₂ hac hac'
      exact hf₄ h z (hsmall hz') z' (hsmall hz'') a c hc (hsmall ha) (hsmall ha')
        (hsmall hc₁) (hsmall hc₂) (hsmall hac) (hsmall hac')
  · have hX : IsOpen (X j) := (hdata j).2.2.2.2.2.2.1
    have ho := hq.isOpen_inter_preimage hX (hH i₀).1.isOpen_compl
    obtain ⟨ρ, hρ, hin⟩ := Metric.isOpen_iff.mp ho z₀ ⟨hx, hmark⟩
    refine ⟨ρ, 1, hρ, zero_lt_one, ?_⟩
    intro m
    refine ⟨fun _ => 0, ?_, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro z hz
      exact tendsto_const_nhds.congr' (Eventually.of_forall fun n =>
        (hoff m n z (hin hz).1 (hin hz).2).symm)
    · intro z _
      rw [norm_zero]
      exact zero_le_one
    · intro z _ z' _
      rw [sub_self, norm_zero]
      positivity
    · intro _
      constructor
      · intro z _
        rw [fderiv_const_apply, norm_zero]
        exact ⟨by fun_prop, zero_le_one⟩
      · intro z _ z' _
        rw [fderiv_const_apply, fderiv_const_apply, sub_self, norm_zero]
        positivity
    · intro _ z _ z' _ a c _ _ _ _ _ _ _
      simp only [diff, sub_self, norm_zero]
      positivity

end KnotHolonomy.ProofExecution20261113.OriginalEveryPhysicalTimedSingletonHasBothRequiredOrdersIncludingAtTheAxisAndCut
