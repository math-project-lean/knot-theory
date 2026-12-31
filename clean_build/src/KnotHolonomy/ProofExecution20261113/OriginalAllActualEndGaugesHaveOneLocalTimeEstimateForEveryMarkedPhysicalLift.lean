import KnotHolonomy.ProofExecution20261113.OriginalEachPhysicalGaugeOnTheOpenEndHasItsActualProjectedGradientAndTheSameCutEquation
import KnotHolonomy.ProofExecution20261113.OriginalTheTwoTrueProfilesOfEachTimedAtomHaveAllBoundsOnOneNeighborhoodInAClosedSlab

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

namespace KnotHolonomy.ProofExecution20261113.OriginalAllActualEndGaugesHaveOneLocalTimeEstimateForEveryMarkedPhysicalLift

universe u

private theorem transportRestriction {Knot : Representative} {disk : ImmersedDisk Knot}
    {ν : ℕ} {omega : ℝ} (S : ASDSetup.Raw.{u} disk ν omega)
    {A B : S.bundle.NativeConnection} (h : A = B) (R : EndRestrictionOutput S B) :
    ∃ R' : EndRestrictionOutput S A, R'.connection = R.connection := by
  cases h
  exact ⟨R, rfl⟩

theorem all_marked_physical_lifts_use_their_actual_projected_gradients_with_joint_low_and_high_bounds :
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
    ∀ (side : Bool),
    let Z₀ := Complement (ASDGeometry.endKnot (K := Knot) side)
    let loc := endSlice S.completion side
    let U := {p : P | ∃ r : Completion.PositiveTime, ∃ y : Z₀, p = loc r y}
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
    ∀ (C₀ : Set P), IsClosed C₀ →
      (∀ a ∈ C₀, a ∈ U → ∃ j, ∃ z ∈ X j, q j z = a.val) →
    ∀ (j : ι) (z₀ : E4) (a : P) (k l : Fin 4), z₀ ∈ X j → q j z₀ = a.val → a ∈ U →
    ∃ (Ω : Set E4) (r : E4 → Completion.PositiveTime) (y : E4 → Z₀)
      (b : Fin 3 → E4 → ℝ) (J₀ : E4 → Matrix2 →L[ℝ] V) (g₁ : ℕ → E4 → SU2),
      let ρ := fun z => loc (r z) (y z)
      IsOpen Ω ∧ z₀ ∈ Ω ∧ Ω ⊆ X j ∧ ρ z₀ = a ∧ (∀ z ∈ Ω, q j z = (ρ z).val) ∧
      (∀ m, ∀ z ∈ Ω, ∀ (Q₁ : FamilyAt Knot) (V₀ : ∀ e, SmoothGradientOutput ν (Q₁ e))
        (path : Bool → ℝ → Perturbation) (a₂ : ActualCore S)
        (R₀ : EndRestrictionOutput S (coreConnection S a₂)) (W : ASDClosedGraph.TwoForm E),
        actualTimedLift S Q₁ V₀ path (coreConnection S a₂) R₀ W →
        actualAd (u₀ j m z) (read (i j) (ASDClosedGraph.selfDualPart E S.metricData.metric W) (α j z) k l) =
        if hr : 1 < (r z).val then
          let G₀ := (V₀ side).gradient (path side (r z).val) (R₀.connection side (r z) hr)
          let L₀ := (g₁ m z : Matrix2)
          J₀ z (∑ h : Fin 3, b h z • (L₀ * G₀.val (y z)
            (patchedConeFrame (ASDGeometry.endKnot (K := Knot) side) (ν : ℝ) 1 (y z) h) * star L₀))
        else 0) ∧
    ((∀ᶠ t in 𝓝 (r z₀), ∀ y' : Z₀, loc t y' ∈ C₀) →
    let K := ASDGeometry.endKnot (K := Knot) side
    ∀ (G : IntrinsicGenerator K) (R₀ : ℝ), 0 < R₀ → R₀ < 1 → ContDiff ℝ ∞ G.disk_density.density →
      (∀ z : ℂ, R₀ ≤ ‖z‖ → G.disk_density.density z = 0) →
    ∀ (Q : ℕ → WeightedFamily K) (i₀ : ℕ → ℕ) (grad : ∀ m, SmoothGradientOutput ν (Q m)),
      (∀ m, (Q m).generator (i₀ m) = G) →
    ∀ (w : Bool → ℝ → ℝ) (u : Bool → ℕ → ℝ),
      (∀ j, ContDiff ℝ ∞ (w j)) → (∀ j, ∀ t ≤ 1, w j t = 0) →
      (∀ j m, |u j m| ≤ 1) →
    let raw := fun m n x =>
      if hr : 1 < (r x).val then
        let B := (R₁ m n).connection side (r x) hr
        let Y := (grad m).gradient (lp.single 1 (i₀ m) ((Q m).weight (i₀ m))) B
        let L := (g₁ m x : Matrix2)
        J₀ x (∑ k : Fin 3, b k x • (L * Y.val (y x) (patchedConeFrame K (ν : ℝ) 1 (y x) k) * star L))
      else 0
    let entry := fun m n x =>
      (w false (r x).val * u false m + w true (r x).val * u true m) • raw m n x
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
      (∀ x ∈ Metric.ball z₀ ρ, Tendsto (fun n => entry m n x) atTop (𝓝 (f x))) ∧
      low (Metric.ball z₀ ρ) L f ∧ (lastStep → third (Metric.ball z₀ ρ) L f)) := by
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
  intro I C χ T ctr proj read hG hν side Z₀ loc U B₂ e ι i R L t α X x A₀ A u₀ B q
    hrows hdata p hp hp1 nextStep lastStep control hcontrol controlled high hhigh hlast
    a₁ R₁ hconn hlim C₀ hC hcover j z₀ a k l hz₀ hqa ha
  obtain ⟨T₀, hcut, hframe, prepare⟩ :=
    every_true_singleton_in_the_common_corrected_frames_has_one_joint_low_and_translated_estimate S side
  let Λ := ULift.{u} {v : ι × E4 × P // v.2.1 ∈ X v.1 ∧ q v.1 v.2.1 = v.2.2.val ∧ v.2.2 ∈ U}
  let idx := fun ξ : Λ => ξ.down.val.1
  let pos := fun ξ : Λ => ξ.down.val.2.1
  let c := fun ξ : Λ => ξ.down.val.2.2
  let mark : Λ := ⟨⟨(j, z₀, a), hz₀, hqa, ha⟩⟩
  choose R' A' hrow using hrows
  choose hsign hchart ht hα himage hsm hX hsmall hA hae hQ using hdata
  have sheets := fun ξ : Λ =>
    the_projected_gradient_and_all_velocities_are_read_on_one_sheet_in_the_same_classical_gauge
      S hG hν side hcut x (i (idx ξ)) (R (idx ξ)) (A₀ (idx ξ)) (L (idx ξ)) (t (idx ξ))
      (α (idx ξ)) (X (idx ξ)) (pos ξ) (c ξ) (R' (c ξ)) (A' (c ξ))
      (hsign (idx ξ)) (hchart (idx ξ)) (hrow (c ξ)) (ht (idx ξ)) (hα (idx ξ))
      (himage (idx ξ)) (hsm (idx ξ)) ξ.down.property.2.2 (hX (idx ξ)) (hsmall (idx ξ))
      ξ.down.property.1 ξ.down.property.2.1 (A (idx ξ)) (hA (idx ξ)) (hae (idx ξ)) k l
  choose Z θ D H P₀ D₀ Ω r y b J₀
    hD _ htarget hO hanchor hcutO hD₀ _ _ hmap _ _ hpull
    hΩ hpos hsub hcenter hρ hq hr hrv hy hb hJ solve using sheets
  choose g observe deriv using (fun ξ : Λ => solve ξ (u₀ (idx ξ)) (B (idx ξ)) (hQ (idx ξ)))
  choose A₁ hA₁ using hconn
  choose R₂ hR₂ using (fun m n => transportRestriction S (hA₁ m n) (R₁ m n))
  let δ := fun m n => dist (actualCoreOf S (a₁ m n)) (x m)
  obtain ⟨g₁, hcorrect, estimate⟩ :=
    prepare Z θ c D (fun ξ => X (idx ξ)) D₀ H P₀
      (fun ξ => ⟨hD ξ, htarget ξ, hD₀ ξ, hmap ξ, hpull ξ⟩) hcutO
      p hp hp1 (fun ξ => B (idx ξ)) nextStep lastStep
      (fun ξ => hcontrol (idx ξ)) (fun h ξ => hhigh h (idx ξ))
      (fun m ξ => g ξ m) A₁ δ R₂ (fun _ _ => dist_nonneg) hlim (by
        intro m ξ ψ F M z hz
        obtain ⟨hd, heq⟩ := deriv ξ m z hz
        refine ⟨hd, ?_⟩
        intro v u f
        obtain ⟨N, hN, herr, hconv⟩ := heq v
        exact ⟨N, hN, fun n => herr (a₁ m n) (A₁ m n) (hA₁ m n),
          hconv (a₁ m) (A₁ m) (hA₁ m) (hlim m)⟩)
  let ρ := fun z => loc (r mark z) (y mark z)
  refine ⟨Ω mark, r mark, y mark, b mark, J₀ mark, fun m z => g₁ m mark (ρ z),
    hΩ mark, hpos mark, hsub mark, hcenter mark, hq mark, ?_, ?_⟩
  · intro m z hz
    have hmem := hρ mark hz
    obtain ⟨hT, hobs⟩ := hframe (ρ z) (hcutO mark _ hmem).1 (Z mark).frameChart
    exact observe mark m z hz (T₀ (Z mark).frameChart (ρ z)) (g₁ m mark (ρ z))
      hT hobs (hcorrect m mark (ρ z) hmem)
  intro hslab K gen R₀ hR hR1 hdens hzero Q i₀ grad hgen w u hw hoff hu
  obtain ⟨N, hN, hopen, htime⟩ := mem_nhds_iff.mp
    (show {t : Completion.PositiveTime | ∀ y' : Z₀, loc t y' ∈ C₀} ∈ 𝓝 (r mark z₀) from hslab)
  let W := Ω mark ∩ r mark ⁻¹' N
  have hW : IsOpen W := (hr mark).continuousOn.isOpen_inter_preimage (hΩ mark) hopen
  have hsubW : W ⊆ Ω mark := fun _ hz => hz.1
  have result := estimate hlast hν C₀ hC hO (by
      intro p₀ hp₀ hU
      obtain ⟨j₀, z, hz, he⟩ := hcover p₀ hp₀ hU
      let ξ : Λ := ⟨⟨(j₀, z, p₀), hz, he, hU⟩⟩
      exact ⟨ξ, hanchor ξ⟩)
    mark z₀ W (r mark) (y mark) hW ⟨hpos mark, htime⟩
    ((hr mark).mono hsubW) ((hy mark).mono hsubW)
    (fun _ hz => hN hz.2) (hρ mark (hpos mark))
    gen R₀ hR hR1 hdens hzero Q i₀ grad hgen (J₀ mark) (b mark)
    (fun s z => w s (r mark z).val) u ((hJ mark).mono hsubW)
    (fun t₀ => (hb mark t₀).mono hsubW)
    (fun s => (hw s).comp_contDiffOn ((hrv mark).mono hsubW))
    (fun s z _ => hoff s (r mark z).val) hu
  simp only [hR₂] at result
  exact result

end KnotHolonomy.ProofExecution20261113.OriginalAllActualEndGaugesHaveOneLocalTimeEstimateForEveryMarkedPhysicalLift
