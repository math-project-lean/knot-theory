import KnotHolonomy.ProofExecution20261113.OriginalOneObservationOnTheActualPhysicalSheetRecoversEveryGaugedFormInItsGenuineFrame
import KnotHolonomy.ProofExecution20261113.OriginalRegularWindowsReadEveryOrdinaryTargetAndItsActualPhysicalTangent
import KnotHolonomy.ProofExecution20261113.OriginalSectionReadsAreSurjectiveAlmostEverywhereOnEverySelectedPhysicalCore
import KnotHolonomy.ProofExecution20261113.OriginalBothPhysicalChartTypesSupplyTheActualTangentsAndSmoothAtomValuesForEveryTwoFormRead
import KnotHolonomy.ProofExecution20261113.OriginalTheTrueTwoFormOnBothPhysicalChartsIsOneSmoothGaugeObservationOfTheActualAtom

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
open OriginalRegularWindowsReadEveryOrdinaryTargetAndItsActualPhysicalTangent
open private smooth_coordinate_derivative from KnotHolonomy.ProofExecution20261113.OriginalBothPhysicalChartTypesSupplyTheActualTangentsAndSmoothAtomValuesForEveryTwoFormRead
open private original_rows_are_valid_on_the_centered_ball normalized_window_in_valid_chart
  section_observation_of_the_pair unitary_action_on_the_observed_pair
  from KnotHolonomy.ProofExecution20261113.OriginalTheTrueTwoFormOnBothPhysicalChartsIsOneSmoothGaugeObservationOfTheActualAtom
set_option maxRecDepth 155000
set_option synthInstance.maxHeartbeats 5700000
set_option maxHeartbeats 759000000

namespace KnotHolonomy.ProofExecution20261113.OriginalTheTrueVelocityExpansionOnBothKindsOfPhysicalChartsUsesOneSmoothObservation

universe u

section CoordinateTest

variable {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}

private theorem zero_form_is_self_dual
    (S : ASDSetup.Raw.{u} disk ν omega) :
    letI := S.completion.ambientCharts
    ∀ q : OriginalNativeCompactInteriorHolonomyEnergy.P S,
      ASDGeometry.hodgeAt S.completion S.metricData.metric q
        ((0 : ASDGeometry.TwoForm S.completion) q) =
        (0 : ASDGeometry.TwoForm S.completion) q := by
  let := S.completion.ambientCharts
  intro q
  apply ContinuousAlternatingMap.ext
  intro v
  simp [ASDGeometry.hodgeAt, ASDGeometry.raisedCoefficient,
    ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smulRight_apply]


/-- A coordinate test only. No loop or perturbation value enters the observation. -/
private theorem coordinate_test (S : ASDSetup.Raw.{u} disk ν omega)
    (a b : OriginalNativeCompactInteriorHolonomyEnergy.P S) (hb : a ∈ complementFrameDomain S.bundle b) :
    ∃ X : Atom S, X.frameChart = b ∧ a ∈ tsupport X.ζ := by
  let := S.completion.ambientCharts
  let := S.completion.ambientManifold
  let c := extChartAt (𝓡 4) a
  let D : Set (OriginalNativeCompactInteriorHolonomyEnergy.P S) := c.source ∩ complementFrameDomain S.bundle b
  have hD : IsOpen D :=
    (isOpen_extChartAt_source (I := 𝓡 4) a).inter
      (complementFrameDomain_open S.bundle b)
  have ha : a ∈ D := ⟨mem_extChartAt_source a, hb⟩
  have hsub : ({a} : Set (OriginalNativeCompactInteriorHolonomyEnergy.P S)) ⊆ D :=
    Set.singleton_subset_iff.mpr ha
  obtain ⟨ζ, ψ, hcompact, _, hsmooth, _, hζ, hψ, hone⟩ :=
    the_whole_actual_compact_loop_image_has_two_nested_smooth_cutoffs
      S.completion {a} D isCompact_singleton hD hsub
  have hψa : ψ a = 1 := hone a (Set.mem_singleton a)
  have hmem : a ∈ Function.support ψ := by
    show ψ a ≠ 0
    rw [hψa]
    exact one_ne_zero
  have hclosed : a ∈ tsupport ψ := subset_closure hmem
  have haζ : a ∈ {q | ζ q = 1} := interior_subset (hψ hclosed).2
  change ζ a = 1 at haζ
  have hmemζ : a ∈ Function.support ζ := by
    show ζ a ≠ 0
    rw [haζ]
    exact one_ne_zero
  have hzero : ASDAdjoint.modelMatrix (0 : ASDAdjoint.AdjointModel) =
      (0 : Matrix2) := by
    funext i j
    rfl
  have hread : ∀ q ∈ tsupport ζ, q ∈ c.source ∧ c q ∈ c.target := by
    intro q hq
    have hsource : q ∈ c.source := (hζ hq).1
    exact ⟨hsource, c.map_source hsource⟩
  have hframe : tsupport ζ ⊆ complementFrameDomain S.bundle b := by
    intro q hq
    exact (hζ hq).2
  let X : Atom S := {
    arity := 0
    baseChart := a
    frameChart := b
    ζ := ζ
    η := 0
    Φ := fun _ => 0
    Φambient := fun _ => 0
    parameterOpen := c.target
    parameterTimeOpen := Set.univ
    Q := fun i => Fin.elim0 i
    parameter_isOpen := isOpen_extChartAt_target a
    time_isOpen := isOpen_univ
    time_covers_core := Set.subset_univ _
    stableΦ := by
      intro z
      rfl
    smoothΦ := contDiff_const
    equivariantΦ := by
      intro g z
      change ASDAdjoint.modelMatrix 0 =
        (g : Matrix2) * ASDAdjoint.modelMatrix 0 * (g⁻¹ : SU2)
      rw [hzero, mul_zero, zero_mul]
    compactζ := hcompact
    smoothζ := hsmooth
    selfDualη := zero_form_is_self_dual S
    smoothη := by
      intro d index
      exact contDiffOn_const
    support_reads := hread
    smoothQ := by intro i; exact Fin.elim0 i
    smoothSlices := by intro i; exact Fin.elim0 i
    commonBase := by intro _chart q hq i; exact Fin.elim0 i
    actualLoopImage_in_normalizing_chart := by intro _chart q hq i; exact Fin.elim0 i
    actualOutput_in_normalizing_chart := hframe
  }
  exact ⟨X, rfl, subset_closure hmemζ⟩

end CoordinateTest

private theorem velocity_chart :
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
    let _ctr := fun i : I => Sum.elim (fun a : P => χ a a)
      (fun s => (C s).chart.chart.symm (Completion.surfaceMap disk s)) i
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
    ∀ (i : I) (α : Model 4 → Model 4) (ρ : Model 4 → P) (a : P)
      (X : Set (Model 4)) (y : Model 4),
      ρ y = a → IsOpen X → y ∈ X → ContDiffOn ℝ ∞ α X → MapsTo α X (valid i) →
      (∀ z ∈ X, proj i (α z) = (ρ z).val) →
      ∃ (Ω : Set E4) (d : E4 → E4) (h : Fin 4 → Fin 4 → E4 → ℝ),
        let v := fun (z : E4) (k : Fin 4) =>
          ∑ j : Fin 4, h k j z • (chartFrame a (d z) j : E4)
        IsOpen Ω ∧ y ∈ Ω ∧ Ω ⊆ X ∧ ContDiffOn ℝ ∞ d Ω ∧ MapsTo d Ω (χ a).target ∧
        (∀ z ∈ Ω, (χ a).symm (d z) = ρ z) ∧
        (∀ k j, ContDiffOn ℝ ∞ (h k j) Ω) ∧
        ∀ z ∈ Ω, ∀ (Y : ASDClosedGraph.TwoForm E) (k l : Fin 4),
          ∃ γ : ASDAdjoint.Section E,
            γ (ρ z) = Y (ρ z) ![v z k, v z l] ∧ obs i γ (α z) = read i Y (α z) k l := by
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
  intro I C χ T _ctr proj obs read valid i α ρ a X y hya hX hy hα hm hp
  let e := S4StereographicMetric.basis
  have hchange :=
    the_same_fixed_ordinary_target_admits_both_the_original_ordinary_and_the_off_axis_physical_changes
      S a Set.univ isOpen_univ
  cases i with
  | inl b =>
    have hpoint (z : Model 4) (hz : z ∈ X) : (χ b).symm (α z) = ρ z :=
      Subtype.ext (hp z hz)
    have hcenter : (χ b).symm (α y) ∈ (χ a).source := by
      rw [hpoint y hy, hya]
      exact mem_extChartAt_source a
    obtain ⟨F, h₀, _, ht, hF, _, hrows⟩ :=
      hchange.1 b Set.univ (α y) isOpen_univ (Set.mem_univ _) (hm hy) hcenter (Set.mem_univ _)
    let Ω := X ∩ α ⁻¹' F.source
    have hopen : IsOpen Ω :=
      hα.continuousOn.isOpen_inter_preimage hX F.open_source
    have hsub : Ω ⊆ X := fun _ hz => hz.1
    have hsrc : MapsTo α Ω F.source := fun _ hz => hz.2
    let β := fun z => F (α z)
    have hβ : ContDiffOn ℝ ∞ β Ω :=
      hF.comp (hα.mono hsub) hsrc
    have htgt : MapsTo β Ω (χ a).target := by
      intro z hz
      exact (ht (F.map_source (hsrc hz))).1
    have hbase (z : Model 4) (hz : z ∈ Ω) :
        (χ a).symm (β z) = ρ z := by
      exact (hrows (α z) hz.2).1.trans (hpoint z hz.1)
    let c := fun (z : Model 4) (i j : Fin 4) =>
      (fderiv ℝ (fun x => F x) (α z) (e i)).ofLp j
    have hc (i j : Fin 4) : ContDiffOn ℝ ∞ (fun z => c z i j) Ω :=
      (smooth_coordinate_derivative F hF (e i) j).comp (hα.mono hsub) hsrc
    let v : Model 4 → Fin 4 → Model 4 := fun z i =>
      ∑ j : Fin 4, c z i j • (chartFrame a (β z) j : Model 4)
    refine ⟨Ω, β, (fun i j z => c z i j), hopen, ⟨hy,h₀⟩, hsub, hβ, htgt, hbase, hc, ?_⟩
    intro z hz Y k l
    let q := (χ b).symm (α z)
    let u : Fin 4 → Model 4 := fun i => chartFrame b (α z) i
    have hu (i : Fin 4) : u i = v z i := (hrows (α z) hz.2).2.2 i
    let t := Y q ![u k,u l]
    let γ : ASDAdjoint.Section E :=
      Function.update (fun x => (0 : ASDAdjoint.Fiber E x)) q t
    have hγ : γ q = t := Function.update_self _ _ _
    refine ⟨γ, ?_, ?_⟩
    · have hval : ∀ x : P, q = x → γ x = Y x ![v z k,v z l] := by
        intro x he
        subst x
        rw [← hu k, ← hu l]
        exact hγ
      exact hval (ρ z) (hpoint z hz.1)
    · exact congrArg ((T b).continuousLinearMapAt ℝ q) hγ
  | inr s =>
    let D := atCover S s
    let p := ASDAdjoint.coverPoint ν (C s).chart
    have hD (z : Model 4) (hz : z ∈ X) : α z ∈ D := by
      refine ⟨hm hz, ?_⟩
      have he : ASDGeometry.uniformizingMap G ν (C s).chart (α z) =
          (ρ z).val := hp z hz
      rw [he]
      exact (ρ z).property
    have hpoint (z : Model 4) (hz : z ∈ X) :
        p ⟨α z,hD z hz⟩ = ρ z :=
      Subtype.ext (hp z hz)
    let w₀ : ↥D := ⟨α y,hD y hy⟩
    have hcenter : p w₀ ∈ (χ a).source := by
      have he : p w₀ = a := (hpoint y hy).trans hya
      rw [he]
      exact mem_extChartAt_source a
    obtain ⟨F, h₀, _, ht, hF, _, hrows⟩ :=
      hchange.2 s Set.univ w₀ isOpen_univ (Set.mem_univ _) hcenter (Set.mem_univ _)
    let Ω := X ∩ α ⁻¹' F.source
    have hopen : IsOpen Ω :=
      hα.continuousOn.isOpen_inter_preimage hX F.open_source
    have hsub : Ω ⊆ X := fun _ hz => hz.1
    have hsrc : MapsTo α Ω F.source := fun _ hz => hz.2
    let β := fun z => F (α z)
    have hβ : ContDiffOn ℝ ∞ β Ω :=
      hF.comp (hα.mono hsub) hsrc
    have htgt : MapsTo β Ω (χ a).target := by
      intro z hz
      exact (ht (F.map_source (hsrc hz))).1
    have hbase (z : Model 4) (hz : z ∈ Ω) :
        (χ a).symm (β z) = ρ z := by
      let w : ↥D := ⟨α z,hD z hz.1⟩
      exact (hrows w hz.2).1.trans (hpoint z hz.1)
    let c := fun (z : Model 4) (i j : Fin 4) =>
      (fderiv ℝ (fun x => F x) (α z) (e i)).ofLp j
    have hc (i j : Fin 4) : ContDiffOn ℝ ∞ (fun z => c z i j) Ω :=
      (smooth_coordinate_derivative F hF (e i) j).comp (hα.mono hsub) hsrc
    let v : Model 4 → Fin 4 → Model 4 := fun z i =>
      ∑ j : Fin 4, c z i j • (chartFrame a (β z) j : Model 4)
    refine ⟨Ω, β, (fun i j z => c z i j), hopen, ⟨hy,h₀⟩, hsub, hβ, htgt, hbase, hc, ?_⟩
    intro z hz Y k l
    have hd : α z ∈ atCover S s := hD z hz.1
    let w : ↥D := ⟨α z,hd⟩
    let q := p w
    let u : Fin 4 → Model 4 :=
      fun i => ASDAdjoint.coverTangent ν (C s).chart w (e i)
    have hu (i : Fin 4) : u i = v z i :=
      (hrows w hz.2).2.2 i
    let t := Y q ![u k,u l]
    let γ : ASDAdjoint.Section E :=
      Function.update (fun x => (0 : ASDAdjoint.Fiber E x)) q t
    have hγ : γ q = t := Function.update_self _ _ _
    refine ⟨γ, ?_, ?_⟩
    · have hval : ∀ x : P, q = x → γ x = Y x ![v z k,v z l] := by
        intro x he
        subst x
        rw [← hu k, ← hu l]
        exact hγ
      exact hval (ρ z) (hpoint z hz.1)
    · dsimp only [obs, read, Sum.elim]
      rw [dite_eq_left hd, dite_eq_left hd]
      exact congrArg ((C s).fiberIsometry w) hγ

theorem every_physical_sheet_reads_all_gauged_pairs_from_the_same_smooth_velocity_expansion :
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
    let M := Completion.Ambient disk
    let Frame := fun (i : I) (y : Model 4) (p : P) (A : E.Fiber p ≃ₗᵢ[ℂ] SU2Model) =>
      ∀ (γ : ASDAdjoint.Section E) (v : E.Fiber p),
        ASDAdjoint.AdjointFiber.toEnd SU2Model (obs i γ y) (A v) =
          A (ASDAdjoint.AdjointFiber.toEnd (E.Fiber p) (γ p) v)
    S.GeometryConditions →
    ∀ (x : ℕ → S.Configuration) (i : I) (R : ℝ) (A₀ : ℕ → Fin 4 → Model 4 → V)
      (L : Model 4 ≃L[ℝ] Model 4) (t : ℝ) (α : Model 4 ≃ₜ Model 4)
      (O : Set M) (X : Set (Model 4)) (y : Model 4) (a : P) (R' : ℝ) (A' : ℕ → Fin 4 → Model 4 → V),
      let q := proj i ∘ α
      let B₂ := Metric.ball (0 : Model 4) (1 / 8 : ℝ)
      let lifts := fun K : Set M => (α ⁻¹' valid i) ∩ q ⁻¹' K
      SameOriginalChartRows S x i R A₀ → SameOriginalChartRows S x (.inl a) R' A' →
      0 < t → (∀ z, α z = L (L.symm (ctr i) + t • z)) →
      α '' ClosedBall ⊆ Metric.ball (ctr i) R →
      (∀ K : Set M, IsCompact K → K ⊆ closure O →
        lifts K ⊆ B₂ ∧ q '' lifts K = K) →
      IsOpen X → X ⊆ B₂ → y ∈ X → q y = a.val →
      ∃ U : Set (Model 4),
        IsOpen U ∧ y ∈ U ∧ U ⊆ X ∧ InjOn q U ∧
        ∀ (b : P) (W : Set P), IsOpen W → a ∈ W → W ⊆ complementFrameDomain E b →
        ∃ (Z : Atom S) (Ω : Set E4) (d : E4 → E4)
          (h : Fin 4 → Fin 4 → E4 → ℝ) (J₀ : E4 → Matrix2 →L[ℝ] V),
          let ρ := fun z => (χ a).symm (d z)
          let v := fun (z : E4) (k : Fin 4) =>
            ∑ j : Fin 4, h k j z • (chartFrame a (d z) j : E4)
          let R₀ := restrictedFrame E b
          let U₀ := normalizedActualAdjointFrame E b
          let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
          Z.frameChart = b ∧
          IsOpen Ω ∧ y ∈ Ω ∧ Ω ⊆ U ∧ ContDiffOn ℝ ∞ d Ω ∧ MapsTo d Ω (χ a).target ∧
          ρ y = a ∧ MapsTo ρ Ω W ∧ (∀ z ∈ Ω, q z = (ρ z).val) ∧
          (∀ k j, ContDiffOn ℝ ∞ (h k j) Ω) ∧ ContDiffOn ℝ ∞ J₀ Ω ∧
          ∀ (u₀ : E4 → SU2) (g : P → SU2),
          (∀ z ∈ U, ∀ p : P, q z = p.val → ∀ B : E.Fiber p ≃ₗᵢ[ℂ] SU2Model,
            Frame i (α z) p B →
            let M₀ := op.symm ((B.symm.trans (R₀ p)).toContinuousLinearEquiv.toContinuousLinearMap)
            M₀ * star M₀ = 1 ∧ star M₀ * M₀ = 1 ∧
            (g p : Matrix2) = M₀ * (u₀ z : Matrix2) * star M₀) →
          ∀ z ∈ Ω, ∀ (Y : ASDClosedGraph.TwoForm E) (k l : Fin 4),
            J₀ z ((g (ρ z) : Matrix2) * matrixRead (U₀ (ρ z) (Y (ρ z) ![v z k, v z l])) *
              (((g (ρ z))⁻¹ : SU2) : Matrix2)) = actualAd (u₀ z) (read i Y (α z) k l) := by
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
  intro I C χ T ctr proj obs read valid M Frame hG x i R A₀ L t α O X y a R' A'
    q B₂ lifts hi hj ht hα himage hlifts hX hsmall hy hbase
  have hsmooth : ContDiff ℝ ∞ α :=
    (the_actual_section_evaluation_reads_every_adjoint_value_on_the_normalized_regular_and_axis_cores
      S hG x i R A₀ hi L t α ht hα himage).2.2.1
  have hvalid : Metric.ball (ctr i) R ⊆ valid i :=
    original_rows_are_valid_on_the_centered_ball S x i R A₀ hi
  obtain ⟨U, hU, hyU, hUX, hinj, hframes, hatoms⟩ :=
    one_open_physical_sheet_reads_every_gauged_form_in_every_actual_frame_by_the_same_smooth_linear_observation
      S hG x i R A₀ L t α O X y a R' A' hi hj ht hα himage hlifts hX hsmall hy hbase
  refine ⟨U, hU, hyU, hUX, hinj, ?_⟩
  intro b W hW haW hframeW
  obtain ⟨Z, hb, hsupport⟩ := coordinate_test S a b (hframeW haW)
  subst b
  obtain ⟨Ω, d, J₀, C₀, hΩ, hyΩ, hΩU, _, hρy, hρW, hproj,
    _, hJ, _, _, _, _, haction⟩ :=
    hatoms Z W hW haW hframeW hsupport
  let ρ := fun z => (χ a).symm (d z)
  have hm : MapsTo α Ω (valid i) :=
    normalized_window_in_valid_chart α (ctr i) R (valid i) X U Ω
      hvalid himage hsmall hUX hΩU
  obtain ⟨D, β, h, hD, hyD, hDΩ, hβ, htgt, heq, hc, hpairs⟩ :=
    velocity_chart S i α ρ a Ω y hρy hΩ hyΩ hsmooth.contDiffOn hm hproj
  let v := fun (z : E4) (k : Fin 4) =>
    ∑ j : Fin 4, h k j z • (chartFrame a (β z) j : E4)
  have hDU : D ⊆ U := hDΩ.trans hΩU
  have hmap : MapsTo (fun z => (χ a).symm (β z)) D W := by
    intro z hz
    change (χ a).symm (β z) ∈ W
    rw [heq z hz]
    exact hρW (hDΩ hz)
  have hbaseD (z : E4) (hz : z ∈ D) : q z = ((χ a).symm (β z)).val := by
    rw [heq z hz]
    exact hproj z (hDΩ hz)
  refine ⟨Z, D, β, h, J₀, rfl, hD, hyD, hDU, hβ, htgt, (heq y hyD).trans hρy,
    hmap, hbaseD, hc, hJ.mono hDΩ, ?_⟩
  intro u₀ g hg z hz Y k l
  have hzU : z ∈ U := hDU hz
  have hq : q z = (ρ z).val := hproj z (hDΩ hz)
  obtain ⟨B, hB⟩ := hframes z hzU (ρ z) hq
  obtain ⟨hsections, _, htransport⟩ := haction z (hDΩ hz) B hB
  have hunitary := hg z hzU (ρ z) hq B hB
  let b := AdjointUnitaryConjugation.adjointConjugation E (ρ z) B
  let f := fun γ : ASDAdjoint.Section E => obs i γ (α z)
  let r := read i Y (α z) k l
  have hread : b (Y (ρ z) ![v z k,v z l]) = r :=
    section_observation_of_the_pair S (ρ z) b f Y (v z) k l r
      hsections (hpairs z hz Y k l)
  let N := normalizedActualAdjointFrame E Z.frameChart (ρ z)
  let R₀ := restrictedFrame E Z.frameChart
  let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
  let M₀ := op.symm ((B.symm.trans (R₀ (ρ z))).toContinuousLinearEquiv.toContinuousLinearMap)
  let eval := fun p : P =>
    J₀ z ((g p : Matrix2) * matrixRead (normalizedActualAdjointFrame E Z.frameChart p
      (Y p ![v z k, v z l])) * (((g p)⁻¹ : SU2) : Matrix2))
  refine (congrArg eval (heq z hz)).trans ?_
  exact unitary_action_on_the_observed_pair S (ρ z) N b (J₀ z) M₀
    (u₀ z) (g (ρ z)) Y (v z) k l r htransport hunitary hread

end KnotHolonomy.ProofExecution20261113.OriginalTheTrueVelocityExpansionOnBothKindsOfPhysicalChartsUsesOneSmoothObservation
