import KnotHolonomy.ProofExecution20261113.OriginalThePhysicalGaugeReadingOfEveryAdjointValueIsOneSmoothLinearObservationOfTheNormalizedAtom
import KnotHolonomy.ProofExecution20261113.OriginalTheSameInjectiveSheetSuppliesTheActualFrameAndSmoothCoefficientsOnOneSupportedNeighborhood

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
open scoped Classical
set_option maxHeartbeats 499000000
set_option maxRecDepth 118000
set_option synthInstance.maxHeartbeats 4400000

namespace KnotHolonomy.ProofExecution20261113.OriginalOneObservationOnTheActualPhysicalSheetRecoversEveryGaugedFormInItsGenuineFrame

universe u

/-- On a single fiber the action on all vectors determines the adjoint
value in the specified complex frame. -/
private theorem adjoint_value_in_fixed_frame
    {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) :
    let E := S.bundle
    let P := ASDGeometry.Complement S.completion
    ∀ (p : P) (B : E.Fiber p ≃ₗᵢ[ℂ] SU2Model)
      (x : ASDAdjoint.Fiber E p) (v : V),
      (∀ w : E.Fiber p,
        ASDAdjoint.AdjointFiber.toEnd SU2Model v (B w) =
          B (ASDAdjoint.AdjointFiber.toEnd (E.Fiber p) x w)) →
      AdjointUnitaryConjugation.adjointConjugation E p B x = v := by
  intro E P p B x v hact
  let U := AdjointUnitaryConjugation.adjointConjugation E p B
  have hconj : ASDAdjoint.AdjointFiber.toEnd SU2Model (U x) =
      ASDAdjoint.conjugateInFrame E p B x :=
    congrFun (AdjointUnitaryConjugation.adjointConjugation_full_value E p B) x
  apply Subtype.ext
  change ASDAdjoint.AdjointFiber.toEnd SU2Model (U x) =
    ASDAdjoint.AdjointFiber.toEnd SU2Model v
  apply ContinuousLinearMap.ext
  intro w
  rw [hconj]
  change B (ASDAdjoint.AdjointFiber.toEnd (E.Fiber p) x (B.symm w)) =
    ASDAdjoint.AdjointFiber.toEnd SU2Model v w
  have heq := hact (B.symm w)
  rw [B.apply_symm_apply] at heq
  exact heq.symm

/-- Both section readings use the same evaluation map. Evaluation is
surjective because these tests range over all sections. -/
private theorem compare_every_fiber_value
    {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) :
    let E := S.bundle
    let P := ASDGeometry.Complement S.completion
    ∀ (p : P) (B : E.Fiber p ≃ₗᵢ[ℂ] SU2Model)
      (f : ASDAdjoint.Section E → V) (r : ASDAdjoint.Fiber E p → V),
      (∀ (γ : ASDAdjoint.Section E) (w : E.Fiber p),
        ASDAdjoint.AdjointFiber.toEnd SU2Model (f γ) (B w) =
          B (ASDAdjoint.AdjointFiber.toEnd (E.Fiber p) (γ p) w)) →
      (∀ γ, f γ = r (γ p)) →
      let B₀ := AdjointUnitaryConjugation.adjointConjugation E p B
      (∀ γ : ASDAdjoint.Section E, B₀ (γ p) = f γ) ∧
        ∀ v : ASDAdjoint.Fiber E p, r v = B₀ v := by
  classical
  intro E P p B f r hframe hread B₀
  have hsection (γ : ASDAdjoint.Section E) : B₀ (γ p) = f γ :=
    adjoint_value_in_fixed_frame S p B (γ p) (f γ) (hframe γ)
  refine ⟨hsection, ?_⟩
  intro v
  let zeroSection : ASDAdjoint.Section E := fun _ => 0
  let γ : ASDAdjoint.Section E := Function.update zeroSection p v
  have hv : γ p = v := Function.update_self p v zeroSection
  calc
    r v = r (γ p) := congrArg r hv.symm
    _ = f γ := (hread γ).symm
    _ = B₀ (γ p) := (hsection γ).symm
    _ = B₀ v := congrArg B₀ hv

/-- Restrict the full matrix observation along the given sheet with the
same constant, including points where the cutoff vanishes. -/
private theorem restrict_to_actual_sheet
    (Ω D : Set E4) (d : E4 → E4)
    (A : E4 → Matrix2 →L[ℝ] V) (C₀ : ℝ)
    (hd : MapsTo d Ω D)
    (hs : ContDiffOn ℝ ∞ d Ω)
    (hA : ContDiffOn ℝ ∞ A D)
    (hb : ∀ w ∈ D, ‖A w‖ ≤ C₀) :
    ContDiffOn ℝ ∞ (fun z => A (d z)) Ω ∧
    ∀ z ∈ Ω, ‖A (d z)‖ ≤ C₀ := by
  refine ⟨hA.comp hs hd, ?_⟩
  intro z hz
  exact hb (d z) (hd hz)

/-- Evaluate a two-form only after fixing the frame and the gauge relation.
This permits independent choices of the two tangent vectors. -/
private theorem evaluate_after_gauge_transport
    {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) :
    let G := S.completion
    letI := G.ambientCharts
    letI := G.ambientManifold
    let E := S.bundle
    let P := ASDGeometry.Complement G
    ∀ (p : P) (N r b : ASDAdjoint.Fiber E p → V)
      (A : Matrix2 →L[ℝ] V) (u₀ g : SU2),
      (∀ v, r v = b v) →
      (∀ v, A ((g : Matrix2) * matrixRead (N v) * ((g⁻¹ : SU2) : Matrix2)) =
        actualAd u₀ (r v)) →
      ∀ (Y : ASDClosedGraph.TwoForm E) (v : Fin 2 → TangentSpace (𝓡 4) p),
        A ((g : Matrix2) * matrixRead (N (Y p v)) * ((g⁻¹ : SU2) : Matrix2)) =
          actualAd u₀ (b (Y p v)) := by
  intro G
  let := G.ambientCharts
  let := G.ambientManifold
  intro E P p N r b A u₀ g hvalue hgauge Y v
  have hpair := hgauge (Y p v)
  exact hpair.trans (congrArg (actualAd u₀) (hvalue (Y p v)))


theorem one_open_physical_sheet_reads_every_gauged_form_in_every_actual_frame_by_the_same_smooth_linear_observation :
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
        (∀ z ∈ U, ∀ p : P, q z = p.val → ∃ B, Frame i (α z) p B) ∧
        ∀ (Z : Atom S) (W : Set P), IsOpen W → a ∈ W →
          W ⊆ complementFrameDomain E Z.frameChart → a ∈ tsupport Z.ζ →
        ∃ (Ω : Set E4) (d : E4 → E4) (J₀ : E4 → Matrix2 →L[ℝ] V) (C₀ : ℝ),
          let ρ := fun z => (χ a).symm (d z)
          let R₀ := restrictedFrame E Z.frameChart
          let U₀ := normalizedActualAdjointFrame E Z.frameChart
          let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
          IsOpen Ω ∧ y ∈ Ω ∧ Ω ⊆ U ∧ ContDiffOn ℝ ∞ d Ω ∧ ρ y = a ∧
          MapsTo ρ Ω W ∧ (∀ z ∈ Ω, q z = (ρ z).val) ∧
          0 < C₀ ∧ ContDiffOn ℝ ∞ J₀ Ω ∧ (∀ z ∈ Ω, ‖J₀ z‖ ≤ C₀) ∧
          ContDiffOn ℝ ∞ (fun z => χ Z.baseChart (ρ z)) Ω ∧
          ContDiffOn ℝ ∞ (fun z => Z.ζ (ρ z)) Ω ∧
          (∀ index : Fin 2 → Fin 4,
            ContDiffOn ℝ ∞ (fun z => Z.η (ρ z) (fun j => chartFrame a (d z) (index j))) Ω) ∧
          ∀ z ∈ Ω, ∀ B : E.Fiber (ρ z) ≃ₗᵢ[ℂ] SU2Model, Frame i (α z) (ρ z) B →
            let M₀ := op.symm ((B.symm.trans (R₀ (ρ z))).toContinuousLinearEquiv.toContinuousLinearMap)
            let B₀ := AdjointUnitaryConjugation.adjointConjugation E (ρ z) B
            (∀ γ : ASDAdjoint.Section E, B₀ (γ (ρ z)) = obs i γ (α z)) ∧
            (∀ v : ASDAdjoint.Fiber E (ρ z), J₀ z (matrixRead (U₀ (ρ z) v)) = B₀ v) ∧
            (M₀ * star M₀ = 1 → star M₀ * M₀ = 1 →
            ∀ u₀ g : SU2, (g : Matrix2) = M₀ * (u₀ : Matrix2) * star M₀ →
            ∀ (Y : ASDClosedGraph.TwoForm E) (v : Fin 2 → TangentSpace (𝓡 4) (ρ z)),
              J₀ z ((g : Matrix2) * matrixRead (U₀ (ρ z) (Y (ρ z) v)) * ((g⁻¹ : SU2) : Matrix2)) =
                actualAd u₀ (B₀ (Y (ρ z) v))) := by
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
  intro I C χ T ctr proj obs valid M Frame hG x i R A₀ L t α O X y a R' A'
    q B₂ lifts hi hj ht hα himage hlifts hX hsmall hy hbase
  obtain ⟨U, hU, hyU, hUX, hinj, hframes, hatoms⟩ :=
    one_genuine_sheet_supports_every_physical_frame_and_all_atom_coefficients_on_a_common_open_domain
      S hG x i R A₀ L t α O X y a R' A' hi hj ht hα himage hlifts hX hsmall hy hbase
  refine ⟨U, hU, hyU, hUX, hinj, hframes, ?_⟩
  intro Z W hW haW hframeW hsupport
  obtain ⟨Ω, D, d, τ, hΩ, hyΩ, hΩU, hD, htarget, hbaseSet, hdomain,
    hτ, hordinary, hmap, hdiff, hρy, hρW, hsheet, hchart, hζ, hη⟩ :=
    hatoms Z W hW haW hframeW hsupport
  obtain ⟨A, C₀, hpos, hA, hbound, hraw, hgauge, _⟩ :=
    one_fixed_smooth_observation_recovers_every_actual_gauged_reading_from_the_normalized_atom_matrix
      S a Z.frameChart D τ hD htarget hbaseSet hdomain hτ hordinary
  let ρ := fun z => (χ a).symm (d z)
  let J₀ := fun z => A (d z)
  have hproj (z : E4) (hz : z ∈ Ω) : q z = (ρ z).val :=
    (hsheet z hz).1
  obtain ⟨hJ, hnorm⟩ :=
    restrict_to_actual_sheet Ω D d A C₀ hmap hdiff hA hbound
  refine ⟨Ω, d, J₀, C₀, hΩ, hyΩ, hΩU, hdiff, hρy, hρW, hproj,
    hpos, hJ, hnorm, hchart, hζ, hη, ?_⟩
  intro z hz B hB M₀ B₀
  let r : ASDAdjoint.Fiber E (ρ z) → V :=
    fun v => τ (d z) ((T a).continuousLinearMapAt ℝ (ρ z) v)
  let N := normalizedActualAdjointFrame E Z.frameChart (ρ z)
  have hread (γ : ASDAdjoint.Section E) :
      obs i γ (α z) = r (γ (ρ z)) :=
    (hsheet z hz).2.1 γ
  obtain ⟨hsections, hvalues⟩ :=
    compare_every_fiber_value S (ρ z) B (fun γ => obs i γ (α z)) r hB hread
  have hw : d z ∈ D := hmap hz
  have hordinaryB := ((hsheet z hz).2.2 B).mpr hB
  refine ⟨hsections, ?_, ?_⟩
  · intro v
    have hphysical : J₀ z (matrixRead (N v)) = r v :=
      hraw (d z) hw v
    exact hphysical.trans (hvalues v)
  · intro hM hS u₀ g hg
    have htransport (v : ASDAdjoint.Fiber E (ρ z)) :
        J₀ z ((g : Matrix2) * matrixRead (N v) * ((g⁻¹ : SU2) : Matrix2)) =
          actualAd u₀ (r v) :=
      hgauge (d z) hw B hordinaryB hM hS u₀ g hg v
    exact evaluate_after_gauge_transport S (ρ z) N r B₀ (J₀ z) u₀ g hvalues htransport

end KnotHolonomy.ProofExecution20261113.OriginalOneObservationOnTheActualPhysicalSheetRecoversEveryGaugedFormInItsGenuineFrame
