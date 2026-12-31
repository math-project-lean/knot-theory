import KnotHolonomy.ProofExecution20261113.OriginalEachPhysicalLiftHasOneInjectiveSheetWithSmoothActualAtomCoefficientsAndOrdinaryReadings
import KnotHolonomy.ProofExecution20261113.OriginalPhysicalChartsRealizeAllSectionReadingsInOneGenuineUnitaryFrame

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle Module
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold BigOperators Bundle ENNReal NNReal InnerProductSpace
open KnotHolonomy.ProofExecution20261113
open OriginalUnitBallDilationPreservesItsActualFormFiberNorms (V)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (bracket matrixRead)
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalAffineLiftPairsKeepTheirActualValueAndGaugeLawAtEveryScale
open scoped Matrix Matrix.Norms.Elementwise Classical
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 21000
set_option maxHeartbeats 37000000
set_option synthInstance.maxHeartbeats 1500000
open OriginalRegularAndBranchedGermsTransportTheSamePhysicalRowsAndAllSectionValues
open OriginalNativeRealizationsAndTheirReferenceRowsAgreeOnTheActualCover
open OriginalSmoothFourDimensionalOverlapTransfersAllActualCompactTests
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (Ball ClosedBall)
open OriginalNormalizedOverlapKeepsTheActualPhysicalUnitaryAndReferenceDifference

open OriginalSectionReadsAreSurjectiveAlmostEverywhereOnEverySelectedPhysicalCore
set_option maxRecDepth 38000
set_option maxHeartbeats 98000000
open OriginalNativeCompactInteriorHolonomyEnergy (Atom)
open KnotHolonomy.Dots.Development.ManifoldConnections
open PhysicalTangentMetric PhysicalTangent
set_option maxHeartbeats 408000000
set_option maxRecDepth 94000
set_option synthInstance.maxHeartbeats 3600000
open OriginalEachPhysicalLiftHasOneInjectiveSheetWithSmoothActualAtomCoefficientsAndOrdinaryReadings OriginalPhysicalChartsRealizeAllSectionReadingsInOneGenuineUnitaryFrame
open private complementFrameDomain from
  KnotHolonomy.ProofExecution20261113.SmoothSU2ReferenceConstruction
set_option maxHeartbeats 355000000
set_option maxRecDepth 109000

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSameInjectiveSheetSuppliesTheActualFrameAndSmoothCoefficientsOnOneSupportedNeighborhood

universe u

/-- Only the ordinary target is restricted by the chosen bundle frame.
Continuity on that target suffices for the open preimage construction. -/
private theorem ordinary_frame_window
    {P : Type*} [TopologicalSpace P]
    (ψ : Model 4 → P)
    (D₀ : Set (Model 4)) (W : Set P)
    (w : Model 4) (a : P)
    (hD₀ : IsOpen D₀)
    (hw : w ∈ D₀)
    (hψ : ContinuousOn ψ D₀)
    (hcenter : ψ w = a)
    (hW : IsOpen W)
    (ha : a ∈ W) :
    let D := D₀ ∩ ψ ⁻¹' W
    IsOpen D ∧ w ∈ D ∧ D ⊆ D₀ ∧ MapsTo ψ D W := by
  intro D
  have hpre : w ∈ ψ ⁻¹' W := by
    change ψ w ∈ W
    rw [hcenter]
    exact ha
  have hsub : D ⊆ D₀ := fun _ hz => hz.1
  have hmap : MapsTo ψ D W := fun _ hz => hz.2
  exact ⟨hψ.isOpen_inter_preimage hD₀ hW, ⟨hw, hpre⟩, hsub, hmap⟩

/-- The atom's own open set can be shrunk without losing the marked
lift. Its image belongs to the domain of the ordinary frame. -/
private theorem supported_window
    {P : Type*}
    (ψ : Model 4 → P)
    (d : Model 4 → Model 4)
    (U Ω₀ D : Set (Model 4)) (W : Set P)
    (y : Model 4)
    (hΩ₀ : IsOpen Ω₀)
    (hy : y ∈ Ω₀)
    (hsub : Ω₀ ⊆ U)
    (hd : ContDiffOn ℝ ∞ d U)
    (hD : IsOpen D)
    (hdy : d y ∈ D)
    (hW : MapsTo ψ D W) :
    let Ω := Ω₀ ∩ d ⁻¹' D
    IsOpen Ω ∧ y ∈ Ω ∧ Ω ⊆ Ω₀ ∧ Ω ⊆ U ∧
      MapsTo d Ω D ∧ ContDiffOn ℝ ∞ d Ω ∧ MapsTo (ψ ∘ d) Ω W := by
  intro Ω
  have hcontinuous : ContinuousOn d Ω₀ :=
    (hd.mono hsub).continuousOn
  have hopen : IsOpen Ω :=
    hcontinuous.isOpen_inter_preimage hΩ₀ hD
  have hatom : Ω ⊆ Ω₀ := fun _ hz => hz.1
  have hsheet : Ω ⊆ U := hatom.trans hsub
  have hmap : MapsTo d Ω D := fun _ hz => hz.2
  have hphysical : MapsTo (ψ ∘ d) Ω W :=
    fun _ hz => hW (hmap hz)
  exact ⟨hopen, ⟨hy, hdy⟩, hatom, hsheet, hmap, hd.mono hsheet, hphysical⟩

/-- Transfer existence back through the inverse of the sheet. Keeping
the frame type indexed by the ordinary coordinate allows the inverse
identity to transport its whole fiber at once. -/
private theorem inverse_frame_supply
    (d H : Model 4 → Model 4)
    (U D₀ D : Set (Model 4))
    (B : Model 4 → Type*)
    (frame : ∀ z, B z → Prop)
    (hD : D ⊆ D₀)
    (hH : MapsTo H D₀ U)
    (hinv : RightInvOn H d D₀)
    (hsupply : ∀ z ∈ U, ∃ b, frame (d z) b) :
    ∀ w ∈ D, ∃ b, frame w b := by
  intro w hw
  have htarget : w ∈ D₀ := hD hw
  have hsource : H w ∈ U := hH htarget
  have hcompatible : ∃ b, frame (d (H w)) b :=
    hsupply (H w) hsource
  have heq : d (H w) = w := hinv htarget
  rw [heq] at hcompatible
  exact hcompatible

/-- The same complex isometry intertwines both readings. The argument
is pointwise in the section, so the frame never depends on that section. -/
private theorem same_frame_law
    {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) :
    let E := S.bundle
    let P := ASDGeometry.Complement S.completion
    ∀ (p : P) (f g : ASDAdjoint.Section E → V)
      (B : E.Fiber p ≃ₗᵢ[ℂ] SU2Model),
      (∀ γ, f γ = g γ) →
      ((∀ (γ : ASDAdjoint.Section E) (v : E.Fiber p),
        ASDAdjoint.AdjointFiber.toEnd SU2Model (g γ) (B v) =
          B (ASDAdjoint.AdjointFiber.toEnd (E.Fiber p) (γ p) v)) ↔
       (∀ (γ : ASDAdjoint.Section E) (v : E.Fiber p),
        ASDAdjoint.AdjointFiber.toEnd SU2Model (f γ) (B v) =
          B (ASDAdjoint.AdjointFiber.toEnd (E.Fiber p) (γ p) v))) := by
  intro E P p f g B hfg
  have heq : f = g := funext hfg
  rw [heq]

theorem one_genuine_sheet_supports_every_physical_frame_and_all_atom_coefficients_on_a_common_open_domain :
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
        ∃ (Ω D : Set (Model 4)) (d : Model 4 → Model 4) (τ : Model 4 → V ≃ₗᵢ[ℝ] V),
          let ψ := (χ a).symm
          let ρ := fun z => ψ (d z)
          let read := fun z (Y : ASDAdjoint.Section E) =>
            τ z ((T a).continuousLinearMapAt ℝ (ψ z) (Y (ψ z)))
          let frame := fun z (B : E.Fiber (ψ z) ≃ₗᵢ[ℂ] SU2Model) =>
            ∀ (γ : ASDAdjoint.Section E) (v : E.Fiber (ψ z)),
              ASDAdjoint.AdjointFiber.toEnd SU2Model (read z γ) (B v) =
                B (ASDAdjoint.AdjointFiber.toEnd (E.Fiber (ψ z)) (γ (ψ z)) v)
          IsOpen Ω ∧ y ∈ Ω ∧ Ω ⊆ U ∧ IsOpen D ∧ D ⊆ (χ a).target ∧
          MapsTo ψ D (T a).baseSet ∧ MapsTo ψ D (complementFrameDomain E Z.frameChart) ∧
          ContDiffOn ℝ ∞ (fun z => (τ z).toContinuousLinearEquiv.toContinuousLinearMap) D ∧
          (∀ z ∈ D, ∃ B, frame z B) ∧
          MapsTo d Ω D ∧ ContDiffOn ℝ ∞ d Ω ∧ ρ y = a ∧ MapsTo ρ Ω W ∧
          (∀ z ∈ Ω, q z = (ρ z).val ∧
            (∀ Y, obs i Y (α z) = read (d z) Y) ∧
            ∀ B, frame (d z) B ↔ Frame i (α z) (ρ z) B) ∧
          ContDiffOn ℝ ∞ (fun z => χ Z.baseChart (ρ z)) Ω ∧
          ContDiffOn ℝ ∞ (fun z => Z.ζ (ρ z)) Ω ∧
          ∀ index : Fin 2 → Fin 4,
            ContDiffOn ℝ ∞ (fun z => Z.η (ρ z) (fun j => chartFrame a (d z) (index j))) Ω := by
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
  obtain ⟨U, D₀, d, H, τ, hU, hyU, hUX, hinj, hD₀, hw, htgt, htriv,
    _, hH, _, hinv, hdy, hd, _, hτ, _, hsections, hatoms⟩ :=
    around_the_actual_lift_one_injective_sheet_transports_all_sections_and_the_actual_smooth_atom_coefficients
      S hG x i R A₀ L t α X y a R' A' hi hj ht hα himage hX hsmall hy hbase
  obtain ⟨hframes, _, _⟩ :=
    actual_normalized_windows_have_unitary_readings_on_every_off_axis_lift_and_above_every_physical_support_point
      S hG x i R A₀ L t α O hi ht hα himage hlifts
  have hwhole : ∀ z ∈ U, ∀ p : P, q z = p.val → ∃ B, Frame i (α z) p B := by
    intro z hz p hp
    have hz₂ : z ∈ B₂ := hsmall (hUX hz)
    exact hframes z hz₂ p hp
  refine ⟨U, hU, hyU, hUX, hinj, hwhole, ?_⟩
  intro Z W hW haW hframeW hsupport
  let ψ := (χ a).symm
  let ρ := fun z => ψ (d z)
  let read := fun z (Y : ASDAdjoint.Section E) =>
    τ z ((T a).continuousLinearMapAt ℝ (ψ z) (Y (ψ z)))
  let frame := fun z (B : E.Fiber (ψ z) ≃ₗᵢ[ℂ] SU2Model) =>
    ∀ (γ : ASDAdjoint.Section E) (v : E.Fiber (ψ z)),
      ASDAdjoint.AdjointFiber.toEnd SU2Model (read z γ) (B v) =
        B (ASDAdjoint.AdjointFiber.toEnd (E.Fiber (ψ z)) (γ (ψ z)) v)
  have hcenter : ψ (χ a a) = a :=
    extChartAt_to_inv (I := 𝓡 4) a
  have hρy : ρ y = a := by
    change ψ (d y) = a
    rw [hdy]
    exact hcenter
  have hψ : ContinuousOn ψ D₀ :=
    ((contMDiffOn_extChartAt_symm (I := 𝓡 4) (n := ∞) a).mono htgt).continuousOn
  let D := D₀ ∩ ψ ⁻¹' W
  obtain ⟨hD, hwD, hsubD, hψW⟩ :=
    ordinary_frame_window ψ D₀ W (χ a a) a hD₀ hw hψ hcenter hW haW
  have htarget : D ⊆ (χ a).target := hsubD.trans htgt
  have hbaseSet : MapsTo ψ D (T a).baseSet :=
    fun z hz => htriv z (hsubD hz)
  have hdomain : MapsTo ψ D (complementFrameDomain E Z.frameChart) :=
    fun _ hz => hframeW (hψW hz)
  have hread : ∀ z ∈ U, ∀ Y, obs i Y (α z) = read (d z) Y :=
    fun z hz => (hsections z hz).2
  have hproj : ∀ z ∈ U, q z = (ρ z).val :=
    fun z hz => (hsections z hz).1
  have hiff : ∀ z ∈ U, ∀ B, frame (d z) B ↔ Frame i (α z) (ρ z) B := by
    intro z hz B
    exact same_frame_law S (ρ z) (fun γ => obs i γ (α z))
      (read (d z)) B (hread z hz)
  have hsupply : ∀ z ∈ U, ∃ B, frame (d z) B := by
    intro z hz
    obtain ⟨B, hB⟩ := hwhole z hz (ρ z) (hproj z hz)
    exact ⟨B, (hiff z hz B).mpr hB⟩
  have hordinary : ∀ z ∈ D, ∃ B, frame z B :=
    inverse_frame_supply d H U D₀ D
      (fun z => E.Fiber (ψ z) ≃ₗᵢ[ℂ] SU2Model)
      frame hsubD hH hinv hsupply
  obtain ⟨Ω₀, hΩ₀, hyΩ₀, hΩ₀U, _, _, hparameter, hζ, hη⟩ :=
    hatoms Z hsupport
  let Ω := Ω₀ ∩ d ⁻¹' D
  have hdyD : d y ∈ D := by
    rw [hdy]
    exact hwD
  obtain ⟨hΩ, hyΩ, hatom, hΩU, hmap, hdiff, hρW⟩ :=
    supported_window ψ d U Ω₀ D W y hΩ₀ hyΩ₀ hΩ₀U hd hD hdyD hψW
  refine ⟨Ω, D, d, τ, hΩ, hyΩ, hΩU, hD, htarget,
    hbaseSet, hdomain, hτ.mono hsubD, hordinary, hmap, hdiff, hρy, hρW,
    ?_, hparameter.mono hatom, hζ.mono hatom, ?_⟩
  · intro z hz
    have hzU : z ∈ U := hΩU hz
    exact ⟨hproj z hzU, hread z hzU, hiff z hzU⟩
  intro index
  exact (hη index).mono hatom

end KnotHolonomy.ProofExecution20261113.OriginalTheSameInjectiveSheetSuppliesTheActualFrameAndSmoothCoefficientsOnOneSupportedNeighborhood
