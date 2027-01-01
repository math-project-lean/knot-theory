import K036IncomingHom
import K036OutgoingHom
import KnotHolonomy.ProofExecution20261113.OriginalSixColourReadingsAreControlledByTargetEnergy
import SilentPhysicalNatural036
import KnotHolonomy.ProofExecution20261113.OriginalNativeWedgeTestDecaysWithItsSquaredDefect
import KnotHolonomy.ProofExecution20261113.OriginalCompactSelectionTransportsThreePhysicalReadings
import ChartOrtho036
import KnotHolonomy.ProofExecution20261113.OriginalNativeSmoothIntersectionAndDefectAreIntegrable
import KnotHolonomy.ProofExecution20261113.OriginalNativePureTargetReadsThePositiveProjectionOfEverySmoothForm
import KnotHolonomy.ProofExecution20261113.OriginalNativeCompactChannelStokesForActualMeasure
import SurfaceRegion036
import CokerTesting036
import OriginalCycles036
import SurfacePoint036
import SilentSourceParallel036
import FlatActualModelRow036
import KnotHolonomy.ProofExecution20261113.OriginalFilledSequencesHaveCommonFrameReadings
import KnotHolonomy.ProofExecution20261113.OriginalIntersectionWithIntegrableMajorant

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 18000
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 300000

open Set Filter Topology MeasureTheory Function
open scoped Topology ContDiff RealInnerProductSpace
open Knot036.Chart Knot036.Trivial Knot036.Clear Knot036.Coh
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualTwoCapCompact001
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open Geometry.GG02 Geometry.GG26CanonicalFibre GG28Construction
open P036OriginalTargetDensity P037SameWitness P043NativeChannelCores
open NativeFiniteJets NativeTargetJets NativeInvariantSmoothing NativeExteriorJets
open I13OriginalNormalizedConjugation KnotHolonomy.P007I13.GaugeTrace GG29Construction
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapShrunkCover
open KnotHolonomy.ContractRevision20261111.SourceActualTwoCapMeasureTransport001
open SourceActualTwoCapSmooth001 SourceActualCapAttachment SourceOpenCollarGluing SourceActualTwoCapDivisor001
open Geometry.GG06 Geometry.GG06.Rescue809 OriginalFrame809 NormalizedFamily809

open Manifold KnotHolonomy.Unknotting.KnotType
open scoped Manifold
open KnotHolonomy.Dots.Development.SingularAnalysis

open OX07 SC24 SC22R1 SC25 Knot036.Forms Knot036.Pairing
open Geometry.GG41Original
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore

attribute [local instance] KnotHolonomy.P002I02.originalAmbientMeasurableSpace
  KnotHolonomy.P002I02.originalAmbientBorelSpace

open GG08Reentry1029 GG08Reentry1032

open scoped InnerProductSpace
open P053N12OriginalChannelDifferential P039OriginalChannelDensity P043ChannelMeasureTransport

namespace KnotHolonomy.ProofExecution20261113.OriginalVanishingFromEquivalentReadings

universe u

/- The approximation and the comparison vector are supplied in L²
   separately. Their actual pointwise difference has integrable square. -/
private theorem distanceIntegrable
    {P F : Type*} [MeasurableSpace P] [NormedAddCommGroup F]
    (μ : Measure P)
    (u : ℕ → P → F) (b : P → F)
    (hu : ∀ m, MemLp (u m) 2 μ)
    (hb : MemLp b 2 μ) :
    ∀ m, Integrable (fun q => ‖u m q - b q‖ ^ 2) μ := by
  intro m
  have hd : MemLp (u m - b) 2 μ := (hu m).sub hb
  exact (memLp_two_iff_integrable_sq_norm hd.aestronglyMeasurable).mp hd

/- Replace the two slots of the same quadratic reading on the
   very same full-measure set. There is no measurability demand
   on the frame used to define u. -/
private theorem transferReadings
    {P F : Type*} [MeasurableSpace P] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F]
    (μ : Measure P)
    (u v : ℕ → P → F)
    (b : P → F)
    (J : F ≃ₗᵢ[ℝ] F)
    (I : ℝ)
    (hv : ∀ m, MemLp (v m) 2 μ)
    (heq : ∀ m, ∀ᵐ q ∂μ, u m q = v m q)
    (hb : MemLp b 2 μ)
    (he0 : Tendsto (fun m => ∫ q, ‖v m q - b q‖ ^ 2 ∂μ) atTop (𝓝 0))
    (hI : Tendsto (fun m => ∫ q, inner ℝ (v m q) (J (v m q)) ∂μ) atTop (𝓝 I)) :
    (∀ m, Integrable (fun q => ‖u m q - b q‖ ^ 2) μ) ∧
    Tendsto (fun m => ∫ q, ‖u m q - b q‖ ^ 2 ∂μ) atTop (𝓝 0) ∧
    Tendsto (fun m => ∫ q, inner ℝ (u m q) (J (u m q)) ∂μ) atTop (𝓝 I) := by
  have hd (m : ℕ) : (fun q => ‖u m q - b q‖ ^ 2) =ᵐ[μ]
      (fun q => ‖v m q - b q‖ ^ 2) := by
    filter_upwards [heq m] with q hq
    exact congrArg (fun z => ‖z - b q‖ ^ 2) hq
  have hj (m : ℕ) :
      (fun q => inner ℝ (u m q) (J (u m q))) =ᵐ[μ]
      (fun q => inner ℝ (v m q) (J (v m q))) := by
    filter_upwards [heq m] with q hq
    exact congrArg (fun z => inner ℝ z (J z)) hq
  refine ⟨fun m => (distanceIntegrable μ v b hv hb m).congr (hd m).symm, ?_, ?_⟩
  · exact he0.congr' (Eventually.of_forall fun m => integral_congr_ae (hd m).symm)
  · exact hI.congr' (Eventually.of_forall fun m => integral_congr_ae (hj m).symm)

set_option maxHeartbeats 7500000 in

theorem vanishingFromEquivalentReadings :
  ∀ (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
    (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
    (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
    (anchor : Circle) (hn : 0 < n) (w : Paired x d n S hn anchor)
    (hR : ReductionEndCondition S.bundle S.normalReduction)
    {reducible : Bool → Prop}
    (hphi : KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S reducible)
    (mu : Bool → ℝ), 2 < n →
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    letI := S.completion.ambientCharts
    let P := ASDGeometry.Complement S.completion
    ∀ β : ℕ → (∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ),
    (∀ m, CovariantSobolev.SmoothTensor ℝ (fun q => (β m q).toContinuousMultilinearMap)) →
    ∀ lift : ℕ → Completion.Surface d.disk → Model 4 → Model 4 [⋀^Fin 2]→L[ℝ] ℝ,
    (∀ m p, ContDiffOn ℝ ∞ (lift m p)
      (uniformizingSource S.completion n (S.atlas.charts p).chart)) →
    (∀ m p, let C := (S.atlas.charts p).chart
          ∀ z : OffAxisSource n C, ∀ v : Fin 2 → Model 4,
            lift m p z.val v = β m (coverPoint n C z) (fun j => coverTangent n C z (v j))) →
    (∀ m (q : P), 7 / 4 < actualAttachedTime d.disk q.val → β m q = 0) →
    (∀ m p, let C := (S.atlas.charts p).chart
          ∀ z ∈ uniformizingSource S.completion n C,
            7 / 4 < actualAttachedTime d.disk (uniformizingMap S.completion n C z) →
              lift m p z = 0) →
    ∀ b : P → EuclideanSpace ℝ (Fin 6),
    ∀ E : ∀ q : P, Fin 4 → TangentSpace (𝓡 4) q,
    (∀ q a b, S.metricData.metric.tensor q (E q a) (E q b) = if a = b then 1 else 0) →
    (∀ q, 0 < ASDGeometry.orientationForm S.completion q (E q)) →
    let u := fun (m : ℕ) (q : P) =>
      (WithLp.toLp 2 (fun j => β m q ![E q (pairFirst j), E q (pairSecond j)]) :
        EuclideanSpace ℝ (Fin 6))
    let err := fun (m : ℕ) (q : P) =>
      let α : SC01.PointForms (M := P) (𝓡 4) 2 :=
        fun p => Complex.ofRealCLM.compContinuousAlternatingMap (β m p)
      let c := chartAt (Model 4) q
      let a₀ := SC01.nativeCoordinate (𝓡 4) 2 α q
      let U := fun j => (mfderiv (𝓡 4) (𝓡 4) c q (E q j) : Model 4)
      ∑ a : Fin 4, ‖extDeriv a₀ (c q) (a.removeNth U)‖ ^ 2
    let V₂ := EuclideanSpace ℝ (Fin 6)
    let e := Function.Involutive.toPerm complementaryPair (by intro i; fin_cases i <;> rfl)
    let J : V₂ ≃ₗᵢ[ℝ] V₂ := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e
    ∀ Z : Lp (EuclideanSpace ℝ (Fin 6)) 2 S.measure,
      ∀ v : ℕ → P → V₂,
      (∀ m, MemLp (v m) 2 S.measure) →
      (∀ m, ∀ᵐ q ∂S.measure, u m q = v m q) →
      MemLp b 2 S.measure →
      Tendsto (fun m => ∫ q, ‖v m q - b q‖ ^ 2 ∂S.measure) atTop (𝓝 0) →
      Tendsto (fun m => ∫ q, inner ℝ (v m q) (J (v m q)) ∂S.measure)
        atTop (𝓝 (‖Z‖ ^ 2)) →
      ∀ D : ℕ → P → ℝ,
        (∀ m, ∀ᵐ q ∂S.measure, err m q ≤ D m q) →
        (∀ m, Integrable (D m) S.measure) →
        Tendsto (fun m => ∫ q, D m q ∂S.measure) atTop (𝓝 0) →
        Z = 0 := by
  intro x d n _ S hS hAb pos anchor hn w hR reducible hphi mu h3
    P β hβ lift hl hr hzβ hzl b E hE hpos u err V₂ e J Z v hv heq hb he0 hI
    D hbound hdi hd0
  let := S.completion.ambientCharts
  let : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  obtain ⟨hei, he0', hI'⟩ := transferReadings S.measure u v b J (‖Z‖ ^ 2)
    hv heq hb he0 hI
  have hsquare : ‖Z‖ ^ 2 ≤ 0 :=
    KnotHolonomy.ProofExecution20261113.OriginalIntersectionWithIntegrableMajorant.intersectionWithIntegrableMajorant
      x d n S hS hAb pos anchor hn w hR hphi mu h3
      β hβ lift hl hr hzβ hzl b E hE hpos (‖Z‖ ^ 2) hI' hei he0' D hbound hdi hd0
  have hzero : ‖Z‖ ^ 2 = 0 := le_antisymm hsquare (sq_nonneg _)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hzero)

private theorem checkedExpected :
  ∀ (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
    (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
    (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
    (anchor : Circle) (hn : 0 < n) (w : Paired x d n S hn anchor)
    (hR : ReductionEndCondition S.bundle S.normalReduction)
    {reducible : Bool → Prop}
    (hphi : KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S reducible)
    (mu : Bool → ℝ), 2 < n →
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    letI := S.completion.ambientCharts
    let P := ASDGeometry.Complement S.completion
    ∀ β : ℕ → (∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ),
    (∀ m, CovariantSobolev.SmoothTensor ℝ (fun q => (β m q).toContinuousMultilinearMap)) →
    ∀ lift : ℕ → Completion.Surface d.disk → Model 4 → Model 4 [⋀^Fin 2]→L[ℝ] ℝ,
    (∀ m p, ContDiffOn ℝ ∞ (lift m p)
      (uniformizingSource S.completion n (S.atlas.charts p).chart)) →
    (∀ m p, let C := (S.atlas.charts p).chart
          ∀ z : OffAxisSource n C, ∀ v : Fin 2 → Model 4,
            lift m p z.val v = β m (coverPoint n C z) (fun j => coverTangent n C z (v j))) →
    (∀ m (q : P), 7 / 4 < actualAttachedTime d.disk q.val → β m q = 0) →
    (∀ m p, let C := (S.atlas.charts p).chart
          ∀ z ∈ uniformizingSource S.completion n C,
            7 / 4 < actualAttachedTime d.disk (uniformizingMap S.completion n C z) →
              lift m p z = 0) →
    ∀ b : P → EuclideanSpace ℝ (Fin 6),
    ∀ E : ∀ q : P, Fin 4 → TangentSpace (𝓡 4) q,
    (∀ q a b, S.metricData.metric.tensor q (E q a) (E q b) = if a = b then 1 else 0) →
    (∀ q, 0 < ASDGeometry.orientationForm S.completion q (E q)) →
    let u := fun (m : ℕ) (q : P) =>
      (WithLp.toLp 2 (fun j => β m q ![E q (pairFirst j), E q (pairSecond j)]) :
        EuclideanSpace ℝ (Fin 6))
    let err := fun (m : ℕ) (q : P) =>
      let α : SC01.PointForms (M := P) (𝓡 4) 2 :=
        fun p => Complex.ofRealCLM.compContinuousAlternatingMap (β m p)
      let c := chartAt (Model 4) q
      let a₀ := SC01.nativeCoordinate (𝓡 4) 2 α q
      let U := fun j => (mfderiv (𝓡 4) (𝓡 4) c q (E q j) : Model 4)
      ∑ a : Fin 4, ‖extDeriv a₀ (c q) (a.removeNth U)‖ ^ 2
    let V₂ := EuclideanSpace ℝ (Fin 6)
    let e := Function.Involutive.toPerm complementaryPair (by intro i; fin_cases i <;> rfl)
    let J : V₂ ≃ₗᵢ[ℝ] V₂ := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e
    ∀ Z : Lp (EuclideanSpace ℝ (Fin 6)) 2 S.measure,
      ∀ v : ℕ → P → V₂,
      (∀ m, MemLp (v m) 2 S.measure) →
      (∀ m, ∀ᵐ q ∂S.measure, u m q = v m q) →
      MemLp b 2 S.measure →
      Tendsto (fun m => ∫ q, ‖v m q - b q‖ ^ 2 ∂S.measure) atTop (𝓝 0) →
      Tendsto (fun m => ∫ q, inner ℝ (v m q) (J (v m q)) ∂S.measure)
        atTop (𝓝 (‖Z‖ ^ 2)) →
      ∀ D : ℕ → P → ℝ,
        (∀ m, ∀ᵐ q ∂S.measure, err m q ≤ D m q) →
        (∀ m, Integrable (D m) S.measure) →
        Tendsto (fun m => ∫ q, D m q ∂S.measure) atTop (𝓝 0) →
        Z = 0 := vanishingFromEquivalentReadings.{u}

end KnotHolonomy.ProofExecution20261113.OriginalVanishingFromEquivalentReadings
