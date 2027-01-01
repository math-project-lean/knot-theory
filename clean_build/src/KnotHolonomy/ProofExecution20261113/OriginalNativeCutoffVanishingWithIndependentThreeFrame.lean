import KnotHolonomy.ProofExecution20261113.OriginalNativeCutoffReadingsAndDefect
import KnotHolonomy.ProofExecution20261113.OriginalCyclicThreeRowsInArbitraryMetricFrames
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
import KnotHolonomy.ProofExecution20261113.OriginalVanishingFromNativeCutoffGerms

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

namespace KnotHolonomy.ProofExecution20261113.OriginalNativeCutoffVanishingWithIndependentThreeFrame

universe u

/- At the center the inverse within-derivative is a left inverse
   on all tangent vectors. We only use the inverse at this one point. -/
private theorem chartLeftInverse
    {P : Type*} [TopologicalSpace P] [ChartedSpace (Model 4) P]
    [IsManifold (𝓡 4) 1 P] (q : P) :
    let c := chartAt (Model 4) q
    let T := mfderiv (𝓡 4) (𝓡 4) c q
    ∃ L : Plane →L[ℝ] Plane, ∀ x : Plane, L (T x) = x := by
  intro c T
  let e := extChartAt (𝓡 4) q
  let L := mfderivWithin (𝓡 4) (𝓡 4) e.symm (Set.range (⇑(𝓡 4))) (e q)
  have he : q ∈ e.source := mem_extChartAt_source q
  have hcomp : L.comp T = ContinuousLinearMap.id ℝ (Model 4) :=
    mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' (I := 𝓡 4) (x := q) he
  exact ⟨L, fun x => congrArg (fun D : Model 4 →L[ℝ] Model 4 => D x) hcomp⟩

/- Pull back both slots with a single left inverse. No orthogonality
   of the chart for the model Euclidean metric is needed. -/
private theorem pulledMetric
    (g : Plane →L[ℝ] Plane →L[ℝ] ℝ) (T L : Plane →L[ℝ] Plane)
    (hL : ∀ x, L (T x) = x) :
    ∃ G : Plane →L[ℝ] Plane →L[ℝ] ℝ,
      ∀ x y, G (T x) (T y) = g x y := by
  let G := ((g.comp L).flip.comp L).flip
  refine ⟨G, ?_⟩
  intro x y
  change g (L (T x)) (L (T y)) = g x y
  rw [hL, hL]

private theorem chartFrames
    {P : Type*} [TopologicalSpace P] [ChartedSpace (Model 4) P]
    [IsManifold (𝓡 4) 1 P] (q : P)
    (g : TangentSpace (𝓡 4) q →L[ℝ] TangentSpace (𝓡 4) q →L[ℝ] ℝ)
    (E₀ E : Fin 4 → TangentSpace (𝓡 4) q)
    (h₀ : ∀ i j, g (E₀ i) (E₀ j) = if i = j then 1 else 0)
    (h : ∀ i j, g (E i) (E j) = if i = j then 1 else 0) :
    let c := chartAt (Model 4) q
    let e₀ := fun j => (mfderiv (𝓡 4) (𝓡 4) c q (E₀ j) : Model 4)
    let f := fun j => (mfderiv (𝓡 4) (𝓡 4) c q (E j) : Model 4)
    ∃ G : Plane →L[ℝ] Plane →L[ℝ] ℝ,
      (∀ i j, G (e₀ i) (e₀ j) = if i = j then 1 else 0) ∧
      (∀ i j, G (f i) (f j) = if i = j then 1 else 0) := by
  intro c e₀ f
  let T := mfderiv (𝓡 4) (𝓡 4) c q
  obtain ⟨L, hL⟩ := chartLeftInverse q
  obtain ⟨G, hG⟩ := pulledMetric g T L hL
  exact ⟨G, fun i j => (hG (E₀ i) (E₀ j)).trans (h₀ i j),
    fun i j => (hG (E i) (E j)).trans (h i j)⟩

set_option maxHeartbeats 7500000 in

theorem nativeCutoffVanishingWithIndependentThreeFrame :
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
    let V₂ := EuclideanSpace ℝ (Fin 6)
    let e := Function.Involutive.toPerm complementaryPair (by intro i; fin_cases i <;> rfl)
    let J : V₂ ≃ₗᵢ[ℝ] V₂ := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e
    ∀ Z : Lp (EuclideanSpace ℝ (Fin 6)) 2 S.measure,
      ∀ v : ℕ → P → V₂,
      (∀ m, MemLp (v m) 2 S.measure) →
      MemLp b 2 S.measure →
      Tendsto (fun m => ∫ q, ‖v m q - b q‖ ^ 2 ∂S.measure) atTop (𝓝 0) →
      Tendsto (fun m => ∫ q, inner ℝ (v m q) (J (v m q)) ∂S.measure)
        atTop (𝓝 (‖Z‖ ^ 2)) →
      ∀ D : ℕ → P → ℝ,
        (∀ m, ∀ᵐ q ∂S.measure,
          let α : SC01.PointForms (M := P) (𝓡 4) 2 :=
            fun p => Complex.ofRealCLM.compContinuousAlternatingMap (β m p)
          let c := chartAt (Model 4) q
          let a₀ := SC01.nativeCoordinate (𝓡 4) 2 α q
          let f := fun j => (mfderiv (𝓡 4) (𝓡 4) c q (E q j) : Model 4)
          ∃ E₀ : Fin 4 → TangentSpace (𝓡 4) q,
          (∀ i j, S.metricData.metric.tensor q (E₀ i) (E₀ j) = if i = j then 1 else 0) ∧
          let e₀ := fun j => (mfderiv (𝓡 4) (𝓡 4) c q (E₀ j) : Model 4)
          let z := c q
          let V := EuclideanSpace ℝ (Fin 3)
          let six : V → V → EuclideanSpace ℝ (Fin 6) := fun u v =>
            WithLp.toLp 2 ![u 0,u 1,u 2,v 0,v 1,v 2]
          (∃ (U : Set Plane) (l : Plane → ℝ) (Z : Plane → Plane [⋀^Fin 2]→L[ℝ] ℂ)
            (B : Plane → Plane [⋀^Fin 1]→L[ℝ] ℂ)
            (d ρ σ : ℝ) (A B₀ C : V) (W : Fin 4 → ℝ),
          IsOpen U ∧ z ∈ U ∧
          ContDiffOn ℝ ∞ l U ∧ ContDiffOn ℝ ∞ Z U ∧ ContDiffOn ℝ ∞ B U ∧
          let a := (fun y => l y • (Z y - extDeriv B y)) + extDeriv (fun y => l y • B y)
          a₀ =ᶠ[𝓝 z] a ∧
          l z = d ∧
          fderiv ℝ l z (f 0) = -(σ * ρ) ∧
          (∀ i : Fin 3, fderiv ℝ l z (f i.succ) = 0) ∧
          (∀ i : Fin 3, Z z ![f 0,f i.succ] = (A i : ℂ)) ∧
          (∀ i : Fin 3,
            ![Z z ![f 2,f 3],Z z ![f 3,f 1],Z z ![f 1,f 2]] i = (A i : ℂ)) ∧
          (∀ i : Fin 3, B z ![f i.succ] = (B₀ i : ℂ)) ∧
          (∀ i : Fin 3,
            ![extDeriv B z ![f 2,f 3],extDeriv B z ![f 3,f 1],
              extDeriv B z ![f 1,f 2]] i = (C i : ℂ)) ∧
          (∀ j : Fin 4,
            ![extDeriv Z z ![e₀ 1,e₀ 2,e₀ 3],extDeriv Z z ![e₀ 0,e₀ 3,e₀ 2],
              extDeriv Z z ![e₀ 0,e₀ 1,e₀ 3],extDeriv Z z ![e₀ 0,e₀ 2,e₀ 1]] j = (W j : ℂ)) ∧
          σ ^ 2 = 1 ∧
          v m q = six (d • A - (σ * ρ) • B₀) (d • A) ∧
          2 * (d ^ 2 * (∑ j : Fin 4, (W j) ^ 2) + ‖ρ • (A - C)‖ ^ 2) ≤ D m q) ∨
          (∃ (U : Set Plane) (Z : Plane → Plane [⋀^Fin 2]→L[ℝ] ℂ)
            (A : V) (W : Fin 4 → ℝ),
          IsOpen U ∧ z ∈ U ∧ ContDiffOn ℝ ∞ Z U ∧ a₀ =ᶠ[𝓝 z] Z ∧
          (∀ i : Fin 3, Z z ![f 0,f i.succ] = (A i : ℂ)) ∧
          (∀ i : Fin 3,
            ![Z z ![f 2,f 3],Z z ![f 3,f 1],Z z ![f 1,f 2]] i = (A i : ℂ)) ∧
          (∀ j : Fin 4,
            ![extDeriv Z z ![e₀ 1,e₀ 2,e₀ 3],extDeriv Z z ![e₀ 0,e₀ 3,e₀ 2],
              extDeriv Z z ![e₀ 0,e₀ 1,e₀ 3],extDeriv Z z ![e₀ 0,e₀ 2,e₀ 1]] j = (W j : ℂ)) ∧
          v m q = six A A ∧
          2 * (∑ j : Fin 4, (W j) ^ 2) ≤ D m q)) →
        (∀ m, Integrable (D m) S.measure) →
        Tendsto (fun m => ∫ q, D m q ∂S.measure) atTop (𝓝 0) →
        Z = 0 := by
  intro x disk n _ S hS hAb pos anchor hn w hR reducible hphi mu h3
    P β hβ lift hl hr hzβ hzl b E hE hpos V₂ e J Z v hv hb he0 hI
    D hloc hdi hd0
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  refine KnotHolonomy.ProofExecution20261113.OriginalVanishingFromNativeCutoffGerms.vanishingFromNativeCutoffGerms
    x disk n S hS hAb pos anchor hn w hR hphi mu h3
    β hβ lift hl hr hzβ hzl b E hE hpos Z v hv hb he0 hI D ?_ hdi hd0
  intro m
  filter_upwards [hloc m] with q hq
  obtain ⟨E₀, h₀, hlocal⟩ := hq
  let c := chartAt (Model 4) q
  let e₀ := fun j => (mfderiv (𝓡 4) (𝓡 4) c q (E₀ j) : Model 4)
  let f := fun j => (mfderiv (𝓡 4) (𝓡 4) c q (E q j) : Model 4)
  obtain ⟨G, he₀, hf⟩ := chartFrames q (S.metricData.metric.tensor q) E₀ (E q) h₀ (hE q)
  have hrows :=
    (KnotHolonomy.ProofExecution20261113.OriginalCyclicThreeRowsInArbitraryMetricFrames.cyclicThreeRowsInArbitraryMetricFrames
      G e₀ f he₀ hf).2
  rcases hlocal with hcut | hcore
  · obtain ⟨U, l, F, B, d, ρ, σ, A, B₀, C, W, hU, hz,
      hL, hF, hB, hg, hd, hrad, hs, hmix, hA, hB₀, hC, hW, hσ, hvq, hD⟩ := hcut
    obtain ⟨W', hw', hsq⟩ := (hrows (extDeriv F (c q))).2 W hW
    refine Or.inl ⟨U, l, F, B, d, ρ, σ, A, B₀, C, W', hU, hz,
      hL, hF, hB, hg, hd, hrad, hs, hmix, hA, hB₀, hC, hw', hσ, hvq, ?_⟩
    rw [hsq]
    exact hD
  · obtain ⟨U, F, A, W, hU, hz, hF, hg, hmix, hA, hW, hvq, hD⟩ := hcore
    obtain ⟨W', hw', hsq⟩ := (hrows (extDeriv F (c q))).2 W hW
    refine Or.inr ⟨U, F, A, W', hU, hz, hF, hg, hmix, hA, hw', hvq, ?_⟩
    rw [hsq]
    exact hD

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
    let V₂ := EuclideanSpace ℝ (Fin 6)
    let e := Function.Involutive.toPerm complementaryPair (by intro i; fin_cases i <;> rfl)
    let J : V₂ ≃ₗᵢ[ℝ] V₂ := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e
    ∀ Z : Lp (EuclideanSpace ℝ (Fin 6)) 2 S.measure,
      ∀ v : ℕ → P → V₂,
      (∀ m, MemLp (v m) 2 S.measure) →
      MemLp b 2 S.measure →
      Tendsto (fun m => ∫ q, ‖v m q - b q‖ ^ 2 ∂S.measure) atTop (𝓝 0) →
      Tendsto (fun m => ∫ q, inner ℝ (v m q) (J (v m q)) ∂S.measure)
        atTop (𝓝 (‖Z‖ ^ 2)) →
      ∀ D : ℕ → P → ℝ,
        (∀ m, ∀ᵐ q ∂S.measure,
          let α : SC01.PointForms (M := P) (𝓡 4) 2 :=
            fun p => Complex.ofRealCLM.compContinuousAlternatingMap (β m p)
          let c := chartAt (Model 4) q
          let a₀ := SC01.nativeCoordinate (𝓡 4) 2 α q
          let f := fun j => (mfderiv (𝓡 4) (𝓡 4) c q (E q j) : Model 4)
          ∃ E₀ : Fin 4 → TangentSpace (𝓡 4) q,
          (∀ i j, S.metricData.metric.tensor q (E₀ i) (E₀ j) = if i = j then 1 else 0) ∧
          let e₀ := fun j => (mfderiv (𝓡 4) (𝓡 4) c q (E₀ j) : Model 4)
          let z := c q
          let V := EuclideanSpace ℝ (Fin 3)
          let six : V → V → EuclideanSpace ℝ (Fin 6) := fun u v =>
            WithLp.toLp 2 ![u 0,u 1,u 2,v 0,v 1,v 2]
          (∃ (U : Set Plane) (l : Plane → ℝ) (Z : Plane → Plane [⋀^Fin 2]→L[ℝ] ℂ)
            (B : Plane → Plane [⋀^Fin 1]→L[ℝ] ℂ)
            (d ρ σ : ℝ) (A B₀ C : V) (W : Fin 4 → ℝ),
          IsOpen U ∧ z ∈ U ∧
          ContDiffOn ℝ ∞ l U ∧ ContDiffOn ℝ ∞ Z U ∧ ContDiffOn ℝ ∞ B U ∧
          let a := (fun y => l y • (Z y - extDeriv B y)) + extDeriv (fun y => l y • B y)
          a₀ =ᶠ[𝓝 z] a ∧
          l z = d ∧
          fderiv ℝ l z (f 0) = -(σ * ρ) ∧
          (∀ i : Fin 3, fderiv ℝ l z (f i.succ) = 0) ∧
          (∀ i : Fin 3, Z z ![f 0,f i.succ] = (A i : ℂ)) ∧
          (∀ i : Fin 3,
            ![Z z ![f 2,f 3],Z z ![f 3,f 1],Z z ![f 1,f 2]] i = (A i : ℂ)) ∧
          (∀ i : Fin 3, B z ![f i.succ] = (B₀ i : ℂ)) ∧
          (∀ i : Fin 3,
            ![extDeriv B z ![f 2,f 3],extDeriv B z ![f 3,f 1],
              extDeriv B z ![f 1,f 2]] i = (C i : ℂ)) ∧
          (∀ j : Fin 4,
            ![extDeriv Z z ![e₀ 1,e₀ 2,e₀ 3],extDeriv Z z ![e₀ 0,e₀ 3,e₀ 2],
              extDeriv Z z ![e₀ 0,e₀ 1,e₀ 3],extDeriv Z z ![e₀ 0,e₀ 2,e₀ 1]] j = (W j : ℂ)) ∧
          σ ^ 2 = 1 ∧
          v m q = six (d • A - (σ * ρ) • B₀) (d • A) ∧
          2 * (d ^ 2 * (∑ j : Fin 4, (W j) ^ 2) + ‖ρ • (A - C)‖ ^ 2) ≤ D m q) ∨
          (∃ (U : Set Plane) (Z : Plane → Plane [⋀^Fin 2]→L[ℝ] ℂ)
            (A : V) (W : Fin 4 → ℝ),
          IsOpen U ∧ z ∈ U ∧ ContDiffOn ℝ ∞ Z U ∧ a₀ =ᶠ[𝓝 z] Z ∧
          (∀ i : Fin 3, Z z ![f 0,f i.succ] = (A i : ℂ)) ∧
          (∀ i : Fin 3,
            ![Z z ![f 2,f 3],Z z ![f 3,f 1],Z z ![f 1,f 2]] i = (A i : ℂ)) ∧
          (∀ j : Fin 4,
            ![extDeriv Z z ![e₀ 1,e₀ 2,e₀ 3],extDeriv Z z ![e₀ 0,e₀ 3,e₀ 2],
              extDeriv Z z ![e₀ 0,e₀ 1,e₀ 3],extDeriv Z z ![e₀ 0,e₀ 2,e₀ 1]] j = (W j : ℂ)) ∧
          v m q = six A A ∧
          2 * (∑ j : Fin 4, (W j) ^ 2) ≤ D m q)) →
        (∀ m, Integrable (D m) S.measure) →
        Tendsto (fun m => ∫ q, D m q ∂S.measure) atTop (𝓝 0) →
        Z = 0 := nativeCutoffVanishingWithIndependentThreeFrame.{u}

end KnotHolonomy.ProofExecution20261113.OriginalNativeCutoffVanishingWithIndependentThreeFrame
