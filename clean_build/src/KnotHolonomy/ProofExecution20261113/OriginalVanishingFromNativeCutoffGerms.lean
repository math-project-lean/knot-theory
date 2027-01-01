import KnotHolonomy.ProofExecution20261113.OriginalNativeCutoffReadingsAndDefect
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
import KnotHolonomy.ProofExecution20261113.OriginalVanishingFromEquivalentReadings

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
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

namespace KnotHolonomy.ProofExecution20261113.OriginalVanishingFromNativeCutoffGerms

universe u

/- A single local choice gives both estimates. Retain their common
   exceptional set when collecting the countably many indices. -/
private theorem jointFullMeasure
    {P : Type*} [MeasurableSpace P] (μ : Measure P)
    (u v : ℕ → P → EuclideanSpace ℝ (Fin 6))
    (err D : ℕ → P → ℝ)
    (h : ∀ m, ∀ᵐ q ∂μ, u m q = v m q ∧ err m q ≤ D m q) :
    ∀ᵐ q ∂μ, (∀ m, u m q = v m q) ∧ ∀ m, err m q ≤ D m q := by
  filter_upwards [ae_all_iff.mpr h] with q hq
  exact ⟨fun m => (hq m).1, fun m => (hq m).2⟩

set_option maxHeartbeats 7500000 in

theorem vanishingFromNativeCutoffGerms :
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
            ![extDeriv Z z ![f 1,f 2,f 3],extDeriv Z z ![f 0,f 3,f 2],
              extDeriv Z z ![f 0,f 1,f 3],extDeriv Z z ![f 0,f 2,f 1]] j = (W j : ℂ)) ∧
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
            ![extDeriv Z z ![f 1,f 2,f 3],extDeriv Z z ![f 0,f 3,f 2],
              extDeriv Z z ![f 0,f 1,f 3],extDeriv Z z ![f 0,f 2,f 1]] j = (W j : ℂ)) ∧
          v m q = six A A ∧
          2 * (∑ j : Fin 4, (W j) ^ 2) ≤ D m q)) →
        (∀ m, Integrable (D m) S.measure) →
        Tendsto (fun m => ∫ q, D m q ∂S.measure) atTop (𝓝 0) →
        Z = 0 := by
  intro x disk n _ S hS hAb pos anchor hn w hR reducible hphi mu h3
    P β hβ lift hl hr hzβ hzl b E hE hpos V₂ e J Z v hv hb he0 hI
    D hloc hdi hd0
  let := S.completion.ambientCharts
  let : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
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
  have hboth (m : ℕ) :
      ∀ᵐ q ∂S.measure, u m q = v m q ∧ err m q ≤ D m q := by
    filter_upwards [hloc m] with q hq
    have point :=
      KnotHolonomy.ProofExecution20261113.OriginalNativeCutoffReadingsAndDefect.nativeCutoffReadingsAndDefect
        x disk n S β E hE hpos m q
    rcases hq with hcut | hcore
    · obtain ⟨U, l, F, B, d, ρ, σ, A, B₀, C, W, hU, hz,
        hL, hF, hB, hg, hd, hrad, hs, hmix, hA, hB₀, hC, hW, hσ, hvq, hD⟩ := hcut
      have hpoint := point U F hU hz hF A W hmix hA hW
      have hrows := hpoint.2.1 l B hL hB hg d ρ σ B₀ C hd hrad hs hB₀ hC hσ
      exact ⟨hrows.1.trans hvq.symm, hrows.2.2.2.trans hD⟩
    · obtain ⟨U, F, A, W, hU, hz, hF, hg, hmix, hA, hW, hvq, hD⟩ := hcore
      have hpoint := point U F hU hz hF A W hmix hA hW
      have hrows := hpoint.2.2 hg
      exact ⟨hrows.1.trans hvq.symm, hrows.2.2.2.trans hD⟩
  have hall := jointFullMeasure S.measure u v err D hboth
  have heq (m : ℕ) : ∀ᵐ q ∂S.measure, u m q = v m q :=
    hall.mono (fun _ h => h.1 m)
  have hbound (m : ℕ) : ∀ᵐ q ∂S.measure, err m q ≤ D m q :=
    hall.mono (fun _ h => h.2 m)
  exact KnotHolonomy.ProofExecution20261113.OriginalVanishingFromEquivalentReadings.vanishingFromEquivalentReadings
    x disk n S hS hAb pos anchor hn w hR hphi mu h3
    β hβ lift hl hr hzβ hzl b E hE hpos Z v hv heq hb he0 hI D hbound hdi hd0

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
            ![extDeriv Z z ![f 1,f 2,f 3],extDeriv Z z ![f 0,f 3,f 2],
              extDeriv Z z ![f 0,f 1,f 3],extDeriv Z z ![f 0,f 2,f 1]] j = (W j : ℂ)) ∧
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
            ![extDeriv Z z ![f 1,f 2,f 3],extDeriv Z z ![f 0,f 3,f 2],
              extDeriv Z z ![f 0,f 1,f 3],extDeriv Z z ![f 0,f 2,f 1]] j = (W j : ℂ)) ∧
          v m q = six A A ∧
          2 * (∑ j : Fin 4, (W j) ^ 2) ≤ D m q)) →
        (∀ m, Integrable (D m) S.measure) →
        Tendsto (fun m => ∫ q, D m q ∂S.measure) atTop (𝓝 0) →
        Z = 0 := vanishingFromNativeCutoffGerms.{u}

end KnotHolonomy.ProofExecution20261113.OriginalVanishingFromNativeCutoffGerms
