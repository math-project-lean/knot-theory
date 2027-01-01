/- P012 replay: the same explicit delta/L are retained; source imports use only current hash-locked parents. -/
import P012IncomingReplay.GG31ActualOriginalSignedDeckMetric
import P012IncomingReplay.GG31OriginalIncomingFullAxisPositiveDeckChartPacket

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
open Set Function Filter Topology MeasureTheory Manifold Bundle
open scoped Topology ENNReal Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Window812
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry Geometry.GG02 Geometry.GG01 Geometry.GG13 Geometry.GG25Canonical
open KnotHolonomy.ContractRevision20261111.SourceActualTwoCapMetricMeasure013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceOpenCollarGluing
open SourceCapBranchedCarrier SourceCapFullDiskTransition SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open SourceCapFilledDeckSmooth SourceCapMetricBoundaryCoverage
open SourceFiniteCoverQuotientMeasure SourceCornerChartMeasure SourceCapMatchedCollarMetric
open SourceActualCapQuotientNeighborhood
open KnotHolonomy.ContractRevision20261110
open SourceActualCapAttachment SourceActualIncomingUnknotCollar001
open SourceActualTwoCapGluing001 SourceActualTwoCapShrunkCover SourceActualTwoCapComplement
open SourceActualTwoCapMeasurePartition SourceActualIncomingMetricWindows001
open SourceActualIncomingPhysicalMeasure001 SourceActualIncomingMetricDescent001
open SourceActualTwoCapMetricPieces001 SourceActualCapOrdinaryMetric001
open SourceActualTwoCapMetricRefinement002
open KnotHolonomy.ContractRevision20261111
open SourceActualTwoCapMeasureTransport001 SourceActualOutgoingMeasureSeam004
open SourceActualIncomingMeasureSeam005 SourceActualTwoCapDirectFiniteMeasure001
open SourceActualTwoCapActualPhysicalMeasure006

open SourceActualIncomingBallNative001 SourceActualIncomingMetricDeck001 SourceActualIncomingGlobalMetric001
open SourceActualIncomingNativeCapGauge001 SourceActualIncomingNativeDeckIsotropy001
open SourceActualIncomingNativeCapDescent001 SourceActualTwoCapPieceDiffeomorph001
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n (x.omega : ℝ))
local instance p012_GG31OriginalIncomingFullAxisAllSignedDeckChartPacket_local_1 : MeasurableSpace (CapFilledCarrier x d n) := borel _
local instance p012_GG31OriginalIncomingFullAxisAllSignedDeckChartPacket_local_2 : BorelSpace (CapFilledCarrier x d n) := ⟨rfl⟩

open SourceCapFilledCompact SourceCapFilledHausdorff SourceCapBranchedTopology SourceActualCapEvenlyCovered
open KnotHolonomy.ContractRevision20261110.SourceActualCapProjectionMetric001
open UniformSpace
local instance p012_GG31OriginalIncomingFullAxisAllSignedDeckChartPacket_local_3 (G:Completion.Geometry d.disk) : TopologicalSpace (ActualTwoCapAttachment x d G) := originalNativeFilledAttachmentTopology x d G
local instance p012_GG31OriginalIncomingFullAxisAllSignedDeckChartPacket_local_4 : MeasurableSpace (ActualTwoCapComplement x d S.completion) :=
  inferInstanceAs (MeasurableSpace ↥(actualTwoCapComplementOpen x d S.completion))
local instance p012_GG31OriginalIncomingFullAxisAllSignedDeckChartPacket_local_5 : BorelSpace (ActualTwoCapComplement x d S.completion) :=
  inferInstanceAs (BorelSpace ↥(actualTwoCapComplementOpen x d S.completion))
open SourceActualTwoCapDivisor001


open GG01 GG25Canonical GG13 GG13CoverNative ASDNormalConventions

open GC03 GC06
open Geometry.GP01 KnotHolonomy.Geometry Completion
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis NormalCone
open KnotHolonomy.FullContracts20261013 ASDGeometry
open Geometry.GG17 Geometry.GG13CoverNative Geometry.GG20 Geometry.GG24
set_option allowUnsafeReducibility true in
attribute [local reducible] IncomingNativeFilledSeam ActualOutgoingFilledSeam
set_option warn.classDefReducibility false in
attribute [local instance] incomingNativeSeamTopology
open KnotHolonomy.ContractRevision20261020.NativeNormalCoverMetricRegularity
open SourceActualCapInteriorModel SourceActualCapInteriorMembership
set_option allowUnsafeReducibility true in
attribute [local reducible] punctBox axisPlane axisBox fullDisk
open KnotHolonomy.ContractRevision20261110.SourceActualIncomingAttachment001
open KnotHolonomy.FullContracts20261013.ASDAdjoint KnotHolonomy.FullContracts20261013.ASDSectors
open Geometry.GP01
open KnotHolonomy.ContractRevision20261029.ActualNormalChartThomIntegral
open KnotHolonomy.ContractRevision20261020.NativeParameterTopForm

open TopologicalSpace
open SourceActualIncomingRadialProjection001 SourceActualIncomingNativeCapGauge001
open SourceActualIncomingAttachment001 SourceActualIncomingUnknotCollar001


open scoped Matrix.Norms.Elementwise
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint EndpointIndexContracts ASDCharacteristicNumbers
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Family.KnotComplement KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry PositiveWeightSupply NativeCoverCoefficientCurvature
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCollarIdentification
open SourceActualCapSphereRegularity
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualIncomingUnknotCollar001
open SourceActualIncomingAttachment001 SourceActualIncomingNativeCapGauge001
open SourceActualIncomingAttachmentSmooth001 SourceActualTwoCapAdjointParallelGauge
open SourceActualIncomingRadialProjection001 SourceActualIncomingBoundaryNative001 SourceActualIncomingBallNative001 SourceActualTwoCapComplement
open SourceActualIncomingNativeBoundaryLift001 SourceActualIncomingCapAdjoint001 SourceActualIncomingBoundaryGauge001

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
local instance p012_GG31OriginalIncomingFullAxisAllSignedDeckChartPacket_local_6 : Fact (Module.finrank ℝ KnotHolonomy.Dots.SharedGeometry.E4 = 3 + 1) := ⟨by simp [KnotHolonomy.Dots.SharedGeometry.E4]⟩
local notation "Ip" => (𝓡 3).prod 𝓘(ℝ,ℝ)
local notation "P" => IncomingPuncturedCollarParameters x d

open SourceActualTwoCapEndFrame SourceActualTwoCapEndFrameSmooth SourceActualTwoCapFrameConnection
open SourceActualTwoCapAdjointParallelGauge
open KnotHolonomy.ContractRevision20261020.NativeCoverCoefficientCurvature
local notation "Iu" => (𝓘(ℝ,Model 4))
set_option synthInstance.maxHeartbeats 85000
variable {n} (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions) (theta : Circle)
  (hR : ReductionEndCondition S.bundle S.normalReduction) (hAb : AbelianBoundary S)
variable (s : Completion.Surface d.disk)
local notation "Csel" => S.atlas.charts s

open Geometry.GG14 Geometry.GG16
local instance p012_GG31OriginalIncomingFullAxisAllSignedDeckChartPacket_local_7 : NormedAddCommGroup ActualModelEnd := ContinuousLinearMap.toNormedAddCommGroup
local instance p012_GG31OriginalIncomingFullAxisAllSignedDeckChartPacket_local_8 : NormedSpace ℝ ActualModelEnd := ContinuousLinearMap.toNormedSpace



/-- The same original incoming normalized relative frame becomes equivariant for
every signed retained deck integer on a genuine smaller Euclidean ball around
the actual selected axis center. No reinterpretation of either isotope. -/
theorem originalGG07IncomingSelected_fullAxisSignedDeckOnBallChartPacket
    (hPos : PositiveNormalConvention S) (a₀ : axisPlane) (δ : ℝ)
    (L : C(axisBox a₀ δ, IncomingNativeFilledSeam x d n))
    (D : OriginalGG07IncomingAdjointGermsWithD5DeckChartPacket x d S hS theta hR hAb s a₀ δ L) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    0 < δ ∧
    (∃ hn : 0<n, Incoming829DeckData x d n hn L) ∧
    GG31OriginalIncomingFullNativeCharts x d n S s a₀ δ L ∧
    (∀ q, originalCollarAmbient x d S.completion false (L q).val.1 =
      uniformizingMap S.completion n (Csel).chart (originalBoxPos q)) ∧
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ hρ : ρ ≤ δ,
    (∀ q : axisBox a₀ ρ, originalBoxPos (full778_shrink hρ q) ∈
      uniformizingSource S.completion n (Csel).chart) ∧
    let k := fun q : axisBox a₀ ρ => originalBoxPos (full778_shrink hρ q)
    let O := {t : Model 4 | ∃ q : axisBox a₀ ρ, k q = t ∧
      (L (full778_shrink hρ q)).val.2 ≠ 0}
    ∃ U : Set (Model 4), IsOpen U ∧ (a₀ : Model 4) ∈ U ∧ U ⊆ range k ∧
    ∃ Q : Model 4 → incomingComplementOpen,
    (∀ (q : axisBox a₀ ρ) (hq : (L (full778_shrink hρ q)).val.2 ≠ 0),
      Q (k q) = incoming773RegularLift x d n (L (full778_shrink hρ q)) hq) ∧
    (∀ t ∈ O, ContMDiffAt Iu (𝓡 4) ∞ Q t) ∧
    let I := actualEndToOriginalModelField S.bundle Csel false
    let J := fun t => (I t).comp (actualModelGaugeOperator
      (actualIncomingNativeCapGauge S hS theta hR hAb (Q t)))
    ∃ X : Model 4 → ActualModelEnd, ContDiffOn ℝ ∞ X U ∧
      EqOn X J (U ∩ O) ∧
      (∀ t ∈ U, ∀ A, ‖X t A‖ = ‖A‖) ∧
      (∀ t ∈ U, ∀ v A,
        fderiv ℝ (fun p => X p A) t v + referenceCoverCoefficients S hS s t v (X t A) = 0) ∧
      ∃ r : ℝ, 0 < r ∧
        let V := Metric.ball (a₀ : Model 4) r
        V ⊆ U ∧
        (∀ j : ℤ, MapsTo (deckCoordinates n j) V V) ∧
        ∀ (j : ℤ) (t : Model 4), t ∈ V → ∀ A : AdjointModel,
          X (deckCoordinates n j t) ((Csel).isotropy j A) = (Csel).isotropy j (X t A) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  obtain ⟨hδ,hDeck,keepCharts,hPost,ρ,hρ,hρδ,hSup,U,hU,hz,hUR,Q,hQ,hQs,X,hX,hEq,hNorm,hPDE,
    hMoved,positive⟩ := originalGG07IncomingSelected_fullAxisPositiveDeckChartPacket
      x d S hS theta hR hAb s hPos a₀ δ L D
  obtain ⟨r,hr,hVU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hz)
  let V := Metric.ball (a₀ : Model 4) r
  let I := (Csel).isotropy
  let Law : ℤ → Prop := fun j => ∀ t ∈ V, ∀ A : AdjointModel,
    X (deckCoordinates n j t) (I j A) = I j (X t A)
  have hMap (j : ℤ) : MapsTo (deckCoordinates n j) V V :=
    gg31OriginalDeckCoords_ball n j a₀ r
  have hIinv (j : ℤ) (A : AdjointModel) : I (-j) (I j A) = A := by
    calc
      _ = I (-j+j) A := ((Csel).isotropy_add (-j) j A).symm
      _ = A := by simp [I,(Csel).isotropy_zero]
  have hNat : ∀ j : ℕ, Law (j : ℤ) := by
    intro j
    induction j with
    | zero =>
        intro t ht A
        change X (deckCoordinates n 0 t) (I 0 A) = I 0 (X t A)
        simp [I,gg31OriginalDeckCoords_zero,(Csel).isotropy_zero]
    | succ j ih =>
        intro t ht A
        have hj := hMap (j : ℤ) ht
        have h1 := hMap 1 hj
        have e := positive (deckCoordinates n j t) (hVU hj) (hVU h1) (I j A)
        change X (deckCoordinates n 1 (deckCoordinates n j t)) (I 1 (I j A)) =
          I 1 (X (deckCoordinates n j t) (I j A)) at e
        rw [ih t ht A,gg31OriginalDeckCoords_add n 1 (j : ℤ) t] at e
        have eA : I 1 (I j A) = I (1+j) A := ((Csel).isotropy_add 1 j A).symm
        have eB : I 1 (I j (X t A)) = I (1+j) (X t A) := ((Csel).isotropy_add 1 j (X t A)).symm
        have hc : (1+(j:ℤ)) = ((j+1:ℕ):ℤ) := by omega
        rw [eA,eB,hc] at e
        exact e
  have hNeg : (∀ j : ℕ, Law (j:ℤ)) → ∀ j : ℕ, Law (-(j:ℤ)) := by
    intro hn j t ht A
    let y := deckCoordinates n (-(j:ℤ)) t
    let B := I (-(j:ℤ)) A
    have hy : y ∈ V := hMap (-(j:ℤ)) ht
    have hxy : deckCoordinates n (j:ℤ) y = t := by
      change deckCoordinates n (j:ℤ) (deckCoordinates n (-(j:ℤ)) t) = t
      rw [gg31OriginalDeckCoords_add,add_neg_cancel,gg31OriginalDeckCoords_zero]
    have hAB : I (j:ℤ) B = A := by simpa [B] using hIinv (-(j:ℤ)) A
    have e := hn j y hy B
    change X (deckCoordinates n (j:ℤ) y) (I (j:ℤ) B) = I (j:ℤ) (X y B) at e
    rw [hxy,hAB] at e
    calc
      X y B = I (-(j:ℤ)) (I (j:ℤ) (X y B)) := (hIinv j (X y B)).symm
      _ = I (-(j:ℤ)) (X t A) := congrArg (I (-(j:ℤ))) e.symm
  have hSigned : ∀ j : ℤ, Law j := Int.negInduction hNat hNeg
  exact ⟨hδ,hDeck,keepCharts,hPost,ρ,hρ,hρδ,hSup,U,hU,hz,hUR,Q,hQ,hQs,X,hX,hEq,hNorm,hPDE,
    r,hr,hVU,hMap,hSigned⟩

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Window812
