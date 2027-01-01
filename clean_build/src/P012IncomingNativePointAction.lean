import P012IncomingAxisCoordinates

noncomputable section
set_option autoImplicit false
set_option Elab.async false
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
local instance p012NativePointAction_local_1 : MeasurableSpace (CapFilledCarrier x d n) := borel _
local instance p012NativePointAction_local_2 : BorelSpace (CapFilledCarrier x d n) := ⟨rfl⟩

open SourceCapFilledCompact SourceCapFilledHausdorff SourceCapBranchedTopology SourceActualCapEvenlyCovered
open KnotHolonomy.ContractRevision20261110.SourceActualCapProjectionMetric001
open UniformSpace
local instance p012NativePointAction_local_3 (G:Completion.Geometry d.disk) : TopologicalSpace (ActualTwoCapAttachment x d G) := originalNativeFilledAttachmentTopology x d G
local instance p012NativePointAction_local_4 : MeasurableSpace (ActualTwoCapComplement x d S.completion) :=
  inferInstanceAs (MeasurableSpace ↥(actualTwoCapComplementOpen x d S.completion))
local instance p012NativePointAction_local_5 : BorelSpace (ActualTwoCapComplement x d S.completion) :=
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
local instance p012NativePointAction_local_6 : Fact (Module.finrank ℝ KnotHolonomy.Dots.SharedGeometry.E4 = 3 + 1) := ⟨by simp [KnotHolonomy.Dots.SharedGeometry.E4]⟩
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
local instance p012NativePointAction_local_7 : NormedAddCommGroup ActualModelEnd := ContinuousLinearMap.toNormedAddCommGroup
local instance p012NativePointAction_local_8 : NormedSpace ℝ ActualModelEnd := ContinuousLinearMap.toNormedSpace




open KnotHolonomy.ContractRevision20261109.SourceActualCapNativeCoverTransition
open KnotHolonomy.Dots.Development.ReferenceConnection

private theorem p012OriginalNormalRotation_add (n : ℕ) (j k : ℤ) (v : Model 2) :
    CompatibleCover.normalRotation (deckCircle n j)
      (CompatibleCover.normalRotation (deckCircle n k) v) =
    CompatibleCover.normalRotation (deckCircle n (j+k)) v := by
  have angles : deckCircle n j * deckCircle n k = deckCircle n (j+k) := by
    simp only [deckCircle,← Circle.exp_add]
    congr 1
    push_cast
    ring
  rw [← angles]
  simp only [← gg31ActualNativeNormalRotation_eq_cover]
  let R := Complex.orthonormalBasisOneI.repr
  change R ((deckCircle n j : ℂ) * R.symm (R ((deckCircle n k : ℂ) * R.symm v))) =
    R (((deckCircle n j : ℂ) * (deckCircle n k : ℂ)) * R.symm v)
  rw [R.symm_apply_apply,mul_assoc]

private theorem p012OriginalNormalRotation_zero (n : ℕ) (v : Model 2) :
    CompatibleCover.normalRotation (deckCircle n 0) v = v := by
  have h : deckCircle n 0 = 1 := by simp [deckCircle]
  rw [h,← gg31ActualNativeNormalRotation_eq_cover]
  let R := Complex.orthonormalBasisOneI.repr
  change R ((1 : ℂ) * R.symm v) = v
  simp

/-- Literal original normal deck rotation on the full native pair. The whole
original boundary point and physical clock are fixed, including at the axis. -/
def p012OriginalIncomingPairDeck (n : ℕ) (j : ℤ)
    (z : (UnitS3 × capAttachmentTimeOpen x d) × Model 2) :
    (UnitS3 × capAttachmentTimeOpen x d) × Model 2 :=
  (z.1,CompatibleCover.normalRotation (deckCircle n j) z.2)

private theorem p012OriginalIncomingPairDeck_add (n : ℕ) (j k : ℤ)
    (z : (UnitS3 × capAttachmentTimeOpen x d) × Model 2) :
    p012OriginalIncomingPairDeck x d n j (p012OriginalIncomingPairDeck x d n k z) =
      p012OriginalIncomingPairDeck x d n (j+k) z := by
  apply Prod.ext
  · rfl
  · exact p012OriginalNormalRotation_add n j k z.2

private theorem p012OriginalIncomingPairDeck_zero (n : ℕ)
    (z : (UnitS3 × capAttachmentTimeOpen x d) × Model 2) :
    p012OriginalIncomingPairDeck x d n 0 z = z := by
  apply Prod.ext
  · rfl
  · exact p012OriginalNormalRotation_zero n z.2

private theorem p012OriginalIncomingPairDeck_inverse (n : ℕ) (j : ℤ)
    (z : (UnitS3 × capAttachmentTimeOpen x d) × Model 2) :
    p012OriginalIncomingPairDeck x d n (-j) (p012OriginalIncomingPairDeck x d n j z) = z := by
  rw [p012OriginalIncomingPairDeck_add,neg_add_cancel,p012OriginalIncomingPairDeck_zero]

variable {a : axisPlane} {δ : ℝ} {L : C(axisBox a δ, IncomingNativeFilledSeam x d n)}
  (D : P012IncomingAxisFrame x d S hS theta hR hAb s a δ L)

/-- The already proved original integer deck map on the same selected ball. -/
def P012IncomingAxisFrame.ballDeck (j : ℤ)
    (t : Metric.ball (a : Model 4) D.radius) : Metric.ball (a : Model 4) D.radius :=
  ⟨deckCoordinates n j t.val,D.moved j t.val t.property⟩

private theorem P012IncomingAxisFrame.ballDeck_add (j k : ℤ)
    (t : Metric.ball (a : Model 4) D.radius) :
    D.ballDeck x d S hS theta hR hAb s j (D.ballDeck x d S hS theta hR hAb s k t) =
      D.ballDeck x d S hS theta hR hAb s (j+k) t :=
  Subtype.ext (gg31OriginalDeckCoords_add n j k t.val)

private theorem P012IncomingAxisFrame.ballDeck_zero
    (t : Metric.ball (a : Model 4) D.radius) :
    D.ballDeck x d S hS theta hR hAb s 0 t = t :=
  Subtype.ext (gg31OriginalDeckCoords_zero n t.val)

/-- Uniqueness of the original full box reader identifies the *same* selected
input under positive deck; no lift is chosen again. -/
theorem P012IncomingAxisFrame.selectedCoordinate_positive (t : Model 4)
    (ht : t ∈ Metric.ball (a : Model 4) D.radius) :
    full778_shrink D.sourceLe
      (D.coordinate x d S hS theta hR hAb s (deckCoordinates n 1 t) (D.moved 1 t ht)) =
      full779_positive n (full778_shrink D.sourceLe (D.coordinate x d S hS theta hR hAb s t ht)) := by
  apply (original786_fullBox_openEmbedding a δ).injective
  rw [D.coordinate_post x d S hS theta hR hAb s (deckCoordinates n 1 t) (D.moved 1 t ht),
    gg31OriginalBoxPos_fullPositive_deckCoordinates,
    D.coordinate_post x d S hS theta hR hAb s t ht]

/-- The original D5 packet already gives the complete positive native pair,
not only its ambient projection. -/
theorem P012IncomingAxisFrame.nativePoint_positive_value (t : Model 4)
    (ht : t ∈ Metric.ball (a : Model 4) D.radius) :
    (D.nativePoint x d S hS theta hR hAb s (deckCoordinates n 1 t) (D.moved 1 t ht)).val =
      p012OriginalIncomingPairDeck x d n 1 (D.nativePoint x d S hS theta hR hAb s t ht).val := by
  obtain ⟨hn,hDeck⟩ := D.deckData
  let q := full778_shrink D.sourceLe (D.coordinate x d S hS theta hR hAb s t ht)
  change (L (full778_shrink D.sourceLe
      (D.coordinate x d S hS theta hR hAb s (deckCoordinates n 1 t) (D.moved 1 t ht)))).val =
    ((L q).val.1,CompatibleCover.normalRotation (deckCircle n 1) (L q).val.2)
  rw [D.selectedCoordinate_positive x d S hS theta hR hAb s t ht]
  apply Prod.ext
  · exact (hDeck.1 q).1
  · change (L (full779_positive n q)).val.2 =
      CompatibleCover.normalRotation (deckCircle n 1) (L q).val.2
    rw [(hDeck.1 q).2,← gg31Original_positiveCircle_eq_deckRoot n,
      gg31ActualNativeNormalRotation_eq_cover]

/-- All signed native pair values follow from that exact positive packet and
the original signed normal rotations. Both original subtype components survive. -/
theorem P012IncomingAxisFrame.nativePoint_signed_value_on_ball (j : ℤ)
    (t : Metric.ball (a : Model 4) D.radius) :
    (D.nativePoint x d S hS theta hR hAb s
      (D.ballDeck x d S hS theta hR hAb s j t).val
      (D.ballDeck x d S hS theta hR hAb s j t).property).val =
      p012OriginalIncomingPairDeck x d n j
        (D.nativePoint x d S hS theta hR hAb s t.val t.property).val := by
  let F := fun u : Metric.ball (a : Model 4) D.radius =>
    (D.nativePoint x d S hS theta hR hAb s u.val u.property).val
  let T := fun k : ℤ => D.ballDeck x d S hS theta hR hAb s k
  let R := p012OriginalIncomingPairDeck x d n
  let Law := fun k : ℤ => ∀ u : Metric.ball (a : Model 4) D.radius, F (T k u) = R k (F u)
  have positive (u : Metric.ball (a : Model 4) D.radius) : F (T 1 u) = R 1 (F u) :=
    D.nativePoint_positive_value x d S hS theta hR hAb s u.val u.property
  have hNat : ∀ k : ℕ, Law (k : ℤ) := by
    intro k
    induction k with
    | zero =>
        intro u
        change F (D.ballDeck x d S hS theta hR hAb s 0 u) =
          p012OriginalIncomingPairDeck x d n 0 (F u)
        rw [D.ballDeck_zero x d S hS theta hR hAb s,p012OriginalIncomingPairDeck_zero]
    | succ k ih =>
        intro u
        have e := positive (T (k : ℤ) u)
        change F (D.ballDeck x d S hS theta hR hAb s 1
          (D.ballDeck x d S hS theta hR hAb s (k : ℤ) u)) = R 1 (F (T (k : ℤ) u)) at e
        rw [D.ballDeck_add x d S hS theta hR hAb s,ih u] at e
        change F (T (1+(k : ℤ)) u) =
          p012OriginalIncomingPairDeck x d n 1
            (p012OriginalIncomingPairDeck x d n (k : ℤ) (F u)) at e
        rw [p012OriginalIncomingPairDeck_add] at e
        have hc : 1+(k : ℤ) = ((k+1 : ℕ) : ℤ) := by omega
        rw [hc] at e
        exact e
  have hNeg : (∀ k : ℕ, Law (k : ℤ)) → ∀ k : ℕ, Law (-(k : ℤ)) := by
    intro h k u
    let y := T (-(k : ℤ)) u
    have hxy : T (k : ℤ) y = u := by
      change D.ballDeck x d S hS theta hR hAb s (k : ℤ)
        (D.ballDeck x d S hS theta hR hAb s (-(k : ℤ)) u) = u
      rw [D.ballDeck_add x d S hS theta hR hAb s,add_neg_cancel,
        D.ballDeck_zero x d S hS theta hR hAb s]
    have e := h k y
    change F (T (k : ℤ) y) = R (k : ℤ) (F y) at e
    rw [hxy] at e
    calc
      F y = R (-(k : ℤ)) (R (k : ℤ) (F y)) :=
        (p012OriginalIncomingPairDeck_inverse x d n (k : ℤ) (F y)).symm
      _ = R (-(k : ℤ)) (F u) := congrArg (R (-(k : ℤ))) e.symm
  have hSigned : ∀ k : ℤ, Law k := Int.negInduction hNat hNeg
  exact hSigned j t

theorem P012IncomingAxisFrame.nativePoint_signed_value (j : ℤ) (t : Model 4)
    (ht : t ∈ Metric.ball (a : Model 4) D.radius) :
    (D.nativePoint x d S hS theta hR hAb s (deckCoordinates n j t) (D.moved j t ht)).val =
      p012OriginalIncomingPairDeck x d n j (D.nativePoint x d S hS theta hR hAb s t ht).val :=
  D.nativePoint_signed_value_on_ball x d S hS theta hR hAb s j ⟨t,ht⟩

/-- The actual original signed normal deck, now as a complete native subtype.
Its membership is supplied by the same D5 window; its data are the literal
original rotation and unchanged physical base/clock. -/
def P012IncomingAxisFrame.originalNativeSignedDeck (j : ℤ) (t : Model 4)
    (ht : t ∈ Metric.ball (a : Model 4) D.radius) : IncomingNativeFilledSeam x d n :=
  ⟨p012OriginalIncomingPairDeck x d n j (D.nativePoint x d S hS theta hR hAb s t ht).val,
    (D.nativePoint_signed_value x d S hS theta hR hAb s j t ht) ▸
      (D.nativePoint x d S hS theta hR hAb s (deckCoordinates n j t) (D.moved j t ht)).property⟩

/-- Full subtype equality for the actual original signed deck, including axis,
original retained/cap base, selected normal root, and physical clock. -/
theorem P012IncomingAxisFrame.nativePoint_signed_deck (j : ℤ) (t : Model 4)
    (ht : t ∈ Metric.ball (a : Model 4) D.radius) :
    D.nativePoint x d S hS theta hR hAb s (deckCoordinates n j t) (D.moved j t ht) =
      D.originalNativeSignedDeck x d S hS theta hR hAb s j t ht :=
  Subtype.ext (D.nativePoint_signed_value x d S hS theta hR hAb s j t ht)

theorem P012IncomingAxisFrame.nativePoint_signed_base (j : ℤ) (t : Model 4)
    (ht : t ∈ Metric.ball (a : Model 4) D.radius) :
    (D.nativePoint x d S hS theta hR hAb s (deckCoordinates n j t) (D.moved j t ht)).val.1 =
      (D.nativePoint x d S hS theta hR hAb s t ht).val.1 := by
  have h := congrArg (fun z : (UnitS3 × capAttachmentTimeOpen x d) × Model 2 => z.1)
    (D.nativePoint_signed_value x d S hS theta hR hAb s j t ht)
  exact h

theorem P012IncomingAxisFrame.nativePoint_signed_clock (j : ℤ) (t : Model 4)
    (ht : t ∈ Metric.ball (a : Model 4) D.radius) :
    (D.nativePoint x d S hS theta hR hAb s (deckCoordinates n j t) (D.moved j t ht)).val.1.2 =
      (D.nativePoint x d S hS theta hR hAb s t ht).val.1.2 :=
  congrArg Prod.snd (D.nativePoint_signed_base x d S hS theta hR hAb s j t ht)

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Window812
