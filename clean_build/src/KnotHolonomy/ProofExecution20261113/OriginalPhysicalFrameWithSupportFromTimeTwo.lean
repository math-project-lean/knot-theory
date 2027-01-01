import K036IncomingHom
import K036OutgoingHom
import KnotHolonomy.ProofExecution20261113.OriginalSixColourReadingsAreControlledByTargetEnergy
import SilentPhysicalNatural036
import KnotHolonomy.ProofExecution20261113.OriginalNativeWedgeTestDecaysWithItsSquaredDefect
import KnotHolonomy.ProofExecution20261113.OriginalCompactSelectionTransportsThreePhysicalReadings
import KnotHolonomy.ProofExecution20261113.OriginalPositiveNativeFramesPreserveAllThreeLocalReadings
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
import KnotHolonomy.ProofExecution20261113.OriginalNativeIntersectionIsNonpositiveFromThreeScalarErrors

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 18000
set_option maxHeartbeats 6500000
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
open P039OriginalChannelDensity P043ChannelMeasureTransport

open scoped InnerProductSpace
open P053N12OriginalChannelDifferential

open OX07 SC24 SC22R1 SC25 Knot036.Forms Knot036.Pairing

open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapGluing001
  SourceActualTwoCapCompact001 SourceActualTwoCapShrunkCover
open KnotHolonomy.ContractRevision20261111.SourceActualTwoCapMeasureTransport001
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open Geometry.GG02 Geometry.GG02.NormalizedFamily809 Geometry.GG41Original GG28Construction
open P037SameWitness

attribute [local instance] KnotHolonomy.P002I02.originalAmbientMeasurableSpace
  KnotHolonomy.P002I02.originalAmbientBorelSpace

namespace KnotHolonomy.ProofExecution20261113.OriginalPhysicalFrameWithSupportFromTimeTwo

universe u

section ChartSelection

variable {X Y P U C Z : Type*}
    [MeasurableSpace P] (ν : Measure P)
    (v : P → Y) (g : U → Y) (inc : U → X)
    (dom : C → Set Z) (proj : C → Z → X)
    (χ : X → C) (z : X → Z)
    (valid : ∀ p, z p ∈ dom (χ p) ∧ proj (χ p) (z p) = p)

include valid

/- A form that vanishes in every chart over the added pieces also
   vanishes at the single selected representative of each such point. -/
private theorem restrict_off_image (T : C → Z → Prop)
    (hall : ∀ i y, y ∈ dom i → proj i y ∉ range inc → T i y) :
    ∀ p ∉ range inc, T (χ p) (z p) := by
  intro p hp
  obtain ⟨hd, he⟩ := valid p
  refine hall (χ p) (z p) hd ?_
  rw [he]
  exact hp

/- Keep the exceptional set indexed by the two approximation indices.
   The chart and frame quantifiers remain inside the event. In particular
   this restriction does not intersect an uncountable family of events. -/
private theorem restrict_on_image
    (T : P → C → Z → Prop)
    (hall : ∀ᵐ q ∂ν, ∀ r, g r = v q →
      ∀ i y, y ∈ dom i → proj i y = inc r → T q i y) :
    ∀ᵐ q ∂ν, ∀ r, g r = v q → T q (χ (inc r)) (z (inc r)) := by
  filter_upwards [hall] with q hq
  intro r hr
  obtain ⟨hd, he⟩ := valid (inc r)
  exact hq r hr _ _ hd he

/- Eliminate the frame pointwise. No measurable choice of a witness
   is needed in order to pass to the scalar readings. -/
private theorem scalar_consequences
    {E : Type*}
    (matchFrame : P → C → Z → E → Prop)
    (conclusion : P → X → Prop)
    (hall : ∀ᵐ q ∂ν, ∀ r, g r = v q →
      ∀ i y, y ∈ dom i → proj i y = inc r → ∃ e, matchFrame q i y e)
    (hread : ∀ q p, z p ∈ dom (χ p) →
      ∀ e, matchFrame q (χ p) (z p) e → conclusion q p) :
    ∀ᵐ q ∂ν, ∀ r, g r = v q → conclusion q (inc r) := by
  have hselected := restrict_on_image ν v g inc dom proj χ z valid
    (fun q i y => ∃ e, matchFrame q i y e) hall
  filter_upwards [hselected] with q hq
  intro r hr
  obtain ⟨e, hm⟩ := hq r hr
  exact hread q (inc r) (valid (inc r)).1 e hm

end ChartSelection

theorem physicalFrameWithSupportFromTimeTwo :
  ∀ (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
    (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
    (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
    (anchor : Circle) (hn : 0 < n) (w : Paired x d n S hn anchor)
    (hR : ReductionEndCondition S.bundle S.normalReduction)
    {reducible : Bool → Prop}
    (hphi : KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S reducible)
    (mu : Bool → ℝ), 2 < n →
    letI : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
      Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
    letI : MeasurableSpace (ActualTwoCapAttachment x d S.completion) := borel _
    letI : MeasurableSpace (retainedOriginalOpen x d S.completion w.B.gamma) := borel _
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    let P := ASDGeometry.Complement S.completion
    let _X := ActualTwoCapAttachment x d S.completion
    let v : P → Completion.Ambient d.disk := Subtype.val
    let inc := retainedOriginalInclusion x d S.completion w.B.gamma
    let g := retainedOriginalAmbientPoint x d S.completion w.B.gamma
    let CC := clearChannel x d n S hS hAb pos anchor hn w hR hphi mu
    let V := EuclideanSpace ℝ (Fin 6)
    let e := Function.Involutive.toPerm complementaryPair (by intro i; fin_cases i <;> rfl)
    let J : V ≃ₗᵢ[ℝ] V := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e
    let refBasis := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
    ∀ β : ℕ → InvariantForm CC.atlas 2,
    ∀ (u : ℕ → P → V) (b : P → V) (D : ℕ → P → ℝ) (I : ℝ),
      (∀ q : P, 2 ≤ actualAttachedTime d.disk q.val →
        (∀ m, u m q = 0) ∧ b q = 0 ∧ ∀ m, D m q = 0) →
      Tendsto (fun m => ∫ q, inner ℝ (u m q) (J (u m q)) ∂S.measure) atTop (𝓝 I) →
      (∀ m, Integrable (fun q => ‖u m q - b q‖ ^ 2) S.measure) →
      Tendsto (fun m => ∫ q, ‖u m q - b q‖ ^ 2 ∂S.measure) atTop (𝓝 0) →
      (∀ m, Integrable (D m) S.measure) →
      Tendsto (fun m => ∫ q, D m q ∂S.measure) atTop (𝓝 0) →
      (∀ m, ∀ (i : CC.atlas.Chart) (z : CC.atlas.Model), z ∈ CC.atlas.domain i →
        CC.atlas.projection i z ∉ range inc →
          (β m).coefficient i z = 0 ∧ (derivForm (β m)).coefficient i z = 0) →
      (∀ m k, ∀ᵐ q ∂S.measure, ∀ r, g r = v q →
        ∀ (i : CC.atlas.Chart) (z : CC.atlas.Model), z ∈ CC.atlas.domain i →
          CC.atlas.projection i z = inc r →
          ∃ f : Fin 4 → Plane,
            (∀ a b, CC.metric.tensor i z (f a) (f b) = if a = b then 1 else 0) ∧
            0 < refBasis.det f ∧
            (WithLp.toLp 2 (fun j => ((β m).coefficient i z
              ![f (pairFirst j), f (pairSecond j)]).re) : V) = u m q ∧
            (WithLp.toLp 2 (fun j => ((β k).coefficient i z
              ![f (pairFirst j), f (pairSecond j)]).re) : V) = u k q ∧
            (∑ a : Fin 4, ‖(derivForm (β m)).coefficient i z
              (a.removeNth f)‖ ^ 2) ≤ D m q) →
      I ≤ 0 := by
  intro x d n _ S hS hAb pos anchor hn w hR reducible hphi mu h3
    P X v inc g CC V e J refBasis β u b D I hsupp hI hei he0 hdi hd0 hoff hon
  let : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
    Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
  let : MeasurableSpace (ActualTwoCapAttachment x d S.completion) := borel _
  let : MeasurableSpace (retainedOriginalOpen x d S.completion w.B.gamma) := borel _
  let : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  -- The scalar estimate uses only the closed tail beginning at time two.
  -- Its three inputs are read from the same point of the complement.
  have hu : ∀ m q, 2 ≤ actualAttachedTime d.disk (v q) → u m q = 0 :=
    fun m q hq => (hsupp q hq).1 m
  have hb : ∀ q, 2 ≤ actualAttachedTime d.disk (v q) → b q = 0 :=
    fun q hq => (hsupp q hq).2.1
  have hd : ∀ m q, 2 ≤ actualAttachedTime d.disk (v q) → D m q = 0 :=
    fun m q hq => (hsupp q hq).2.2 m

  have hsel :=
    OriginalCompactSelectionTransportsThreePhysicalReadings.compact_selection_transports_three_physical_readings
      x d n S hS hAb pos anchor hn w hR hphi mu
  have charts := hsel.2.2.2
  let χ := Classical.choose charts
  have coords := Classical.choose_spec charts
  let z := Classical.choose coords
  have selected := Classical.choose_spec coords
  have valid := selected.1
  have hrest := selected.2
  have htest := hrest.2.2.2.1
  have htransfer := hrest.2.2.2.2
  let F := fun (p : CC.Base) (a : Fin 4) =>
    Geometry.GG37.nativeMetricFrame CC.atlas CC.metric (χ p) (z p)
      (Fin.cast CC.dimension_four.symm a)
  let R := fun (m : ℕ) (i : CC.atlas.Chart) (y : CC.atlas.Model) (f : Fin 4 → Plane) =>
    (WithLp.toLp 2 (fun j => ((β m).coefficient i y
      ![f (pairFirst j), f (pairSecond j)]).re) : V)
  let err := fun (m : ℕ) (i : CC.atlas.Chart) (y : CC.atlas.Model) (f : Fin 4 → Plane) =>
    ∑ a : Fin 4, ‖(derivForm (β m)).coefficient i y (a.removeNth f)‖ ^ 2
  let h := fun (m : ℕ) (p : CC.Base) => R m (χ p) (z p) (F p)
  have hcap (m : ℕ) : ∀ p ∉ range inc,
      (β m).coefficient (χ p) (z p) = 0 ∧
      (derivForm (β m)).coefficient (χ p) (z p) = 0 :=
    restrict_off_image inc CC.atlas.domain CC.atlas.projection χ z valid
      (fun i y => (β m).coefficient i y = 0 ∧
        (derivForm (β m)).coefficient i y = 0) (hoff m)

  have frame :=
    OriginalPositiveNativeFramesPreserveAllThreeLocalReadings.positive_native_frames_preserve_all_three_local_readings
      x d n S hS hAb pos anchor hn w hR hphi mu
  have hmatch (m k : ℕ) : ∀ᵐ q ∂S.measure, ∀ r, g r = v q →
      inner ℝ (h m (inc r)) (J (h m (inc r))) = inner ℝ (u m q) (J (u m q)) ∧
      ‖h m (inc r) - h k (inc r)‖ ^ 2 = ‖u m q - u k q‖ ^ 2 ∧
      err m (χ (inc r)) (z (inc r)) (F (inc r)) ≤ D m q := by
    let matchFrame := fun (q : P) (i : CC.atlas.Chart) (y : CC.atlas.Model)
        (f : Fin 4 → Plane) =>
      (∀ a b, CC.metric.tensor i y (f a) (f b) = if a = b then 1 else 0) ∧
      0 < refBasis.det f ∧
      R m i y f = u m q ∧
      R k i y f = u k q ∧
      err m i y f ≤ D m q
    let conclusion := fun (q : P) (p : CC.Base) =>
      inner ℝ (h m p) (J (h m p)) = inner ℝ (u m q) (J (u m q)) ∧
      ‖h m p - h k p‖ ^ 2 = ‖u m q - u k q‖ ^ 2 ∧
      err m (χ p) (z p) (F p) ≤ D m q
    refine scalar_consequences S.measure v g inc CC.atlas.domain CC.atlas.projection
      χ z valid matchFrame conclusion (hon m k) ?_
    intro q p hz f hf
    have hframe := frame (χ p) (z p) hz
    have same := hframe.2.2 f hf.1 hf.2.1 (β m) (β k)
    exact same.2.2.2 (u m q) (u k q) (D m q) hf.2.2.1 hf.2.2.2.1 hf.2.2.2.2

  have transferred := htransfer β u D hcap hmatch
  let c := (EuclideanSpace.basisFun (Fin 3) ℝ) 0
  have hc : ‖c‖ = 1 := (EuclideanSpace.basisFun (Fin 3) ℝ).norm_eq_one 0
  exact
    OriginalNativeIntersectionIsNonpositiveFromThreeScalarErrors.native_intersection_is_nonpositive_from_three_scalar_errors
      x d n S hS hAb pos anchor hn w hR hphi mu h3
      χ z valid c hc β u b D I hu hb hd hI hei he0 hdi hd0
      transferred.1 transferred.2.1 transferred.2.2 htest

private theorem checkedExpected :
  ∀ (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
    (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
    (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
    (anchor : Circle) (hn : 0 < n) (w : Paired x d n S hn anchor)
    (hR : ReductionEndCondition S.bundle S.normalReduction)
    {reducible : Bool → Prop}
    (hphi : KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S reducible)
    (mu : Bool → ℝ), 2 < n →
    letI : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
      Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
    letI : MeasurableSpace (ActualTwoCapAttachment x d S.completion) := borel _
    letI : MeasurableSpace (retainedOriginalOpen x d S.completion w.B.gamma) := borel _
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    let P := ASDGeometry.Complement S.completion
    let _X := ActualTwoCapAttachment x d S.completion
    let v : P → Completion.Ambient d.disk := Subtype.val
    let inc := retainedOriginalInclusion x d S.completion w.B.gamma
    let g := retainedOriginalAmbientPoint x d S.completion w.B.gamma
    let CC := clearChannel x d n S hS hAb pos anchor hn w hR hphi mu
    let V := EuclideanSpace ℝ (Fin 6)
    let e := Function.Involutive.toPerm complementaryPair (by intro i; fin_cases i <;> rfl)
    let J : V ≃ₗᵢ[ℝ] V := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e
    let refBasis := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
    ∀ β : ℕ → InvariantForm CC.atlas 2,
    ∀ (u : ℕ → P → V) (b : P → V) (D : ℕ → P → ℝ) (I : ℝ),
      (∀ q : P, 2 ≤ actualAttachedTime d.disk q.val →
        (∀ m, u m q = 0) ∧ b q = 0 ∧ ∀ m, D m q = 0) →
      Tendsto (fun m => ∫ q, inner ℝ (u m q) (J (u m q)) ∂S.measure) atTop (𝓝 I) →
      (∀ m, Integrable (fun q => ‖u m q - b q‖ ^ 2) S.measure) →
      Tendsto (fun m => ∫ q, ‖u m q - b q‖ ^ 2 ∂S.measure) atTop (𝓝 0) →
      (∀ m, Integrable (D m) S.measure) →
      Tendsto (fun m => ∫ q, D m q ∂S.measure) atTop (𝓝 0) →
      (∀ m, ∀ (i : CC.atlas.Chart) (z : CC.atlas.Model), z ∈ CC.atlas.domain i →
        CC.atlas.projection i z ∉ range inc →
          (β m).coefficient i z = 0 ∧ (derivForm (β m)).coefficient i z = 0) →
      (∀ m k, ∀ᵐ q ∂S.measure, ∀ r, g r = v q →
        ∀ (i : CC.atlas.Chart) (z : CC.atlas.Model), z ∈ CC.atlas.domain i →
          CC.atlas.projection i z = inc r →
          ∃ f : Fin 4 → Plane,
            (∀ a b, CC.metric.tensor i z (f a) (f b) = if a = b then 1 else 0) ∧
            0 < refBasis.det f ∧
            (WithLp.toLp 2 (fun j => ((β m).coefficient i z
              ![f (pairFirst j), f (pairSecond j)]).re) : V) = u m q ∧
            (WithLp.toLp 2 (fun j => ((β k).coefficient i z
              ![f (pairFirst j), f (pairSecond j)]).re) : V) = u k q ∧
            (∑ a : Fin 4, ‖(derivForm (β m)).coefficient i z
              (a.removeNth f)‖ ^ 2) ≤ D m q) →
      I ≤ 0 := physicalFrameWithSupportFromTimeTwo.{u}

end KnotHolonomy.ProofExecution20261113.OriginalPhysicalFrameWithSupportFromTimeTwo
