import K036IncomingHom
import K036OutgoingHom
import KnotHolonomy.ProofExecution20261113.OriginalSixColourReadingsAreControlledByTargetEnergy
import KnotHolonomy.ProofExecution20261113.OriginalPhysicalCutHasExactScalarTransport
import SilentPhysicalNatural036
import KnotHolonomy.ProofExecution20261113.OriginalNativeWedgeTestDecaysWithItsSquaredDefect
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
import KnotHolonomy.ProofExecution20261113.OriginalProjectedCauchyFormsHaveNonpositiveLimitingIntersection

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

namespace KnotHolonomy.ProofExecution20261113.OriginalNativeIntersectionIsNonpositiveFromThreeScalarErrors

universe u

section Transport

variable {X Y V : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup V]
    (μ : Measure X) (ν : Measure Y) (cut : Y → Prop) (E : (Y → ℝ) → X → ℝ)

/- The test for a vector difference compares two vectors at the same
   physical point. The reference vector disappears before transport. -/
private theorem distance_pair (u v b : V) :
    ‖u - v‖ ^ 2 ≤ 2 * (‖u - b‖ ^ 2 + ‖v - b‖ ^ 2) := by
  have ht := norm_sub_le (u - b) (v - b)
  rw [sub_sub_sub_cancel_right] at ht
  have hs := pow_le_pow_left₀ (norm_nonneg _) ht 2
  linarith only [hs, sq_nonneg (‖u - b‖ - ‖v - b‖)]

/- The same retained point works for every real reading. Off the image
   and on the surface all extensions vanish together. -/
omit [MeasurableSpace X] [MeasurableSpace Y] in
private theorem extend_sum (hpoint : ∀ p,
    (∀ f, E f p = 0) ∨ ∃ q, ∀ f, E f p = f q)
    (f g : Y → ℝ) (p : X) :
    E (fun q => 2 * (f q + g q)) p = 2 * (E f p + E g p) := by
  rcases hpoint p with h | ⟨q, h⟩
  · rw [h, h, h]
    ring
  · rw [h, h, h]

private theorem transport_pair
    (hpoint : ∀ p, (∀ f, E f p = 0) ∨ ∃ q, ∀ f, E f p = f q)
    (horder : ∀ f : Y → ℝ, (∀ q, cut q → f q = 0) →
      ∀ g : Y → ℝ, (∀ q, cut q → g q = 0) →
        ((∀ᵐ p ∂μ, E f p ≤ E g p) ↔ ∀ᵐ q ∂ν, f q ≤ g q))
    (u v b : Y → V) (hu : ∀ q, cut q → u q = 0)
    (hv : ∀ q, cut q → v q = 0) (hb : ∀ q, cut q → b q = 0) :
    ∀ᵐ p ∂μ, E (fun q => ‖u q - v q‖ ^ 2) p ≤
      2 * (E (fun q => ‖u q - b q‖ ^ 2) p + E (fun q => ‖v q - b q‖ ^ 2) p) := by
  let f := fun q => ‖u q - v q‖ ^ 2
  let e₁ := fun q => ‖u q - b q‖ ^ 2
  let e₂ := fun q => ‖v q - b q‖ ^ 2
  let g := fun q => 2 * (e₁ q + e₂ q)
  have hf : ∀ q, cut q → f q = 0 := by
    intro q hq
    simp [f, hu q hq, hv q hq]
  have hg : ∀ q, cut q → g q = 0 := by
    intro q hq
    simp [g, e₁, e₂, hu q hq, hv q hq, hb q hq]
  have hpair : ∀ᵐ p ∂μ, E f p ≤ E g p :=
    (horder f hf g hg).2 (Eventually.of_forall fun q => distance_pair (u q) (v q) (b q))
  filter_upwards [hpair] with p hp
  exact hp.trans_eq (extend_sum E hpoint e₁ e₂ p)

/- Transfer integral limits by exact identities. This step needs no
   measurability of individual entries in the physical frame. -/
private theorem transport_limit
    (htransfer : ∀ f : Y → ℝ, (∀ q, cut q → f q = 0) →
      (∫ p, E f p ∂μ) = (∫ q, f q ∂ν))
    (f : ℕ → Y → ℝ) (hf : ∀ m q, cut q → f m q = 0)
    (I : ℝ) (hI : Tendsto (fun m => ∫ q, f m q ∂ν) atTop (𝓝 I)) :
    Tendsto (fun m => ∫ p, E (f m) p ∂μ) atTop (𝓝 I) := by
  apply hI.congr'
  exact Eventually.of_forall fun m => (htransfer (f m) (hf m)).symm

private theorem transport_integrable_errors
    (htransfer : ∀ f : Y → ℝ, (∀ q, cut q → f q = 0) →
      (Integrable (E f) μ ↔ Integrable f ν) ∧ (∫ p, E f p ∂μ) = (∫ q, f q ∂ν))
    (f : ℕ → Y → ℝ) (hf : ∀ m q, cut q → f m q = 0)
    (hi : ∀ m, Integrable (f m) ν)
    (hz : Tendsto (fun m => ∫ q, f m q ∂ν) atTop (𝓝 0)) :
    (∀ m, Integrable (E (f m)) μ) ∧
    Tendsto (fun m => ∫ p, E (f m) p ∂μ) atTop (𝓝 0) := by
  constructor
  · exact fun m => (htransfer (f m) (hf m)).1.2 (hi m)
  · exact transport_limit μ ν cut E (fun g hg => (htransfer g hg).2) f hf 0 hz

end Transport

private theorem point_of_lift {X Y R Z : Type*} (inc : R → X) (g : R → Z)
    (v : Y → Z) (surface : Set Z) (E : (Y → ℝ) → X → ℝ)
    (hlift : ∀ r, g r ∉ surface → ∃! q, g r = v q)
    (hr : ∀ f, (∀ r q, g r = v q → E f (inc r) = f q) ∧
      (∀ p, p ∉ range inc → E f p = 0) ∧
      (∀ r, g r ∈ surface → E f (inc r) = 0)) :
    ∀ p, (∀ f, E f p = 0) ∨ ∃ q, ∀ f, E f p = f q := by
  intro p
  by_cases hp : p ∈ range inc
  · obtain ⟨r, rfl⟩ := hp
    by_cases ht : g r ∈ surface
    · exact Or.inl fun f => (hr f).2.2 r ht
    · obtain ⟨q, hq, _⟩ := hlift r ht
      exact Or.inr ⟨q, fun f => (hr f).1 r q hq⟩
  · exact Or.inl fun f => (hr f).2.1 p hp

private theorem on_native_channel :
  ∀ (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
    (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
    (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
    (anchor : Circle) (hn : 0 < n) (w : Paired x d n S hn anchor)
    (hR : ReductionEndCondition S.bundle S.normalReduction)
    {reducible : Bool → Prop}
    (hphi : KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S reducible)
    (mu : Bool → ℝ), 2 < n →
    let CC := clearChannel x d n S hS hAb pos anchor hn w hR hphi mu
    let V := EuclideanSpace ℝ (Fin 6)
    let e := Function.Involutive.toPerm complementaryPair (by intro i; fin_cases i <;> rfl)
    let J : V ≃ₗᵢ[ℝ] V := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e
    let j := J.toContinuousLinearEquiv.toContinuousLinearMap
    let _P := (2⁻¹ : ℝ) • (ContinuousLinearMap.id ℝ V + j)
    let valid := fun (χ : CC.Base → CC.atlas.Chart) (z : CC.Base → CC.atlas.Model) =>
      ∀ y, z y ∈ CC.atlas.domain (χ y) ∧ CC.atlas.projection (χ y) (z y) = y
    ∀ χ z, valid χ z →
      ∀ c : EuclideanSpace ℝ (Fin 3), ‖c‖ = 1 →
      let read := fun (y : CC.Base) (a : NativeAlternating CC.atlas.dimension 2 (CC.colour (χ y))) =>
        let F := fun b : Fin 4 => Geometry.GG37.nativeMetricFrame CC.atlas CC.metric (χ y) (z y)
          (Fin.cast CC.dimension_four.symm b)
        let L := fun b : CC.colour (χ y) =>
          inner ℝ c (Geometry.GG37.nativeColour CC.atlas CC.colour CC.adjoint (χ y) b)
        (WithLp.toLp 2 (fun k => L (a ![F (pairFirst k), F (pairSecond k)])) : V)
      let _d₀ := fun (s : CC.SourceCore) (y : CC.Base) =>
        Real.sqrt 2 • read y (realAlternationLinear CC.atlas.dimension 2 (CC.colour (χ y))
          (orderedCovariantTensor CC.connection (χ y) (s.val (χ y)) (z y)))
      let F := fun (p : CC.Base) (i : Fin 4) =>
        Geometry.GG37.nativeMetricFrame CC.atlas CC.metric (χ p) (z p) (Fin.cast CC.dimension_four.symm i)
      let R := fun (β : InvariantForm CC.atlas 2) (p : CC.Base) =>
        (WithLp.toLp 2 (fun k => (β.coefficient (χ p) (z p)
          ![F p (pairFirst k), F p (pairSecond k)]).re) : V)
      let Q := fun (a b : CC.Base → V) p => inner ℝ (a p) (J (b p))
      ∀ β : ℕ → InvariantForm CC.atlas 2,
      let h := fun n => R (β n)
      let _W := fun (a : InvariantForm CC.atlas 1) (n : ℕ) p =>
        (SC03.complexWedge₁ 3 (a.coefficient (χ p) (z p))
          ((derivForm (β n)).coefficient (χ p) (z p)) (F p)).re
      ∀ I : ℝ,
        Tendsto (fun m => ∫ p, Q (h m) (h m) p ∂CC.measure) atTop (𝓝 I) →
        (∃ E : ℕ → CC.Base → ℝ,
          (∀ m, Integrable (E m) CC.measure) ∧
          (∀ m k, ∀ᵐ p ∂CC.measure, ‖h m p - h k p‖ ^ 2 ≤ 2 * (E m p + E k p)) ∧
          Tendsto (fun m => ∫ p, E m p ∂CC.measure) atTop (𝓝 0)) →
        (∃ D : ℕ → CC.Base → ℝ,
          (∀ m, Integrable (D m) CC.measure ∧
            ∀ᵐ p ∂CC.measure, (∑ i : Fin 4,
              ‖(derivForm (β m)).coefficient (χ p) (z p) (i.removeNth (F p))‖ ^ 2) ≤ D m p) ∧
          Tendsto (fun m => ∫ p, D m p ∂CC.measure) atTop (𝓝 0)) →
        (∀ a : InvariantForm CC.atlas 1, ∃ A : CC.Base → ℝ, Integrable A CC.measure ∧
          ∀ᵐ p ∂CC.measure, (∑ i : Fin 4,
            ‖a.coefficient (χ p) (z p) (fun _ => F p i)‖ ^ 2) ≤ A p) →
        I ≤ 0 := by
  intro x d n _ S hS hAb pos anchor hn w hR reducible hphi mu h3 CC V e J j P valid
    χ z hz c hc read d₀ F R Q β h W I hI hE hD hA
  have hi := OriginalNativeSmoothIntersectionAndDefectAreIntegrable.native_smooth_intersection_and_defect_are_integrable
    x d n S hS hAb pos anchor hn w hR hphi mu χ z hz
  have hwedge := OriginalNativeWedgeTestDecaysWithItsSquaredDefect.native_wedge_test_decays_with_its_squared_defect
    x d n S hS hAb pos anchor hn w hR hphi mu h3 χ z hz c hc β hE hD
  refine OriginalProjectedCauchyFormsHaveNonpositiveLimitingIntersection.projected_cauchy_forms_have_nonpositive_limiting_intersection
    x d n S hS hAb pos anchor hn w hR hphi mu h3 χ z hz c hc β I
    (fun m => (hi (β m)).1) hI hwedge.1 ?_
  intro a
  have hw : ∀ m, Integrable (W a m) CC.measure := fun m => (hi (β m)).2 a
  exact ⟨hw, hwedge.2 a (hA a) hw⟩

theorem native_intersection_is_nonpositive_from_three_scalar_errors :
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
    let E := fun h : P → ℝ =>
      Function.extend inc ((Function.extend v h (fun _ => 0)) ∘ g) (fun _ => 0)
    let CC := clearChannel x d n S hS hAb pos anchor hn w hR hphi mu
    let V := EuclideanSpace ℝ (Fin 6)
    let e := Function.Involutive.toPerm complementaryPair (by intro i; fin_cases i <;> rfl)
    let J : V ≃ₗᵢ[ℝ] V := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e
    let j := J.toContinuousLinearEquiv.toContinuousLinearMap
    let _P := (2⁻¹ : ℝ) • (ContinuousLinearMap.id ℝ V + j)
    let valid := fun (χ : CC.Base → CC.atlas.Chart) (z : CC.Base → CC.atlas.Model) =>
      ∀ y, z y ∈ CC.atlas.domain (χ y) ∧ CC.atlas.projection (χ y) (z y) = y
    ∀ χ z, valid χ z →
      ∀ c : EuclideanSpace ℝ (Fin 3), ‖c‖ = 1 →
      let read := fun (y : CC.Base) (a : NativeAlternating CC.atlas.dimension 2 (CC.colour (χ y))) =>
        let F := fun b : Fin 4 => Geometry.GG37.nativeMetricFrame CC.atlas CC.metric (χ y) (z y)
          (Fin.cast CC.dimension_four.symm b)
        let L := fun b : CC.colour (χ y) =>
          inner ℝ c (Geometry.GG37.nativeColour CC.atlas CC.colour CC.adjoint (χ y) b)
        (WithLp.toLp 2 (fun k => L (a ![F (pairFirst k), F (pairSecond k)])) : V)
      let _d₀ := fun (s : CC.SourceCore) (y : CC.Base) =>
        Real.sqrt 2 • read y (realAlternationLinear CC.atlas.dimension 2 (CC.colour (χ y))
          (orderedCovariantTensor CC.connection (χ y) (s.val (χ y)) (z y)))
      let F := fun (p : CC.Base) (i : Fin 4) =>
        Geometry.GG37.nativeMetricFrame CC.atlas CC.metric (χ p) (z p) (Fin.cast CC.dimension_four.symm i)
      let R := fun (β : InvariantForm CC.atlas 2) (p : CC.Base) =>
        (WithLp.toLp 2 (fun k => (β.coefficient (χ p) (z p)
          ![F p (pairFirst k), F p (pairSecond k)]).re) : V)
      let Q := fun (a b : CC.Base → V) p => inner ℝ (a p) (J (b p))
      ∀ β : ℕ → InvariantForm CC.atlas 2,
      let h := fun n => R (β n)
      ∀ (u : ℕ → P → V) (b : P → V) (D : ℕ → P → ℝ) (I : ℝ),
        (∀ m q, 2 ≤ actualAttachedTime d.disk (v q) → u m q = 0) →
        (∀ q, 2 ≤ actualAttachedTime d.disk (v q) → b q = 0) →
        (∀ m q, 2 ≤ actualAttachedTime d.disk (v q) → D m q = 0) →
        Tendsto (fun m => ∫ q, inner ℝ (u m q) (J (u m q)) ∂S.measure) atTop (𝓝 I) →
        (∀ m, Integrable (fun q => ‖u m q - b q‖ ^ 2) S.measure) →
        Tendsto (fun m => ∫ q, ‖u m q - b q‖ ^ 2 ∂S.measure) atTop (𝓝 0) →
        (∀ m, Integrable (D m) S.measure) →
        Tendsto (fun m => ∫ q, D m q ∂S.measure) atTop (𝓝 0) →
        (∀ m, Q (h m) (h m) =ᵐ[CC.measure] E (fun q => inner ℝ (u m q) (J (u m q)))) →
        (∀ m k, (fun p => ‖h m p - h k p‖ ^ 2) =ᵐ[CC.measure]
          E (fun q => ‖u m q - u k q‖ ^ 2)) →
        (∀ m, (fun p => ∑ i : Fin 4,
          ‖(derivForm (β m)).coefficient (χ p) (z p) (i.removeNth (F p))‖ ^ 2)
            ≤ᵐ[CC.measure] E (D m)) →
        (∀ a : InvariantForm CC.atlas 1, ∃ A : CC.Base → ℝ, Integrable A CC.measure ∧
          ∀ᵐ p ∂CC.measure, (∑ i : Fin 4,
            ‖a.coefficient (χ p) (z p) (fun _ => F p i)‖ ^ 2) ≤ A p) →
        I ≤ 0 := by
  intro x d n _ S hS hAb pos anchor hn w hR reducible hphi mu h3
    P X v inc g E CC V e J j proj valid χ z hz c hc read d₀ F R Q β h
    u b D I hu hb hd hI hei he0 hdi hd0 hQ hdiff hdef hA
  let : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
    Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
  let : MeasurableSpace (ActualTwoCapAttachment x d S.completion) := borel _
  let : MeasurableSpace (retainedOriginalOpen x d S.completion w.B.gamma) := borel _
  let : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  let cut := fun q : P => 2 ≤ actualAttachedTime d.disk (v q)
  have hM := OriginalPhysicalCutHasExactScalarTransport.original_physical_cut_has_exact_scalar_transport
    x d n S hS anchor hn w
  have hlift := hM.2.2.2.2.2.2.2.1
  have hr := hM.2.2.2.2.2.2.2.2.1
  have hs := hM.2.2.2.2.2.2.2.2.2
  have hpoint : ∀ p : X, (∀ f, E f p = 0) ∨ ∃ q, ∀ f, E f p = f q :=
    point_of_lift inc g v (range (Completion.surfaceMap d.disk)) E hlift hr
  have htransfer : ∀ f : P → ℝ, (∀ q, cut q → f q = 0) →
      (Integrable (E f) w.Q.mu ↔ Integrable f S.measure) ∧
      (∫ p, E f p ∂w.Q.mu) = (∫ q, f q ∂S.measure) :=
    fun f hf => ⟨(hs f hf).1, (hs f hf).2.1⟩
  have horder : ∀ f : P → ℝ, (∀ q, cut q → f q = 0) →
      ∀ k : P → ℝ, (∀ q, cut q → k q = 0) →
        ((∀ᵐ p ∂w.Q.mu, E f p ≤ E k p) ↔ ∀ᵐ q ∂S.measure, f q ≤ k q) :=
    fun f hf => (hs f hf).2.2.2.2.2
  let self := fun m q => inner ℝ (u m q) (J (u m q))
  have hself : ∀ m q, cut q → self m q = 0 := by
    intro m q hq
    simp [self, hu m q hq]
  let error := fun m q => ‖u m q - b q‖ ^ 2
  have herror : ∀ m q, cut q → error m q = 0 := by
    intro m q hq
    simp [error, hu m q hq, hb q hq]
  have hlim := transport_limit w.Q.mu S.measure cut E
    (fun f hf => (htransfer f hf).2) self hself I hI
  have herr := transport_integrable_errors w.Q.mu S.measure cut E
    htransfer error herror hei he0
  have hD := transport_integrable_errors w.Q.mu S.measure cut E
    htransfer D hd hdi hd0
  refine on_native_channel
    x d n S hS hAb pos anchor hn w hR hphi mu h3 χ z hz c hc β I ?_ ?_ ?_ hA
  · apply hlim.congr'
    exact Eventually.of_forall fun m => (integral_congr_ae (hQ m)).symm
  · refine ⟨fun m => E (error m), herr.1, ?_, herr.2⟩
    intro m k
    have hmk := transport_pair w.Q.mu S.measure cut E hpoint horder
      (u m) (u k) b (hu m) (hu k) hb
    exact (Filter.Eventually.and (hdiff m k) hmk).mono fun _ hp => hp.1.trans_le hp.2
  · exact ⟨fun m => E (D m), fun m => ⟨hD.1 m, hdef m⟩, hD.2⟩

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
    let E := fun h : P → ℝ =>
      Function.extend inc ((Function.extend v h (fun _ => 0)) ∘ g) (fun _ => 0)
    let CC := clearChannel x d n S hS hAb pos anchor hn w hR hphi mu
    let V := EuclideanSpace ℝ (Fin 6)
    let e := Function.Involutive.toPerm complementaryPair (by intro i; fin_cases i <;> rfl)
    let J : V ≃ₗᵢ[ℝ] V := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e
    let j := J.toContinuousLinearEquiv.toContinuousLinearMap
    let _P := (2⁻¹ : ℝ) • (ContinuousLinearMap.id ℝ V + j)
    let valid := fun (χ : CC.Base → CC.atlas.Chart) (z : CC.Base → CC.atlas.Model) =>
      ∀ y, z y ∈ CC.atlas.domain (χ y) ∧ CC.atlas.projection (χ y) (z y) = y
    ∀ χ z, valid χ z →
      ∀ c : EuclideanSpace ℝ (Fin 3), ‖c‖ = 1 →
      let read := fun (y : CC.Base) (a : NativeAlternating CC.atlas.dimension 2 (CC.colour (χ y))) =>
        let F := fun b : Fin 4 => Geometry.GG37.nativeMetricFrame CC.atlas CC.metric (χ y) (z y)
          (Fin.cast CC.dimension_four.symm b)
        let L := fun b : CC.colour (χ y) =>
          inner ℝ c (Geometry.GG37.nativeColour CC.atlas CC.colour CC.adjoint (χ y) b)
        (WithLp.toLp 2 (fun k => L (a ![F (pairFirst k), F (pairSecond k)])) : V)
      let _d₀ := fun (s : CC.SourceCore) (y : CC.Base) =>
        Real.sqrt 2 • read y (realAlternationLinear CC.atlas.dimension 2 (CC.colour (χ y))
          (orderedCovariantTensor CC.connection (χ y) (s.val (χ y)) (z y)))
      let F := fun (p : CC.Base) (i : Fin 4) =>
        Geometry.GG37.nativeMetricFrame CC.atlas CC.metric (χ p) (z p) (Fin.cast CC.dimension_four.symm i)
      let R := fun (β : InvariantForm CC.atlas 2) (p : CC.Base) =>
        (WithLp.toLp 2 (fun k => (β.coefficient (χ p) (z p)
          ![F p (pairFirst k), F p (pairSecond k)]).re) : V)
      let Q := fun (a b : CC.Base → V) p => inner ℝ (a p) (J (b p))
      ∀ β : ℕ → InvariantForm CC.atlas 2,
      let h := fun n => R (β n)
      ∀ (u : ℕ → P → V) (b : P → V) (D : ℕ → P → ℝ) (I : ℝ),
        (∀ m q, 2 ≤ actualAttachedTime d.disk (v q) → u m q = 0) →
        (∀ q, 2 ≤ actualAttachedTime d.disk (v q) → b q = 0) →
        (∀ m q, 2 ≤ actualAttachedTime d.disk (v q) → D m q = 0) →
        Tendsto (fun m => ∫ q, inner ℝ (u m q) (J (u m q)) ∂S.measure) atTop (𝓝 I) →
        (∀ m, Integrable (fun q => ‖u m q - b q‖ ^ 2) S.measure) →
        Tendsto (fun m => ∫ q, ‖u m q - b q‖ ^ 2 ∂S.measure) atTop (𝓝 0) →
        (∀ m, Integrable (D m) S.measure) →
        Tendsto (fun m => ∫ q, D m q ∂S.measure) atTop (𝓝 0) →
        (∀ m, Q (h m) (h m) =ᵐ[CC.measure] E (fun q => inner ℝ (u m q) (J (u m q)))) →
        (∀ m k, (fun p => ‖h m p - h k p‖ ^ 2) =ᵐ[CC.measure]
          E (fun q => ‖u m q - u k q‖ ^ 2)) →
        (∀ m, (fun p => ∑ i : Fin 4,
          ‖(derivForm (β m)).coefficient (χ p) (z p) (i.removeNth (F p))‖ ^ 2)
            ≤ᵐ[CC.measure] E (D m)) →
        (∀ a : InvariantForm CC.atlas 1, ∃ A : CC.Base → ℝ, Integrable A CC.measure ∧
          ∀ᵐ p ∂CC.measure, (∑ i : Fin 4,
            ‖a.coefficient (χ p) (z p) (fun _ => F p i)‖ ^ 2) ≤ A p) →
        I ≤ 0 := native_intersection_is_nonpositive_from_three_scalar_errors.{u}

end KnotHolonomy.ProofExecution20261113.OriginalNativeIntersectionIsNonpositiveFromThreeScalarErrors
