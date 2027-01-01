import KnotHolonomy.ProofExecution20261113.OriginalPhysicalCutHasExactScalarTransport
import GaugeShift
import TraceRowsDecay036
import ScaledFirst036
import KnotHolonomy.ProofExecution20261113.OriginalOneCompactSelectionBoundsAllInvariantTestForms

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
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

namespace KnotHolonomy.ProofExecution20261113.OriginalCompactSelectionTransportsThreePhysicalReadings

universe u

section Transport

variable {X Y U P : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace U] [MeasurableSpace P]

/- A predicate on the image need not be measurable. Pull back its universal
   fibre condition along v, restrict to the range of g, then read it back at
   each retained point. This leaves no pointwise obligation on the axis. -/
private theorem physical_ae
    {inc : U → X} {g : U → Y} {v : P → Y}
    {μ : Measure X} {ν : Measure Y} {ρ : Measure P}
    (hi : MeasurableEmbedding inc) (hg : MeasurableEmbedding g)
    (hv : MeasurableEmbedding v)
    (hν : ν = Measure.map v ρ)
    (hμ : ν.restrict (range g) = Measure.map g (Measure.comap inc μ))
    (T : X → Prop) (hout : ∀ p ∉ range inc, T p)
    (hphys : ∀ᵐ q ∂ρ, ∀ r, g r = v q → T (inc r)) :
    ∀ᵐ p ∂μ, T p := by
  let B := fun y : Y => ∀ r, g r = y → T (inc r)
  have hY : ∀ᵐ y ∂ν, B y := by
    rw [hν, hv.ae_map_iff]
    exact hphys
  have hU : ∀ᵐ r ∂Measure.comap inc μ, B (g r) := by
    have hrest : ∀ᵐ y ∂ν.restrict (range g), B y := ae_restrict_of_ae hY
    rw [hμ, hg.ae_map_iff] at hrest
    exact hrest
  have hX : ∀ᵐ p ∂μ.restrict (range inc), T p := by
    rw [← hi.map_comap, hi.ae_map_iff]
    filter_upwards [hU] with r hr
    exact hr r rfl
  rw [ae_restrict_iff' hi.measurableSet_range] at hX
  filter_upwards [hX] with p hp
  by_cases h : p ∈ range inc
  · exact hp h
  · exact hout p h

variable (μ : Measure X) (ρ : Measure P)
    (inc : U → X) (g : U → Y) (v : P → Y)
    (E : (P → ℝ) → X → ℝ)

/- The same operation applies to both scalar comparisons since each relation
   accepts the two zero values off the retained image. -/
omit [MeasurableSpace Y] [MeasurableSpace U] in
private theorem lift_scalars
    (hT : ∀ T : X → Prop, (∀ p ∉ range inc, T p) →
      (∀ᵐ q ∂ρ, ∀ r, g r = v q → T (inc r)) → ∀ᵐ p ∂μ, T p)
    (hread : ∀ h : P → ℝ, ∀ r q, g r = v q → E h (inc r) = h q)
    (hzero : ∀ h : P → ℝ, ∀ p ∉ range inc, E h p = 0)
    (rel : ℝ → ℝ → Prop) (hr : rel 0 0)
    (f : X → ℝ) (h : P → ℝ)
    (hoff : ∀ p ∉ range inc, f p = 0)
    (hon : ∀ᵐ q ∂ρ, ∀ r, g r = v q → rel (f (inc r)) (h q)) :
    ∀ᵐ p ∂μ, rel (f p) (E h p) := by
  apply hT (fun p => rel (f p) (E h p))
  · intro p hp
    rw [hoff p hp, hzero h p hp]
    exact hr
  · filter_upwards [hon] with q hq
    intro r he
    rw [hread h r q he]
    exact hq r he

/- Pairwise comparisons are supplied for each pair separately. On the
   diagonal they also supply the self-intersection and derivative tests. -/
omit [MeasurableSpace Y] [MeasurableSpace U] in
private theorem lift_three
    (heq : ∀ (f : X → ℝ) (h : P → ℝ), (∀ p ∉ range inc, f p = 0) →
      (∀ᵐ q ∂ρ, ∀ r, g r = v q → f (inc r) = h q) → f =ᵐ[μ] E h)
    (hle : ∀ (f : X → ℝ) (h : P → ℝ), (∀ p ∉ range inc, f p = 0) →
      (∀ᵐ q ∂ρ, ∀ r, g r = v q → f (inc r) ≤ h q) → f ≤ᵐ[μ] E h)
    (A : ℕ → X → ℝ) (B : ℕ → ℕ → X → ℝ) (C : ℕ → X → ℝ)
    (a : ℕ → P → ℝ) (b : ℕ → ℕ → P → ℝ) (c : ℕ → P → ℝ)
    (hoff : ∀ m k, ∀ p ∉ range inc, A m p = 0 ∧ B m k p = 0 ∧ C m p = 0)
    (hon : ∀ m k, ∀ᵐ q ∂ρ, ∀ r, g r = v q →
      A m (inc r) = a m q ∧ B m k (inc r) = b m k q ∧ C m (inc r) ≤ c m q) :
    (∀ m, A m =ᵐ[μ] E (a m)) ∧
    (∀ m k, B m k =ᵐ[μ] E (b m k)) ∧
    (∀ m, C m ≤ᵐ[μ] E (c m)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro m
    apply heq _ _ (fun p hp => (hoff m m p hp).1)
    filter_upwards [hon m m] with q hq
    exact fun r he => (hq r he).1
  · intro m k
    apply heq _ _ (fun p hp => (hoff m k p hp).2.1)
    filter_upwards [hon m k] with q hq
    exact fun r he => (hq r he).2.1
  · intro m
    apply hle _ _ (fun p hp => (hoff m m p hp).2.2)
    filter_upwards [hon m m] with q hq
    exact fun r he => (hq r he).2.2

end Transport

private theorem off_support {M : Type} [TopologicalSpace M]
    (N : NativeAtlasData M) (χ : M → N.Chart) (z : M → N.Model)
    (F : M → Fin 4 → N.Model)
    (β : InvariantForm N 2) (p : M)
    (hb : β.coefficient (χ p) (z p) = 0)
    (hd : (derivForm β).coefficient (χ p) (z p) = 0) :
    (WithLp.toLp 2 (fun k => (β.coefficient (χ p) (z p)
      ![F p (pairFirst k), F p (pairSecond k)]).re) : EuclideanSpace ℝ (Fin 6)) = 0 ∧
    (∑ i : Fin 4,
      ‖(derivForm β).coefficient (χ p) (z p) (i.removeNth (F p))‖ ^ 2) = 0 := by
  constructor
  · ext k
    simp [hb]
  · simp [hd]

theorem compact_selection_transports_three_physical_readings :
  ∀ (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
    (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
    (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
    (anchor : Circle) (hn : 0 < n) (w : Paired x d n S hn anchor)
    (hR : ReductionEndCondition S.bundle S.normalReduction)
    {reducible : Bool → Prop}
    (hphi : KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S reducible)
    (mu : Bool → ℝ),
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
    (∀ T : CC.Base → Prop, (∀ p ∉ range inc, T p) →
      (∀ᵐ q ∂S.measure, ∀ r, g r = v q → T (inc r)) →
        ∀ᵐ p ∂CC.measure, T p) ∧
    (∀ (f : CC.Base → ℝ) (h : P → ℝ), (∀ p ∉ range inc, f p = 0) →
      (∀ᵐ q ∂S.measure, ∀ r, g r = v q → f (inc r) = h q) →
        f =ᵐ[CC.measure] E h) ∧
    (∀ (f : CC.Base → ℝ) (h : P → ℝ), (∀ p ∉ range inc, f p = 0) →
      (∀ᵐ q ∂S.measure, ∀ r, g r = v q → f (inc r) ≤ h q) →
        f ≤ᵐ[CC.measure] E h) ∧
    ∃ (χ : CC.Base → CC.atlas.Chart) (z : CC.Base → CC.atlas.Model),
      (∀ p, z p ∈ CC.atlas.domain (χ p) ∧ CC.atlas.projection (χ p) (z p) = p) ∧
      let F := fun (p : CC.Base) (i : Fin 4) =>
        Geometry.GG37.nativeMetricFrame CC.atlas CC.metric (χ p) (z p)
          (Fin.cast CC.dimension_four.symm i)
      (∀ p, ∀ i j : Fin 4, CC.metric.tensor (χ p) (z p) (F p i) (F p j) =
        if i = j then 1 else 0) ∧
      (∃ R : ℝ, 0 < R ∧ ∀ p, ∀ i : Fin 4, ‖F p i‖ ≤ R) ∧
      (∀ k : ℕ, ∀ b : InvariantForm CC.atlas k, ∃ C : ℝ, 0 ≤ C ∧
        ∀ p, ∀ v : Fin k → CC.atlas.Model,
          (∀ i, CC.metric.tensor (χ p) (z p) (v i) (v i) = 1) →
            ‖b.coefficient (χ p) (z p) v‖ ≤ C) ∧
      (∀ a : InvariantForm CC.atlas 1, ∃ A : CC.Base → ℝ, Integrable A CC.measure ∧
        ∀ᵐ p ∂CC.measure, (∑ i : Fin 4,
          ‖a.coefficient (χ p) (z p) (fun _ => F p i)‖ ^ 2) ≤ A p) ∧
      let R := fun (β : InvariantForm CC.atlas 2) (p : CC.Base) =>
        (WithLp.toLp 2 (fun k => (β.coefficient (χ p) (z p)
          ![F p (pairFirst k), F p (pairSecond k)]).re) : V)
      let Q := fun (a b : CC.Base → V) p => inner ℝ (a p) (J (b p))
      ∀ β : ℕ → InvariantForm CC.atlas 2,
      let h := fun n => R (β n)
      let defect := fun (m : ℕ) (p : CC.Base) => ∑ i : Fin 4,
        ‖(derivForm (β m)).coefficient (χ p) (z p) (i.removeNth (F p))‖ ^ 2
      ∀ (u : ℕ → P → V) (D : ℕ → P → ℝ),
        (∀ m, ∀ p ∉ range inc,
          (β m).coefficient (χ p) (z p) = 0 ∧
          (derivForm (β m)).coefficient (χ p) (z p) = 0) →
        (∀ m k, ∀ᵐ q ∂S.measure, ∀ r, g r = v q →
          Q (h m) (h m) (inc r) = inner ℝ (u m q) (J (u m q)) ∧
          ‖h m (inc r) - h k (inc r)‖ ^ 2 = ‖u m q - u k q‖ ^ 2 ∧
          defect m (inc r) ≤ D m q) →
        (∀ m, Q (h m) (h m) =ᵐ[CC.measure] E (fun q => inner ℝ (u m q) (J (u m q)))) ∧
        (∀ m k, (fun p => ‖h m p - h k p‖ ^ 2) =ᵐ[CC.measure]
          E (fun q => ‖u m q - u k q‖ ^ 2)) ∧
        (∀ m, (fun p => ∑ i : Fin 4,
          ‖(derivForm (β m)).coefficient (χ p) (z p) (i.removeNth (F p))‖ ^ 2)
            ≤ᵐ[CC.measure] E (D m)) := by
  intro x d n _ S hS hAb pos anchor hn w hR reducible hphi mu
    P X v inc g E CC V e J
  let : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
    Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
  let : MeasurableSpace (ActualTwoCapAttachment x d S.completion) := borel _
  let : MeasurableSpace (retainedOriginalOpen x d S.completion w.B.gamma) := borel _
  let : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  have hM :=
    OriginalPhysicalCutHasExactScalarTransport.original_physical_cut_has_exact_scalar_transport
      x d n S hS anchor hn w
  have read := hM.2.2.2.2.2.2.2.2.1
  have hT : ∀ T : X → Prop, (∀ p ∉ range inc, T p) →
      (∀ᵐ q ∂S.measure, ∀ r, g r = v q → T (inc r)) → ∀ᵐ p ∂w.Q.mu, T p :=
    physical_ae hM.1 hM.2.1 hM.2.2.1 hM.2.2.2.1 hM.2.2.2.2.1
  have lift := lift_scalars w.Q.mu S.measure inc g v E hT
    (fun h => (read h).1) (fun h => (read h).2.1)
  have heq : ∀ (f : X → ℝ) (h : P → ℝ), (∀ p ∉ range inc, f p = 0) →
      (∀ᵐ q ∂S.measure, ∀ r, g r = v q → f (inc r) = h q) →
      f =ᵐ[w.Q.mu] E h :=
    lift Eq rfl
  have hle : ∀ (f : X → ℝ) (h : P → ℝ), (∀ p ∉ range inc, f p = 0) →
      (∀ᵐ q ∂S.measure, ∀ r, g r = v q → f (inc r) ≤ h q) →
      f ≤ᵐ[w.Q.mu] E h :=
    lift (· ≤ ·) le_rfl
  have pick :=
    OriginalOneCompactSelectionBoundsAllInvariantTestForms.one_compact_selection_bounds_all_invariant_test_forms
      x d n S hS hAb pos anchor hn w hR hphi mu
  let χ : CC.Base → CC.atlas.Chart := pick.choose
  let z : CC.Base → CC.atlas.Model := pick.choose_spec.choose
  have hs := pick.choose_spec.choose_spec
  have hf := hs.2.2
  refine ⟨hT, heq, hle, χ, z, hs.1, hf.1, hf.2.1, hf.2.2.1, hf.2.2.2, ?_⟩
  let F := fun (p : CC.Base) (i : Fin 4) =>
    Geometry.GG37.nativeMetricFrame CC.atlas CC.metric (χ p) (z p)
      (Fin.cast CC.dimension_four.symm i)
  intro R Q β h defect u D hoff hon
  have hz (m : ℕ) (p : CC.Base) (hp : p ∉ range inc) :
      h m p = 0 ∧ defect m p = 0 :=
    off_support CC.atlas χ z F (β m) p (hoff m p hp).1 (hoff m p hp).2
  refine lift_three w.Q.mu S.measure inc g v E heq hle
    (fun m => Q (h m) (h m))
    (fun m k p => ‖h m p - h k p‖ ^ 2) defect
    (fun m q => inner ℝ (u m q) (J (u m q)))
    (fun m k q => ‖u m q - u k q‖ ^ 2) D ?_ hon
  intro m k p hp
  have hm := (hz m p hp).1
  have hd := (hz m p hp).2
  refine ⟨?_, ?_, hd⟩
  · change inner ℝ (h m p) (J (h m p)) = 0
    rw [hm, inner_zero_left]
  · simp [hm, (hz k p hp).1]

private theorem checkedExpected :
  ∀ (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
    (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
    (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
    (anchor : Circle) (hn : 0 < n) (w : Paired x d n S hn anchor)
    (hR : ReductionEndCondition S.bundle S.normalReduction)
    {reducible : Bool → Prop}
    (hphi : KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S reducible)
    (mu : Bool → ℝ),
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
    (∀ T : CC.Base → Prop, (∀ p ∉ range inc, T p) →
      (∀ᵐ q ∂S.measure, ∀ r, g r = v q → T (inc r)) →
        ∀ᵐ p ∂CC.measure, T p) ∧
    (∀ (f : CC.Base → ℝ) (h : P → ℝ), (∀ p ∉ range inc, f p = 0) →
      (∀ᵐ q ∂S.measure, ∀ r, g r = v q → f (inc r) = h q) →
        f =ᵐ[CC.measure] E h) ∧
    (∀ (f : CC.Base → ℝ) (h : P → ℝ), (∀ p ∉ range inc, f p = 0) →
      (∀ᵐ q ∂S.measure, ∀ r, g r = v q → f (inc r) ≤ h q) →
        f ≤ᵐ[CC.measure] E h) ∧
    ∃ (χ : CC.Base → CC.atlas.Chart) (z : CC.Base → CC.atlas.Model),
      (∀ p, z p ∈ CC.atlas.domain (χ p) ∧ CC.atlas.projection (χ p) (z p) = p) ∧
      let F := fun (p : CC.Base) (i : Fin 4) =>
        Geometry.GG37.nativeMetricFrame CC.atlas CC.metric (χ p) (z p)
          (Fin.cast CC.dimension_four.symm i)
      (∀ p, ∀ i j : Fin 4, CC.metric.tensor (χ p) (z p) (F p i) (F p j) =
        if i = j then 1 else 0) ∧
      (∃ R : ℝ, 0 < R ∧ ∀ p, ∀ i : Fin 4, ‖F p i‖ ≤ R) ∧
      (∀ k : ℕ, ∀ b : InvariantForm CC.atlas k, ∃ C : ℝ, 0 ≤ C ∧
        ∀ p, ∀ v : Fin k → CC.atlas.Model,
          (∀ i, CC.metric.tensor (χ p) (z p) (v i) (v i) = 1) →
            ‖b.coefficient (χ p) (z p) v‖ ≤ C) ∧
      (∀ a : InvariantForm CC.atlas 1, ∃ A : CC.Base → ℝ, Integrable A CC.measure ∧
        ∀ᵐ p ∂CC.measure, (∑ i : Fin 4,
          ‖a.coefficient (χ p) (z p) (fun _ => F p i)‖ ^ 2) ≤ A p) ∧
      let R := fun (β : InvariantForm CC.atlas 2) (p : CC.Base) =>
        (WithLp.toLp 2 (fun k => (β.coefficient (χ p) (z p)
          ![F p (pairFirst k), F p (pairSecond k)]).re) : V)
      let Q := fun (a b : CC.Base → V) p => inner ℝ (a p) (J (b p))
      ∀ β : ℕ → InvariantForm CC.atlas 2,
      let h := fun n => R (β n)
      let defect := fun (m : ℕ) (p : CC.Base) => ∑ i : Fin 4,
        ‖(derivForm (β m)).coefficient (χ p) (z p) (i.removeNth (F p))‖ ^ 2
      ∀ (u : ℕ → P → V) (D : ℕ → P → ℝ),
        (∀ m, ∀ p ∉ range inc,
          (β m).coefficient (χ p) (z p) = 0 ∧
          (derivForm (β m)).coefficient (χ p) (z p) = 0) →
        (∀ m k, ∀ᵐ q ∂S.measure, ∀ r, g r = v q →
          Q (h m) (h m) (inc r) = inner ℝ (u m q) (J (u m q)) ∧
          ‖h m (inc r) - h k (inc r)‖ ^ 2 = ‖u m q - u k q‖ ^ 2 ∧
          defect m (inc r) ≤ D m q) →
        (∀ m, Q (h m) (h m) =ᵐ[CC.measure] E (fun q => inner ℝ (u m q) (J (u m q)))) ∧
        (∀ m k, (fun p => ‖h m p - h k p‖ ^ 2) =ᵐ[CC.measure]
          E (fun q => ‖u m q - u k q‖ ^ 2)) ∧
        (∀ m, (fun p => ∑ i : Fin 4,
          ‖(derivForm (β m)).coefficient (χ p) (z p) (i.removeNth (F p))‖ ^ 2)
            ≤ᵐ[CC.measure] E (D m)) := compact_selection_transports_three_physical_readings.{u}

end KnotHolonomy.ProofExecution20261113.OriginalCompactSelectionTransportsThreePhysicalReadings
