import P043OriginalProductOrders
import NeckBinding
import FastBound
import K036RetainedInverseIntegrals
import P043GlobalChannelEnergyFinalAssembly
import P043GlobalPhysicalReadbacksAssembly
import P043GlobalCapCylinderNativeBound
import P043GlobalIncomingEnergy
import P043GlobalOutgoingEnergy
import P043GlobalTargetReadbacksAssembly
import P043GlobalTargetReadbacksPrefix
import P043GlobalTargetReadbacksTail
import P043GlobalRetainedIndependentEnergyTail
import K036RetainedTargetBound
import P043GlobalRetainedEnergyAssembly
import P043GlobalDominatedEnergyIntegration
import P043OutgoingPhysicalMeasurePieces
import P043IncomingPhysicalMeasurePieces
import P043OutgoingPhysicalCapRestriction
import P043IncomingPhysicalCapRestriction
import P043GlobalCompactCapIndependentEnergyTail
import K036OutgoingInverseBound
import K036CapSourceBound
import K036CapTargetBound
import P043GlobalCompactCapEnergyAssembly
import P043GlobalOriginalForwardEnergyAssembly
import P043GlobalCapCylinderSourceBound
import P043GlobalProductBound
import K036SourceAllOrders
import FastScale
import K036TargetReadbacks
import K036TargetAllOrders
import K036BackLift
import P043GlobalOriginalEnergySupport
import K036IncomingColumn
import K036IncomingSupport
import K036IncomingOriginalBound
import K036OutgoingOriginalEnergy
import K036OutgoingOriginalBound
import K036SourceInverse

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 18000
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 300000

open Set Filter Topology MeasureTheory Function
open scoped Topology RealInnerProductSpace
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapGluing001
  SourceActualTwoCapCompact001 SourceActualTwoCapShrunkCover
open KnotHolonomy.ContractRevision20261111.SourceActualTwoCapMeasureTransport001
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open Geometry.GG02 Geometry.GG02.NormalizedFamily809 Geometry.GG41Original GG28Construction
open P037SameWitness

attribute [local instance] KnotHolonomy.P002I02.originalAmbientMeasurableSpace
  KnotHolonomy.P002I02.originalAmbientBorelSpace

namespace KnotHolonomy.ProofExecution20261113.OriginalPhysicalCutHasExactScalarTransport

universe u

/- The retained open R has two different embeddings.  First move from X to R by
   comap, then to Y by map.  Restriction to the images loses no information for
   functions vanishing on the respective complements. -/
section Transport

variable {X Y R P : Type*}
  [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace R] [MeasurableSpace P]

private theorem ae_on_image
    {μ : Measure X} {s : Set X} (hs : MeasurableSet s)
    (A : X → Prop) (h : ∀ x ∉ s, A x) :
    (∀ᵐ x ∂μ, A x) ↔ ∀ᵐ x ∂μ.restrict s, A x := by
  rw [ae_restrict_iff' hs]
  constructor
  · intro ha
    filter_upwards [ha] with x hx
    exact fun _ => hx
  · intro ha
    filter_upwards [ha] with x hx
    by_cases hxs : x ∈ s
    · exact hx hxs
    · exact h x hxs

private theorem retained_ae
    {i : R → X} {g : R → Y}
    (hi : MeasurableEmbedding i) (hg : MeasurableEmbedding g)
    {μ : Measure X} {ν : Measure Y}
    (hμ : ν.restrict (range g) = Measure.map g (Measure.comap i μ))
    (A : X → Prop) (B : Y → Prop)
    (hA : ∀ x ∉ range i, A x) (hB : ∀ y ∉ range g, B y)
    (hp : ∀ r, A (i r) ↔ B (g r)) :
    (∀ᵐ x ∂μ, A x) ↔ ∀ᵐ y ∂ν, B y := by
  rw [ae_on_image hi.measurableSet_range A hA, ae_on_image hg.measurableSet_range B hB]
  rw [← hi.map_comap, hμ, hi.ae_map_iff, hg.ae_map_iff]
  exact Filter.eventually_congr (Eventually.of_forall hp)

private theorem integrable_on_image
    {μ : Measure X} {s : Set X} {a : X → ℝ} (ha : ∀ x ∉ s, a x = 0) :
    Integrable a μ ↔ Integrable a (μ.restrict s) := by
  have hs : Function.support a ⊆ s := by
    intro x hx
    by_contra h
    exact hx (ha x h)
  exact (integrableOn_iff_integrable_of_support_subset hs).symm

private theorem retained_integrable
    {i : R → X} {g : R → Y}
    (hi : MeasurableEmbedding i) (hg : MeasurableEmbedding g)
    {μ : Measure X} {ν : Measure Y}
    (hμ : ν.restrict (range g) = Measure.map g (Measure.comap i μ))
    {a : X → ℝ} {b : Y → ℝ}
    (ha : ∀ x ∉ range i, a x = 0) (hb : ∀ y ∉ range g, b y = 0)
    (hp : ∀ r, a (i r) = b (g r)) :
    Integrable a μ ↔ Integrable b ν := by
  have heq : a ∘ i = b ∘ g := funext hp
  rw [integrable_on_image ha, integrable_on_image hb, ← hi.map_comap, hμ,
    hi.integrable_map_iff, hg.integrable_map_iff, heq]

private theorem retained_integral
    {i : R → X} {g : R → Y}
    (hi : MeasurableEmbedding i) (hg : MeasurableEmbedding g)
    {μ : Measure X} {ν : Measure Y}
    (hμ : ν.restrict (range g) = Measure.map g (Measure.comap i μ))
    {a : X → ℝ} {b : Y → ℝ}
    (ha : ∀ x ∉ range i, a x = 0) (hb : ∀ y ∉ range g, b y = 0)
    (hp : ∀ r, a (i r) = b (g r)) :
    (∫ x, a x ∂μ) = ∫ y, b y ∂ν := by
  calc
    (∫ x, a x ∂μ) = ∫ x in range i, a x ∂μ :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero ha).symm
    _ = ∫ r, a (i r) ∂Measure.comap i μ := by
      rw [← hi.map_comap]
      exact hi.integral_map a
    _ = ∫ r, b (g r) ∂Measure.comap i μ :=
      integral_congr_ae (Eventually.of_forall hp)
    _ = ∫ y in range g, b y ∂ν := by
      rw [hμ]
      exact (hg.integral_map b).symm
    _ = ∫ y, b y ∂ν := setIntegral_eq_integral_of_forall_compl_eq_zero hb

/- For arbitrary signs and arbitrary predicates we need a pointwise extension,
   including the points of Y which have no lift to P. -/
omit [MeasurableSpace Y] [MeasurableSpace R] [MeasurableSpace P] in
private theorem first_extension
    {v : P → Y} (hv : Injective v)
    {g : R → Y} {t : Y → ℝ} (hcover : ∀ y, t y < 2 → y ∈ range g)
    {h : P → ℝ} (hcut : ∀ q, 2 ≤ t (v q) → h q = 0) :
    let b := Function.extend v h (fun _ => 0)
    (∀ q, b (v q) = h q) ∧ (∀ y ∉ range g, b y = 0) := by
  intro b
  have hvq : ∀ q, b (v q) = h q := hv.extend_apply h (fun _ => 0)
  refine ⟨hvq, ?_⟩
  intro y hy
  by_cases hmem : y ∈ range v
  · obtain ⟨q, rfl⟩ := hmem
    rw [hvq]
    exact hcut q (le_of_not_gt fun hlt => hy (hcover _ hlt))
  · exact Function.extend_apply' _ _ y hmem

omit [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace R] [MeasurableSpace P] in
private theorem scalar_readback
    {v : P → Y} {i : R → X} {g : R → Y}
    (hv : Injective v) (hi : Injective i) (h : P → ℝ) :
    let a := Function.extend i ((Function.extend v h (fun _ => 0)) ∘ g) (fun _ => 0)
    (∀ r q, g r = v q → a (i r) = h q) ∧
    (∀ x ∉ range i, a x = 0) ∧
    (∀ r, g r ∉ range v → a (i r) = 0) := by
  intro a
  have hiq : ∀ r, a (i r) = Function.extend v h (fun _ => 0) (g r) :=
    hi.extend_apply _ _
  refine ⟨?_, ?_, ?_⟩
  · intro r q he
    rw [hiq, he]
    exact hv.extend_apply _ _ _
  · intro x hx
    exact Function.extend_apply' _ _ x hx
  · intro r hr
    rw [hiq]
    exact Function.extend_apply' _ _ (g r) hr

private theorem scalar_transport
    {v : P → Y} {i : R → X} {g : R → Y}
    (hv : MeasurableEmbedding v) (hi : MeasurableEmbedding i)
    (hg : MeasurableEmbedding g)
    {μ : Measure X} {ν : Measure Y} {ρ : Measure P}
    (hν : ν = Measure.map v ρ)
    (hμ : ν.restrict (range g) = Measure.map g (Measure.comap i μ))
    {t : Y → ℝ} (hcover : ∀ y, t y < 2 → y ∈ range g)
    (h : P → ℝ) (hcut : ∀ q, 2 ≤ t (v q) → h q = 0) :
    let a := Function.extend i ((Function.extend v h (fun _ => 0)) ∘ g) (fun _ => 0)
    (Integrable a μ ↔ Integrable h ρ) ∧
    (∫ x, a x ∂μ) = (∫ q, h q ∂ρ) ∧
    ∀ A : ℝ → Prop, A 0 → ((∀ᵐ x ∂μ, A (a x)) ↔ ∀ᵐ q ∂ρ, A (h q)) := by
  intro a
  let b := Function.extend v h (fun _ => 0)
  obtain ⟨hvq, hb⟩ := first_extension hv.injective hcover hcut
  have ha : ∀ x ∉ range i, a x = 0 := fun x hx => Function.extend_apply' _ _ x hx
  have hp : ∀ r, a (i r) = b (g r) := hi.injective.extend_apply (b ∘ g) _
  have heq : b ∘ v = h := funext hvq
  refine ⟨?_, ?_, ?_⟩
  · refine (retained_integrable hi hg hμ ha hb hp).trans ?_
    change Integrable b ν ↔ Integrable h ρ
    rw [hν, hv.integrable_map_iff, heq]
  · calc
      (∫ x, a x ∂μ) = ∫ y, b y ∂ν := retained_integral hi hg hμ ha hb hp
      _ = ∫ y, b y ∂Measure.map v ρ := by rw [hν]
      _ = ∫ q, b (v q) ∂ρ := hv.integral_map b
      _ = ∫ q, h q ∂ρ := integral_congr_ae (Eventually.of_forall hvq)
  · intro A hA
    refine (retained_ae hi hg hμ (fun x => A (a x)) (fun y => A (b y)) ?_ ?_ ?_).trans ?_
    · intro x hx
      rw [ha x hx]
      exact hA
    · intro y hy
      change A (Function.extend v h (fun _ => 0) y)
      rw [hb y hy]
      exact hA
    · intro r
      rw [hp]
    · rw [hν, hv.ae_map_iff]
      exact Filter.eventually_congr (Eventually.of_forall fun q =>
        iff_of_eq (congrArg A (hvq q)))

private theorem scalar_compare
    {v : P → Y} {i : R → X} {g : R → Y}
    (hv : MeasurableEmbedding v) (hi : MeasurableEmbedding i)
    (hg : MeasurableEmbedding g)
    {μ : Measure X} {ν : Measure Y} {ρ : Measure P}
    (hν : ν = Measure.map v ρ)
    (hμ : ν.restrict (range g) = Measure.map g (Measure.comap i μ))
    {t : Y → ℝ} (hcover : ∀ y, t y < 2 → y ∈ range g)
    (h k : P → ℝ) (hh : ∀ q, 2 ≤ t (v q) → h q = 0)
    (hk : ∀ q, 2 ≤ t (v q) → k q = 0) :
    let E := fun l : P → ℝ =>
      Function.extend i ((Function.extend v l (fun _ => 0)) ∘ g) (fun _ => 0)
    (∀ᵐ x ∂μ, E h x ≤ E k x) ↔ ∀ᵐ q ∂ρ, h q ≤ k q := by
  intro E
  let B := fun l : P → ℝ => Function.extend v l (fun _ => 0)
  obtain ⟨h₁, h₂⟩ := first_extension hv.injective hcover hh
  obtain ⟨k₁, k₂⟩ := first_extension hv.injective hcover hk
  have hx : ∀ (l : P → ℝ) x, x ∉ range i → E l x = 0 :=
    fun _ x hx => Function.extend_apply' _ _ x hx
  have hr : ∀ (l : P → ℝ) r, E l (i r) = B l (g r) :=
    fun l => hi.injective.extend_apply (B l ∘ g) _
  have hXY : (∀ᵐ x ∂μ, E h x ≤ E k x) ↔ ∀ᵐ y ∂ν, B h y ≤ B k y := by
    apply retained_ae hi hg hμ
    · intro x hx'
      rw [hx h x hx', hx k x hx']
    · intro y hy
      unfold B
      rw [h₂ y hy, k₂ y hy]
    · intro r
      rw [hr, hr]
  rw [hXY, hν, hv.ae_map_iff]
  apply Filter.eventually_congr
  apply Eventually.of_forall
  intro q
  unfold B
  rw [h₁, k₁]


/- Keep selection of lifts and evaluation of the extension independent of the
   representation of points in the completion and the attached space. -/
private theorem on_complement
    {v : P → Y} {inc : R → X} {g : R → Y}
    (hi : MeasurableEmbedding inc) (hg : MeasurableEmbedding g)
    (hv : MeasurableEmbedding v)
    {μ : Measure X} {ν : Measure Y} {ρ : Measure P}
    (hν : ν = Measure.map v ρ)
    (hμ : ν.restrict (range g) = Measure.map g (Measure.comap inc μ))
    {t : Y → ℝ} (hcover : ∀ p, t p < 2 → p ∈ range g)
    {axis : Set Y} (hlift : ∀ y, y ∉ axis ↔ y ∈ range v) :
    let E := fun h : P → ℝ =>
      Function.extend inc ((Function.extend v h (fun _ => 0)) ∘ g) (fun _ => 0)
    MeasurableEmbedding inc ∧ MeasurableEmbedding g ∧ MeasurableEmbedding v ∧
    ν = Measure.map v ρ ∧
    (ν).restrict (range g) = Measure.map g (Measure.comap inc μ) ∧
    (∀ p, t p < 2 → p ∈ range g) ∧
    (∀ q : P, t (v q) < 2 →
      ∃! r, g r = v q) ∧
    (∀ r, g r ∉ axis → ∃! q : P, g r = v q) ∧
    (∀ h : P → ℝ,
      (∀ r q, g r = v q → E h (inc r) = h q) ∧
      (∀ p : X, p ∉ range inc → E h p = 0) ∧
      (∀ r, g r ∈ axis → E h (inc r) = 0)) ∧
    ∀ h : P → ℝ, (∀ q, 2 ≤ t (v q) → h q = 0) →
      (Integrable (E h) μ ↔ Integrable h ρ) ∧
      (∫ p, E h p ∂μ) = (∫ q, h q ∂ρ) ∧
      (∀ A : ℝ → Prop, A 0 →
        ((∀ᵐ p ∂μ, A (E h p)) ↔ ∀ᵐ q ∂ρ, A (h q))) ∧
      ((∀ᵐ p ∂μ, E h p = 0) ↔ ∀ᵐ q ∂ρ, h q = 0) ∧
      (∀ C : ℝ, 0 ≤ C →
        ((∀ᵐ p ∂μ, |E h p| ≤ C) ↔ ∀ᵐ q ∂ρ, |h q| ≤ C)) ∧
      (∀ k : P → ℝ, (∀ q, 2 ≤ t (v q) → k q = 0) →
        ((∀ᵐ p ∂μ, E h p ≤ E k p) ↔ ∀ᵐ q ∂ρ, h q ≤ k q)) := by
  intro E
  refine ⟨hi, hg, hv, hν, hμ, hcover, ?_, ?_, ?_, ?_⟩
  · intro q hq
    obtain ⟨r, hr⟩ := hcover _ hq
    exact ⟨r, hr, fun s hs => hg.injective (hs.trans hr.symm)⟩
  · intro r hr
    obtain ⟨q, hq⟩ := (hlift (g r)).1 hr
    have he : g r = v q := hq.symm
    exact ⟨q, he, fun q' hq' => hv.injective (hq'.symm.trans he)⟩
  · intro h
    have hread := scalar_readback (g := g) (v := v) (i := inc) hv.injective hi.injective h
    refine ⟨hread.1, hread.2.1, ?_⟩
    intro r haxis
    apply hread.2.2 r
    exact fun hy => (hlift _).2 hy haxis
  · intro h hh
    have ht := scalar_transport (t := t) hv hi hg hν hμ hcover h hh
    have hae := ht.2.2
    refine ⟨ht.1, ht.2.1, hae, hae (fun u => u = 0) rfl, ?_, ?_⟩
    · intro C hC
      exact hae (fun u => |u| ≤ C) (by simpa only [abs_zero] using hC)
    · intro k hk
      exact scalar_compare hv hi hg hν hμ hcover h k hh hk

end Transport

theorem original_physical_cut_has_exact_scalar_transport :
  ∀ (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
    (S : ASDSetup.Raw.{u} d.disk n x.omega) (_hS : S.GeometryConditions)
    (anchor : Circle) (hn : 0 < n) (w : Paired x d n S hn anchor),
    letI : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
      Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
    letI : MeasurableSpace (ActualTwoCapAttachment x d S.completion) := borel _
    letI : MeasurableSpace (retainedOriginalOpen x d S.completion w.B.gamma) := borel _
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    let P := ASDGeometry.Complement S.completion
    let X := ActualTwoCapAttachment x d S.completion
    let v : P → Completion.Ambient d.disk := Subtype.val
    let inc := retainedOriginalInclusion x d S.completion w.B.gamma
    let g := retainedOriginalAmbientPoint x d S.completion w.B.gamma
    let E := fun h : P → ℝ =>
      Function.extend inc ((Function.extend v h (fun _ => 0)) ∘ g) (fun _ => 0)
    MeasurableEmbedding inc ∧ MeasurableEmbedding g ∧ MeasurableEmbedding v ∧
    originalFullMeasure S = Measure.map v S.measure ∧
    (originalFullMeasure S).restrict (range g) = Measure.map g (Measure.comap inc w.Q.mu) ∧
    (∀ p, actualAttachedTime d.disk p < 2 → p ∈ range g) ∧
    (∀ q : P, actualAttachedTime d.disk (v q) < 2 →
      ∃! r, g r = v q) ∧
    (∀ r, g r ∉ range (Completion.surfaceMap d.disk) → ∃! q : P, g r = v q) ∧
    (∀ h : P → ℝ,
      (∀ r q, g r = v q → E h (inc r) = h q) ∧
      (∀ p : X, p ∉ range inc → E h p = 0) ∧
      (∀ r, g r ∈ range (Completion.surfaceMap d.disk) → E h (inc r) = 0)) ∧
    ∀ h : P → ℝ, (∀ q, 2 ≤ actualAttachedTime d.disk (v q) → h q = 0) →
      (Integrable (E h) w.Q.mu ↔ Integrable h S.measure) ∧
      (∫ p, E h p ∂w.Q.mu) = (∫ q, h q ∂S.measure) ∧
      (∀ A : ℝ → Prop, A 0 →
        ((∀ᵐ p ∂w.Q.mu, A (E h p)) ↔ ∀ᵐ q ∂S.measure, A (h q))) ∧
      ((∀ᵐ p ∂w.Q.mu, E h p = 0) ↔ ∀ᵐ q ∂S.measure, h q = 0) ∧
      (∀ C : ℝ, 0 ≤ C →
        ((∀ᵐ p ∂w.Q.mu, |E h p| ≤ C) ↔ ∀ᵐ q ∂S.measure, |h q| ≤ C)) ∧
      (∀ k : P → ℝ, (∀ q, 2 ≤ actualAttachedTime d.disk (v q) → k q = 0) →
        ((∀ᵐ p ∂w.Q.mu, E h p ≤ E k p) ↔ ∀ᵐ q ∂S.measure, h q ≤ k q)) := by
  intro x d n _ S hS anchor hn w P X v inc g E
  let : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
    Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
  let : MeasurableSpace (ActualTwoCapAttachment x d S.completion) := borel _
  let : MeasurableSpace (retainedOriginalOpen x d S.completion w.B.gamma) := borel _
  let : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  let : BorelSpace (ActualTwoCapAttachment x d S.completion) := ⟨rfl⟩
  let : BorelSpace (retainedOriginalOpen x d S.completion w.B.gamma) := ⟨rfl⟩
  let : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩
  have hi : MeasurableEmbedding inc :=
    (retainedOriginalInclusion_isOpenEmbedding x d S.completion w.B.gamma).measurableEmbedding
  have hg : MeasurableEmbedding g :=
    (retainedOriginalAmbientPoint_isOpenEmbedding x d S.completion w.B.gamma).measurableEmbedding
  have hv : MeasurableEmbedding v := by
    have ho : Topology.IsOpenEmbedding v :=
      S.completion.complementOpen.isOpen.isOpenEmbedding_subtypeVal
    exact ho.measurableEmbedding
  have hν : originalFullMeasure S = Measure.map v S.measure := rfl
  have hμ : (originalFullMeasure S).restrict (range g) =
      Measure.map g (Measure.comap inc w.Q.mu) :=
    P043GlobalRetainedMeasure.original_restriction x d n S hS hn anchor w
  have hcover : ∀ p, actualAttachedTime d.disk p < 2 → p ∈ range g := by
    intro p hp
    have hpiece : p ∈ capAttachmentOriginalPiece x d S.completion := by
      change actualAttachedTime d.disk p < 1 + capAttachmentWidth x d + 1
      linarith only [hp, capAttachmentWidth_pos x d]
    refine ⟨⟨⟨p, hpiece⟩, ?_⟩, rfl⟩
    change actualAttachedTime d.disk p < 2 + w.B.gamma
    have hγ : 0 < w.B.gamma := w.B.gamma_pos
    exact hp.trans (lt_add_of_pos_right _ hγ)
  have hlift : ∀ p, p ∉ range (Completion.surfaceMap d.disk) ↔ p ∈ range v := by
    intro p
    constructor
    · exact fun hp => ⟨⟨p, hp⟩, rfl⟩
    · intro hl
      exact Exists.elim hl (fun q hq => hq ▸ (show v q ∉ range (Completion.surfaceMap d.disk)
        from q.property))
  exact on_complement (t := actualAttachedTime d.disk) hi hg hv hν hμ hcover hlift

private theorem checkedExpected :
  ∀ (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
    (S : ASDSetup.Raw.{u} d.disk n x.omega) (_hS : S.GeometryConditions)
    (anchor : Circle) (hn : 0 < n) (w : Paired x d n S hn anchor),
    letI : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
      Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
    letI : MeasurableSpace (ActualTwoCapAttachment x d S.completion) := borel _
    letI : MeasurableSpace (retainedOriginalOpen x d S.completion w.B.gamma) := borel _
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    let P := ASDGeometry.Complement S.completion
    let X := ActualTwoCapAttachment x d S.completion
    let v : P → Completion.Ambient d.disk := Subtype.val
    let inc := retainedOriginalInclusion x d S.completion w.B.gamma
    let g := retainedOriginalAmbientPoint x d S.completion w.B.gamma
    let E := fun h : P → ℝ =>
      Function.extend inc ((Function.extend v h (fun _ => 0)) ∘ g) (fun _ => 0)
    MeasurableEmbedding inc ∧ MeasurableEmbedding g ∧ MeasurableEmbedding v ∧
    originalFullMeasure S = Measure.map v S.measure ∧
    (originalFullMeasure S).restrict (range g) = Measure.map g (Measure.comap inc w.Q.mu) ∧
    (∀ p, actualAttachedTime d.disk p < 2 → p ∈ range g) ∧
    (∀ q : P, actualAttachedTime d.disk (v q) < 2 →
      ∃! r, g r = v q) ∧
    (∀ r, g r ∉ range (Completion.surfaceMap d.disk) → ∃! q : P, g r = v q) ∧
    (∀ h : P → ℝ,
      (∀ r q, g r = v q → E h (inc r) = h q) ∧
      (∀ p : X, p ∉ range inc → E h p = 0) ∧
      (∀ r, g r ∈ range (Completion.surfaceMap d.disk) → E h (inc r) = 0)) ∧
    ∀ h : P → ℝ, (∀ q, 2 ≤ actualAttachedTime d.disk (v q) → h q = 0) →
      (Integrable (E h) w.Q.mu ↔ Integrable h S.measure) ∧
      (∫ p, E h p ∂w.Q.mu) = (∫ q, h q ∂S.measure) ∧
      (∀ A : ℝ → Prop, A 0 →
        ((∀ᵐ p ∂w.Q.mu, A (E h p)) ↔ ∀ᵐ q ∂S.measure, A (h q))) ∧
      ((∀ᵐ p ∂w.Q.mu, E h p = 0) ↔ ∀ᵐ q ∂S.measure, h q = 0) ∧
      (∀ C : ℝ, 0 ≤ C →
        ((∀ᵐ p ∂w.Q.mu, |E h p| ≤ C) ↔ ∀ᵐ q ∂S.measure, |h q| ≤ C)) ∧
      (∀ k : P → ℝ, (∀ q, 2 ≤ actualAttachedTime d.disk (v q) → k q = 0) →
        ((∀ᵐ p ∂w.Q.mu, E h p ≤ E k p) ↔ ∀ᵐ q ∂S.measure, h q ≤ k q)) := original_physical_cut_has_exact_scalar_transport.{u}

end KnotHolonomy.ProofExecution20261113.OriginalPhysicalCutHasExactScalarTransport
