import NativeSites036
import TwistedMatrix
import ActualJacobian
import SaturatedSets
import K036RetainedPhysical
import P043GlobalOriginalCylinderOutgoingCoreReadback
import P043SourceIncomingCanonicalReadPrefix
import NeutralSpace036

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 18000
set_option maxHeartbeats 550000
set_option synthInstance.maxHeartbeats 300000

open Set Filter Topology MeasureTheory Function
open scoped Topology ContDiff RealInnerProductSpace
open Knot036.Chart
open Knot036.Trivial
open Knot036.Clear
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


open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapGluing001
  SourceActualTwoCapCompact001 SourceActualTwoCapShrunkCover
open KnotHolonomy.ContractRevision20261111.SourceActualTwoCapMeasureTransport001
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open Geometry.GG02 Geometry.GG02.NormalizedFamily809 Geometry.GG41Original GG28Construction
open P037SameWitness

attribute [local instance] KnotHolonomy.P002I02.originalAmbientMeasurableSpace
  KnotHolonomy.P002I02.originalAmbientBorelSpace

open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open SourceActualTwoCapDivisor001

namespace KnotHolonomy.ProofExecution20261113.OriginalRetainedCoreAndZeroRegionCoverADenseOpenSet

universe u

/- First work entirely on the original side. The truncated piece and the
   retained open both contain the closed time sublevel, including its edge. -/
section Original

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
  (G : Completion.Geometry d.disk) (γ : ℝ)

private theorem below_original_cut
    (p : Completion.Ambient d.disk)
    (hp : actualAttachedTime d.disk p ≤ 7 / 4) :
    p ∈ capAttachmentOriginalPiece x d G := by
  change actualAttachedTime d.disk p < (1 + capAttachmentWidth x d) + 1
  have h := capAttachmentWidth_pos x d
  linarith only [hp, h]

private theorem lift_original_sublevel
    (hγ : 0 < γ) (p : Completion.Ambient d.disk)
    (hp : actualAttachedTime d.disk p ≤ 7 / 4) :
    ∃! r, retainedOriginalAmbientPoint x d G γ r = p := by
  let y : capAttachmentOriginalPiece x d G :=
    ⟨p, below_original_cut x d G p hp⟩
  have htime : actualAttachedTime d.disk y.val ≤ 2 := by
    exact hp.trans (by norm_num)
  have hy : y ∈ retainedOriginalOpen x d G γ :=
    originalCore_mem_retained x d G γ hγ y htime
  let r : retainedOriginalOpen x d G γ := ⟨y, hy⟩
  have he : retainedOriginalAmbientPoint x d G γ r = p := rfl
  refine ⟨r, he, ?_⟩
  intro s hs
  exact (retainedOriginalAmbientPoint_isOpenEmbedding x d G γ).injective
    (hs.trans he.symm)

private theorem image_original_sublevel
    (hγ : 0 < γ) :
    let g := retainedOriginalAmbientPoint x d G γ
    g '' {r | actualAttachedTime d.disk (g r) ≤ 7 / 4} =
      {p | actualAttachedTime d.disk p ≤ 7 / 4} := by
  intro g
  ext p
  constructor
  · rintro ⟨r, hr, rfl⟩
    exact hr
  · intro hp
    obtain ⟨r, hr, _⟩ := lift_original_sublevel x d G γ hγ p hp
    refine ⟨r, ?_, hr⟩
    change actualAttachedTime d.disk (g r) ≤ 7 / 4
    rw [show g r = p from hr]
    exact hp

private theorem compact_retained_sublevel
    (hγ : 0 < γ) :
    let g := retainedOriginalAmbientPoint x d G γ
    IsCompact {r | actualAttachedTime d.disk (g r) ≤ 7 / 4} := by
  intro g
  have hg : IsOpenEmbedding g :=
    retainedOriginalAmbientPoint_isOpenEmbedding x d G γ
  apply hg.isInducing.isCompact_iff.mpr
  have he : g '' {r | actualAttachedTime d.disk (g r) ≤ 7 / 4} =
      {p | actualAttachedTime d.disk p ≤ 7 / 4} :=
    image_original_sublevel x d G γ hγ
  rw [he]
  exact nativeAttachedTime_sublevel_isCompact d.disk (7 / 4)

private theorem original_surface_in_divisor
    (r : retainedOriginalOpen x d G γ)
    (hr : retainedOriginalAmbientPoint x d G γ r ∈ range (Completion.surfaceMap d.disk)) :
    retainedOriginalInclusion x d G γ r ∈ actualTwoCapDivisor x d G := by
  exact Or.inr ⟨r.val, hr, rfl⟩

end Original

/- The only measure input needed on the filled side is already part of
   the selected witness. Keep the same measure and the same width. -/
private theorem selected_divisor_null
    (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
    (S : ASDSetup.Raw.{u} d.disk n x.omega)
    (anchor : Circle) (hn : 0 < n) (B : GG41OriginalSelection x d n S hn anchor) :
    letI : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
      Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
    letI : MeasurableSpace (ActualTwoCapAttachment x d S.completion) := borel _
    0 < B.gamma ∧ B.mu.IsOpenPosMeasure ∧
      B.mu (actualTwoCapDivisor x d S.completion) = 0 := by
  rcases B with ⟨g, σ, ν, W, V, γ, gX, μ, D, hD,
    _, _, hγ, _, _, _, _, _, hnull, hpos, _⟩
  exact ⟨hγ, hpos, hnull⟩

section Regions

variable {R X Y : Type} [TopologicalSpace R] [TopologicalSpace X]
  [TopologicalSpace Y]

private theorem null_complement_dense
    [MeasurableSpace X] (μ : Measure X) (hμ : μ.IsOpenPosMeasure)
    (D : Set X) (hD : μ D = 0) :
    Dense Dᶜ := by
  let _ : μ.IsOpenPosMeasure := hμ
  intro p
  rw [mem_closure_iff]
  intro O hO hp
  by_contra h
  have hsub : O ⊆ D := by
    intro q hq
    by_contra hqD
    exact h ⟨q, hq, hqD⟩
  exact hO.measure_ne_zero μ ⟨p, hp⟩ (measure_mono_null hsub hD)

private theorem regular_region_open
    (inc : R → X) (g : R → Y) (A : Set Y)
    (hi : IsOpenEmbedding inc) (hg : IsOpenEmbedding g)
    (hA : IsClosed A) :
    IsOpen (inc '' (g ⁻¹' Aᶜ)) := by
  have hpre : IsOpen (g ⁻¹' Aᶜ) :=
    hA.isOpen_compl.preimage hg.continuous
  exact hi.isOpenMap _ hpre

end Regions

section Tests

variable {R X Y : Type}

private theorem regular_region_test
    (inc : R → X) (g : R → Y) (A : Set Y)
    (hi : Injective inc) (r : R) :
    inc r ∈ inc '' (g ⁻¹' Aᶜ) ↔ g r ∉ A := by
  constructor
  · rintro ⟨s, hs, he⟩
    have hsr := hi he
    subst s
    exact hs
  · intro hr
    exact ⟨r, hr, rfl⟩

private theorem exterior_region_test
    (inc : R → X) (t : R → ℝ) (hi : Injective inc) (r : R) :
    inc r ∈ (inc '' {s | t s ≤ 7 / 4})ᶜ ↔ 7 / 4 < t r := by
  constructor
  · intro hr
    apply lt_of_not_ge
    intro ht
    exact hr ⟨r, ht, rfl⟩
  · intro ht
    rintro ⟨s, hs, he⟩
    have hsr := hi he
    subst s
    exact (not_le.mpr ht) hs

private theorem outside_retained_in_exterior
    (inc : R → X) (L : Set R) (y : X) (hy : y ∉ range inc) :
    y ∈ (inc '' L)ᶜ := by
  rintro ⟨r, _, he⟩
  exact hy ⟨r, he⟩

private theorem cover_off_divisor
    (inc : R → X) (g : R → Y) (A : Set Y) (L : Set R)
    (D : Set X) (hD : ∀ r, g r ∈ A → inc r ∈ D) :
    Dᶜ ⊆ inc '' (g ⁻¹' Aᶜ) ∪ (inc '' L)ᶜ := by
  intro y hy
  by_cases h : y ∈ inc '' L
  · obtain ⟨r, _, rfl⟩ := h
    have hr : g r ∉ A := fun hA => hy (hD r hA)
    exact Or.inl ⟨r, hr, rfl⟩
  · exact Or.inr h

end Tests

theorem retained_core_and_zero_region_cover_a_dense_open_set :
  ∀ (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
    (S : ASDSetup.Raw.{u} d.disk n x.omega)
    (anchor : Circle) (hn : 0 < n) (w : Paired x d n S hn anchor),
    letI : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
      Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
    let inc := retainedOriginalInclusion x d S.completion w.B.gamma
    let g := retainedOriginalAmbientPoint x d S.completion w.B.gamma
    let A := range (Completion.surfaceMap d.disk)
    let V := inc '' (g ⁻¹' Aᶜ)
    let K := inc '' {r | actualAttachedTime d.disk (g r) ≤ 7 / 4}
    let U := Kᶜ
    IsOpenEmbedding inc ∧ IsOpenEmbedding g ∧
      IsOpen V ∧ IsOpen U ∧ IsCompact K ∧ Dense (V ∪ U) ∧
      (∀ r, inc r ∈ V ↔ g r ∉ A) ∧
      (∀ r, inc r ∈ U ↔ 7 / 4 < actualAttachedTime d.disk (g r)) ∧
      (∀ y, y ∉ range inc → y ∈ U) ∧
      ∀ q : ASDGeometry.Complement S.completion,
        actualAttachedTime d.disk q.val ≤ 7 / 4 → ∃! r, g r = q.val := by
  intro x d n _ S anchor hn w inc g A V K U
  let : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
    Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
  let : MeasurableSpace (ActualTwoCapAttachment x d S.completion) := borel _
  let _ : T2Space (ActualTwoCapAttachment x d S.completion) :=
    actualTwoCapAttachment_t2Space x d S.completion
  have hsel := selected_divisor_null x d n S anchor hn w.B
  have hγ := hsel.1
  have hpos := hsel.2.1
  have hnull := hsel.2.2
  have hi : IsOpenEmbedding inc :=
    retainedOriginalInclusion_isOpenEmbedding x d S.completion w.B.gamma
  have hg : IsOpenEmbedding g :=
    retainedOriginalAmbientPoint_isOpenEmbedding x d S.completion w.B.gamma
  have hV : IsOpen V :=
    regular_region_open inc g A hi hg S.completion.surfaceClosed
  let L := {r | actualAttachedTime d.disk (g r) ≤ 7 / 4}
  have hL : IsCompact L :=
    compact_retained_sublevel x d S.completion w.B.gamma hγ
  have hK : IsCompact K := hL.image hi.continuous
  have hU : IsOpen U := hK.isClosed.isOpen_compl
  let D := actualTwoCapDivisor x d S.completion
  have hD : Dense Dᶜ :=
    null_complement_dense w.B.mu hpos D hnull
  have hsub : Dᶜ ⊆ V ∪ U :=
    cover_off_divisor inc g A L D
      (original_surface_in_divisor x d S.completion w.B.gamma)
  have hdense : Dense (V ∪ U) := hD.mono hsub
  refine ⟨hi, hg, hV, hU, hK, hdense, ?_, ?_, ?_, ?_⟩
  · exact regular_region_test inc g A hi.injective
  · exact exterior_region_test inc (fun r => actualAttachedTime d.disk (g r)) hi.injective
  · exact outside_retained_in_exterior inc L
  · intro q hq
    exact lift_original_sublevel x d S.completion w.B.gamma hγ q.val hq

private theorem checkedExpected :
  ∀ (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
    (S : ASDSetup.Raw.{u} d.disk n x.omega)
    (anchor : Circle) (hn : 0 < n) (w : Paired x d n S hn anchor),
    letI : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
      Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
    let inc := retainedOriginalInclusion x d S.completion w.B.gamma
    let g := retainedOriginalAmbientPoint x d S.completion w.B.gamma
    let A := range (Completion.surfaceMap d.disk)
    let V := inc '' (g ⁻¹' Aᶜ)
    let K := inc '' {r | actualAttachedTime d.disk (g r) ≤ 7 / 4}
    let U := Kᶜ
    IsOpenEmbedding inc ∧ IsOpenEmbedding g ∧
      IsOpen V ∧ IsOpen U ∧ IsCompact K ∧ Dense (V ∪ U) ∧
      (∀ r, inc r ∈ V ↔ g r ∉ A) ∧
      (∀ r, inc r ∈ U ↔ 7 / 4 < actualAttachedTime d.disk (g r)) ∧
      (∀ y, y ∉ range inc → y ∈ U) ∧
      ∀ q : ASDGeometry.Complement S.completion,
        actualAttachedTime d.disk q.val ≤ 7 / 4 → ∃! r, g r = q.val := retained_core_and_zero_region_cover_a_dense_open_set.{u}

end KnotHolonomy.ProofExecution20261113.OriginalRetainedCoreAndZeroRegionCoverADenseOpenSet
