import KnotHolonomy.ProofExecution20261113.OriginalRetainedCoreAndZeroRegionCoverADenseOpenSet
import FlatSourceDeckObservation036
import NeutralOp036
import RecoverSource036
import PhysicalMixed
import CapClosedOutside
import IncomingCapGap
import EraseActual
import RecoverTarget036
import KnotHolonomy.ProofExecution20261113.OriginalLocalPhysicalPullbacksGlueAcrossTheZeroRegion
import SheetOrbit036
import FoldSheet036
import ClearSheet036
import TwoCurlRows036
import RowsIntegrable036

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

open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open SourceActualTwoCapDivisor001

namespace KnotHolonomy.ProofExecution20261113.OriginalRetainedPhysicalReadingsExtendToTheFilledAtlas

universe u

/- Transfer between the geometric descriptions of points and the
   two open sets used in the local gluing theorem. No choice of an
   inverse to the inclusion is needed at points outside its image. -/
section Points

variable {R X Y : Type} (inc : R → X) (g : R → Y) (A : Set Y)
  (t : R → ℝ) (V U : Set X)

private theorem supply_regular
    (hV : V = inc '' (g ⁻¹' Aᶜ))
    (P : X → Prop)
    (h : ∀ r, g r ∉ A → P (inc r)) :
    ∀ y ∈ V, P y := by
  intro y hy
  rw [hV] at hy
  obtain ⟨r, hr, rfl⟩ := hy
  exact h r hr

private theorem on_intersection
    (hV : V = inc '' (g ⁻¹' Aᶜ))
    (hU : ∀ r, inc r ∈ U ↔ 7 / 4 < t r)
    (y : X) (hv : y ∈ V) (hu : y ∈ U) :
    ∃ r, g r ∉ A ∧ 7 / 4 < t r ∧ y = inc r := by
  rw [hV] at hv
  obtain ⟨r, hr, rfl⟩ := hv
  exact ⟨r, hr, (hU r).mp hu, rfl⟩

private theorem missing_points
    (hV : ∀ r, inc r ∈ V ↔ g r ∉ A)
    (hU : ∀ r, inc r ∈ U ↔ 7 / 4 < t r)
    (hoff : ∀ y, y ∉ range inc → y ∈ U)
    (y : X) (hy : y ∉ V ∪ U) :
    ∃ r, g r ∈ A ∧ t r ≤ 7 / 4 ∧ y = inc r := by
  have hnu : y ∉ U := fun h => hy (Or.inr h)
  have him : y ∈ range inc := by
    by_contra h
    exact hnu (hoff y h)
  obtain ⟨r, rfl⟩ := him
  have hA : g r ∈ A := by
    by_contra h
    exact hy (Or.inl ((hV r).mpr h))
  have ht : t r ≤ 7 / 4 := by
    apply le_of_not_gt
    intro h
    exact hnu ((hU r).mpr h)
  exact ⟨r, hA, ht, rfl⟩

private theorem exterior_cases
    (hU : ∀ r, inc r ∈ U ↔ 7 / 4 < t r)
    (y : X) (hy : y ∈ U) :
    y ∉ range inc ∨ ∃ r, 7 / 4 < t r ∧ y = inc r := by
  by_cases h : y ∈ range inc
  · obtain ⟨r, rfl⟩ := h
    exact Or.inr ⟨r, (hU r).mp hy, rfl⟩
  · exact Or.inl h

end Points

section Charts

variable {X R Y : Type} [TopologicalSpace X]
  (T : NativeAtlasData X) (inc : R → X) (g : R → Y) (A : Set Y)
  (t : R → ℝ) (V U : Set X)
  (a : T.Chart → T.Model → T.Model [⋀^Fin 2]→L[ℝ] ℂ)

private theorem overlap_zero
    (hV : V = inc '' (g ⁻¹' Aᶜ))
    (hU : ∀ r, inc r ∈ U ↔ 7 / 4 < t r)
    (h : ∀ r, g r ∉ A → 7 / 4 < t r →
      ∀ i, ∀ z ∈ T.domain i, T.projection i z = inc r → a i z = 0) :
    ∀ i, ∀ z ∈ T.domain i, T.projection i z ∈ V →
      T.projection i z ∈ U → a i z = 0 := by
  intro i z hz hv hu
  obtain ⟨r, hr, ht, he⟩ :=
    on_intersection inc g A t V U hV hU (T.projection i z) hv hu
  exact h r hr ht i z hz he

private theorem extend_missing
    (hV : ∀ r, inc r ∈ V ↔ g r ∉ A)
    (hU : ∀ r, inc r ∈ U ↔ 7 / 4 < t r)
    (hoff : ∀ y, y ∉ range inc → y ∈ U)
    (h : ∀ r, g r ∈ A → t r ≤ 7 / 4 →
      ∀ i, ∀ z ∈ T.domain i, T.projection i z = inc r →
        ∃ b : T.Model → T.Model [⋀^Fin 2]→L[ℝ] ℂ, ContDiffAt ℝ ∞ b z ∧
          ∀ᶠ y in 𝓝 z, (T.projection i y ∈ V → b y = a i y) ∧
            (T.projection i y ∈ U → b y = 0)) :
    ∀ i, ∀ z ∈ T.domain i, T.projection i z ∉ V ∪ U →
      ∃ b : T.Model → T.Model [⋀^Fin 2]→L[ℝ] ℂ, ContDiffAt ℝ ∞ b z ∧
        ∀ᶠ y in 𝓝 z, (T.projection i y ∈ V → b y = a i y) ∧
          (T.projection i y ∈ U → b y = 0) := by
  intro i z hz hy
  obtain ⟨r, hr, ht, he⟩ :=
    missing_points inc g A t V U hV hU hoff (T.projection i z) hy
  exact h r hr ht i z hz he

private theorem regular_comparison
    (hV : V = inc '' (g ⁻¹' Aᶜ))
    (β : InvariantForm T 2)
    (h : ∀ r, g r ∉ A →
      ∀ i, ∀ z ∈ T.domain i, T.projection i z = inc r →
        β.coefficient i z = a i z) :
    ∀ i, ∀ z ∈ T.domain i, T.projection i z ∈ V →
      β.coefficient i z = a i z := by
  intro i z hz hv
  rw [hV] at hv
  obtain ⟨r, hr, he⟩ := hv
  exact h r hr i z hz he.symm

private theorem exterior_comparison
    (hU : ∀ r, inc r ∈ U ↔ 7 / 4 < t r)
    (β : InvariantForm T 2)
    (hoff : ∀ i, ∀ z ∈ T.domain i, T.projection i z ∉ range inc →
      β.coefficient i z = 0)
    (hlate : ∀ r, 7 / 4 < t r →
      ∀ i, ∀ z ∈ T.domain i, T.projection i z = inc r →
        β.coefficient i z = 0) :
    ∀ i, ∀ z ∈ T.domain i, T.projection i z ∈ U →
      β.coefficient i z = 0 := by
  intro i z hz hu
  rcases exterior_cases inc t U hU (T.projection i z) hu with h | ⟨r, ht, he⟩
  · exact hoff i z hz h
  · exact hlate r ht i z hz he

end Charts

/- The atlas need only be unfolded when instantiating this statement.
   All chartwise uniqueness arguments are independent of its construction. -/
private theorem transfer_gluing
    {X R Y : Type} [TopologicalSpace X]
    (T : NativeAtlasData X) (inc : R → X) (g : R → Y) (A : Set Y)
    (t : R → ℝ) (V U : Set X)
    (a : T.Chart → T.Model → T.Model [⋀^Fin 2]→L[ℝ] ℂ)
    (himage : V = inc '' (g ⁻¹' Aᶜ))
    (hV : ∀ r, inc r ∈ V ↔ g r ∉ A)
    (hU : ∀ r, inc r ∈ U ↔ 7 / 4 < t r)
    (hoff : ∀ y, y ∉ range inc → y ∈ U) :
    let Reads := fun (W : Set X) (φ : X → T.Model)
        (b : T.Model → T.Model [⋀^Fin 2]→L[ℝ] ℂ) =>
      ∀ i, ∀ z ∈ T.domain i, T.projection i z ∈ W →
        let ψ := φ ∘ T.projection i
        ContDiffAt ℝ ∞ ψ z ∧ ContDiffAt ℝ ∞ b (ψ z) ∧
          a i z = (b (ψ z)).compContinuousLinearMap (fderiv ℝ ψ z)
    (
    (∀ q ∈ V, ∃ (W : Set X) (φ : X → T.Model)
      (w : T.Model → T.Model [⋀^Fin 2]→L[ℝ] ℂ),
      IsOpen W ∧ q ∈ W ∧ W ⊆ V ∧ Reads W φ w) →
    (∀ i, ∀ z ∈ T.domain i, T.projection i z ∈ V →
      T.projection i z ∈ U → a i z = 0) →
    (∀ i, ∀ z ∈ T.domain i, T.projection i z ∉ V ∪ U →
      ∃ b : T.Model → T.Model [⋀^Fin 2]→L[ℝ] ℂ, ContDiffAt ℝ ∞ b z ∧
        ∀ᶠ y in 𝓝 z, (T.projection i y ∈ V → b y = a i y) ∧
          (T.projection i y ∈ U → b y = 0)) →
    ∃ α : InvariantForm T 2,
      (∀ i, ∀ z ∈ T.domain i, T.projection i z ∈ V →
        α.coefficient i z = a i z ∧ α.coefficient i =ᶠ[𝓝 z] a i ∧
        (derivForm α).coefficient i z = extDeriv (a i) z) ∧
      (∀ (W : Set X) (φ : X → T.Model)
        (w : T.Model → T.Model [⋀^Fin 2]→L[ℝ] ℂ),
        IsOpen W → W ⊆ V → Reads W φ w →
        ∀ i, ∀ z ∈ T.domain i, T.projection i z ∈ W →
          let ψ := φ ∘ T.projection i
          α.coefficient i z = (w (ψ z)).compContinuousLinearMap (fderiv ℝ ψ z) ∧
          (derivForm α).coefficient i z =
            (extDeriv w (ψ z)).compContinuousLinearMap (fderiv ℝ ψ z)) ∧
      (∀ i, ∀ z ∈ T.domain i, T.projection i z ∈ U →
        α.coefficient i z = 0 ∧ (derivForm α).coefficient i z = 0) ∧
      (∀ i, ∀ z ∈ T.domain i, ∀ b : T.Model → T.Model [⋀^Fin 2]→L[ℝ] ℂ,
        ContDiffAt ℝ ∞ b z →
        (∀ᶠ y in 𝓝 z, (T.projection i y ∈ V → b y = a i y) ∧
          (T.projection i y ∈ U → b y = 0)) →
        α.coefficient i =ᶠ[𝓝 z] b ∧
        (derivForm α).coefficient i z = extDeriv b z) ∧
      ∀ β : InvariantForm T 2,
        (∀ i, ∀ z ∈ T.domain i, T.projection i z ∈ V → β.coefficient i z = a i z) →
        (∀ i, ∀ z ∈ T.domain i, T.projection i z ∈ U → β.coefficient i z = 0) →
        ∀ i, EqOn (β.coefficient i) (α.coefficient i) (T.domain i) ∧
          EqOn ((derivForm β).coefficient i) ((derivForm α).coefficient i) (T.domain i)) →
    (∀ r, g r ∉ A → ∃ (W : Set X) (φ : X → T.Model)
      (b : T.Model → T.Model [⋀^Fin 2]→L[ℝ] ℂ),
      IsOpen W ∧ inc r ∈ W ∧ W ⊆ V ∧ Reads W φ b) →
    (∀ r, g r ∉ A → 7 / 4 < t r →
      ∀ i, ∀ z ∈ T.domain i, T.projection i z = inc r → a i z = 0) →
    (∀ r, g r ∈ A → t r ≤ 7 / 4 →
      ∀ i, ∀ z ∈ T.domain i, T.projection i z = inc r →
        ∃ b : T.Model → T.Model [⋀^Fin 2]→L[ℝ] ℂ, ContDiffAt ℝ ∞ b z ∧
          ∀ᶠ y in 𝓝 z, (T.projection i y ∈ V → b y = a i y) ∧
            (T.projection i y ∈ U → b y = 0)) →
    ∃ β : InvariantForm T 2,
      (∀ i, ∀ z ∈ T.domain i, T.projection i z ∉ range inc →
        β.coefficient i z = 0 ∧ (derivForm β).coefficient i z = 0) ∧
      (∀ r, g r ∉ A →
        ∀ i, ∀ z ∈ T.domain i, T.projection i z = inc r →
          β.coefficient i z = a i z ∧ β.coefficient i =ᶠ[𝓝 z] a i ∧
          (derivForm β).coefficient i z = extDeriv (a i) z) ∧
      (∀ (W : Set X) (φ : X → T.Model)
        (b : T.Model → T.Model [⋀^Fin 2]→L[ℝ] ℂ),
        IsOpen W → W ⊆ V → Reads W φ b →
        ∀ i, ∀ z ∈ T.domain i, T.projection i z ∈ W →
          let ψ := φ ∘ T.projection i
          β.coefficient i z = (b (ψ z)).compContinuousLinearMap (fderiv ℝ ψ z) ∧
          (derivForm β).coefficient i z =
            (extDeriv b (ψ z)).compContinuousLinearMap (fderiv ℝ ψ z)) ∧
      (∀ r, 7 / 4 < t r →
        ∀ i, ∀ z ∈ T.domain i, T.projection i z = inc r →
          β.coefficient i z = 0 ∧ (derivForm β).coefficient i z = 0) ∧
      (∀ i, ∀ z ∈ T.domain i, ∀ b : T.Model → T.Model [⋀^Fin 2]→L[ℝ] ℂ,
        ContDiffAt ℝ ∞ b z →
        (∀ᶠ y in 𝓝 z, (T.projection i y ∈ V → b y = a i y) ∧
          (T.projection i y ∈ U → b y = 0)) →
        β.coefficient i =ᶠ[𝓝 z] b ∧
        (derivForm β).coefficient i z = extDeriv b z) ∧
      ∀ α : InvariantForm T 2,
        (∀ r, g r ∉ A →
          ∀ i, ∀ z ∈ T.domain i, T.projection i z = inc r →
            α.coefficient i z = a i z) →
        (∀ i, ∀ z ∈ T.domain i, T.projection i z ∉ range inc →
          α.coefficient i z = 0) →
        (∀ r, 7 / 4 < t r →
          ∀ i, ∀ z ∈ T.domain i, T.projection i z = inc r →
            α.coefficient i z = 0) →
        ∀ i, EqOn (α.coefficient i) (β.coefficient i) (T.domain i) ∧
          EqOn ((derivForm α).coefficient i) ((derivForm β).coefficient i) (T.domain i) := by
  intro Reads glue hphys hzero hboundary
  have hlocal : ∀ q ∈ V, ∃ (W : Set X) (φ : X → T.Model)
      (b : T.Model → T.Model [⋀^Fin 2]→L[ℝ] ℂ),
      IsOpen W ∧ q ∈ W ∧ W ⊆ V ∧ Reads W φ b :=
    supply_regular inc g A V himage
      (fun q => ∃ (W : Set X) (φ : X → T.Model)
        (b : T.Model → T.Model [⋀^Fin 2]→L[ℝ] ℂ),
        IsOpen W ∧ q ∈ W ∧ W ⊆ V ∧ Reads W φ b) hphys
  have hover := overlap_zero T inc g A t V U a himage hU hzero
  have hext := extend_missing T inc g A t V U a hV hU hoff hboundary
  obtain ⟨β, hreg, hpull, hout, hgerm, huniq⟩ :=
    glue hlocal hover hext
  refine ⟨β, ?_, ?_, hpull, ?_, hgerm, ?_⟩
  · intro i z hz h
    exact hout i z hz (hoff _ h)
  · intro r hr i z hz he
    have hmem : T.projection i z ∈ V := by rw [he]; exact (hV r).mpr hr
    exact hreg i z hz hmem
  · intro r ht i z hz he
    have hmem : T.projection i z ∈ U := by rw [he]; exact (hU r).mpr ht
    exact hout i z hz hmem
  · intro α hα hαoff hαlate
    have ha := regular_comparison T inc g A V a himage α hα
    have hb := exterior_comparison T inc t U hU α hαoff hαlate
    exact huniq α ha hb

theorem retained_physical_readings_extend_to_the_filled_atlas :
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
    let X := ActualTwoCapAttachment x d S.completion
    let inc := retainedOriginalInclusion x d S.completion w.B.gamma
    let g := retainedOriginalAmbientPoint x d S.completion w.B.gamma
    let CC := clearChannel x d n S hS hAb pos anchor hn w hR hphi mu
    let A := range (Completion.surfaceMap d.disk)
    let V := inc '' (g ⁻¹' Aᶜ)
    let K := inc '' {r | actualAttachedTime d.disk (g r) ≤ 7 / 4}
    let U := Kᶜ
    (fun (T : NativeAtlasData X) =>
    ∀ a : T.Chart → T.Model → T.Model [⋀^Fin 2]→L[ℝ] ℂ,
    let Reads := fun (W : Set X) (φ : X → T.Model)
        (b : T.Model → T.Model [⋀^Fin 2]→L[ℝ] ℂ) =>
      ∀ i, ∀ z ∈ T.domain i, T.projection i z ∈ W →
        let ψ := φ ∘ T.projection i
        ContDiffAt ℝ ∞ ψ z ∧ ContDiffAt ℝ ∞ b (ψ z) ∧
          a i z = (b (ψ z)).compContinuousLinearMap (fderiv ℝ ψ z)
    (∀ r, g r ∉ A → ∃ (W : Set X) (φ : X → T.Model)
      (b : T.Model → T.Model [⋀^Fin 2]→L[ℝ] ℂ),
      IsOpen W ∧ inc r ∈ W ∧ W ⊆ V ∧ Reads W φ b) →
    (∀ r, g r ∉ A → 7 / 4 < actualAttachedTime d.disk (g r) →
      ∀ i, ∀ z ∈ T.domain i, T.projection i z = inc r → a i z = 0) →
    (∀ r, g r ∈ A → actualAttachedTime d.disk (g r) ≤ 7 / 4 →
      ∀ i, ∀ z ∈ T.domain i, T.projection i z = inc r →
        ∃ b : T.Model → T.Model [⋀^Fin 2]→L[ℝ] ℂ, ContDiffAt ℝ ∞ b z ∧
          ∀ᶠ y in 𝓝 z, (T.projection i y ∈ V → b y = a i y) ∧
            (T.projection i y ∈ U → b y = 0)) →
    ∃ β : InvariantForm T 2,
      (∀ i, ∀ z ∈ T.domain i, T.projection i z ∉ range inc →
        β.coefficient i z = 0 ∧ (derivForm β).coefficient i z = 0) ∧
      (∀ r, g r ∉ A →
        ∀ i, ∀ z ∈ T.domain i, T.projection i z = inc r →
          β.coefficient i z = a i z ∧ β.coefficient i =ᶠ[𝓝 z] a i ∧
          (derivForm β).coefficient i z = extDeriv (a i) z) ∧
      (∀ (W : Set X) (φ : X → T.Model)
        (b : T.Model → T.Model [⋀^Fin 2]→L[ℝ] ℂ),
        IsOpen W → W ⊆ V → Reads W φ b →
        ∀ i, ∀ z ∈ T.domain i, T.projection i z ∈ W →
          let ψ := φ ∘ T.projection i
          β.coefficient i z = (b (ψ z)).compContinuousLinearMap (fderiv ℝ ψ z) ∧
          (derivForm β).coefficient i z =
            (extDeriv b (ψ z)).compContinuousLinearMap (fderiv ℝ ψ z)) ∧
      (∀ r, 7 / 4 < actualAttachedTime d.disk (g r) →
        ∀ i, ∀ z ∈ T.domain i, T.projection i z = inc r →
          β.coefficient i z = 0 ∧ (derivForm β).coefficient i z = 0) ∧
      (∀ i, ∀ z ∈ T.domain i, ∀ b : T.Model → T.Model [⋀^Fin 2]→L[ℝ] ℂ,
        ContDiffAt ℝ ∞ b z →
        (∀ᶠ y in 𝓝 z, (T.projection i y ∈ V → b y = a i y) ∧
          (T.projection i y ∈ U → b y = 0)) →
        β.coefficient i =ᶠ[𝓝 z] b ∧
        (derivForm β).coefficient i z = extDeriv b z) ∧
      ∀ α : InvariantForm T 2,
        (∀ r, g r ∉ A →
          ∀ i, ∀ z ∈ T.domain i, T.projection i z = inc r →
            α.coefficient i z = a i z) →
        (∀ i, ∀ z ∈ T.domain i, T.projection i z ∉ range inc →
          α.coefficient i z = 0) →
        (∀ r, 7 / 4 < actualAttachedTime d.disk (g r) →
          ∀ i, ∀ z ∈ T.domain i, T.projection i z = inc r →
            α.coefficient i z = 0) →
        ∀ i, EqOn (α.coefficient i) (β.coefficient i) (T.domain i) ∧
          EqOn ((derivForm α).coefficient i) ((derivForm β).coefficient i) (T.domain i)) CC.atlas := by
  intro x d n _ S hS hAb pos anchor hn w hR reducible hphi mu
    X inc g CC A V K U
  let : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
    Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
  let : MeasurableSpace (ActualTwoCapAttachment x d S.completion) := borel _
  let : MeasurableSpace (retainedOriginalOpen x d S.completion w.B.gamma) := borel _
  let : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  let t := fun r => actualAttachedTime d.disk (g r)
  have hc := OriginalRetainedCoreAndZeroRegionCoverADenseOpenSet.retained_core_and_zero_region_cover_a_dense_open_set x d n S anchor hn w
  have hv := hc.2.2.1
  have hu := hc.2.2.2.1
  have hdense := hc.2.2.2.2.2.1
  have hV := hc.2.2.2.2.2.2.1
  have hU := hc.2.2.2.2.2.2.2.1
  have hoff := hc.2.2.2.2.2.2.2.2.1
  exact (fun (T : NativeAtlasData X) a =>
    transfer_gluing T inc g A t V U a rfl hV hU hoff
      (OriginalLocalPhysicalPullbacksGlueAcrossTheZeroRegion.local_physical_pullbacks_glue_across_the_zero_region T (k := 2) V U hv hu hdense a)) CC.atlas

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
    let X := ActualTwoCapAttachment x d S.completion
    let inc := retainedOriginalInclusion x d S.completion w.B.gamma
    let g := retainedOriginalAmbientPoint x d S.completion w.B.gamma
    let CC := clearChannel x d n S hS hAb pos anchor hn w hR hphi mu
    let A := range (Completion.surfaceMap d.disk)
    let V := inc '' (g ⁻¹' Aᶜ)
    let K := inc '' {r | actualAttachedTime d.disk (g r) ≤ 7 / 4}
    let U := Kᶜ
    (fun (T : NativeAtlasData X) =>
    ∀ a : T.Chart → T.Model → T.Model [⋀^Fin 2]→L[ℝ] ℂ,
    let Reads := fun (W : Set X) (φ : X → T.Model)
        (b : T.Model → T.Model [⋀^Fin 2]→L[ℝ] ℂ) =>
      ∀ i, ∀ z ∈ T.domain i, T.projection i z ∈ W →
        let ψ := φ ∘ T.projection i
        ContDiffAt ℝ ∞ ψ z ∧ ContDiffAt ℝ ∞ b (ψ z) ∧
          a i z = (b (ψ z)).compContinuousLinearMap (fderiv ℝ ψ z)
    (∀ r, g r ∉ A → ∃ (W : Set X) (φ : X → T.Model)
      (b : T.Model → T.Model [⋀^Fin 2]→L[ℝ] ℂ),
      IsOpen W ∧ inc r ∈ W ∧ W ⊆ V ∧ Reads W φ b) →
    (∀ r, g r ∉ A → 7 / 4 < actualAttachedTime d.disk (g r) →
      ∀ i, ∀ z ∈ T.domain i, T.projection i z = inc r → a i z = 0) →
    (∀ r, g r ∈ A → actualAttachedTime d.disk (g r) ≤ 7 / 4 →
      ∀ i, ∀ z ∈ T.domain i, T.projection i z = inc r →
        ∃ b : T.Model → T.Model [⋀^Fin 2]→L[ℝ] ℂ, ContDiffAt ℝ ∞ b z ∧
          ∀ᶠ y in 𝓝 z, (T.projection i y ∈ V → b y = a i y) ∧
            (T.projection i y ∈ U → b y = 0)) →
    ∃ β : InvariantForm T 2,
      (∀ i, ∀ z ∈ T.domain i, T.projection i z ∉ range inc →
        β.coefficient i z = 0 ∧ (derivForm β).coefficient i z = 0) ∧
      (∀ r, g r ∉ A →
        ∀ i, ∀ z ∈ T.domain i, T.projection i z = inc r →
          β.coefficient i z = a i z ∧ β.coefficient i =ᶠ[𝓝 z] a i ∧
          (derivForm β).coefficient i z = extDeriv (a i) z) ∧
      (∀ (W : Set X) (φ : X → T.Model)
        (b : T.Model → T.Model [⋀^Fin 2]→L[ℝ] ℂ),
        IsOpen W → W ⊆ V → Reads W φ b →
        ∀ i, ∀ z ∈ T.domain i, T.projection i z ∈ W →
          let ψ := φ ∘ T.projection i
          β.coefficient i z = (b (ψ z)).compContinuousLinearMap (fderiv ℝ ψ z) ∧
          (derivForm β).coefficient i z =
            (extDeriv b (ψ z)).compContinuousLinearMap (fderiv ℝ ψ z)) ∧
      (∀ r, 7 / 4 < actualAttachedTime d.disk (g r) →
        ∀ i, ∀ z ∈ T.domain i, T.projection i z = inc r →
          β.coefficient i z = 0 ∧ (derivForm β).coefficient i z = 0) ∧
      (∀ i, ∀ z ∈ T.domain i, ∀ b : T.Model → T.Model [⋀^Fin 2]→L[ℝ] ℂ,
        ContDiffAt ℝ ∞ b z →
        (∀ᶠ y in 𝓝 z, (T.projection i y ∈ V → b y = a i y) ∧
          (T.projection i y ∈ U → b y = 0)) →
        β.coefficient i =ᶠ[𝓝 z] b ∧
        (derivForm β).coefficient i z = extDeriv b z) ∧
      ∀ α : InvariantForm T 2,
        (∀ r, g r ∉ A →
          ∀ i, ∀ z ∈ T.domain i, T.projection i z = inc r →
            α.coefficient i z = a i z) →
        (∀ i, ∀ z ∈ T.domain i, T.projection i z ∉ range inc →
          α.coefficient i z = 0) →
        (∀ r, 7 / 4 < actualAttachedTime d.disk (g r) →
          ∀ i, ∀ z ∈ T.domain i, T.projection i z = inc r →
            α.coefficient i z = 0) →
        ∀ i, EqOn (α.coefficient i) (β.coefficient i) (T.domain i) ∧
          EqOn ((derivForm α).coefficient i) ((derivForm β).coefficient i) (T.domain i)) CC.atlas := retained_physical_readings_extend_to_the_filled_atlas.{u}

end KnotHolonomy.ProofExecution20261113.OriginalRetainedPhysicalReadingsExtendToTheFilledAtlas
