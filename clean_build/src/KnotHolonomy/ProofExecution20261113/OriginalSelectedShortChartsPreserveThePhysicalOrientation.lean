import KnotHolonomy.ProofExecution20261113.OriginalShortTimeExcludesBothNormalizedCapCharts
import KnotHolonomy.ProofExecution20261113.OriginalRetainedChartsUseThePhysicalOrientation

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
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapShrunkCover
open KnotHolonomy.ContractRevision20261111.SourceActualTwoCapMeasureTransport001
open SourceActualTwoCapSmooth001 SourceActualCapAttachment SourceOpenCollarGluing SourceActualTwoCapDivisor001
open Geometry.GG06 Geometry.GG06.Rescue809 OriginalFrame809 NormalizedFamily809

open Manifold KnotHolonomy.Unknotting.KnotType
open scoped Manifold
open KnotHolonomy.Dots.Development.SingularAnalysis

open Geometry.GG41Original
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore

attribute [local instance] KnotHolonomy.P002I02.originalAmbientMeasurableSpace
  KnotHolonomy.P002I02.originalAmbientBorelSpace

open GG08Reentry1029 GG08Reentry1032

namespace KnotHolonomy.ProofExecution20261113.OriginalSelectedShortChartsPreserveThePhysicalOrientation

universe u

local instance (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
    (G : Completion.Geometry d.disk) : TopologicalSpace (ActualTwoCapAttachment x d G) :=
  originalNativeFilledAttachmentTopology x d G

section Selected

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
  (n : ℕ) (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0 < n)
  (D : GG07Data x d n S hn)

local notation "Y₀" => ASDGeometry.Complement S.completion
local notation "T₀" => Reentry1023.selected1023Atlas x d n S hn D.charts
local notation "K₀" => normalized809Family x d n S hn D.charts.beta
/- First match the family index. Both the domain and the projection
   use this same index, so the germ is passed to the corresponding
   retained branch without any change to the physical map. -/
set_option maxHeartbeats 900000 in
private theorem selected_positive
    (i : Fin D.charts.finite.size)
    (hindex : ∃ k, D.charts.finite.index i = Sum.inr (Sum.inr k))
    (z : Model 4) (hz : z ∈ (T₀).domain i)
    (f : Model 4 → Y₀)
    (hf : ∀ᶠ y in 𝓝 z, ∃ r,
      (T₀).projection i y = retainedOriginalInclusion x d S.completion D.charts.beta r ∧
      retainedOriginalAmbientPoint x d S.completion D.charts.beta r = (f y).val) :
    letI := S.completion.ambientCharts
    let J := (mfderiv (𝓡 4) (𝓡 4) f z).comp
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm.toContinuousLinearMap
    0 < ASDGeometry.orientationForm S.completion (f z)
      (fun i => J (EuclideanSpace.basisFun (Fin 4) ℝ i)) := by
  have h :=
    KnotHolonomy.ProofExecution20261113.OriginalRetainedChartsUseThePhysicalOrientation.retainedChartsUseThePhysicalOrientation
      x d n S hn D.charts.beta
  change z ∈ (K₀ (D.charts.finite.index i)).domain at hz
  change ∀ᶠ y in 𝓝 z, ∃ r,
    (K₀ (D.charts.finite.index i)).projection y =
      retainedOriginalInclusion x d S.completion D.charts.beta r ∧
    retainedOriginalAmbientPoint x d S.completion D.charts.beta r = (f y).val at hf
  obtain ⟨k, hi⟩ := hindex
  rw [hi] at hz hf
  rcases k with ⟨p, b⟩ | ⟨q, b⟩
  · exact h.1 p b z hz f hf
  · exact h.2 q b z hz f hf

/- Transport the retained germ along the supplied cutting parameter
   equality before applying the selected chart calculation. -/
private theorem selected_orientation
    (β : ℝ) (hβ : D.charts.beta = β)
    (i : Fin D.charts.finite.size)
    (hindex : ∃ k, D.charts.finite.index i = Sum.inr (Sum.inr k))
    (z : Model 4) (hz : z ∈ (T₀).domain i)
    (f : Model 4 → Y₀)
    (hf : ∀ᶠ y in 𝓝 z, ∃ r,
      (T₀).projection i y = retainedOriginalInclusion x d S.completion β r ∧
      retainedOriginalAmbientPoint x d S.completion β r = (f y).val) :
    letI := S.completion.ambientCharts
    let J := (mfderiv (𝓡 4) (𝓡 4) f z).comp
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm.toContinuousLinearMap
    0 < ASDGeometry.orientationForm S.completion (f z)
      (fun i => J (EuclideanSpace.basisFun (Fin 4) ℝ i)) := by
  subst β
  exact selected_positive x d n S hn D i hindex z hz f hf

end Selected

/-- The derivative of a physical reading of the selected short-time
    chart sends the ordered Euclidean basis to a positive frame for
    the orientation of the original complement. -/

theorem selectedShortChartsPreserveThePhysicalOrientation :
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
    let _X := ActualTwoCapAttachment x d S.completion
    let inc := retainedOriginalInclusion x d S.completion w.B.gamma
    let g := retainedOriginalAmbientPoint x d S.completion w.B.gamma
    let CC := clearChannel x d n S hS hAb pos anchor hn w hR hphi mu
    letI := S.completion.ambientCharts
    let T := CC.atlas
    let P := ASDGeometry.Complement S.completion
    ∀ (i : T.Chart) (z : Model 4), z ∈ T.domain i →
      ∀ r, T.projection i z = inc r → actualAttachedTime d.disk (g r) ≤ 2 →
      ∀ f : Model 4 → P,
        (∀ᶠ y in 𝓝 z, ∃ r', T.projection i y = inc r' ∧ g r' = (f y).val) →
        let J := (mfderiv (𝓡 4) (𝓡 4) f z).comp
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm.toContinuousLinearMap
        0 < ASDGeometry.orientationForm S.completion (f z)
          (fun i => J (EuclideanSpace.basisFun (Fin 4) ℝ i)) := by
  intro x d n _ S hS hAb pos anchor hn w hR reducible hphi mu
    _X inc g CC T P i z hz r he ht f hf
  have hβ : w.Q.D7.charts.beta = w.B.gamma := w.Q.D11.betaEq.trans w.beta_eq
  have hshortβ : ∀ β : ℝ, w.Q.D7.charts.beta = β →
      ∀ r' : retainedOriginalOpen x d S.completion β,
      T.projection i z = retainedOriginalInclusion x d S.completion β r' →
      actualAttachedTime d.disk (retainedOriginalAmbientPoint x d S.completion β r') ≤ 2 →
      ∃ k, w.Q.D7.charts.finite.index i = Sum.inr (Sum.inr k) := by
    intro β h r' hp ht'
    subst β
    exact KnotHolonomy.ProofExecution20261113.OriginalShortTimeExcludesBothNormalizedCapCharts.shortTimeIndexIsRetained
      x d n S hn w.Q.D7.charts.beta r' ht' (w.Q.D7.charts.finite.index i) z hp
  have hi := hshortβ w.B.gamma hβ r he ht
  exact selected_orientation x d n S hn w.Q.D7 w.B.gamma hβ i hi z hz f hf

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
    let _X := ActualTwoCapAttachment x d S.completion
    let inc := retainedOriginalInclusion x d S.completion w.B.gamma
    let g := retainedOriginalAmbientPoint x d S.completion w.B.gamma
    let CC := clearChannel x d n S hS hAb pos anchor hn w hR hphi mu
    letI := S.completion.ambientCharts
    let T := CC.atlas
    let P := ASDGeometry.Complement S.completion
    ∀ (i : T.Chart) (z : Model 4), z ∈ T.domain i →
      ∀ r, T.projection i z = inc r → actualAttachedTime d.disk (g r) ≤ 2 →
      ∀ f : Model 4 → P,
        (∀ᶠ y in 𝓝 z, ∃ r', T.projection i y = inc r' ∧ g r' = (f y).val) →
        let J := (mfderiv (𝓡 4) (𝓡 4) f z).comp
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm.toContinuousLinearMap
        0 < ASDGeometry.orientationForm S.completion (f z)
          (fun i => J (EuclideanSpace.basisFun (Fin 4) ℝ i)) := selectedShortChartsPreserveThePhysicalOrientation.{u}

end KnotHolonomy.ProofExecution20261113.OriginalSelectedShortChartsPreserveThePhysicalOrientation
