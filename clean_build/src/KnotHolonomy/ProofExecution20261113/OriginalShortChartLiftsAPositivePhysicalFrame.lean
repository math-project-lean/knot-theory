import KnotHolonomy.ProofExecution20261113.OriginalSelectedShortChartsPreserveThePhysicalOrientation
import KnotHolonomy.ProofExecution20261113.OriginalSelectedShortChartsArePhysicalIsometries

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

namespace KnotHolonomy.ProofExecution20261113.OriginalShortChartLiftsAPositivePhysicalFrame

universe u

/- The sign of the pullback is tested on the actual reference basis.
   No choice of a physical reference frame enters the determinant. -/
private theorem determinant_positive
    (A : Model 4 [⋀^Fin 4]→L[ℝ] ℝ)
    (e : Fin 4 → Model 4)
    (h₀ : 0 < A (EuclideanSpace.basisFun (Fin 4) ℝ))
    (he : 0 < A e) :
    0 < (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det e := by
  let B := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  let L := A.toAlternatingMap
  have h : L e = L B * B.det e :=
    congrArg (fun T : Model 4 [⋀^Fin 4]→ₗ[ℝ] ℝ => T e)
      (AlternatingMap.eq_smul_basis_det B L)
  have hp : 0 < L B * B.det e := h ▸ (show 0 < L e from he)
  exact pos_of_mul_pos_right hp (show 0 ≤ L B from h₀.le)

/- First solve for vectors using the actual differential. The metric
   controls the Gram matrix, whereas the top form fixes its sign. -/
private theorem lift_frame
    (A : Model 4 →L[ℝ] Model 4 →L[ℝ] ℝ)
    (G : Model 4 →L[ℝ] Model 4 →L[ℝ] ℝ)
    (Ω : Model 4 [⋀^Fin 4]→L[ℝ] ℝ)
    (J : Model 4 →L[ℝ] Model 4)
    (hJ : (∀ u v, A u v = G (J u) (J v)) ∧ Bijective J)
    (hpos : 0 < Ω (fun a => J (EuclideanSpace.basisFun (Fin 4) ℝ a)))
    (E : Fin 4 → Model 4)
    (hGram : ∀ a b, G (E a) (E b) = if a = b then 1 else 0)
    (hΩ : 0 < Ω E) :
    ∃ e : Fin 4 → Model 4,
      (∀ a b, A (e a) (e b) = if a = b then 1 else 0) ∧
      0 < (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det e ∧
      ∀ a, J (e a) = E a := by
  choose e he using fun a => hJ.2.surjective (E a)
  refine ⟨e, ?_, ?_, he⟩
  · intro a b
    rw [hJ.1, he, he, hGram]
  · have h : (fun a => J (e a)) = E := funext he
    apply determinant_positive (Ω.compContinuousLinearMap J) e hpos
    change 0 < Ω (fun a => J (e a))
    rw [h]
    exact hΩ

/- Lift a prescribed positive physical frame along a short retained
    chart germ, simultaneously preserving its metric and orientation. -/
set_option maxHeartbeats 1200000 in

theorem shortChartLiftsAPositivePhysicalFrame :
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
        ∀ (q : P), f z = q →
        ∀ E : Fin 4 → TangentSpace (𝓡 4) q,
          (∀ a b, S.metricData.metric.tensor q (E a) (E b) = if a = b then 1 else 0) →
          0 < ASDGeometry.orientationForm S.completion q E →
          let J := (mfderiv (𝓡 4) (𝓡 4) f z).comp
            (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm.toContinuousLinearMap
          ∃ e : Fin 4 → Model 4,
            (∀ a b, CC.metric.tensor i z (e a) (e b) = if a = b then 1 else 0) ∧
            0 < (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det e ∧
            ∀ a, @Eq (TangentSpace (𝓡 4) q) (J (e a)) (E a) := by
  intro x d n _ S hS hAb pos anchor hn w hR reducible hphi mu
    _X inc g CC T P i z hz r he ht f hf q hq
  subst q
  intro E hGram hΩ J
  have hJ :=
    KnotHolonomy.ProofExecution20261113.OriginalSelectedShortChartsArePhysicalIsometries.selectedShortChartsArePhysicalIsometries
      x d n S hS hAb pos anchor hn w hR hphi mu i z hz r he ht f hf
  have hpos :=
    KnotHolonomy.ProofExecution20261113.OriginalSelectedShortChartsPreserveThePhysicalOrientation.selectedShortChartsPreserveThePhysicalOrientation
      x d n S hS hAb pos anchor hn w hR hphi mu i z hz r he ht f hf
  exact lift_frame (CC.metric.tensor i z) (S.metricData.metric.tensor (f z))
    (ASDGeometry.orientationForm S.completion (f z)) J hJ hpos E hGram hΩ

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
        ∀ (q : P), f z = q →
        ∀ E : Fin 4 → TangentSpace (𝓡 4) q,
          (∀ a b, S.metricData.metric.tensor q (E a) (E b) = if a = b then 1 else 0) →
          0 < ASDGeometry.orientationForm S.completion q E →
          let J := (mfderiv (𝓡 4) (𝓡 4) f z).comp
            (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm.toContinuousLinearMap
          ∃ e : Fin 4 → Model 4,
            (∀ a b, CC.metric.tensor i z (e a) (e b) = if a = b then 1 else 0) ∧
            0 < (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det e ∧
            ∀ a, @Eq (TangentSpace (𝓡 4) q) (J (e a)) (E a) := shortChartLiftsAPositivePhysicalFrame.{u}

end KnotHolonomy.ProofExecution20261113.OriginalShortChartLiftsAPositivePhysicalFrame
