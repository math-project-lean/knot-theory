import KnotHolonomy.ProofExecution20261113.OriginalSmoothRealLiftsSupplyRetainedPhysicalReadings
import DualColumn
import KnotHolonomy.ProofExecution20261113.OriginalRetainedPhysicalReadingsExtendToTheFilledAtlas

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
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapShrunkCover
open KnotHolonomy.ContractRevision20261111.SourceActualTwoCapMeasureTransport001
open SourceActualTwoCapSmooth001 SourceActualCapAttachment SourceOpenCollarGluing SourceActualTwoCapDivisor001
open Geometry.GG06 Geometry.GG06.Rescue809 OriginalFrame809 NormalizedFamily809

open Manifold KnotHolonomy.Unknotting.KnotType
open scoped Manifold
open KnotHolonomy.Dots.Development.SingularAnalysis

open OX07 SC24 SC22R1 SC25 Knot036.Forms Knot036.Pairing
open Geometry.GG41Original
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore

attribute [local instance] KnotHolonomy.P002I02.originalAmbientMeasurableSpace
  KnotHolonomy.P002I02.originalAmbientBorelSpace

namespace KnotHolonomy.ProofExecution20261113.OriginalFilledReadingsKeepTheEntireRegularSection

universe u

set_option maxHeartbeats 900000 in
private theorem assemble
    (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
    (n : ℕ) (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0 < n)
    (A : GG06Data x d n S hn) (γ : ℝ)  :
    letI := originalNativeFilledAttachmentTopology x d S.completion
    A.beta = γ →
    letI := S.completion.ambientCharts
    let X := ActualTwoCapAttachment x d S.completion
    let T := Reentry1023.selected1023Atlas x d n S hn A
    let inc := retainedOriginalInclusion x d S.completion γ
    let g := retainedOriginalAmbientPoint x d S.completion γ
    let D := range (Completion.surfaceMap d.disk)
    let P := ASDGeometry.Complement S.completion
    ∀ β : (∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ),
    let α : SC01.PointForms (M := P) (𝓡 4) 2 :=
      fun q => Complex.ofRealCLM.compContinuousAlternatingMap (β q)
    let face := fun (f : Model 4 → P) (z : Model 4) =>
      (α (f z)).compContinuousLinearMap
        ((mfderiv (𝓡 4) (𝓡 4) f z).comp
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm.toContinuousLinearMap)
    (let g := retainedOriginalAmbientPoint x d S.completion A.beta
     let inc := retainedOriginalInclusion x d S.completion A.beta
     let V := inc '' (g ⁻¹' Dᶜ)
     let K := inc '' {r | actualAttachedTime d.disk (g r) ≤ 7 / 4}
     let U := Kᶜ
     ∃ σ : X → P,
       (∀ r, g r ∉ D → (σ (inc r)).val = g r) ∧ ContinuousOn σ V ∧
       (∀ i, ∀ z : Model 4, z ∈ T.domain i → ∀ r, T.projection i z = inc r →
         g r ∉ D → actualAttachedTime d.disk (g r) ≤ 2 →
         let f : Model 4 → P := σ ∘ T.projection i
         ContMDiffAt (𝓡 4) (𝓡 4) ∞ f z ∧ ContDiffAt ℝ ∞ (face f) z ∧
         ∀ q : P, f z ∈ (chartAt (Model 4) q).source →
           let ψ := (chartAt (Model 4) q) ∘ f
           let b := SC01.nativeCoordinate (𝓡 4) 2 α q
           ContDiffAt ℝ ∞ ψ z ∧ ContDiffAt ℝ ∞ b (ψ z) ∧
             face f z = (b (ψ z)).compContinuousLinearMap (fderiv ℝ ψ z) ∧
             face f =ᶠ[𝓝 z] fun y => (b (ψ y)).compContinuousLinearMap (fderiv ℝ ψ y)) ∧
       let a : T.Chart → T.Model → T.Model [⋀^Fin 2]→L[ℝ] ℂ :=
         fun i => face (σ ∘ T.projection i)
       let Reads := fun (W : Set X) (φ : X → T.Model)
           (b : T.Model → T.Model [⋀^Fin 2]→L[ℝ] ℂ) =>
         ∀ i, ∀ z ∈ T.domain i, T.projection i z ∈ W →
           let ψ := φ ∘ T.projection i
           ContDiffAt ℝ ∞ ψ z ∧ ContDiffAt ℝ ∞ b (ψ z) ∧
             a i z = (b (ψ z)).compContinuousLinearMap (fderiv ℝ ψ z)
       (∀ q : P, let c := chartAt (Model 4) q
         let W := (V ∩ σ ⁻¹' c.source) ∩ inc '' {r | actualAttachedTime d.disk (g r) < 2}
         IsOpen W ∧ W ⊆ V ∧ Reads W (c ∘ σ) (SC01.nativeCoordinate (𝓡 4) 2 α q)) ∧
       (∀ r, g r ∉ D → ∃ (W : Set X) (φ : X → T.Model)
         (b : T.Model → T.Model [⋀^Fin 2]→L[ℝ] ℂ),
         IsOpen W ∧ inc r ∈ W ∧ W ⊆ V ∧ Reads W φ b) ∧
       (∀ r, g r ∉ D → 7 / 4 < actualAttachedTime d.disk (g r) →
         ∀ i, ∀ z ∈ T.domain i, T.projection i z = inc r → a i z = 0) ∧
       (∀ r, g r ∈ D → actualAttachedTime d.disk (g r) ≤ 7 / 4 →
         ∀ i, ∀ z ∈ T.domain i, T.projection i z = inc r →
           ∃ b : T.Model → T.Model [⋀^Fin 2]→L[ℝ] ℂ, ContDiffAt ℝ ∞ b z ∧
             ∀ᶠ y in 𝓝 z, (T.projection i y ∈ V → b y = a i y) ∧
               (T.projection i y ∈ U → b y = 0))) →
    (let V := inc '' (g ⁻¹' Dᶜ)
     let K := inc '' {r | actualAttachedTime d.disk (g r) ≤ 7 / 4}
     let U := Kᶜ
     ∀ a : T.Chart → T.Model → T.Model [⋀^Fin 2]→L[ℝ] ℂ,
     let Reads := fun (W : Set X) (φ : X → T.Model)
         (b : T.Model → T.Model [⋀^Fin 2]→L[ℝ] ℂ) =>
       ∀ i, ∀ z ∈ T.domain i, T.projection i z ∈ W →
         let ψ := φ ∘ T.projection i
         ContDiffAt ℝ ∞ ψ z ∧ ContDiffAt ℝ ∞ b (ψ z) ∧
           a i z = (b (ψ z)).compContinuousLinearMap (fderiv ℝ ψ z)
     (∀ r, g r ∉ D → ∃ (W : Set X) (φ : X → T.Model)
       (b : T.Model → T.Model [⋀^Fin 2]→L[ℝ] ℂ),
       IsOpen W ∧ inc r ∈ W ∧ W ⊆ V ∧ Reads W φ b) →
     (∀ r, g r ∉ D → 7 / 4 < actualAttachedTime d.disk (g r) →
       ∀ i, ∀ z ∈ T.domain i, T.projection i z = inc r → a i z = 0) →
     (∀ r, g r ∈ D → actualAttachedTime d.disk (g r) ≤ 7 / 4 →
       ∀ i, ∀ z ∈ T.domain i, T.projection i z = inc r →
         ∃ b : T.Model → T.Model [⋀^Fin 2]→L[ℝ] ℂ, ContDiffAt ℝ ∞ b z ∧
           ∀ᶠ y in 𝓝 z, (T.projection i y ∈ V → b y = a i y) ∧
             (T.projection i y ∈ U → b y = 0)) →
     ∃ β : InvariantForm T 2,
       (∀ i, ∀ z ∈ T.domain i, T.projection i z ∉ range inc →
         β.coefficient i z = 0 ∧ (derivForm β).coefficient i z = 0) ∧
       (∀ r, g r ∉ D →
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
         (∀ r, g r ∉ D →
           ∀ i, ∀ z ∈ T.domain i, T.projection i z = inc r →
             α.coefficient i z = a i z) →
         (∀ i, ∀ z ∈ T.domain i, T.projection i z ∉ range inc →
           α.coefficient i z = 0) →
         (∀ r, 7 / 4 < actualAttachedTime d.disk (g r) →
           ∀ i, ∀ z ∈ T.domain i, T.projection i z = inc r →
             α.coefficient i z = 0) →
         ∀ i, EqOn (α.coefficient i) (β.coefficient i) (T.domain i) ∧
           EqOn ((derivForm α).coefficient i) ((derivForm β).coefficient i) (T.domain i)) →
    ∃ (σ : X → P) (β' : InvariantForm T 2),
      (∀ r, g r ∉ D → (σ (inc r)).val = g r) ∧
      (∀ i, ∀ z ∈ T.domain i, T.projection i z ∉ range inc →
        β'.coefficient i z = 0 ∧ (derivForm β').coefficient i z = 0) ∧
      (∀ r, 7 / 4 < actualAttachedTime d.disk (g r) →
        ∀ i, ∀ z ∈ T.domain i, T.projection i z = inc r →
          β'.coefficient i z = 0 ∧ (derivForm β').coefficient i z = 0) ∧
      ∀ r, g r ∉ D → actualAttachedTime d.disk (g r) ≤ 7 / 4 →
        (σ (inc r)).val = g r ∧
        ∀ i, ∀ z : Model 4, z ∈ T.domain i → T.projection i z = inc r →
          let f : Model 4 → P := σ ∘ T.projection i
          ContMDiffAt (𝓡 4) (𝓡 4) ∞ f z ∧
          β'.coefficient i z = face f z ∧
          ∀ q : P, f z ∈ (chartAt (Model 4) q).source →
            let ψ := (chartAt (Model 4) q) ∘ f
            let b := SC01.nativeCoordinate (𝓡 4) 2 α q
            ContDiffAt ℝ ∞ ψ z ∧ ContDiffAt ℝ ∞ b (ψ z) ∧
            β'.coefficient i z = (b (ψ z)).compContinuousLinearMap (fderiv ℝ ψ z) ∧
            (derivForm β').coefficient i z =
              (extDeriv b (ψ z)).compContinuousLinearMap (fderiv ℝ ψ z) := by
  intro hEq
  subst γ
  intro X T inc g D P β α face hphysical hglue
  let := originalNativeFilledAttachmentTopology x d S.completion
  let := S.completion.ambientCharts
  obtain ⟨σ, hs, _, hall, hshort, hreg, hzero, haxis⟩ := hphysical
  -- The physical reading already vanishes on the late regular region.
  -- Gluing therefore needs no further change of its coefficients.
  let raw : T.Chart → T.Model → T.Model [⋀^Fin 2]→L[ℝ] ℂ :=
    fun i => face (σ ∘ T.projection i)
  obtain ⟨β', hout, hcoeff, hchart, hafter, _⟩ :=
    hglue raw hreg hzero haxis
  refine ⟨σ, β', hs, hout, hafter, ?_⟩
  intro r hoff ht
  refine ⟨hs r hoff, ?_⟩
  intro i z hz he f
  have ht₂ : actualAttachedTime d.disk (g r) < 2 := ht.trans_lt (by norm_num)
  have hf := hall i z hz r he hoff ht₂.le
  refine ⟨hf.1, (hcoeff r hoff i z hz he).1, ?_⟩
  intro q hq ψ bq
  obtain ⟨hop, hsub, hread⟩ := hshort q
  have hd := hf.2.2 q hq
  exact ⟨hd.1, hd.2.1, hchart _ _ _ hop hsub hread i z hz
    ⟨⟨⟨r, hoff, he.symm⟩, hq⟩, ⟨r, ht₂, he.symm⟩⟩⟩

set_option maxHeartbeats 1000000 in

theorem filledReadingsKeepTheEntireRegularSection :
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
    letI := S.completion.ambientCharts
    let T := CC.atlas
    let D := range (Completion.surfaceMap d.disk)
    let P := ASDGeometry.Complement S.completion
    P →
    ∀ β : (∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ),
    CovariantSobolev.SmoothTensor ℝ (fun q => (β q).toContinuousMultilinearMap) →
    ∀ lift : Completion.Surface d.disk → Model 4 → Model 4 [⋀^Fin 2]→L[ℝ] ℝ,
    (∀ p, ContDiffOn ℝ ∞ (lift p)
      (uniformizingSource S.completion n (S.atlas.charts p).chart)) →
    (∀ p, let C := (S.atlas.charts p).chart
          ∀ z : OffAxisSource n C, ∀ v : Fin 2 → Model 4,
            lift p z.val v = β (coverPoint n C z) (fun j => coverTangent n C z (v j))) →
    (∀ q : P, 7 / 4 < actualAttachedTime d.disk q.val → β q = 0) →
    (∀ p, let C := (S.atlas.charts p).chart
          ∀ z ∈ uniformizingSource S.completion n C,
            7 / 4 < actualAttachedTime d.disk (uniformizingMap S.completion n C z) →
              lift p z = 0) →
    let α : SC01.PointForms (M := P) (𝓡 4) 2 :=
      fun q => Complex.ofRealCLM.compContinuousAlternatingMap (β q)
    let face := fun (f : Model 4 → P) (z : Model 4) =>
      (α (f z)).compContinuousLinearMap
        ((mfderiv (𝓡 4) (𝓡 4) f z).comp
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm.toContinuousLinearMap)
    ∃ (σ : X → P) (β' : InvariantForm T 2),
      (∀ r, g r ∉ D → (σ (inc r)).val = g r) ∧
      (∀ i, ∀ z ∈ T.domain i, T.projection i z ∉ range inc →
        β'.coefficient i z = 0 ∧ (derivForm β').coefficient i z = 0) ∧
      (∀ r, 7 / 4 < actualAttachedTime d.disk (g r) →
        ∀ i, ∀ z ∈ T.domain i, T.projection i z = inc r →
          β'.coefficient i z = 0 ∧ (derivForm β').coefficient i z = 0) ∧
      ∀ r, g r ∉ D → actualAttachedTime d.disk (g r) ≤ 7 / 4 →
        (σ (inc r)).val = g r ∧
        ∀ i, ∀ z : Model 4, z ∈ T.domain i → T.projection i z = inc r →
          let f : Model 4 → P := σ ∘ T.projection i
          ContMDiffAt (𝓡 4) (𝓡 4) ∞ f z ∧
          β'.coefficient i z = face f z ∧
          ∀ q : P, f z ∈ (chartAt (Model 4) q).source →
            let ψ := (chartAt (Model 4) q) ∘ f
            let b := SC01.nativeCoordinate (𝓡 4) 2 α q
            ContDiffAt ℝ ∞ ψ z ∧ ContDiffAt ℝ ∞ b (ψ z) ∧
            β'.coefficient i z = (b (ψ z)).compContinuousLinearMap (fderiv ℝ ψ z) ∧
            (derivForm β').coefficient i z =
              (extDeriv b (ψ z)).compContinuousLinearMap (fderiv ℝ ψ z) := by
  intro x d n _ S hS hAb pos anchor hn w hR reducible hphi mu
    X inc g CC T D P p₀ β hβ lift hl hr hzβ hzl α face
  let := originalNativeFilledAttachmentTopology x d S.completion
  let := S.completion.ambientCharts
  have hγ : w.Q.D7.charts.beta = w.B.gamma := w.Q.D11.betaEq.trans w.beta_eq
  exact assemble x d n S hn w.Q.D7.charts w.B.gamma hγ β
    (KnotHolonomy.ProofExecution20261113.OriginalSmoothRealLiftsSupplyRetainedPhysicalReadings.smooth_real_lifts_supply_retained_physical_readings x d n S hn w.Q.D7.charts p₀ β hβ lift hl hr hzβ hzl)
    (KnotHolonomy.ProofExecution20261113.OriginalRetainedPhysicalReadingsExtendToTheFilledAtlas.retained_physical_readings_extend_to_the_filled_atlas x d n S hS hAb pos anchor hn w hR hphi mu)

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
    letI := S.completion.ambientCharts
    let T := CC.atlas
    let D := range (Completion.surfaceMap d.disk)
    let P := ASDGeometry.Complement S.completion
    P →
    ∀ β : (∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ),
    CovariantSobolev.SmoothTensor ℝ (fun q => (β q).toContinuousMultilinearMap) →
    ∀ lift : Completion.Surface d.disk → Model 4 → Model 4 [⋀^Fin 2]→L[ℝ] ℝ,
    (∀ p, ContDiffOn ℝ ∞ (lift p)
      (uniformizingSource S.completion n (S.atlas.charts p).chart)) →
    (∀ p, let C := (S.atlas.charts p).chart
          ∀ z : OffAxisSource n C, ∀ v : Fin 2 → Model 4,
            lift p z.val v = β (coverPoint n C z) (fun j => coverTangent n C z (v j))) →
    (∀ q : P, 7 / 4 < actualAttachedTime d.disk q.val → β q = 0) →
    (∀ p, let C := (S.atlas.charts p).chart
          ∀ z ∈ uniformizingSource S.completion n C,
            7 / 4 < actualAttachedTime d.disk (uniformizingMap S.completion n C z) →
              lift p z = 0) →
    let α : SC01.PointForms (M := P) (𝓡 4) 2 :=
      fun q => Complex.ofRealCLM.compContinuousAlternatingMap (β q)
    let face := fun (f : Model 4 → P) (z : Model 4) =>
      (α (f z)).compContinuousLinearMap
        ((mfderiv (𝓡 4) (𝓡 4) f z).comp
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm.toContinuousLinearMap)
    ∃ (σ : X → P) (β' : InvariantForm T 2),
      (∀ r, g r ∉ D → (σ (inc r)).val = g r) ∧
      (∀ i, ∀ z ∈ T.domain i, T.projection i z ∉ range inc →
        β'.coefficient i z = 0 ∧ (derivForm β').coefficient i z = 0) ∧
      (∀ r, 7 / 4 < actualAttachedTime d.disk (g r) →
        ∀ i, ∀ z ∈ T.domain i, T.projection i z = inc r →
          β'.coefficient i z = 0 ∧ (derivForm β').coefficient i z = 0) ∧
      ∀ r, g r ∉ D → actualAttachedTime d.disk (g r) ≤ 7 / 4 →
        (σ (inc r)).val = g r ∧
        ∀ i, ∀ z : Model 4, z ∈ T.domain i → T.projection i z = inc r →
          let f : Model 4 → P := σ ∘ T.projection i
          ContMDiffAt (𝓡 4) (𝓡 4) ∞ f z ∧
          β'.coefficient i z = face f z ∧
          ∀ q : P, f z ∈ (chartAt (Model 4) q).source →
            let ψ := (chartAt (Model 4) q) ∘ f
            let b := SC01.nativeCoordinate (𝓡 4) 2 α q
            ContDiffAt ℝ ∞ ψ z ∧ ContDiffAt ℝ ∞ b (ψ z) ∧
            β'.coefficient i z = (b (ψ z)).compContinuousLinearMap (fderiv ℝ ψ z) ∧
            (derivForm β').coefficient i z =
              (extDeriv b (ψ z)).compContinuousLinearMap (fderiv ℝ ψ z) := filledReadingsKeepTheEntireRegularSection.{u}

end KnotHolonomy.ProofExecution20261113.OriginalFilledReadingsKeepTheEntireRegularSection
