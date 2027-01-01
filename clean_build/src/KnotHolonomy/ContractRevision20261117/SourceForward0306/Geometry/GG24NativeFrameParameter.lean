import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG24NativeParameterSmooth
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold InnerProductSpace
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG24
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint EndpointIndexContracts
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109.SourceEndpointContracts
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry PositiveWeightSupply
open GG20 GG22 GG17PhysicalConnection GG21PhysicalODEReadback GG21NativeTransportRegularity
open GG21NativeTransportCoefficient GG21EndCoverFrameChange GG21AdjointConjugation
open GG13CoverLift GG13CoverNative GG21WithinEndpoint GG21EndBoundaryCurve
universe u
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (hPositive : PositiveNormalConvention S)
  (anchor : Circle) (D20 : GG20Data x d S anchor)
  (p : Completion.Surface d.disk) (gamma : P→Model 4)
  (hoff : ∀s,gamma s ∈ OffAxisSource (G:=S.completion) n (S.atlas.charts p).chart)
  (hend : ∀s,(actualNativeParameterPoint S p gamma hoff s).val ∈ actualEndOpen S.completion true)
  (L : P→ActualBoundaryCover x d n)
  (hproj : ∀s,actualBoundaryCoverProjection x d n (L s)=
    actualPhysicalEndProjection S.completion true ⟨actualNativeParameterPoint S p gamma hoff s,hend s⟩)

def actualNativeParameterLift (s : P) : ActualPulledEndCover x d S :=
  ⟨(L s,⟨actualNativeParameterPoint S p gamma hoff s,hend s⟩),hproj s⟩

def actualNativeFrameParameter (v : GG26CanonicalFibre.V S hS hAb anchor) (s : P) : AdjointModel :=
  (S.atlas.charts p).fiberIsometry ⟨gamma s,hoff s⟩
    (actualCanonicalPhysicalFrame x d S hS hAb anchor
      (actualNativeParameterLift x d S p gamma hoff hend L hproj s) v)

theorem contDiffAt_of_actualRealEnd {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (f : P→AdjointModel) (x : P)
    (hf : ContDiffAt ℝ ∞ (fun y=>AdjointFiber.realEndInclusion SU2Model (f y)) x) :
    ContDiffAt ℝ ∞ f x := by
  let L := AdjointFiber.realEndInclusion SU2Model
  have hi : Function.Injective L := by
    intro a b h
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro v
    exact congrArg (fun A : SU2Model →L[ℝ] SU2Model=>A v) h
  obtain ⟨g,hg⟩ := LinearMap.exists_leftInverse_of_injective L.toLinearMap (LinearMap.ker_eq_bot.mpr hi)
  have h := g.toContinuousLinearMap.contDiff.contDiffAt.comp x hf
  have he : (fun y=>g.toContinuousLinearMap (L (f y)))=f := by
    funext y
    exact congrArg (fun A : AdjointModel →ₗ[ℝ] AdjointModel=>A (f y)) hg
  change ContDiffAt ℝ ∞ (fun y=>g.toContinuousLinearMap (L (f y))) x at h
  rw [he] at h
  exact h

theorem actualNativeFrameParameter_coefficient (v : GG26CanonicalFibre.V S hS hAb anchor) (s : P) :
    actualNativeFrameParameter x d S hS hAb anchor p gamma hoff hend L hproj v s=
      unitaryConjugate (endToCoverFrame S p true ⟨gamma s,hoff s⟩ (hend s))
        (actualChosenCoverModelFrame x d S hAb (L s)
          (actualCanonicalInitialCoefficient x d S hS hAb anchor v)) := by
  unfold actualNativeFrameParameter
  rw [end_cover_coefficient S p true ⟨gamma s,hoff s⟩ (hend s)]
  exact congrArg (unitaryConjugate (endToCoverFrame S p true ⟨gamma s,hoff s⟩ (hend s)))
    (actualCanonicalPhysicalFrame_coefficient x d S hS hAb anchor
      (actualNativeParameterLift x d S p gamma hoff hend L hproj s) v)

include hPositive D20 in
theorem actualNativeFrameParameter_smoothAt (hL : Continuous L) (hg : ContDiff ℝ ∞ gamma)
    (v : GG26CanonicalFibre.V S hS hAb anchor) (t : P) :
    ContDiffAt ℝ ∞ (actualNativeFrameParameter x d S hS hAb anchor p gamma hoff hend L hproj v) t := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  let a0 := originalAnchor S hS hAb anchor (GG21Production.radius S anchor) (GG21Production.radius_pos S anchor)
  let beta := endBoundary S.completion true a0 ∘ actualNativeParameterPoint S p gamma hoff
  let A0 := actualCanonicalInitialCoefficient x d S hS hAb anchor v
  let M := fun s=>actualChosenCoverModelFrame x d S hAb (L s) A0
  let Kc := fun s=>endToCoverReal S p true ⟨gamma s,hoff s⟩ (hend s)
  have hK : ContDiffAt ℝ ∞ Kc t := endToCoverReal_parameter_smoothAt S p true gamma hoff hend t hg.contDiffAt
  have hi := endToCoverReal_invertible S p true ⟨gamma t,hoff t⟩ (hend t)
  change (Kc t).IsInvertible at hi
  have hinv : ContDiffAt ℝ ∞ (fun J : SU2Model →L[ℝ] SU2Model=>J.inverse) (Kc t) := hi.contDiffAt_map_inverse
  have hKi : ContDiffAt ℝ ∞ (fun s=>(Kc s).inverse) t := by
    simpa only [Function.comp_def] using hinv.comp t hK
  have hq : ContMDiffAt 𝓘(ℝ,P) (𝓡 4) ∞ (actualNativeParameterPoint S p gamma hoff) t := by
    let q0 := actualNativeParameterPoint S p gamma hoff t
    have he : actualNativeParameterPoint S p gamma hoff = coverBaseExtension S p q0 ∘ gamma := by
      funext s
      exact (coverBaseExtension_apply S p q0 ⟨gamma s,hoff s⟩).symm
    rw [he]
    exact (coverBaseExtension_smoothAt S p q0 ⟨gamma t,hoff t⟩).comp t hg.contDiffAt.contMDiffAt
  have hb : ContMDiffAt 𝓘(ℝ,P) (𝓡 3) ∞ beta t :=
    (endBoundary_contMDiffAt S.completion true a0 (actualNativeParameterPoint S p gamma hoff t) (hend t)).comp t hq
  have hpr : (fun s=>actualBoundaryCoverProjection x d n (L s))=beta := by
    funext s
    exact (hproj s).trans (actualPhysicalProjection_originalBoundary S.completion true a0
      ⟨actualNativeParameterPoint S p gamma hoff s,hend s⟩)
  have hbase : ContMDiffAt 𝓘(ℝ,P) (𝓡 3) ∞
      (fun s=>actualBoundaryCoverProjection x d n (L s)) t := by
    rw [hpr]
    exact hb
  have hM : ContDiffAt ℝ ∞ M t :=
    (actualChosenCoverModelFrame_comp_smoothAt x d S hS hAb hPositive anchor D20 L t hL.continuousAt hbase A0)
  have hm : ContDiffAt ℝ ∞ (fun s=>AdjointFiber.realEndInclusion SU2Model (M s)) t :=
    (AdjointFiber.realEndInclusion SU2Model).contDiff.contDiffAt.comp t hM
  have hprod := hK.clm_comp (hm.clm_comp hKi)
  have he : (fun s=>AdjointFiber.realEndInclusion SU2Model
      (actualNativeFrameParameter x d S hS hAb anchor p gamma hoff hend L hproj v s)) =
      fun s=>(Kc s).comp ((AdjointFiber.realEndInclusion SU2Model (M s)).comp (Kc s).inverse) := by
    funext s
    rw [actualNativeFrameParameter_coefficient]
    apply ContinuousLinearMap.ext
    intro w
    let Q := endToCoverFrame S p true ⟨gamma s,hoff s⟩ (hend s)
    have hiS := endToCoverReal_invertible S p true ⟨gamma s,hoff s⟩ (hend s)
    have hw : (Kc s).inverse w=Q.symm w := by
      apply Q.injective
      change Kc s ((Kc s).inverse w)=Q (Q.symm w)
      rw [hiS.self_apply_inverse]
      exact (Q.apply_symm_apply w).symm
    change Q ((AdjointFiber.toEnd SU2Model (M s)) (Q.symm w)) =
      Kc s ((AdjointFiber.realEndInclusion SU2Model (M s)) ((Kc s).inverse w))
    rw [hw]
    rfl
  apply contDiffAt_of_actualRealEnd
  rw [he]
  exact hprod

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG24
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG24.actualNativeFrameParameter_smoothAt
