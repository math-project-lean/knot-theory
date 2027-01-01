import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG24NativeFrameCurve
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
open GG13 GG20 GG22 GG17PhysicalConnection GG21PhysicalODEReadback GG21NativeTransportRegularity
open GG21NativeTransportCoefficient GG21EndCoverFrameChange GG21AdjointConjugation
open GG21WithinEndpoint GG21EndBoundaryCurve
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (hPositive : PositiveNormalConvention S)
  (anchor : Circle) (D20 : GG20Data x d S anchor)
  (p : Completion.Surface d.disk) (gamma : ℝ→Model 4)
  (hoff : ∀s,gamma s ∈ OffAxisSource (G:=S.completion) n (S.atlas.charts p).chart)
  (hend : ∀s,(physicalCurve S p gamma hoff s).val ∈ actualEndOpen S.completion true)
  (L : ℝ→ActualBoundaryCover x d n)
  (hproj : ∀s,actualBoundaryCoverProjection x d n (L s)=
    actualPhysicalEndProjection S.completion true ⟨physicalCurve S p gamma hoff s,hend s⟩)
include hPositive D20

theorem actualNativeFrameCurve_differentiableAt (hL : Continuous L) (hg : ContDiff ℝ ∞ gamma)
    (v : GG26CanonicalFibre.V S hS hAb anchor) (t : ℝ) :
    DifferentiableAt ℝ (actualNativeFrameCurve x d S hS hAb anchor p gamma hoff hend L hproj v) t := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  let a0 := originalAnchor S hS hAb anchor (GG21Production.radius S anchor) (GG21Production.radius_pos S anchor)
  let beta := originalBoundaryCurve S true a0 (physicalCurve S p gamma hoff)
  let A0 := actualCanonicalInitialCoefficient x d S hS hAb anchor v
  let M := fun s=>actualChosenCoverModelFrame x d S hAb (L s) A0
  let Kc := fun s=>endToCoverReal S p true ⟨gamma s,hoff s⟩ (hend s)
  have hK : ContDiffAt ℝ ∞ Kc t := endToCoverReal_curve_smoothAt S p true gamma hoff hend t hg.contDiffAt
  have hi := endToCoverReal_invertible S p true ⟨gamma t,hoff t⟩ (hend t)
  change (Kc t).IsInvertible at hi
  have hinv : ContDiffAt ℝ ∞ (fun J : SU2Model →L[ℝ] SU2Model=>J.inverse) (Kc t) := hi.contDiffAt_map_inverse
  have hKi : ContDiffAt ℝ ∞ (fun s=>(Kc s).inverse) t := by
    simpa only [Function.comp_def] using hinv.comp t hK
  have hb := originalBoundaryCurve_smooth S true a0 (physicalCurve S p gamma hoff) hend
    (actualPhysicalCurve_smooth S p gamma hoff hg)
  have hpr : (fun s=>actualBoundaryCoverProjection x d n (L s))=beta := by
    funext s
    exact (hproj s).trans (actualPhysicalProjection_originalBoundary S.completion true a0
      ⟨physicalCurve S p gamma hoff s,hend s⟩)
  have hbase : ContMDiffAt 𝓘(ℝ,ℝ) (𝓡 3) ∞
      (fun s=>actualBoundaryCoverProjection x d n (L s)) t := by
    rw [hpr]
    exact hb t
  have hM : DifferentiableAt ℝ M t :=
    (actualChosenCoverModelFrame_comp_smoothAt x d S hS hAb hPositive anchor D20 L t hL.continuousAt hbase A0).differentiableAt (by simp)
  have hm : DifferentiableAt ℝ (fun s=>AdjointFiber.realEndInclusion SU2Model (M s)) t :=
    (AdjointFiber.realEndInclusion SU2Model).differentiableAt.comp t hM
  have hprod := (hK.differentiableAt (by simp)).clm_comp
    (hm.clm_comp (hKi.differentiableAt (by simp)))
  have he : (fun s=>AdjointFiber.realEndInclusion SU2Model
      (actualNativeFrameCurve x d S hS hAb anchor p gamma hoff hend L hproj v s)) =
      fun s=>(Kc s).comp ((AdjointFiber.realEndInclusion SU2Model (M s)).comp (Kc s).inverse) := by
    funext s
    rw [actualNativeFrameCurve_coefficient]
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
  apply differentiableAt_of_realEnd
  rw [he]
  exact hprod

theorem actualNativeFrameCurve_hasDerivAt (hL : Continuous L) (hg : ContDiff ℝ ∞ gamma)
    (v : GG26CanonicalFibre.V S hS hAb anchor) (t : ℝ)
    (ht : 1 < actualAttachedTime d.disk (physicalCurve S p gamma hoff t).val) :
    HasDerivAt (actualNativeFrameCurve x d S hS hAb anchor p gamma hoff hend L hproj v)
      (-(actualReferenceCoverCoefficients S hS p (gamma t) (deriv gamma t)
        (actualNativeFrameCurve x d S hS hAb anchor p gamma hoff hend L hproj v t))) t := by
  have hd := (actualNativeFrameCurve_differentiableAt x d S hS hAb hPositive anchor D20 p gamma hoff hend L hproj hL hg v t).hasDerivAt
  have hg' : HasDerivAt gamma (deriv gamma t) t := (hg.contDiffAt.differentiableAt (by simp)).hasDerivAt
  have he := nativeODE_of_originalMetricParallel S hS p gamma hoff
    (actualNativeFrameCurve x d S hS hAb anchor p gamma hoff hend L hproj v) t _ _ hg' hd
    (actualNativeFrameCurve_originalParallel x d S hS hAb hPositive anchor D20 p gamma hoff hend L hproj hL hg v t ht)
  rw [he] at hd
  exact hd
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG24
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG24.actualNativeFrameCurve_hasDerivAt
