import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG24LocalNativeODE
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

open GG13
include hPositive D20 in
theorem actualNativeFrameParameter_fderiv
    (v : GG26CanonicalFibre.V S hS hAb anchor) (t w : P)
    (hL : ContinuousAt L t) (hg : ContDiffAt ℝ ∞ gamma t)
    (ht : 1 < actualAttachedTime d.disk (actualNativeParameterPoint S p gamma hoff t).val) :
    fderiv ℝ (actualNativeFrameParameter x d S hS hAb anchor p gamma hoff hend L hproj v) t w =
      -(actualReferenceCoverCoefficients S hS p (gamma t) (fderiv ℝ gamma t w)
        (actualNativeFrameParameter x d S hS hAb anchor p gamma hoff hend L hproj v t)) := by
  let line : ℝ→P := fun r=>t+r • w
  have hl : HasDerivAt line w 0 := by
    have hd := (hasDerivAt_const (0:ℝ) t).add ((hasDerivAt_id (0:ℝ)).smul_const w)
    change HasDerivAt line (0+1 • w) 0 at hd
    simpa only [zero_add,one_smul] using hd
  have hl0 : line 0=t := by simp [line]
  have hls : ContDiffAt ℝ ∞ line 0 := contDiff_const.contDiffAt.add (contDiff_id.contDiffAt.smul contDiff_const.contDiffAt)
  have hgline : ContDiffAt ℝ ∞ (gamma ∘ line) 0 := by
    apply ContDiffAt.comp 0 _ hls
    simpa only [hl0] using hg
  have hLline : ContinuousAt (L ∘ line) 0 := by
    apply ContinuousAt.comp _ hls.continuousAt
    simpa only [hl0] using hL
  have hgamma : HasDerivAt (gamma ∘ line) (fderiv ℝ gamma t w) 0 := by
    have hh : HasFDerivAt gamma (fderiv ℝ gamma t) (line 0) := by
      rw [hl0]
      exact (hg.differentiableAt (by simp)).hasFDerivAt
    exact hh.comp_hasDerivAt 0 hl
  let G := actualNativeFrameParameter x d S hS hAb anchor p gamma hoff hend L hproj v
  have hsm := actualNativeFrameParameter_local_smoothAt x d S hS hAb hPositive anchor D20
    p gamma hoff hend L hproj v t hL hg
  have hG : HasDerivAt (G ∘ line) (fderiv ℝ G t w) 0 := by
    have hh : HasFDerivAt G (fderiv ℝ G t) (line 0) := by
      rw [hl0]
      exact (hsm.differentiableAt (by simp)).hasFDerivAt
    exact hh.comp_hasDerivAt 0 hl
  have he := actualNativeFrameCurve_local_hasDerivAt x d S hS hAb hPositive anchor D20 p
    (gamma ∘ line) (fun r=>hoff (line r)) (fun r=>hend (line r))
    (L ∘ line) (fun r=>hproj (line r)) v 0 hLline hgline (by simpa only [physicalCurve,actualNativeParameterPoint,Function.comp_def,hl0] using ht)
  have hd : deriv (gamma ∘ line) 0=fderiv ℝ gamma t w := hgamma.deriv
  rw [hd] at he
  change HasDerivAt (G ∘ line)
      (-(actualReferenceCoverCoefficients S hS p (gamma (line 0)) (fderiv ℝ gamma t w) (G (line 0)))) 0 at he
  rw [hl0] at he
  exact hG.unique he
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG24
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG24.actualNativeFrameParameter_fderiv
