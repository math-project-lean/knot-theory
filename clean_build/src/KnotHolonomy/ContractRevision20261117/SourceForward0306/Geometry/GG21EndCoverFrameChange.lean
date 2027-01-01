import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21PhysicalCoefficient
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG17PhysicalConnection
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21EndCoverFrameChange
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry PositiveWeightSupply
open GG13CoverLift GG13CoverNative GG13EndFrameTests GG21EndFrame GG21PhysicalCoefficient GG17PhysicalConnection
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)

def endToCoverFrame (p : Completion.Surface d) (side : Bool)
    (z : OffAxisSource (G:=S.completion) nu (S.atlas.charts p).chart)
    (hend : (coverPoint nu (S.atlas.charts p).chart z).val ∈ actualEndOpen S.completion side) :
    SU2Model ≃ₗᵢ[ℂ] SU2Model :=
  (originalEndFrame S.bundle side (coverPoint nu (S.atlas.charts p).chart z) hend).symm.trans
    ((S.atlas.charts p).unitaryFrame z)

def endToCoverReal (p : Completion.Surface d) (side : Bool)
    (z : OffAxisSource (G:=S.completion) nu (S.atlas.charts p).chart)
    (hend : (coverPoint nu (S.atlas.charts p).chart z).val ∈ actualEndOpen S.completion side) :
    SU2Model →L[ℝ] SU2Model :=
  (endToCoverFrame S p side z hend).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ

theorem endToCoverReal_invertible (p : Completion.Surface d) (side : Bool)
    (z : OffAxisSource (G:=S.completion) nu (S.atlas.charts p).chart)
    (hend : (coverPoint nu (S.atlas.charts p).chart z).val ∈ actualEndOpen S.completion side) :
    (endToCoverReal S p side z hend).IsInvertible := by
  apply ContinuousLinearMap.IsInvertible.of_inverse (g:=
    (endToCoverFrame S p side z hend).symm.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ)
  · apply ContinuousLinearMap.ext; intro v
    exact (endToCoverFrame S p side z hend).apply_symm_apply v
  · apply ContinuousLinearMap.ext; intro v
    exact (endToCoverFrame S p side z hend).symm_apply_apply v

/-- Reconstruct the actual rank-two frame change from original smooth test
sections with constant END coefficient germs. No frame regularity premise. -/
theorem endToCoverReal_curve_smoothAt (p : Completion.Surface d) (side : Bool)
    (gamma : ℝ→Model 4)
    (hoff : ∀s,gamma s ∈ OffAxisSource (G:=S.completion) nu (S.atlas.charts p).chart)
    (hend : ∀s,(physicalCurve S p gamma hoff s).val ∈ actualEndOpen S.completion side)
    (t : ℝ) (hg : ContDiffAt ℝ ∞ gamma t) :
    ContDiffAt ℝ ∞ (fun s=>endToCoverReal S p side ⟨gamma s,hoff s⟩ (hend s)) t := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  let q0 := physicalCurve S p gamma hoff t
  have hq : ContinuousAt (physicalCurve S p gamma hoff) t := by
    have he : physicalCurve S p gamma hoff = coverBaseExtension S p q0 ∘ gamma := by
      funext s
      exact (coverBaseExtension_apply S p q0 ⟨gamma s,hoff s⟩).symm
    rw [he]
    have hb : ContinuousAt (coverBaseExtension S p q0) (gamma t) :=
      (coverBaseExtension_smoothAt S p q0 ⟨gamma t,hoff t⟩).continuousAt
    exact hb.comp hg.continuousAt
  have hs (i : FrameIndex) := actual_globalEndFrameConstant S side q0 (hend t) (frameBasis i)
  choose ss hss hval using hs
  let c := fun s i=>actualFrameCoefficient S p (ss i) (gamma s)
  let C := fun s=>frameColumns (c s)
  let Kc := fun s=>endToCoverReal S p side ⟨gamma s,hoff s⟩ (hend s)
  have hC : ContDiffAt ℝ ∞ C t := frameColumns_smoothAt c t (fun i=>
    (actualFrameCoefficient_smoothAt S p (ss i) (hss i) ⟨gamma t,hoff t⟩).comp t hg)
  have hall : ∀ᶠ q in 𝓝 q0,∀i,ASDReference.endCoefficient S.bundle side q (ss i q)=frameBasis i :=
    Filter.eventually_all.mpr hval
  have hnear := hq.eventually hall
  have heq : Kc =ᶠ[𝓝 t] C := by
    filter_upwards [hnear] with s hs
    have hv (i : FrameIndex) : Kc s (frameBasis i)=c s i := by
      change (S.atlas.charts p).unitaryFrame ⟨gamma s,hoff s⟩
        ((originalEndFrame S.bundle side (physicalCurve S p gamma hoff s) (hend s)).symm (frameBasis i)) =
        actualFrameCoefficient S p (ss i) (gamma s)
      rw [actualFrameCoefficient_readback S p (ss i) ⟨gamma s,hoff s⟩]
      congr 1
      apply (originalEndFrame S.bundle side (physicalCurve S p gamma hoff s) (hend s)).injective
      rw [LinearIsometryEquiv.apply_symm_apply,originalEndFrame_apply]
      exact (hs i).symm
    calc Kc s = frameColumns (fun i=>Kc s (frameBasis i)) := by
           simpa only [frameColumns_basis,ContinuousLinearMap.comp_id] using
             frameColumns_map (Kc s) (fun i=>frameBasis i)
         _ = C s := by congr 1; exact funext hv
  exact hC.congr_of_eventuallyEq heq
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21EndCoverFrameChange
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21EndCoverFrameChange.endToCoverReal_curve_smoothAt
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21EndCoverFrameChange.endToCoverReal_invertible
