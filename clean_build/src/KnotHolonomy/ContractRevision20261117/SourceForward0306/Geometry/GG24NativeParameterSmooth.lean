import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG24NativeFrameODE
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG24
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry PositiveWeightSupply
open GG13CoverLift GG13CoverNative GG13EndFrameTests GG21EndFrame GG21PhysicalCoefficient GG17PhysicalConnection
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)

open GG21EndCoverFrameChange
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

def actualNativeParameterPoint (p : Completion.Surface d) (gamma : P→Model 4)
    (hoff : ∀s,gamma s ∈ OffAxisSource (G:=S.completion) nu (S.atlas.charts p).chart)
    (t : P) : ASDGeometry.Complement S.completion := coverPoint nu (S.atlas.charts p).chart ⟨gamma t,hoff t⟩

theorem endToCoverReal_parameter_smoothAt (p : Completion.Surface d) (side : Bool)
    (gamma : P→Model 4)
    (hoff : ∀s,gamma s ∈ OffAxisSource (G:=S.completion) nu (S.atlas.charts p).chart)
    (hend : ∀s,(actualNativeParameterPoint S p gamma hoff s).val ∈ actualEndOpen S.completion side)
    (t : P) (hg : ContDiffAt ℝ ∞ gamma t) :
    ContDiffAt ℝ ∞ (fun s=>endToCoverReal S p side ⟨gamma s,hoff s⟩ (hend s)) t := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  let q0 := actualNativeParameterPoint S p gamma hoff t
  have hq : ContinuousAt (actualNativeParameterPoint S p gamma hoff) t := by
    have he : actualNativeParameterPoint S p gamma hoff = coverBaseExtension S p q0 ∘ gamma := by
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
        ((originalEndFrame S.bundle side (actualNativeParameterPoint S p gamma hoff s) (hend s)).symm (frameBasis i)) =
        actualFrameCoefficient S p (ss i) (gamma s)
      rw [actualFrameCoefficient_readback S p (ss i) ⟨gamma s,hoff s⟩]
      congr 1
      apply (originalEndFrame S.bundle side (actualNativeParameterPoint S p gamma hoff s) (hend s)).injective
      rw [LinearIsometryEquiv.apply_symm_apply,originalEndFrame_apply]
      exact (hs i).symm
    calc Kc s = frameColumns (fun i=>Kc s (frameBasis i)) := by
           simpa only [frameColumns_basis,ContinuousLinearMap.comp_id] using
             frameColumns_map (Kc s) (fun i=>frameBasis i)
         _ = C s := by congr 1; exact funext hv
  exact hC.congr_of_eventuallyEq heq
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG24
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG24.endToCoverReal_parameter_smoothAt
