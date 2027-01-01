import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21NativeTransportCoefficient
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21ModelDerivative
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21NativeTransportRegularity
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry PositiveWeightSupply
open KnotHolonomy.ContractRevision20261031.ActualNormalMeridianScalarLimit
open GG13CoverNative GG21EndCoverFrameChange GG21NativeTransportCoefficient GG21ModelDerivative
open GG21PhysicalCoefficient GG21ActualBoundaryForward GG21AdjointForward GG21EndBoundaryCurve GG17PhysicalConnection

theorem differentiableAt_of_realEnd {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (f : P→AdjointModel) (x : P)
    (hf : DifferentiableAt ℝ (fun y=>AdjointFiber.realEndInclusion SU2Model (f y)) x) :
    DifferentiableAt ℝ f x := by
  let L := AdjointFiber.realEndInclusion SU2Model
  have hi : Function.Injective L := by
    intro a b h
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro v
    exact congrArg (fun A : SU2Model →L[ℝ] SU2Model=>A v) h
  obtain ⟨g,hg⟩ := LinearMap.exists_leftInverse_of_injective L.toLinearMap (LinearMap.ker_eq_bot.mpr hi)
  have h := g.toContinuousLinearMap.differentiableAt.comp x hf
  have he : (fun y=>g.toContinuousLinearMap (L (f y)))=f := by
    funext y
    exact congrArg (fun A : AdjointModel →ₗ[ℝ] AdjointModel=>A (f y)) hg
  change DifferentiableAt ℝ (fun y=>g.toContinuousLinearMap (L (f y))) x at h
  rw [he] at h
  exact h

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)

theorem actualPhysicalCurve_smooth (p : Completion.Surface d) (gamma : ℝ→Model 4)
    (hoff : ∀s,gamma s ∈ OffAxisSource (G:=S.completion) nu (S.atlas.charts p).chart)
    (hg : ContDiff ℝ ∞ gamma) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    ContMDiff 𝓘(ℝ,ℝ) (𝓡 4) ∞ (physicalCurve S p gamma hoff) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  intro t
  let q0 := physicalCurve S p gamma hoff t
  have he : physicalCurve S p gamma hoff = coverBaseExtension S p q0 ∘ gamma := by
    funext s
    exact (coverBaseExtension_apply S p q0 ⟨gamma s,hoff s⟩).symm
  rw [he]
  exact (coverBaseExtension_smoothAt S p q0 ⟨gamma t,hoff t⟩).comp t hg.contDiffAt.contMDiffAt

theorem nativePhysicalTransport_differentiableAt (p : Completion.Surface d) (side : Bool)
    (anchor : physicalEndOpen S.completion side) (gamma : ℝ→Model 4)
    (hoff : ∀s,gamma s ∈ OffAxisSource (G:=S.completion) nu (S.atlas.charts p).chart)
    (hend : ∀s,(physicalCurve S p gamma hoff s).val ∈ actualEndOpen S.completion side)
    (hg : ContDiff ℝ ∞ gamma) (t0 : ℝ)
    (A : Fiber S.bundle (physicalCurve S p gamma hoff t0)) (t : ℝ) :
    DifferentiableAt ℝ (nativePhysicalTransport S p side anchor gamma hoff hend t0 A) t := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  let beta := originalBoundaryCurve S side anchor (physicalCurve S p gamma hoff)
  let A0 := originalAdjointEndFrame S.bundle side (physicalCurve S p gamma hoff t0) (hend t0) A
  let M := fun s=>originalBoundaryAdjointCurve S side beta t0 A0 s
  let Kc := fun s=>endToCoverReal S p side ⟨gamma s,hoff s⟩ (hend s)
  have hK : ContDiffAt ℝ ∞ Kc t := endToCoverReal_curve_smoothAt S p side gamma hoff hend t hg.contDiffAt
  have hi := endToCoverReal_invertible S p side ⟨gamma t,hoff t⟩ (hend t)
  change (Kc t).IsInvertible at hi
  have hinv : ContDiffAt ℝ ∞ (fun L : SU2Model →L[ℝ] SU2Model=>L.inverse) (Kc t) :=
    hi.contDiffAt_map_inverse
  have hKi : ContDiffAt ℝ ∞ (fun s=>(Kc s).inverse) t := by
    simpa only [Function.comp_def] using hinv.comp t hK
  have hb := originalBoundaryCurve_smooth S side anchor (physicalCurve S p gamma hoff) hend
    (actualPhysicalCurve_smooth S p gamma hoff hg)
  have hm : DifferentiableAt ℝ (fun s=>AdjointFiber.realEndInclusion SU2Model (M s)) t :=
    givenRealEnd_differentiableAt _ (actualBoundaryCurveScalarIntegrand_continuous S side beta hb) t0 A0 t
  have hprod := (hK.differentiableAt (by simp)).clm_comp
    (hm.clm_comp (hKi.differentiableAt (by simp)))
  have he : (fun s=>AdjointFiber.realEndInclusion SU2Model
      (nativePhysicalTransport S p side anchor gamma hoff hend t0 A s)) =
      fun s=>(Kc s).comp ((AdjointFiber.realEndInclusion SU2Model (M s)).comp (Kc s).inverse) := by
    funext s
    rw [nativePhysicalTransport_coefficient]
    apply ContinuousLinearMap.ext
    intro v
    let Q := endToCoverFrame S p side ⟨gamma s,hoff s⟩ (hend s)
    have hiS := endToCoverReal_invertible S p side ⟨gamma s,hoff s⟩ (hend s)
    have hv : (Kc s).inverse v=Q.symm v := by
      apply Q.injective
      change Kc s ((Kc s).inverse v)=Q (Q.symm v)
      rw [hiS.self_apply_inverse]
      exact (Q.apply_symm_apply v).symm
    change Q ((AdjointFiber.toEnd SU2Model (M s)) (Q.symm v)) =
      Kc s ((AdjointFiber.realEndInclusion SU2Model (M s)) ((Kc s).inverse v))
    rw [hv]
    rfl
  apply differentiableAt_of_realEnd
  rw [he]
  exact hprod
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21NativeTransportRegularity
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21NativeTransportRegularity.nativePhysicalTransport_differentiableAt
