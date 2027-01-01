import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21EndAlong
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG26EndFrameLie
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG27
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry PositiveWeightSupply
open NativeCovariantCalculus GG21EndAdjoint GG21PhysicalCoefficient
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)

include hS in
/-- Local typed receiver for an actual boundary-frame producer. The hypothesis
is the BOUNDARY covariant equation, not the desired collar equation. The
physical pointmap is the original endBoundary and the coefficient is the
original S.reference via hS.ends. No deformation connection or rate is chosen. -/
theorem original_product_all_slots
    (side : Bool) (anchor : physicalEndOpen S.completion side)
    (T : Section S.bundle) (hT : SmoothSection S.bundle S.adjoint T)
    (q : ASDGeometry.Complement S.completion) (hq : q.val ∈ actualEndOpen S.completion side)
    (ht : 1<actualAttachedTime d q.val)
    (b : SU2Model → KnotHolonomy.Family.KnotComplement.Complement (endKnot (K:=K) side) → SU2Model) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    (∀v, ContMDiffAt (𝓡 3) 𝓘(ℝ,SU2Model) ∞ (b v) (endBoundary S.completion side anchor q)) →
    (∀v, nativeEndAdjointColumn S.bundle side T v =ᶠ[𝓝 q]
      (b v ∘ endBoundary S.completion side anchor)) →
    (∀ (w : TangentSpace (𝓡 3) (endBoundary S.completion side anchor q)) (v : SU2Model),
      let B := (S.boundary side).val (endBoundary S.completion side anchor q) w
      mvfderiv (𝓡 3) (b v) (endBoundary S.completion side anchor q) w +
        WithLp.toLp 2 (fun i=>∑j:Fin 2,B i j*b v (endBoundary S.completion side anchor q) j) -
        b (WithLp.toLp 2 (fun i=>∑j:Fin 2,B i j*v j)) (endBoundary S.completion side anchor q)=0) →
    ∀X : TangentSpace (𝓡 4) q, S.nativeAdjoint.val T q X=0 := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  intro hb hlocal hboundary X
  have hprojection := (endBoundary_contMDiffAt S.completion side anchor q hq).mdifferentiableAt (by simp)
  have hcol (v : SU2Model) : nativeEndAdjointValue S.bundle side q (S.nativeAdjoint.val T q X) v=0 := by
    have hD := originalEndAdjointConnection_column S hS side anchor T hT q hq ht X v
    dsimp only at hD
    have hd : mvfderiv (𝓡 4) (nativeEndAdjointColumn S.bundle side T v) q X =
        mvfderiv (𝓡 4) (b v ∘ endBoundary S.completion side anchor) q X := by
      unfold mvfderiv
      rw [(hlocal v).mfderiv_eq,(hlocal v).eq_of_nhds]
      rfl
    have hc := mvfderiv_comp_apply q ((hb v).mdifferentiableAt (by simp)) hprojection X
    rw [hd,hc] at hD
    have hv (a : SU2Model) : nativeEndAdjointValue S.bundle side q (T q) a =
        b a (endBoundary S.completion side anchor q) := (hlocal a).self_of_nhds
    simp only [hv] at hD
    exact hD.trans (hboundary (mfderiv (𝓡 4) (𝓡 3) (endBoundary S.completion side anchor) q X) v)
  apply (originalAdjointEndFrame S.bundle side q hq).injective
  rw [map_zero]
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro v
  change AdjointFiber.toEnd SU2Model (originalAdjointEndFrame S.bundle side q hq (S.nativeAdjoint.val T q X)) v=0
  rw [originalAdjointEndFrame_column]
  exact hcol v

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG27
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG27.original_product_all_slots
