import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG06NormalPowerOpen
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG06
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapGluing001 SourceOpenCollarGluing
open GG01 GG25Canonical GP02
attribute [local instance] quotientTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
universe u
variable (S : ASDSetup.Raw.{u} d.disk n x.omega) (p : Completion.Surface d.disk)
set_option quotPrecheck false
local notation "C" => (S.atlas.charts p).chart
local notation "F" => uniformizingMap S.completion n C
open GG13 GG17 GG13CoverNative
def originalSplitE4 : (axisPlane × E2) ≃L[ℝ] Model 4 := by
  let j : (axisPlane × E2) →ₗ[ℝ] Model 4 :=
    (axisPlane.subtype.comp (LinearMap.fst ℝ axisPlane E2)) +
      normalInclusion.toLinearMap.comp (LinearMap.snd ℝ axisPlane E2)
  let l : (axisPlane × E2) ≃ₗ[ℝ] Model 4 :=
    { j with
      invFun := fun z => (⟨z-normalInclusion (normalProjection z),by
        change normalProjection (_-_) = 0; rw [map_sub,original_normalProjection_inclusion,sub_self]⟩,normalProjection z)
      left_inv := by
        intro t; apply Prod.ext
        · apply Subtype.ext
          change axisBoxJoin t-normalInclusion (normalProjection (axisBoxJoin t)) = _
          rw [join_normproj]; exact add_sub_cancel_right _ _
        · exact join_normproj t
      right_inv := by intro z; exact sub_add_cancel _ _ }
  exact l.toContinuousLinearEquiv
include hn in
theorem originalUniformizing_open : IsOpenMap (normalUniformizingCoordinates n) := by
  let e := originalSplitE4.toHomeomorph
  let f := Prod.map (id : axisPlane → axisPlane) (coverMap n)
  have H : normalUniformizingCoordinates n = e ∘ f ∘ e.symm := by
    funext z
    obtain ⟨t,rfl⟩ := e.surjective z
    simp only [Function.comp_apply,e.symm_apply_apply]
    exact join_cov t
  rw [H]
  exact e.isOpenMap.comp (((IsOpenMap.id).prodMap (normalPower_open n hn)).comp e.symm.isOpenMap)
#print axioms originalUniformizing_open
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG06
