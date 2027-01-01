import ChartPulse
import KnotHolonomy.ContractRevision20261029.NativeNormalTopFormPullback
import ActualSix
import ReferenceCount

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000
set_option maxRecDepth 12000

open scoped BigOperators
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDSectors
open EndpointIndexContracts ASDNormalConventions ASDCharacteristicNumbers
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ContractRevision20261109.SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapGluing001
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.ContractRevision20261020 KnotHolonomy.ContractRevision20261029
open P030Original P026OriginalContext

namespace Knot036.Chart

universe u

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n (x.omega : ℝ)) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (pos : PositiveNormalConvention S) (anchor : Circle)
  (hn : 0 < n)

local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion

variable (Q : C0 x d n S hn anchor)
  (hR : ReductionEndCondition S.bundle S.normalReduction)
  (i : Q.D7.native.Chart) (z : E4)

theorem quarter_change (L : Frame4) :
    quarterCurvatureSix x d n S hS hAb pos anchor hn Q hR i z
        (fun j => L (EuclideanSpace.basisFun (Fin 4) ℝ j)) =
      LinearMap.det L.toLinearEquiv.toLinearMap *
        quarterCurvatureSix x d n S hS hAb pos anchor hn Q hR i z
          (EuclideanSpace.basisFun (Fin 4) ℝ) := by
  let e := GG28Construction.selectedCoordinates x d n S hS hAb anchor hn Q.D7 i
  let C := (P026Original.ofOriginal x d n S hS hAb pos anchor hn Q hR).D32.curvature i z
  let F : E4 [⋀^Fin 2]→L[ℝ] AdjointModel :=
    e.toContinuousLinearEquiv.toContinuousLinearMap.compContinuousAlternatingMap C
  let T : E4 [⋀^Fin 4]→L[ℝ] ℝ :=
    NativeCurvatureTraceFourForm.traceTwoTwoFourForm SU2Model F F
  have hF (v : Fin 2 → E4) : F v = e (C v) := rfl
  have hT (v : Fin 4 → E4) :
      quarterCurvatureSix x d n S hS hAb pos anchor hn Q hR i z v = T v := by
    change _ = (NativeCurvatureTraceFourForm.traceTwoTwoFourForm SU2Model F F) v
    rw [NativeCurvatureTraceFourForm.traceTwoTwoFourForm_eq_original_six]
    unfold quarterCurvatureSix
    apply Finset.sum_congr rfl
    intro j _
    simp only [hF, P044NativeKad.quarterPair_eq_inner x d n S hS hAb pos anchor hn Q hR i,
      NativeCurvatureTraceBounds.realTraceProduct_eq, e.inner_map_map]
    rfl
  rw [hT, hT]
  exact NativeNormalTopFormPullback.modelFourForm_linear_pullback T L.toContinuousLinearMap

#print axioms quarter_change

end Knot036.Chart

end
