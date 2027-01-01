import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG22NativeAxisFilling
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG22
open KnotHolonomy.FullContracts20261013 FloerObjects KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapContractibleCharts SourceActualCapLocalNativeTube
open SourceCapBranchedCarrier SourceCapBranchedTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

/-- Every actual native normal-disk loop has this literal filling through
the original axis. No global avoidance assertion is an input. -/
def actualNativeNormalLoopFilling (n : ℕ) (p : CapSurface x)
    (u : capContractibleChart x d p)
    (gamma : C(Circle,ball (0:E2) (capLocalNativeRadius x d))) :
    ((actualAxisDiskMap x d n p u).comp gamma).Homotopy
      (ContinuousMap.const _ (capBranchInclusion x d n u.val)) where
  toFun tv := actualNativeAxisFilling x d n p u (tv.1,gamma tv.2)
  continuous_toFun := (actualNativeAxisFilling x d n p u).continuous.comp
    (continuous_fst.prodMk (gamma.continuous.comp continuous_snd))
  map_zero_left v := (actualNativeAxisFilling x d n p u).map_zero_left (gamma v)
  map_one_left v := (actualNativeAxisFilling x d n p u).map_one_left (gamma v)

theorem actualNativeNormalLoopFilling_projection (n : ℕ) (p : CapSurface x)
    (u : capContractibleChart x d p)
    (gamma : C(Circle,ball (0:E2) (capLocalNativeRadius x d)))
    (t : unitInterval) (v : Circle) :
    capBranchedProjection x d n (actualNativeNormalLoopFilling x d n p u gamma (t,v))=
      capLocalNativeTube x d p (capFullLocalProductCover x d n p
        (u,actualNormalDiskContraction (capLocalNativeRadius x d) t (gamma v))) :=
  actualNativeAxisFilling_projection x d n p u t (gamma v)

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG22
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG22.actualNativeNormalLoopFilling
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG22.actualNativeNormalLoopFilling_projection
