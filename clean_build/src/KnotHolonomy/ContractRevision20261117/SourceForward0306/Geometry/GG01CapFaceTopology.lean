import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Metric
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapContractibleCharts SourceActualCapLocalNativeTube
open SourceCapBranchedCarrier SourceCapBranchedTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

/-- The induced topology of the literal actual cap/native graph; no smooth
seam is postulated. Inverse lift here is only the cap-face coordinate inverse. -/
def actualCapNativeFaceHomeomorph (n : ℕ) (p : CapSurface x) :
    CapFullChartDomain x d p ≃ₜ ActualCapNativeFace x d n p where
  toEquiv := actualCapNativeFaceEquiv x d n p
  continuous_toFun := ((capFullChartMap_continuous x d n p).prodMk continuous_id).subtype_mk _
  continuous_invFun := continuous_snd.comp continuous_subtype_val

def ActualPuncturedCapNativeFace (n : ℕ) (p : CapSurface x) :=
  {z : ActualCapNativeFace x d n p | z.val.1∉range (capBranchInclusion x d n)}

def actualPuncturedCapNativeFaceHomeomorph (n : ℕ) (p : CapSurface x) :
    {q : CapFullChartDomain x d p | q.2.val≠0} ≃ₜ ActualPuncturedCapNativeFace x d n p :=
  (actualCapNativeFaceHomeomorph x d n p).subtype (fun q =>
    (actualCapNativeFace_punctured_iff x d n p
      (actualCapNativeFaceEquiv x d n p q)).symm)

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01.actualCapNativeFaceHomeomorph
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01.actualPuncturedCapNativeFaceHomeomorph
