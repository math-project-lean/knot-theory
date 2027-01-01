import KnotHolonomy.ContractRevision20261109.SourceCapIntegralClamp001

/-! Actual normalized B-minus-A Gauss maps for both signed raw offsets
of the SAME clamped SOURCE loops. Both maps and nonvanishing are produced
from original geometry before invoking the original all-loop pairing Input. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Set
namespace KnotHolonomy.ContractRevision20261109.SourceCapSignedRawGauss001
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.Handoff20261011 TargetLinkingGaussMap TargetSeifertPairing TargetPushOffSeparation
open KnotHolonomy.ContractRevision20261024.SourcePairingContract
open KnotHolonomy.ProofContracts20261013.Classical
open SourceEndpointContracts SourceActualCapNormalCharts SourceCapInteriorMembrane
open SourceCapRawOffsetRibbon SourceCapRawComparisonParameters SourceCapIntegralClamp001

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

theorem capSignedRawGaussDifference_ne_zero {p q : CapSurface x}
    (γ : Path p p) (η : Path q q) (positive : Bool) (z : Torus) :
    sourceLoopGaussDifference x.m (capRawPositive x) (capInteriorLoop x d γ)
      (capInteriorLoop x d η) (capRawSignedStep x d positive) z≠0 := by
  intro hzero
  have heq:=r3ToE3_injective (sub_eq_zero.mp hzero)
  have hn:=rawNormalOffset_small_not_mem x.m (capRawPositive x)
    (capRawSignedStep x d positive)
    (by simpa only [Real.norm_eq_abs,capRawSeparationWidth] using
      (capRawSignedStep_bound x d positive).trans_lt (capRawComparisonRadius_lt_separation x d))
    (capRawSignedStep_ne_zero x d positive) (closedLoopMap (capInteriorLoop x d γ) z.1)
  apply hn
  exact heq ▸ (closedLoopMap (capInteriorLoop x d η) z.2).property

def capSignedRawGaussMap {p q : CapSurface x}
    (γ : Path p p) (η : Path q q) (positive : Bool) : C(Torus,Sphere2) :=
  normalizeToSphere2
    (sourceLoopGaussDifference x.m (capRawPositive x) (capInteriorLoop x d γ)
      (capInteriorLoop x d η) (capRawSignedStep x d positive))
    (sourceLoopGaussDifference_continuous x.m (capRawPositive x) (capInteriorLoop x d γ)
      (capInteriorLoop x d η) (capRawSignedStep x d positive))
    (capSignedRawGaussDifference_ne_zero x d γ η positive)

theorem capSignedRawGaussMap_spec {p q : CapSurface x}
    (γ : Path p p) (η : Path q q) (positive : Bool) (z : Torus) :
    (capSignedRawGaussMap x d γ η positive z:E3)=
      ‖sourceLoopGaussDifference x.m (capRawPositive x) (capInteriorLoop x d γ)
        (capInteriorLoop x d η) (capRawSignedStep x d positive) z‖⁻¹ •
      sourceLoopGaussDifference x.m (capRawPositive x) (capInteriorLoop x d γ)
        (capInteriorLoop x d η) (capRawSignedStep x d positive) z := rfl

theorem capSignedRawGaussMap_positive {p q : CapSurface x}
    (γ : Path p p) (η : Path q q) :
    capSignedRawGaussMap x d γ η true=
      actualSourcePositiveLoopGaussMap x.m (capRawPositive x) (capInteriorLoop x d γ)
        (capInteriorLoop x d η) (capRawComparisonStep x d)
        (capRawComparisonStep_mem_separation x d) := rfl

theorem capSignedRawGaussMap_negative_spec {p q : CapSurface x}
    (γ : Path p p) (η : Path q q) :
    IsActualLoopGaussMap x.m (capRawPositive x) (capInteriorLoop x d γ)
      (capInteriorLoop x d η) (capRawComparisonStep x d)
      (capSignedRawGaussMap x d γ η false) := fun _=>rfl

#print axioms capSignedRawGaussMap
end KnotHolonomy.ContractRevision20261109.SourceCapSignedRawGauss001
