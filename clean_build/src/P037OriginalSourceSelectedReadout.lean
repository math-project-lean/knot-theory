import P037OriginalSourceCopiedFields

/-! Literal readout of the SOURCE-only cap pullback through an actual GG07
selected arrow. The coefficient is the stored original family transition and
the tangent slots are the same actual native derivatives used by GG42. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
open Set Function Filter Topology
open scoped ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P037OriginalSourceSections
open Geometry.GG02.NormalizedFamily809 GG28Construction
open P026FullBundle P026FullFamilyGroupoid P026SelectedFamilyBundle
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
universe u v
variable {x : TargetSpectralPoint} {d : SourceWorkingDisk x} {n : ℕ}
  {S : ASDSetup.Raw.{u} d.disk n x.omega} {hn : 0<n}
local instance : TopologicalSpace
    (KnotHolonomy.ContractRevision20261110.SourceActualTwoCapGluing001.ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
variable (D7 : GG07Data x d n S hn) (D : Family x d n S hn D7.charts.beta)
  {I : Type v} {index : I → Normalized809Index x d n S}
  (s : SourceSection x d n S hn D7.charts.beta D I index)
  (i : Normalized809Index x d n S) (j : I) (a : D7.native.Arrow)
  (hs : D7.charts.finite.index (D7.native.sourceChart a)=i)
  (ht : D7.charts.finite.index (D7.native.targetChart a)=index j)
  (y : E4)

theorem selected_pullScalar :
    pullScalar s j (selectedArrow x d n S hn D7 a i (index j) hs ht) y =
    (selectedTransition x d n S hn D7 D a y).symm (s.scalar j (D7.native.arrow a y)) :=
  (congrArg (fun E : ModelMap => E.symm (s.scalar j (D7.native.arrow a y)))
    (congrFun (selectedTransition_eq x d n S hn D7 D a i (index j) hs ht) y)).symm

theorem selected_pullOne_slot (hy : y∈D7.native.arrowDomain a) (v : E4) :
    pullOne s j (selectedArrow x d n S hn D7 a i (index j) hs ht) y v =
    (selectedTransition x d n S hn D7 D a y).symm
      (s.one j (D7.native.arrow a y) (D7.native.derivative a y v)) := by
  have hc := congrFun (selectedTransition_eq x d n S hn D7 D a i (index j) hs ht) y
  have hd := GG29Construction.arrowDerivative_eq_fderiv D7.native a y hy
  exact (congrArg (fun E : ModelMap => E.symm
    (s.one j (D7.native.arrow a y) (fderiv ℝ (D7.native.arrow a) y v))) hc).symm.trans
      (congrArg (fun t => (selectedTransition x d n S hn D7 D a y).symm
        (s.one j (D7.native.arrow a y) t))
        (congrArg (fun L : E4 →L[ℝ] E4 => L v) hd.symm))

theorem selected_pullTwo_slots (hy : y∈D7.native.arrowDomain a) (v : Fin 2 → E4) :
    pullTwo s j (selectedArrow x d n S hn D7 a i (index j) hs ht) y v =
    (selectedTransition x d n S hn D7 D a y).symm
      (s.two j (D7.native.arrow a y) (fun k => D7.native.derivative a y (v k))) := by
  have hc := congrFun (selectedTransition_eq x d n S hn D7 D a i (index j) hs ht) y
  have hd := GG29Construction.arrowDerivative_eq_fderiv D7.native a y hy
  exact (congrArg (fun E : ModelMap => E.symm
    (s.two j (D7.native.arrow a y) (fun k => fderiv ℝ (D7.native.arrow a) y (v k)))) hc).symm.trans
      (congrArg (fun t => (selectedTransition x d n S hn D7 D a y).symm
        (s.two j (D7.native.arrow a y) t))
        (funext (fun k => congrArg (fun L : E4 →L[ℝ] E4 => L (v k)) hd.symm)))

#print axioms selected_pullScalar
#print axioms selected_pullOne_slot
#print axioms selected_pullTwo_slots
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037OriginalSourceSections
