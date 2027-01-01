import Positive985Inverse
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Reentry985
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapGluing001 SourceOpenCollarGluing
open SourceActualTwoCapShrunkCover
open GG01 GG25Canonical GG02

open GG06.Rescue809 GG02.Reentry981 GG02.Reentry982 GG02.Reentry983 GG02.Reentry984
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Registry809
open KnotHolonomy.ContractRevision20261029.ActualNormalChartThomIntegral
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
variable (S : ASDSetup.Raw.{u} d.disk n x.omega)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  originalNativeFilledAttachmentTopology x d S.completion
theorem registered985_both_positive_partial (hn:0<n) (p q:Completion.Surface d.disk)
    (bp:retained949Domain x d n S p) (bq:retained949Domain x d n S q)
    (z:retained949Domain x d n S p) (w:retained949Domain x d n S q)
    (same:(retained949Chart x d n hn S p bp).projection z.val =
      (retained949Chart x d n hn S q bq).projection w.val) :
    let ga:=retained950NativeGauge (retained984Weight x d n S p z.val)
    let gb:=retained950NativeGauge (retained984Weight x d n S q w.val)
    ∃P:OpenPartialHomeomorph (Model 4) (Model 4),
      ga z.val∈P.source ∧ P (ga z.val)=gb w.val ∧
      ContDiffOn ℝ ∞ P P.source ∧ ContDiffOn ℝ ∞ P.symm P.target ∧
      (∀u∈P.source,0<(fderiv ℝ P u).det) ∧
      (∀u∈P.target,0<(fderiv ℝ P.symm u).det) ∧
      (∀u∈P.source,ga.symm u∈retained949Domain x d n S p) ∧
      (∀u∈P.target,gb.symm u∈retained949Domain x d n S q) ∧
      ∀u∈P.source,(retained949Chart x d n hn S q bq).projection (gb.symm (P u))=
        (retained949Chart x d n hn S p bp).projection (ga.symm u) := by
  obtain ⟨P,mem,value,fw,bw,pos,src,tar,proj⟩ := registered985_positive_partial x d n S hn p q bp bq z w same
  exact ⟨P,mem,value,fw,bw,pos,positive985_inverse P fw bw pos,src,tar,proj⟩
#print axioms registered985_both_positive_partial
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Reentry985
