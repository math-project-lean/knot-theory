import Registry809Chart
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG06.Rescue809
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapGluing001 SourceOpenCollarGluing
open GG01 GG25Canonical

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
universe u
variable (S : ASDSetup.Raw.{u} d.disk n x.omega) (p : Completion.Surface d.disk)
open GG02
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) := originalNativeFilledAttachmentTopology x d S.completion
set_option quotPrecheck false
local notation "C" => (S.atlas.charts p).chart
local notation "F" => uniformizingMap S.completion n C

open SourceNormalDeckAlgebra
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Registry809



theorem registry809_axis (b r:retained949Domain x d n S p):
 (retained949Chart x d n hn S p b).projection r.val∈SourceActualTwoCapDivisor001.actualTwoCapDivisor x d S.completion ↔ r.val 2=0 ∧ r.val 3=0 :=by
 change native949Extend (retained949Map x d n S p) b r.val∈_ ↔ _
 rw [native949_extend_apply]
 exact retained809_original_axis x d n S p r

theorem registry809_regular_Xreg (b:retained949Domain x d n S p) (z:Model 4)
 (hz:z∈(retained949Chart x d n hn S p b).domain)
 (reg:(retained949Chart x d n hn S p b).projection z∉SourceActualTwoCapDivisor001.actualTwoCapDivisor x d S.completion):
 let :=S.completion.ambientCharts
 let :=S.completion.ambientManifold
 ∃P:PartialDiffeomorph (𝓡 4) (𝓡 4) (Model 4) (SourceActualTwoCapComplement.ActualTwoCapComplement x d S.completion) ∞,
 z∈P.source ∧ ∀t∈P.source,t∈(retained949Chart x d n hn S p b).domain→
 (P t).val=(retained949Chart x d n hn S p b).projection t:=by
 let :=S.completion.ambientCharts
 let :=S.completion.ambientManifold
 have eqz:(retained949Chart x d n hn S p b).projection z=retained949Map x d n S p ⟨z,hz⟩:=native949_extend_apply _ b ⟨z,hz⟩
 obtain ⟨P,hp,law⟩:=GG02.RetainedRepair809.retained949_singular_regular_Xreg x d n S hn p z hz (eqz ▸ reg)
 refine ⟨P,hp,?_⟩
 intro t ht hd
 exact (law t ht hd).trans (native949_extend_apply _ b ⟨t,hd⟩).symm
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG06.Rescue809
