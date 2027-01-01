import P053N12CompactWeightOriginal
/-! The literal original same-Q compact weight. Its values are unchanged;
only the proof of native smoothness uses the stored equality Q.D7=B.D.
Compact lower, reciprocal and finite native jet bounds are consequences. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 160000
open Set Function Filter Topology
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043CompactWeight
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualTwoCapCompact001
open P037SameWitness GG39bOriginalNative Geometry.GG41Original

universe u
private def recastWeight {M : Type u} [TopologicalSpace M]
    (A B : NativeAtlasData M) (h : A=B) (v : NativePositiveWeights.BaseWeight B) :
    NativePositiveWeights.BaseWeight A where
  val := v.val
  pos := v.pos
  smooth := by
    cases h
    exact v.smooth

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0<n) [NeZero n]
  (hS : S.GeometryConditions) (anchor : Circle)
  (w : Paired x d n S hn anchor)
  {reducible : Bool→Prop} {delta : Bool→ℝ}
  (hphi : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
    S.bundle S.atlas reducible delta S.weight) (mu : Bool→ℝ)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : T2Space (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_t2Space x d S.completion

def pairedCompactWeight : NativePositiveWeights.BaseWeight w.Q.D7.native :=
  recastWeight w.Q.D7.native w.B.D.native
    (congrArg (fun D : GG07Data x d n S hn => D.native) w.chart_eq)
    (originalCompactWeight x d n S hn hS anchor w.B hphi mu)

theorem pairedCompactWeight_val (p : ActualTwoCapAttachment x d S.completion) :
    (pairedCompactWeight x d n S hn hS anchor w hphi mu).val p=
      (originalCompactWeight x d n S hn hS anchor w.B hphi mu).val p := rfl


#print axioms pairedCompactWeight
#print axioms pairedCompactWeight_val
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043CompactWeight
