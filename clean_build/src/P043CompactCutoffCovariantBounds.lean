import P043NativeScalarCompactBounds
import P043RotationPhysicalCutoff
import P043CompactWeightSameQ

/-! Actual same-Q suppliers for every finite scalar covariant jet bound of
the original rotation cutoff and its sine/cosine entries.  The functions and
metric are the literal original same-Q data. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 160000
open Set Function
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043CompactCutoffCovariantBounds
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualTwoCapCompact001
open P037SameWitness P043RotationPhysicalCutoff GG39bOriginalNative GG39bOriginalNativeProduct

universe u
private theorem recast_smooth {M : Type u} [TopologicalSpace M]
    (A B : NativeAtlasData M) (h : A=B) (rho : M → ℝ)
    (hs : ∀ i, ContDiffOn ℝ ∞ (fun z => rho (B.projection i z)) (B.domain i)) :
    ∀ i, ContDiffOn ℝ ∞ (fun z => rho (A.projection i z)) (A.domain i) := by
  cases h
  exact hs

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0<n) (anchor : Circle)
  (w : Paired x d n S hn anchor)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : T2Space (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_t2Space x d S.completion

theorem paired_theta_smooth : ∀ i, ContDiffOn ℝ ∞
    (fun z => thetaC x d n S hn anchor w.B (w.Q.D7.native.projection i z))
    (w.Q.D7.native.domain i) := by
  apply recast_smooth w.Q.D7.native w.B.D.native
    (congrArg (fun D : GG07Data x d n S hn => D.native) w.chart_eq)
  intro i
  exact (thetaCutoff x d n S hn w.B.D (sameBandLevels x d n S hn anchor w.B)).smooth i

theorem paired_f_smooth : ∀ i, ContDiffOn ℝ ∞
    (fun z => fC x d n S hn anchor w.B (w.Q.D7.native.projection i z))
    (w.Q.D7.native.domain i) := by
  intro i
  exact entryF_smooth.comp_contDiffOn (paired_theta_smooth x d n S hn anchor w i)

theorem paired_g_smooth : ∀ i, ContDiffOn ℝ ∞
    (fun z => gC x d n S hn anchor w.B (w.Q.D7.native.projection i z))
    (w.Q.D7.native.domain i) := by
  intro i
  exact entryG_smooth.comp_contDiffOn (paired_theta_smooth x d n S hn anchor w i)

def paired_theta_covariant_bounds (m : ℕ) :=
  letI : CompactSpace (ActualTwoCapAttachment x d S.completion) :=
    actualTwoCapAttachment_compactSpace x d S.completion
  P043NativeScalarJets.compactSpace_scalar_covariant_jets w.Q.D7.native w.Q.D7.laws w.Q.D8.metric
    (thetaC x d n S hn anchor w.B) (paired_theta_smooth x d n S hn anchor w) m

def paired_f_covariant_bounds (m : ℕ) :=
  letI : CompactSpace (ActualTwoCapAttachment x d S.completion) :=
    actualTwoCapAttachment_compactSpace x d S.completion
  P043NativeScalarJets.compactSpace_scalar_covariant_jets w.Q.D7.native w.Q.D7.laws w.Q.D8.metric
    (fC x d n S hn anchor w.B) (paired_f_smooth x d n S hn anchor w) m

def paired_g_covariant_bounds (m : ℕ) :=
  letI : CompactSpace (ActualTwoCapAttachment x d S.completion) :=
    actualTwoCapAttachment_compactSpace x d S.completion
  P043NativeScalarJets.compactSpace_scalar_covariant_jets w.Q.D7.native w.Q.D7.laws w.Q.D8.metric
    (gC x d n S hn anchor w.B) (paired_g_smooth x d n S hn anchor w) m

#print axioms paired_theta_covariant_bounds
#print axioms paired_f_covariant_bounds
#print axioms paired_g_covariant_bounds
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043CompactCutoffCovariantBounds
end
