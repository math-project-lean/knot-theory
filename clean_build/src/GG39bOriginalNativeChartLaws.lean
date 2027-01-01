import GG39bOriginalBandLevels
import P037NativeScalarTransfer

/-! All original native charts and genuine GG07 arrows see the same scalar
core functions. Finite selection augmentation uses the original D5 and leaves
every old chart, beta, metric, and positive branch convention unchanged. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option warningAsError false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 1700000
open Set Function Filter Topology
open scoped ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GG39bOriginalNativeLaws
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001
open Geometry.GG02.NormalizedFamily809 GG39bOriginalNative GG39bOriginalPartition
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0<n) (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion

theorem all_native_smooth (f : ActualTwoCapAttachment x d S.completion→ℝ)
    (hf : (GC10Primitive1085.calculus (actual1085Atlas x d n S hn B.D)).regular f)
    (j : Normalized809Index x d n S) :
    ContDiffOn ℝ ∞ (f ∘ (normalized809Family x d n S hn B.D.charts.beta j).projection)
      (normalized809Family x d n S hn B.D.charts.beta j).domain := by
  apply P037NativeScalarTransfer.smooth_on_every_original_chart x d n S hn B.D.charts B.g B.sameD5 f _ j
  intro i
  have h := hf i
  change ContDiffOn ℝ ∞ (f ∘ ((actual1085Atlas x d n S hn B.D).chart i).projection)
    ((actual1085Atlas x d n S hn B.D).chart i).domain at h
  rw [(native1087_actual_projection x d n S hn B.D i).1,
    (native1087_actual_projection x d n S hn B.D i).2] at h
  exact h

theorem cutoff_all_native_smooth (L : CoreLevels x d) (j : Normalized809Index x d n S) :
    ContDiffOn ℝ ∞ ((thetaCutoff x d n S hn B.D L).scalar ∘
      (normalized809Family x d n S hn B.D.charts.beta j).projection)
      (normalized809Family x d n S hn B.D.charts.beta j).domain :=
  all_native_smooth x d n S hn anchor B _ (thetaCutoff x d n S hn B.D L).smooth j

theorem core_all_native_smooth (L : CoreLevels x d) (i : Index x d n S hn B.D)
    (j : Normalized809Index x d n S) :
    ContDiffOn ℝ ∞ (thetaScalar x d n S hn B.D L i ∘
      (normalized809Family x d n S hn B.D.charts.beta j).projection)
      (normalized809Family x d n S hn B.D.charts.beta j).domain :=
  all_native_smooth x d n S hn anchor B _ (thetaScalar_native_smooth x d n S hn B.D L i) j

theorem guard_all_native_smooth (L : CoreLevels x d) (i : Index x d n S hn B.D)
    (j : Normalized809Index x d n S) :
    ContDiffOn ℝ ∞ (thetaGuard x d n S hn B.D L i ∘
      (normalized809Family x d n S hn B.D.charts.beta j).projection)
      (normalized809Family x d n S hn B.D.charts.beta j).domain :=
  all_native_smooth x d n S hn anchor B _ (thetaGuard_native_smooth x d n S hn B.D L i) j

theorem actual_arrow_pullback (f : ActualTwoCapAttachment x d S.completion→ℝ)
    (a : B.D.native.Arrow) (z : E4) (hz : z∈B.D.native.arrowDomain a) :
    f (B.D.native.projection (B.D.native.targetChart a) (B.D.native.arrow a z))=
      f (B.D.native.projection (B.D.native.sourceChart a) z) :=
  congrArg f (B.D.native.arrow_projection a z hz)

theorem actual_arrow_jet (f : ActualTwoCapAttachment x d S.completion→ℝ)
    (a : B.D.native.Arrow) (z : E4) (hz : z∈B.D.native.arrowDomain a) (m : ℕ) :
    iteratedFDeriv ℝ m (fun y => f (B.D.native.projection (B.D.native.targetChart a) (B.D.native.arrow a y))) z=
      iteratedFDeriv ℝ m (fun y => f (B.D.native.projection (B.D.native.sourceChart a) y)) z := by
  have he : (fun y => f (B.D.native.projection (B.D.native.targetChart a) (B.D.native.arrow a y))) =ᶠ[𝓝 z]
      (fun y => f (B.D.native.projection (B.D.native.sourceChart a) y)) := by
    filter_upwards [(B.D.native.arrowDomain_open a).mem_nhds hz] with y hy
    exact actual_arrow_pullback x d n S hn anchor B f a y hy
  exact (he.iteratedFDeriv ℝ m).eq_of_nhds

#print axioms cutoff_all_native_smooth
#print axioms actual_arrow_jet
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GG39bOriginalNativeLaws
