import P037NativeScalarTransfer
import GG39bOriginalNativeCutoff
/-! Local smoothness transfer on the unchanged compact native atlas. A
convenient full original chart is added to the same finite selection solely
to invoke its already proved genuine native lift; no geometric datum or
selected chart is replaced. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
open Set Function Filter Topology
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043CompactWeight
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001
open Geometry.GG02.NormalizedFamily809

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0<n) (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion

/-- Smoothness at one genuine full original covering point transfers to any
same-base selected native point using the unchanged original lift law. -/
theorem smoothAt_of_normalized_chart
    (f : ActualTwoCapAttachment x d S.completion → ℝ)
    (j : Normalized809Index x d n S) (i : B.D.native.Chart) (y z : E4)
    (hy : y ∈ (normalized809Family x d n S hn B.D.charts.beta j).domain)
    (hz : z ∈ B.D.native.domain i)
    (hp : (normalized809Family x d n S hn B.D.charts.beta j).projection y =
      B.D.native.projection i z)
    (hf : ContDiffAt ℝ ∞
      (f ∘ (normalized809Family x d n S hn B.D.charts.beta j).projection) y) :
    ContDiffAt ℝ ∞ (f ∘ B.D.native.projection i) z := by
  let A' := P037NativeScalarTransfer.augment x d n S hn B.D.charts j
  let D := GG07Data.ofRegistered A' B.g B.sameD5
  let J := D.native
  let L : NativeAtlasLaws J := D.laws
  have hzJ : z ∈ J.domain i.succ := hz
  have hyJ : y ∈ J.domain (0 : Fin (B.D.charts.finite.size+1)) := hy
  have hpJ : J.projection i.succ z =
      J.projection (0 : Fin (B.D.charts.finite.size+1)) y := hp.symm
  obtain ⟨a, hs, ht, hza, hay⟩ := L.lift_complete i.succ
    (0 : Fin (B.D.charts.finite.size+1)) z y hzJ hyJ hpJ
  have htarget : ContDiffAt ℝ ∞ (f ∘ J.projection (J.targetChart a)) (J.arrow a z) := by
    rw [ht, hay]
    exact hf
  have hc := htarget.comp z ((J.arrow_smooth a).contDiffAt
    ((J.arrowDomain_open a).mem_nhds hza))
  apply hc.congr_of_eventuallyEq
  filter_upwards [(J.arrowDomain_open a).mem_nhds hza] with v hv
  have he := J.arrow_projection a v hv
  rw [hs] at he
  exact congrArg f he.symm

theorem native_smooth_of_local_normalized
    (f : ActualTwoCapAttachment x d S.completion → ℝ)
    (hf : ∀ p, ∃ (j : Normalized809Index x d n S) (y : E4),
      y ∈ (normalized809Family x d n S hn B.D.charts.beta j).domain ∧
      (normalized809Family x d n S hn B.D.charts.beta j).projection y = p ∧
      ContDiffAt ℝ ∞
        (f ∘ (normalized809Family x d n S hn B.D.charts.beta j).projection) y) :
    ∀ i, ContDiffOn ℝ ∞ (f ∘ B.D.native.projection i) (B.D.native.domain i) := by
  intro i z hz
  obtain ⟨j,y,hy,hp,hs⟩ := hf (B.D.native.projection i z)
  exact (smoothAt_of_normalized_chart x d n S hn anchor B f j i y z hy hz hp hs).contDiffWithinAt

/-- The compact blend uses the same original gamma, with an open margin on
both sides of the original common matching band. -/
def compactLevels : GG39bOriginalNative.CoreLevels x d where
  low := 2 + 2*B.gamma/3
  high := 2 + 5*B.gamma/6
  low_pos := by
    have hg : 0 < B.gamma := B.gamma_pos
    linarith
  ordered := by
    have hg : 0 < B.gamma := B.gamma_pos
    linarith
  inside_retained := by
    have hg : 0 < B.gamma := B.gamma_pos
    have hw : B.gamma < SourceActualCapAttachment.capAttachmentWidth x d := B.gamma_lt_width
    linarith

def compactCutoff :=
  GG39bOriginalNative.thetaCutoff x d n S hn B.D (compactLevels x d n S hn anchor B)

#print axioms smoothAt_of_normalized_chart
#print axioms native_smooth_of_local_normalized
#print axioms compactCutoff

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043CompactWeight
