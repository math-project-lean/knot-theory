import GG39bOriginalNativeProductFunctions
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! One actual original cutoff, read on C, A and both preserved product
cylinders. Its source is the original thetaCutoff at the literal a,b band.
The N01 logarithmic-weight cutoff is a different function. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
open Set Function Filter Topology Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationPhysicalCutoff
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapBranchedCarrier SourceCapFilledChartedSpace
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualCapAttachment
open GG39bOriginalNative GG39bOriginalTails GG39bOriginalNativeProduct GG39bOriginalEnds
open Geometry.GG41Original Geometry.GG41Product

def entryF (r : ℝ) : ℝ := Real.sin (Real.pi/2*r)
def entryG (r : ℝ) : ℝ := Real.cos (Real.pi/2*r)
theorem entryF_smooth : ContDiff ℝ ∞ entryF :=
  Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)
theorem entryG_smooth : ContDiff ℝ ∞ entryG :=
  Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)
theorem entry_circle (r : ℝ) : entryF r^2+entryG r^2=1 :=
  Real.sin_sq_add_cos_sq _
@[simp] theorem entryF_zero : entryF 0=0 := by simp [entryF]
@[simp] theorem entryG_zero : entryG 0=1 := by simp [entryG]
@[simp] theorem entryF_one : entryF 1=1 := by simp [entryF]
@[simp] theorem entryG_one : entryG 1=0 := by simp [entryG]

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0<n) (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion

def thetaC : ActualTwoCapAttachment x d S.completion→ℝ :=
  (thetaCutoff x d n S hn B.D (sameBandLevels x d n S hn anchor B)).scalar
def thetaA : Completion.Ambient d.disk→ℝ := cutoff x d n S hn anchor B
def fC := entryF ∘ thetaC x d n S hn anchor B
def gC := entryG ∘ thetaC x d n S hn anchor B
def fA := entryF ∘ thetaA x d n S hn anchor B
def gA := entryG ∘ thetaA x d n S hn anchor B
def fIncoming := entryF ∘ incomingCutoff x d n S hn anchor B
def gIncoming := entryG ∘ incomingCutoff x d n S hn anchor B
def fOutgoing := entryF ∘ outgoingCutoff x d n S hn anchor B
def gOutgoing := entryG ∘ outgoingCutoff x d n S hn anchor B

theorem compact_circle (p : ActualTwoCapAttachment x d S.completion) :
    fC x d n S hn anchor B p^2+gC x d n S hn anchor B p^2=1 := entry_circle _
theorem original_circle (p : Completion.Ambient d.disk) :
    fA x d n S hn anchor B p^2+gA x d n S hn anchor B p^2=1 := entry_circle _
theorem incoming_circle (p : IncomingBoundary×ℝ) :
    fIncoming x d n S hn anchor B p^2+gIncoming x d n S hn anchor B p^2=1 := entry_circle _
theorem outgoing_circle (p : OutgoingBoundary x d n×ℝ) :
    fOutgoing x d n S hn anchor B p^2+gOutgoing x d n S hn anchor B p^2=1 := entry_circle _

theorem compact_f_smooth (j : Geometry.GG02.NormalizedFamily809.Normalized809Index x d n S) :
    ContDiffOn ℝ ∞ (fC x d n S hn anchor B ∘
      (Geometry.GG02.NormalizedFamily809.normalized809Family x d n S hn B.D.charts.beta j).projection)
      (Geometry.GG02.NormalizedFamily809.normalized809Family x d n S hn B.D.charts.beta j).domain :=
  entryF_smooth.comp_contDiffOn
    (GG39bOriginalNativeLaws.cutoff_all_native_smooth x d n S hn anchor B _ j)
theorem compact_g_smooth (j : Geometry.GG02.NormalizedFamily809.Normalized809Index x d n S) :
    ContDiffOn ℝ ∞ (gC x d n S hn anchor B ∘
      (Geometry.GG02.NormalizedFamily809.normalized809Family x d n S hn B.D.charts.beta j).projection)
      (Geometry.GG02.NormalizedFamily809.normalized809Family x d n S hn B.D.charts.beta j).domain :=
  entryG_smooth.comp_contDiffOn
    (GG39bOriginalNativeLaws.cutoff_all_native_smooth x d n S hn anchor B _ j)

theorem original_f_read (p : capAttachmentOriginalPiece x d S.completion) :
    fA x d n S hn anchor B p.val=fC x d n S hn anchor B (copy x d n S p) :=
  congrArg entryF (originalCutoff_at_retained x d n S hn B.D _ p)
theorem original_g_read (p : capAttachmentOriginalPiece x d S.completion) :
    gA x d n S hn anchor B p.val=gC x d n S hn anchor B (copy x d n S p) :=
  congrArg entryG (originalCutoff_at_retained x d n S hn B.D _ p)

theorem incoming_f_smooth :
    ContMDiff ((𝓡 3).prod 𝓘(ℝ)) 𝓘(ℝ) ∞ (fIncoming x d n S hn anchor B) :=
  entryF_smooth.contMDiff.comp (incomingCutoff_smooth x d n S hn anchor B)
theorem incoming_g_smooth :
    ContMDiff ((𝓡 3).prod 𝓘(ℝ)) 𝓘(ℝ) ∞ (gIncoming x d n S hn anchor B) :=
  entryG_smooth.contMDiff.comp (incomingCutoff_smooth x d n S hn anchor B)

theorem outgoing_f_smooth (hS : S.GeometryConditions) :
    letI := outgoingBoundaryChartedSpace x d n hn
    ContMDiff OutgoingNativeProductModel 𝓘(ℝ) ∞ (fOutgoing x d n S hn anchor B) := by
  letI := outgoingBoundaryChartedSpace x d n hn
  exact entryF_smooth.contMDiff.comp (outgoingCutoff_smooth x d n S hn anchor B hS)
theorem outgoing_g_smooth (hS : S.GeometryConditions) :
    letI := outgoingBoundaryChartedSpace x d n hn
    ContMDiff OutgoingNativeProductModel 𝓘(ℝ) ∞ (gOutgoing x d n S hn anchor B) := by
  letI := outgoingBoundaryChartedSpace x d n hn
  exact entryG_smooth.contMDiff.comp (outgoingCutoff_smooth x d n S hn anchor B hS)

theorem incoming_f_read (p : IncomingBoundary×Completion.PositiveTime) :
    fIncoming x d n S hn anchor B (p.1,p.2.val)=
      fA x d n S hn anchor B (incomingPosting x d n p) :=
  congrArg entryF (incomingCutoff_exact x d n S hn anchor B p)
theorem incoming_g_read (p : IncomingBoundary×Completion.PositiveTime) :
    gIncoming x d n S hn anchor B (p.1,p.2.val)=
      gA x d n S hn anchor B (incomingPosting x d n p) :=
  congrArg entryG (incomingCutoff_exact x d n S hn anchor B p)
theorem outgoing_f_read (p : OutgoingBoundary x d n×Completion.PositiveTime) :
    fOutgoing x d n S hn anchor B (p.1,p.2.val)=
      fA x d n S hn anchor B (outgoingPosting x d n p) :=
  congrArg entryF (outgoingCutoff_exact x d n S hn anchor B p)
theorem outgoing_g_read (p : OutgoingBoundary x d n×Completion.PositiveTime) :
    gOutgoing x d n S hn anchor B (p.1,p.2.val)=
      gA x d n S hn anchor B (outgoingPosting x d n p) :=
  congrArg entryG (outgoingCutoff_exact x d n S hn anchor B p)

theorem incoming_lower (p : IncomingBoundary×ℝ) (hp : p.2≤2+B.gamma/3) :
    fIncoming x d n S hn anchor B p=1 ∧ gIncoming x d n S hn anchor B p=0 := by
  have h := incomingCutoff_low x d n S hn anchor B p hp
  simp only [fIncoming,gIncoming,Function.comp_apply,h,entryF_one,entryG_one,and_self]
theorem incoming_upper (p : IncomingBoundary×ℝ) (hp : 2+2*B.gamma/3≤p.2) :
    fIncoming x d n S hn anchor B p=0 ∧ gIncoming x d n S hn anchor B p=1 := by
  have h := incomingCutoff_high x d n S hn anchor B p hp
  simp only [fIncoming,gIncoming,Function.comp_apply,h,entryF_zero,entryG_zero,and_self]
theorem outgoing_lower (p : OutgoingBoundary x d n×ℝ) (hp : p.2≤2+B.gamma/3) :
    fOutgoing x d n S hn anchor B p=1 ∧ gOutgoing x d n S hn anchor B p=0 := by
  have h := outgoingCutoff_low x d n S hn anchor B p hp
  simp only [fOutgoing,gOutgoing,Function.comp_apply,h,entryF_one,entryG_one,and_self]
theorem outgoing_upper (p : OutgoingBoundary x d n×ℝ) (hp : 2+2*B.gamma/3≤p.2) :
    fOutgoing x d n S hn anchor B p=0 ∧ gOutgoing x d n S hn anchor B p=1 := by
  have h := outgoingCutoff_high x d n S hn anchor B p hp
  simp only [fOutgoing,gOutgoing,Function.comp_apply,h,entryF_zero,entryG_zero,and_self]

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationPhysicalCutoff
