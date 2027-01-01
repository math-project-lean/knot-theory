import P053E29OriginalIncomingPhysicalAtlas
import P053N12OriginalQuotientWeight
import P053N12OriginalN01CapWeights
/-! The constructed N01 weight on the exact original incoming physical
cap. Its pullback is exactly the old full-native finite invariant weight. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 240000
set_option maxRecDepth 8192
open Set Function Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043IncomingPhysicalWeight
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open Geometry.GG41Original Geometry.GG41Product
open P037IncomingAuxiliary P037IncomingGeometry P037IncomingDeckOrientation
open P037ActualNative P037OriginalFlat NativePositiveWeights

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n] (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor)
local notation "cs" => P037IncomingShort.chartedSpace x d B.gamma B.gamma_pos B.gamma_lt_width.le
local notation "L" => radialDiffeomorph x d B.gamma B.gamma_pos B.gamma_lt_width.le
local notation "D" => P043IncomingPhysicalAtlas.cover x d n
local notation "w" => P043N01CapWeights.Incoming.value x d n hn S anchor B

def nativeValue (delta mu : ℝ) (z : NativeE 4) : ℝ := by
  letI := cs
  exact w delta mu ((L).symm z)

theorem nativeValue_positive (delta mu : ℝ) (z : NativeE 4) :
    0<nativeValue x d n hn S anchor B delta mu z :=
  P043N01CapWeights.Incoming.value_positive x d n hn S anchor B delta mu _

theorem nativeValue_smooth (delta mu : ℝ) :
    ContDiff ℝ ∞ (nativeValue x d n hn S anchor B delta mu) := by
  letI := cs
  exact contMDiff_iff_contDiff.mp
    ((P043N01CapWeights.Incoming.value_smooth x d n hn S anchor B delta mu).comp
      (L).symm.contMDiff)

theorem nativeValue_signed (delta mu : ℝ) (k : ZMod n) (z : NativeE 4) :
    nativeValue x d n hn S anchor B delta mu ((D).deck k z)=
      nativeValue x d n hn S anchor B delta mu z := by
  letI := cs
  have hc : (L).symm (originalLinearAction n k z)=
      shortFiniteDiffeomorph x d B.gamma B.gamma_pos B.gamma_lt_width.le n k ((L).symm z) := by
    apply (L).injective
    change L ((L).symm (originalLinearAction n k z))=
      L (shortFiniteDiffeomorph x d B.gamma B.gamma_pos B.gamma_lt_width.le n k ((L).symm z))
    calc
      _ = originalLinearAction n k z := (L).apply_symm_apply _
      _ = originalLinearAction n k (L ((L).symm z)) :=
        congrArg (originalLinearAction n k) ((L).apply_symm_apply z).symm
      _ = _ := (originalLinearAction_conjugacy x d B.gamma B.gamma_pos
        B.gamma_lt_width.le n k ((L).symm z)).symm
  change w delta mu ((L).symm (originalLinearAction n k z))=w delta mu ((L).symm z)
  exact (congrArg (w delta mu) hc).trans
    (P043N01CapWeights.Incoming.value_signed x d n hn S anchor B delta mu k _)

def weight (delta mu : ℝ) : BaseWeight (P043IncomingPhysicalAtlas.atlas x d n) :=
  P043QuotientWeight.weight D (nativeValue x d n hn S anchor B delta mu)
    (nativeValue_positive x d n hn S anchor B delta mu)
    (nativeValue_smooth x d n hn S anchor B delta mu)
    (nativeValue_signed x d n hn S anchor B delta mu)

theorem weight_original_readback (delta mu : ℝ) (p : ActualIncomingNativeCap x d) :
    (weight x d n hn S anchor B delta mu).val (physicalProjection x d n p)=w delta mu p := by
  letI := cs
  have h := P043QuotientWeight.weight_readback D
    (nativeValue x d n hn S anchor B delta mu)
    (nativeValue_positive x d n hn S anchor B delta mu)
    (nativeValue_smooth x d n hn S anchor B delta mu)
    (nativeValue_signed x d n hn S anchor B delta mu) (L p)
  change (weight x d n hn S anchor B delta mu).val (physicalProjection x d n p)=
    w delta mu ((L).symm (L p)) at h
  rwa [(L).symm_apply_apply] at h

#print axioms weight
#print axioms weight_original_readback
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043IncomingPhysicalWeight
