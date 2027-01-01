import GG39bOriginalBoundedProduct
import GG39bOriginalFamily

/-! Globally smooth native product representatives of the actual ORIGINAL-A
cutoff and its finite core family. All representatives use the unchanged
boundary, the same gamma and literal original clock; the compact core
representatives agree on the actual product part of the core/ends cover. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option warningAsError false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 1800000
open Set Function Filter Topology
open scoped ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GG39bOriginalNativeProduct
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapBranchedCarrier SourceCapFilledChartedSpace
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001
open KnotHolonomy.ContractRevision20261020 PositiveWeightSupply
open Geometry.GG41Original Geometry.GG41Product
open GG39bOriginalNative GG39bOriginalBounded GG39bOriginalEnds GG39bOriginalTails
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0<n) (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion

theorem originalCutoff_zero (a : Completion.Ambient d.disk)
    (ha : (sameBandLevels x d n S hn anchor B).high≤actualAttachedTime d.disk a) :
    cutoff x d n S hn anchor B a=0 := by
  apply image_eq_zero_of_notMem_tsupport
  intro hh
  exact not_lt_of_ge ha (originalCutoff_support x d n S hn B.D _ hh)

theorem clamped_eq {Y : Type*} (f : Y×Completion.PositiveTime→ℝ) (c₀ c₁ : ℝ)
    (hlo : ∀p,p.2.val≤(sameBandLevels x d n S hn anchor B).low→f p=c₀)
    (hhi : ∀p,(sameBandLevels x d n S hn anchor B).high≤p.2.val→f p=c₁)
    (p : Y×Completion.PositiveTime) :
    f (p.1,positiveClock x d n S hn anchor B p.2.val)=f p := by
  by_cases hl : p.2.val≤(sameBandLevels x d n S hn anchor B).low
  · rw [hlo p hl,hlo _ (positiveClock_low x d n S hn anchor B _ hl)]
  by_cases hh : (sameBandLevels x d n S hn anchor B).high≤p.2.val
  · rw [hhi p hh,hhi _ (positiveClock_high x d n S hn anchor B _ hh)]
  · have he := positiveClock_identity x d n S hn anchor B p.2.val ⟨le_of_not_ge hl,le_of_not_ge hh⟩
    exact congrArg f (Prod.ext rfl (Subtype.ext he))

theorem clamped_eq_above {Y : Type*} (f : Y×Completion.PositiveTime→ℝ)
    (hhi : ∀p,(sameBandLevels x d n S hn anchor B).high≤p.2.val→f p=0)
    (p : Y×Completion.PositiveTime) (hp : (sameBandLevels x d n S hn anchor B).low≤p.2.val) :
    f (p.1,positiveClock x d n S hn anchor B p.2.val)=f p := by
  by_cases hh : (sameBandLevels x d n S hn anchor B).high≤p.2.val
  · rw [hhi p hh,hhi _ (positiveClock_high x d n S hn anchor B _ hh)]
  · have he := positiveClock_identity x d n S hn anchor B p.2.val ⟨hp,le_of_not_ge hh⟩
    exact congrArg f (Prod.ext rfl (Subtype.ext he))

def incomingCutoff : IncomingBoundary×ℝ→ℝ := incomingNative x d n S hn anchor B
  (thetaCutoff x d n S hn B.D (sameBandLevels x d n S hn anchor B)).scalar
def outgoingCutoff : OutgoingBoundary x d n×ℝ→ℝ := outgoingNative x d n S hn anchor B
  (thetaCutoff x d n S hn B.D (sameBandLevels x d n S hn anchor B)).scalar

theorem incomingCutoff_smooth : ContMDiff ((𝓡 3).prod 𝓘(ℝ)) 𝓘(ℝ) ∞ (incomingCutoff x d n S hn anchor B) :=
  incomingNative_smooth x d n S hn anchor B _ (thetaCutoff x d n S hn B.D _).smooth

theorem outgoingCutoff_smooth (hS : S.GeometryConditions) :
    letI := outgoingBoundaryChartedSpace x d n hn
    ContMDiff OutgoingNativeProductModel 𝓘(ℝ) ∞ (outgoingCutoff x d n S hn anchor B) :=
  outgoingNative_smooth x d n S hn anchor B _ (thetaCutoff x d n S hn B.D _).smooth hS

theorem incomingCutoff_clamped (p : IncomingBoundary×ℝ) : incomingCutoff x d n S hn anchor B p=
    cutoff x d n S hn anchor B (incomingPosting x d n (p.1,positiveClock x d n S hn anchor B p.2)) :=
  incomingNative_readback x d n S hn anchor B _ p

theorem outgoingCutoff_clamped (p : OutgoingBoundary x d n×ℝ) : outgoingCutoff x d n S hn anchor B p=
    cutoff x d n S hn anchor B (outgoingPosting x d n (p.1,positiveClock x d n S hn anchor B p.2)) :=
  outgoingNative_readback x d n S hn anchor B _ p

theorem incomingCutoff_low (p : IncomingBoundary×ℝ) (hp : p.2≤(sameBandLevels x d n S hn anchor B).low) :
    incomingCutoff x d n S hn anchor B p=1 := by
  rw [incomingCutoff_clamped]
  apply originalCutoff_one
  rw [incoming_clock]
  exact positiveClock_low x d n S hn anchor B _ hp

theorem incomingCutoff_high (p : IncomingBoundary×ℝ) (hp : (sameBandLevels x d n S hn anchor B).high≤p.2) :
    incomingCutoff x d n S hn anchor B p=0 := by
  rw [incomingCutoff_clamped]
  apply originalCutoff_zero
  rw [incoming_clock]
  exact positiveClock_high x d n S hn anchor B _ hp

theorem outgoingCutoff_low (p : OutgoingBoundary x d n×ℝ) (hp : p.2≤(sameBandLevels x d n S hn anchor B).low) :
    outgoingCutoff x d n S hn anchor B p=1 := by
  rw [outgoingCutoff_clamped]
  apply originalCutoff_one
  rw [outgoing_clock]
  exact positiveClock_low x d n S hn anchor B _ hp

theorem outgoingCutoff_high (p : OutgoingBoundary x d n×ℝ) (hp : (sameBandLevels x d n S hn anchor B).high≤p.2) :
    outgoingCutoff x d n S hn anchor B p=0 := by
  rw [outgoingCutoff_clamped]
  apply originalCutoff_zero
  rw [outgoing_clock]
  exact positiveClock_high x d n S hn anchor B _ hp

theorem incomingCutoff_exact (p : IncomingBoundary×Completion.PositiveTime) :
    incomingCutoff x d n S hn anchor B (p.1,p.2.val)=cutoff x d n S hn anchor B (incomingPosting x d n p) := by
  rw [incomingCutoff_clamped]
  refine clamped_eq x d n S hn anchor B (fun q=>cutoff x d n S hn anchor B (incomingPosting x d n q)) 1 0 ?_ ?_ p
  · intro q hq
    apply originalCutoff_one
    rwa [incoming_clock]
  · intro q hq
    apply originalCutoff_zero
    rwa [incoming_clock]

theorem outgoingCutoff_exact (p : OutgoingBoundary x d n×Completion.PositiveTime) :
    outgoingCutoff x d n S hn anchor B (p.1,p.2.val)=cutoff x d n S hn anchor B (outgoingPosting x d n p) := by
  rw [outgoingCutoff_clamped]
  refine clamped_eq x d n S hn anchor B (fun q=>cutoff x d n S hn anchor B (outgoingPosting x d n q)) 1 0 ?_ ?_ p
  · intro q hq
    apply originalCutoff_one
    rwa [outgoing_clock]
  · intro q hq
    apply originalCutoff_zero
    rwa [outgoing_clock]

/-- A single finite family includes the actual scalar and its strictly larger guard. -/
def thetaCore (g : Bool) (i : GG39bOriginalPartition.Index x d n S hn B.D) :=
  if g then GG39bOriginalPartition.thetaGuard x d n S hn B.D (sameBandLevels x d n S hn anchor B) i
  else GG39bOriginalPartition.thetaScalar x d n S hn B.D (sameBandLevels x d n S hn anchor B) i

theorem thetaCore_smooth (g : Bool) (i : GG39bOriginalPartition.Index x d n S hn B.D) :
    (GC10Primitive1085.calculus (actual1085Atlas x d n S hn B.D)).regular (thetaCore x d n S hn anchor B g i) := by
  cases g
  · exact GG39bOriginalPartition.thetaScalar_native_smooth x d n S hn B.D _ i
  · exact GG39bOriginalPartition.thetaGuard_native_smooth x d n S hn B.D _ i

theorem transportedCore_high (g : Bool) (i : GG39bOriginalPartition.Index x d n S hn B.D)
    (a : Completion.Ambient d.disk) (ha : (sameBandLevels x d n S hn anchor B).high≤actualAttachedTime d.disk a) :
    GG39bOriginalPartition.transport x d n S (thetaCore x d n S hn anchor B g i) a=0 := by
  apply image_eq_zero_of_notMem_tsupport
  intro hh
  have hs : actualAttachedTime d.disk a<(sameBandLevels x d n S hn anchor B).high := by
    cases g
    · exact GG39bOriginalPartition.scalar_support x d n S hn B.D _ i hh
    · exact GG39bOriginalPartition.guard_support x d n S hn B.D _ i hh
  exact not_lt_of_ge ha hs

def coreClockGuard (t : ℝ) := Real.smoothTransition ((t-(2+B.gamma/6))/(B.gamma/6))

theorem coreClockGuard_smooth : ContDiff ℝ ∞ (coreClockGuard x d n S hn anchor B) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
theorem coreClockGuard_low (t : ℝ) (ht : t≤2+B.gamma/6) : coreClockGuard x d n S hn anchor B t=0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by have hγ : 0<B.gamma := B.gamma_pos;linarith))
theorem coreClockGuard_high (t : ℝ) (ht : (sameBandLevels x d n S hn anchor B).low≤t) :
    coreClockGuard x d n S hn anchor B t=1 := by
  apply Real.smoothTransition.one_of_one_le
  apply (le_div_iff₀ (show 0<B.gamma/6 by have hγ : 0<B.gamma := B.gamma_pos;linarith)).mpr
  change 2+B.gamma/3≤t at ht
  linarith

def incomingCore (gi : Bool×GG39bOriginalPartition.Index x d n S hn B.D) (p : IncomingBoundary×ℝ) : ℝ :=
  coreClockGuard x d n S hn anchor B p.2*incomingNative x d n S hn anchor B (thetaCore x d n S hn anchor B gi.1 gi.2) p

def outgoingCore (gi : Bool×GG39bOriginalPartition.Index x d n S hn B.D) (p : OutgoingBoundary x d n×ℝ) : ℝ :=
  coreClockGuard x d n S hn anchor B p.2*outgoingNative x d n S hn anchor B (thetaCore x d n S hn anchor B gi.1 gi.2) p

theorem incomingCore_smooth (gi : Bool×GG39bOriginalPartition.Index x d n S hn B.D) :
    ContMDiff ((𝓡 3).prod 𝓘(ℝ)) 𝓘(ℝ) ∞ (incomingCore x d n S hn anchor B gi) :=
  ((coreClockGuard_smooth x d n S hn anchor B).contMDiff.comp contMDiff_snd).mul
    (incomingNative_smooth x d n S hn anchor B _ (thetaCore_smooth x d n S hn anchor B gi.1 gi.2))

theorem outgoingCore_smooth (hS : S.GeometryConditions) (gi : Bool×GG39bOriginalPartition.Index x d n S hn B.D) :
    letI := outgoingBoundaryChartedSpace x d n hn
    ContMDiff OutgoingNativeProductModel 𝓘(ℝ) ∞ (outgoingCore x d n S hn anchor B gi) := by
  letI := outgoingBoundaryChartedSpace x d n hn
  exact ((coreClockGuard_smooth x d n S hn anchor B).contMDiff.comp contMDiff_snd).mul
    (outgoingNative_smooth x d n S hn anchor B _ (thetaCore_smooth x d n S hn anchor B gi.1 gi.2) hS)

theorem incomingCore_low (gi : Bool×GG39bOriginalPartition.Index x d n S hn B.D)
    (p : IncomingBoundary×ℝ) (hp : p.2≤2+B.gamma/6) : incomingCore x d n S hn anchor B gi p=0 := by
  simp only [incomingCore,coreClockGuard_low x d n S hn anchor B _ hp,zero_mul]
theorem outgoingCore_low (gi : Bool×GG39bOriginalPartition.Index x d n S hn B.D)
    (p : OutgoingBoundary x d n×ℝ) (hp : p.2≤2+B.gamma/6) : outgoingCore x d n S hn anchor B gi p=0 := by
  simp only [outgoingCore,coreClockGuard_low x d n S hn anchor B _ hp,zero_mul]

theorem incomingCore_high (gi : Bool×GG39bOriginalPartition.Index x d n S hn B.D)
    (p : IncomingBoundary×ℝ) (hp : (sameBandLevels x d n S hn anchor B).high≤p.2) : incomingCore x d n S hn anchor B gi p=0 := by
  rw [incomingCore,incomingNative_readback,transportedCore_high]
  · exact mul_zero _
  · rw [incoming_clock]
    exact positiveClock_high x d n S hn anchor B _ hp

theorem outgoingCore_high (gi : Bool×GG39bOriginalPartition.Index x d n S hn B.D)
    (p : OutgoingBoundary x d n×ℝ) (hp : (sameBandLevels x d n S hn anchor B).high≤p.2) : outgoingCore x d n S hn anchor B gi p=0 := by
  rw [outgoingCore,outgoingNative_readback,transportedCore_high]
  · exact mul_zero _
  · rw [outgoing_clock]
    exact positiveClock_high x d n S hn anchor B _ hp

theorem incomingCore_exact (gi : Bool×GG39bOriginalPartition.Index x d n S hn B.D)
    (p : IncomingBoundary×Completion.PositiveTime) (hp : (sameBandLevels x d n S hn anchor B).low≤p.2.val) :
    incomingCore x d n S hn anchor B gi (p.1,p.2.val)=
      GG39bOriginalPartition.transport x d n S (thetaCore x d n S hn anchor B gi.1 gi.2) (incomingPosting x d n p) := by
  rw [incomingCore,coreClockGuard_high x d n S hn anchor B _ hp,one_mul,incomingNative_readback]
  refine clamped_eq_above x d n S hn anchor B (fun q=>GG39bOriginalPartition.transport x d n S
    (thetaCore x d n S hn anchor B gi.1 gi.2) (incomingPosting x d n q)) ?_ p hp
  intro q hq
  apply transportedCore_high
  rwa [incoming_clock]

theorem outgoingCore_exact (gi : Bool×GG39bOriginalPartition.Index x d n S hn B.D)
    (p : OutgoingBoundary x d n×Completion.PositiveTime) (hp : (sameBandLevels x d n S hn anchor B).low≤p.2.val) :
    outgoingCore x d n S hn anchor B gi (p.1,p.2.val)=
      GG39bOriginalPartition.transport x d n S (thetaCore x d n S hn anchor B gi.1 gi.2) (outgoingPosting x d n p) := by
  rw [outgoingCore,coreClockGuard_high x d n S hn anchor B _ hp,one_mul,outgoingNative_readback]
  refine clamped_eq_above x d n S hn anchor B (fun q=>GG39bOriginalPartition.transport x d n S
    (thetaCore x d n S hn anchor B gi.1 gi.2) (outgoingPosting x d n q)) ?_ p hp
  intro q hq
  apply transportedCore_high
  rwa [outgoing_clock]

#print axioms incomingCutoff_exact
#print axioms outgoingCore_smooth
#print axioms outgoingCore_exact
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GG39bOriginalNativeProduct
