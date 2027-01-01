import P015IncomingNativeCompatibility
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
open Set Function Filter Topology Manifold Metric
open scoped Topology Manifold ContDiff
attribute [local instance] Classical.propDecidable

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41

open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110
open SourceActualCapAttachment SourceActualIncomingUnknotCollar001 SourceActualIncomingAttachment001
open GG01 GG02 GG25Canonical Window812

universe u
variable {x : TargetSpectralPoint} {d : SourceWorkingDisk x} {n : ℕ}
  {S : ASDSetup.Raw.{u} d.disk n (x.omega : ℝ)}
  {p : Completion.Surface d.disk} {a : axisPlane}
  (N : P012IncomingSelection x d S p a) (q₀ : axisBox a N.radius)

/-- A total representative of the actual local product map.
Its arbitrary exterior value is the original anchor; all statements are on the original open source. -/
def incomingD5ProductExtension (v : Model 4) : IncomingNativeProduct x d :=
  if h : v ∈ incomingD5SourceOpen N q₀ then incomingD5ProductForward N q₀ ⟨v,h⟩
  else capAttachmentAnchor x d

theorem incomingD5ProductExtension_on (v : Model 4) (hv : v ∈ incomingD5SourceOpen N q₀) :
    incomingD5ProductExtension N q₀ v = incomingD5ProductForward N q₀ ⟨v,hv⟩ := by
  simp only [incomingD5ProductExtension,dif_pos hv]

/-- This representative reads back through the literal original cap inclusion. -/
def incomingD5ProductCapReadout (v : Model 4) : E4 :=
  (incomingAttachmentCapPoint x d (incomingD5ProductExtension N q₀ v)).val

theorem incomingD5ProductCapReadout_on :
    EqOn (incomingD5ProductCapReadout N q₀) (fun v => (N.nativeForward q₀ v).val)
      (incomingD5SourceOpen N q₀) := by
  intro v hv
  unfold incomingD5ProductCapReadout
  rw [incomingD5ProductExtension_on N q₀ v hv,incomingD5ProductForward_cap]

theorem incomingD5ProductCapReadout_germ (v : Model 4) (hv : v ∈ incomingD5SourceOpen N q₀) :
    incomingD5ProductCapReadout N q₀ =ᶠ[𝓝 v] (fun w => (N.nativeForward q₀ w).val) := by
  filter_upwards [(incomingD5SourceOpen N q₀).isOpen.mem_nhds hv] with w hw
  exact incomingD5ProductCapReadout_on N q₀ hw

/-- Every finite Frechet jet is the jet of the same actual original D5 native map. -/
theorem incomingD5ProductCapReadout_allJets (v : Model 4) (hv : v ∈ incomingD5SourceOpen N q₀)
    (k : ℕ) :
    iteratedFDeriv ℝ k (incomingD5ProductCapReadout N q₀) v =
      iteratedFDeriv ℝ k (fun w => (N.nativeForward q₀ w).val) v :=
  ((incomingD5ProductCapReadout_germ N q₀ v hv).iteratedFDeriv (𝕜:=ℝ) k).self_of_nhds

theorem incomingD5ProductCapReadout_allJetsWithin (v : Model 4) (hv : v ∈ incomingD5SourceOpen N q₀)
    (k : ℕ) :
    iteratedFDerivWithin ℝ k (incomingD5ProductCapReadout N q₀) (incomingD5SourceOpen N q₀) v =
      iteratedFDerivWithin ℝ k (fun w => (N.nativeForward q₀ w).val) (incomingD5SourceOpen N q₀) v :=
  iteratedFDerivWithin_congr (incomingD5ProductCapReadout_on N q₀) hv k

theorem incomingD5ProductCapReadout_allJets_slots (v : Model 4) (hv : v ∈ incomingD5SourceOpen N q₀)
    (k : ℕ) (w : Fin k → Model 4) :
    iteratedFDeriv ℝ k (incomingD5ProductCapReadout N q₀) v w =
      iteratedFDeriv ℝ k (fun z => (N.nativeForward q₀ z).val) v w := by
  rw [incomingD5ProductCapReadout_allJets N q₀ v hv k]

def incomingD5InverseRoundTrip (v : Model 4) : Model 4 :=
  N.nativeInverse q₀ (incomingAttachmentCapPoint x d (incomingD5ProductExtension N q₀ v))

theorem incomingD5InverseRoundTrip_on :
    EqOn (incomingD5InverseRoundTrip N q₀) id (incomingD5SourceOpen N q₀) := by
  intro v hv
  unfold incomingD5InverseRoundTrip
  rw [incomingD5ProductExtension_on N q₀ v hv,incomingD5ProductForward_cap]
  exact N.nativeLeftInv q₀ hv

theorem incomingD5InverseRoundTrip_allJets (v : Model 4) (hv : v ∈ incomingD5SourceOpen N q₀)
    (k : ℕ) :
    iteratedFDeriv ℝ k (incomingD5InverseRoundTrip N q₀) v = iteratedFDeriv ℝ k id v := by
  have h : incomingD5InverseRoundTrip N q₀ =ᶠ[𝓝 v] id := by
    filter_upwards [(incomingD5SourceOpen N q₀).isOpen.mem_nhds hv] with w hw
    exact incomingD5InverseRoundTrip_on N q₀ hw
  exact (h.iteratedFDeriv (𝕜:=ℝ) k).self_of_nhds

def incomingD5RawTarget : Set E4 := Subtype.val '' (incomingD5TargetOpen N q₀ : Set incomingCapBall)

theorem incomingD5RawTarget_open : IsOpen (incomingD5RawTarget N q₀) :=
  incomingCapBall.isOpen.isOpenEmbedding_subtypeVal.isOpenMap _ (incomingD5TargetOpen N q₀).isOpen

def incomingRawCapExtension (v : E4) : incomingCapBall :=
  if h : v ∈ incomingCapBall then ⟨v,h⟩ else incomingAttachmentCapPoint x d (capAttachmentAnchor x d)

theorem incomingRawCapExtension_on (v : incomingCapBall) :
    incomingRawCapExtension (x:=x) (d:=d) v.val = v := by
  simp only [incomingRawCapExtension,dif_pos v.property]

def incomingD5ForwardRoundTrip (v : E4) : E4 :=
  (incomingAttachmentCapPoint x d (incomingD5ProductExtension N q₀
    (N.nativeInverse q₀ (incomingRawCapExtension (x:=x) (d:=d) v)))).val

theorem incomingD5ForwardRoundTrip_on :
    EqOn (incomingD5ForwardRoundTrip N q₀) id (incomingD5RawTarget N q₀) := by
  intro v hv
  obtain ⟨z,hz,rfl⟩ := hv
  unfold incomingD5ForwardRoundTrip
  rw [incomingRawCapExtension_on]
  have hinv := incomingD5Inverse_mem N q₀ ⟨z,hz⟩
  rw [incomingD5ProductExtension_on N q₀ (N.nativeInverse q₀ z) hinv,incomingD5ProductForward_cap]
  exact congrArg Subtype.val (N.nativeRightInv q₀ hz)

/-- The actual inverse identity also holds to every finite jet order on the true cap target. -/
theorem incomingD5ForwardRoundTrip_allJets (v : E4) (hv : v ∈ incomingD5RawTarget N q₀)
    (k : ℕ) :
    iteratedFDeriv ℝ k (incomingD5ForwardRoundTrip N q₀) v = iteratedFDeriv ℝ k id v := by
  have h : incomingD5ForwardRoundTrip N q₀ =ᶠ[𝓝 v] id := by
    filter_upwards [(incomingD5RawTarget_open N q₀).mem_nhds hv] with w hw
    exact incomingD5ForwardRoundTrip_on N q₀ hw
  exact (h.iteratedFDeriv (𝕜:=ℝ) k).self_of_nhds

#print axioms incomingD5ProductCapReadout_allJets
#print axioms incomingD5ProductCapReadout_allJetsWithin
#print axioms incomingD5InverseRoundTrip_allJets
#print axioms incomingD5ForwardRoundTrip_allJets

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41
