import P015OutgoingNativeCompatibility
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
set_option linter.style.haveILetI false
open Set Function Filter Topology Manifold
open scoped Topology Manifold ContDiff
attribute [local instance] Classical.propDecidable

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original

open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open KnotHolonomy.ContractRevision20261110.SourceActualCapAttachment
open KnotHolonomy.ContractRevision20261117.SourceForward0306.P012Original
open GG01 GG02 GG25Canonical GC03

universe u
variable {x : TargetSpectralPoint} {d : SourceWorkingDisk x} {n : ℕ}
  {S : ASDSetup.Raw.{u} d.disk n (x.omega : ℝ)} {hn : 0 < n}
  {g : CapFilledCarrier x d n → E4 →L[ℝ] E4 →L[ℝ] ℝ}
  {β : ℝ} {p : Completion.Surface d.disk} {a : axisPlane}
  (N : OriginalOutgoing933Window x d n S hn g β p a) (q₀ : axisBox a N.radius)

/-- Total representative, using the same original selected center only outside
the original open source. Every comparison below is on that genuine source. -/
def outgoingD5ProductExtension (v : Model 4) : OutgoingProductCollar x d n :=
  if h : v ∈ outgoingD5SourceOpen N q₀ then outgoingD5ProductForward N q₀ ⟨v,h⟩
  else (outgoingFullProductHomeomorph x d n hn).symm (N.L q₀)

theorem outgoingD5ProductExtension_on (v : Model 4) (hv : v ∈ outgoingD5SourceOpen N q₀) :
    outgoingD5ProductExtension N q₀ v = outgoingD5ProductForward N q₀ ⟨v,hv⟩ := by
  simp only [outgoingD5ProductExtension,dif_pos hv]

def outgoingD5ProductCapReadout (v : Model 4) : CapFilledCarrier x d n :=
  (outgoingFullCapHomeomorph x d n hn (outgoingD5ProductExtension N q₀ v)).val

theorem outgoingD5ProductCapReadout_on :
    EqOn (outgoingD5ProductCapReadout N q₀) (outgoingD5NativeForward N q₀)
      (outgoingD5SourceOpen N q₀) := by
  intro v hv
  unfold outgoingD5ProductCapReadout
  rw [outgoingD5ProductExtension_on N q₀ v hv,outgoingD5ProductForward_cap]

theorem outgoingD5ProductCapReadout_germ (v : Model 4) (hv : v ∈ outgoingD5SourceOpen N q₀) :
    outgoingD5ProductCapReadout N q₀ =ᶠ[𝓝 v] outgoingD5NativeForward N q₀ := by
  filter_upwards [(outgoingD5SourceOpen N q₀).isOpen.mem_nhds hv] with w hw
  exact outgoingD5ProductCapReadout_on N q₀ hw

theorem outgoingD5ProductCapReadout_smooth :
    letI := capFilledChartedSpace x d n hn
    ContMDiffOn 𝓘(ℝ,Model 4) (modelWithCornersEuclideanHalfSpace 4) ∞
      (outgoingD5ProductCapReadout N q₀) (outgoingD5SourceOpen N q₀) := by
  letI := capFilledChartedSpace x d n hn
  exact (N.nativeSmoothForward q₀).congr (outgoingD5ProductCapReadout_on N q₀)

/-- The original full native cap chart is the coordinate readout for all jets. -/
def outgoingD5NativeCoordinateReadout (v : Model 4) : Coord 4 :=
  (outgoingD5CapChart N q₀).symm (outgoingD5ProductCapReadout N q₀ v)

theorem outgoingD5NativeCoordinateReadout_on :
    EqOn (outgoingD5NativeCoordinateReadout N q₀)
      (fun w => (outgoingD5CapChart N q₀).symm (outgoingD5NativeForward N q₀ w))
      (outgoingD5SourceOpen N q₀) := by
  intro v hv
  exact congrArg (outgoingD5CapChart N q₀).symm (outgoingD5ProductCapReadout_on N q₀ hv)

theorem outgoingD5NativeCoordinateReadout_allJets (v : Model 4)
    (hv : v ∈ outgoingD5SourceOpen N q₀) (k : ℕ) :
    iteratedFDeriv ℝ k (outgoingD5NativeCoordinateReadout N q₀) v =
      iteratedFDeriv ℝ k
        (fun w => (outgoingD5CapChart N q₀).symm (outgoingD5NativeForward N q₀ w)) v := by
  have h : outgoingD5NativeCoordinateReadout N q₀ =ᶠ[𝓝 v]
      (fun w => (outgoingD5CapChart N q₀).symm (outgoingD5NativeForward N q₀ w)) :=
    (outgoingD5ProductCapReadout_germ N q₀ v hv).fun_comp (outgoingD5CapChart N q₀).symm
  exact (h.iteratedFDeriv (𝕜:=ℝ) k).self_of_nhds

theorem outgoingD5NativeCoordinateReadout_allJetsWithin (v : Model 4)
    (hv : v ∈ outgoingD5SourceOpen N q₀) (k : ℕ) :
    iteratedFDerivWithin ℝ k (outgoingD5NativeCoordinateReadout N q₀) (outgoingD5SourceOpen N q₀) v =
      iteratedFDerivWithin ℝ k
        (fun w => (outgoingD5CapChart N q₀).symm (outgoingD5NativeForward N q₀ w))
        (outgoingD5SourceOpen N q₀) v :=
  iteratedFDerivWithin_congr (outgoingD5NativeCoordinateReadout_on N q₀) hv k

theorem outgoingD5NativeCoordinateReadout_allJets_slots (v : Model 4)
    (hv : v ∈ outgoingD5SourceOpen N q₀) (k : ℕ) (w : Fin k → Model 4) :
    iteratedFDeriv ℝ k (outgoingD5NativeCoordinateReadout N q₀) v w =
      iteratedFDeriv ℝ k
        (fun z => (outgoingD5CapChart N q₀).symm (outgoingD5NativeForward N q₀ z)) v w := by
  rw [outgoingD5NativeCoordinateReadout_allJets N q₀ v hv k]

def outgoingD5InverseRoundTrip (v : Model 4) : Model 4 :=
  outgoingD5NativeInverse N q₀ (outgoingD5ProductCapReadout N q₀ v)

theorem outgoingD5InverseRoundTrip_on :
    EqOn (outgoingD5InverseRoundTrip N q₀) id (outgoingD5SourceOpen N q₀) := by
  intro v hv
  unfold outgoingD5InverseRoundTrip
  rw [outgoingD5ProductCapReadout_on N q₀ hv]
  exact N.nativeLeftInv q₀ hv

theorem outgoingD5InverseRoundTrip_allJets (v : Model 4) (hv : v ∈ outgoingD5SourceOpen N q₀)
    (k : ℕ) :
    iteratedFDeriv ℝ k (outgoingD5InverseRoundTrip N q₀) v = iteratedFDeriv ℝ k id v := by
  have h : outgoingD5InverseRoundTrip N q₀ =ᶠ[𝓝 v] id := by
    filter_upwards [(outgoingD5SourceOpen N q₀).isOpen.mem_nhds hv] with w hw
    exact outgoingD5InverseRoundTrip_on N q₀ hw
  exact (h.iteratedFDeriv (𝕜:=ℝ) k).self_of_nhds

def outgoingD5CoordinateTarget : TopologicalSpace.Opens (Coord 4) :=
  ⟨outgoingD5CoordinatePair N q₀ '' N.nativeDomain q₀,
    (outgoingD5CoordinatePair N q₀).isOpen_image_of_subset_source
      (N.nativeFourCoordinates q₀).1 (outgoingD5Source_mem N q₀)⟩

theorem outgoingD5CoordinateTarget_chart (v : outgoingD5CoordinateTarget N q₀) :
    v.val ∈ (outgoingD5CapChart N q₀).source := by
  obtain ⟨w,hw,hv⟩ := v.property
  rw [←hv]
  have ht := (outgoingD5CoordinatePair N q₀).map_source (outgoingD5Source_mem N q₀ w hw)
  exact (((outgoing884_domains x d n hn a N.radius N.L N.embedding q₀
    original891SourceFrame original891TargetFrame).2 _).mp ht).1

def outgoingD5ForwardRoundTrip (v : Coord 4) : Coord 4 :=
  (outgoingD5CapChart N q₀).symm
    (outgoingD5ProductCapReadout N q₀ (outgoingD5NativeInverse N q₀ (outgoingD5CapChart N q₀ v)))

theorem outgoingD5ForwardRoundTrip_on :
    EqOn (outgoingD5ForwardRoundTrip N q₀) id (outgoingD5CoordinateTarget N q₀) := by
  intro v hv
  have ht : outgoingD5CapChart N q₀ v ∈ outgoingD5TargetOpen N q₀ := ⟨v,hv,rfl⟩
  have hi := outgoingD5Inverse_mem N q₀ ⟨_,ht⟩
  unfold outgoingD5ForwardRoundTrip
  rw [outgoingD5ProductCapReadout_on N q₀ hi]
  have hr : outgoingD5NativeForward N q₀
      (outgoingD5NativeInverse N q₀ (outgoingD5CapChart N q₀ v)) = outgoingD5CapChart N q₀ v :=
    N.nativeRightInv q₀ ht
  exact (congrArg (outgoingD5CapChart N q₀).symm hr).trans
    ((outgoingD5CapChart N q₀).left_inv (outgoingD5CoordinateTarget_chart N q₀ ⟨v,hv⟩))

/-- Every finite jet of the actual native cap-coordinate forward roundtrip is identity. -/
theorem outgoingD5ForwardRoundTrip_allJets (v : Coord 4) (hv : v ∈ outgoingD5CoordinateTarget N q₀)
    (k : ℕ) :
    iteratedFDeriv ℝ k (outgoingD5ForwardRoundTrip N q₀) v = iteratedFDeriv ℝ k id v := by
  have h : outgoingD5ForwardRoundTrip N q₀ =ᶠ[𝓝 v] id := by
    filter_upwards [(outgoingD5CoordinateTarget N q₀).isOpen.mem_nhds hv] with w hw
    exact outgoingD5ForwardRoundTrip_on N q₀ hw
  exact (h.iteratedFDeriv (𝕜:=ℝ) k).self_of_nhds

/-- The full product-to-cap native expression in the original retained frame. -/
def outgoingD5ProductCoordinateMap (v : Coord 4) : Coord 4 :=
  outgoingD5NativeCoordinateReadout N q₀ (original891SourceFrame v)

theorem outgoingD5ProductCoordinateMap_on :
    EqOn (outgoingD5ProductCoordinateMap N q₀) (outgoingD5CoordinatePair N q₀)
      (N.nativeDomain q₀) := by
  intro v hv
  have ht := outgoingD5CoordinateTarget_chart N q₀
    ⟨outgoingD5CoordinatePair N q₀ v,⟨v,hv,rfl⟩⟩
  change (outgoingD5CapChart N q₀).symm
    (outgoingD5ProductCapReadout N q₀ (original891SourceFrame v)) = _
  rw [outgoingD5ProductCapReadout_on N q₀ ⟨v,hv,rfl⟩,outgoingD5Forward_apply]
  exact (outgoingD5CapChart N q₀).left_inv ht

theorem outgoingD5ProductCoordinateMap_germ (v : Coord 4) (hv : v ∈ N.nativeDomain q₀) :
    outgoingD5ProductCoordinateMap N q₀ =ᶠ[𝓝 v] outgoingD5CoordinatePair N q₀ := by
  filter_upwards [(N.nativeFourCoordinates q₀).1.mem_nhds hv] with w hw
  exact outgoingD5ProductCoordinateMap_on N q₀ hw

/-- Every finite mixed jet is exactly the stored original four-coordinate transition jet. -/
theorem outgoingD5ProductCoordinateMap_allJets (v : Coord 4) (hv : v ∈ N.nativeDomain q₀)
    (k : ℕ) :
    iteratedFDeriv ℝ k (outgoingD5ProductCoordinateMap N q₀) v =
      iteratedFDeriv ℝ k (outgoingD5CoordinatePair N q₀) v :=
  ((outgoingD5ProductCoordinateMap_germ N q₀ v hv).iteratedFDeriv (𝕜:=ℝ) k).self_of_nhds

#print axioms outgoingD5NativeCoordinateReadout_allJets
#print axioms outgoingD5NativeCoordinateReadout_allJetsWithin
#print axioms outgoingD5InverseRoundTrip_allJets
#print axioms outgoingD5ForwardRoundTrip_allJets
#print axioms outgoingD5ProductCoordinateMap_allJets

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original
