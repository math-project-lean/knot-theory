import KnotHolonomy.ContractRevision20261031.FixedRootEndpointTransport
import Mathlib.Topology.Connected.LocallyPathConnected

/-!
The finite-path chart-change edge. Two endpoint transports agree when the
endpoints are joined by an actual continuous path in the overlap. The
overlap need not be connected: its original path component supplies the
open connected set internally. The phase is still the scalar phase whose
root rotation has angle 2*psi.

Only the already supplied phase gradients, SAME raw-field AE readouts,
continuous representatives, and actual potential derivatives enter. No
global representation, arbitrary rough curve trace, or assumed affine
transition is introduced. SOURCE_ONLY until matching native validation.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set Function MeasureTheory
open scoped Topology ContDiff

namespace KnotHolonomy.ContractRevision20261031.FixedRootEndpointPathOverlap
open FixedRootAffineOverlap FixedRootEndpointTransport

/-- Actual `JoinedIn` supplies precisely the connected overlap needed for
one finite path segment; a transition certificate is derived, not input. -/
theorem rootEndpointTransport_eq_of_joinedIn
    (U V : Set Coordinates) (hU : IsOpen U) (hV : IsOpen V)
    (psiP psiQ : Coordinates → ℝ)
    (hDP : DifferentiableOn ℝ psiP U) (hDQ : DifferentiableOn ℝ psiQ V)
    (hgrad : ∀ z ∈ U ∩ V, fderiv ℝ psiP z = fderiv ℝ psiQ z)
    (aP aQ bP bQ : Fin 3 → Fin 3 → Coordinates → ℝ)
    (FP FQ : Fin 3 → Coordinates → ℝ)
    (haP : ∀ c i, aP c i =ᵐ[volume.restrict U] bP c i)
    (haQ : ∀ c i, aQ c i =ᵐ[volume.restrict V] bQ c i)
    (hcP : ∀ c i, ContinuousOn (bP c i) U)
    (hcQ : ∀ c i, ContinuousOn (bQ c i) V)
    (hraw : ∀ c i z, z ∈ U ∩ V →
      aP c i z = rootPhaseRotate (psiP z-psiQ z) (fun d => aQ d i z) c)
    (hFP : ∀ c z, z ∈ U → HasFDerivAt (FP c) (modelCoordinateCovector (bP c) z) z)
    (hFQ : ∀ c z, z ∈ V → HasFDerivAt (FQ c) (modelCoordinateCovector (bQ c) z) z)
    (x y : Coordinates) (hxy : JoinedIn (U ∩ V) x y) :
    rootEndpointTransport psiP FP x y = rootEndpointTransport psiQ FQ x y := by
  let W := pathComponentIn (U ∩ V) x
  have hx : x ∈ U ∩ V := hxy.source_mem
  have hWx : x ∈ W := mem_pathComponentIn_self hx
  have hWy : y ∈ W := hxy
  have hW : IsOpen W := (hU.inter hV).pathComponentIn x
  have hWconn : IsPreconnected W :=
    (isPathConnected_pathComponentIn hx).isConnected.isPreconnected
  have hWUV : W ⊆ U ∩ V := pathComponentIn_subset
  have hWU : W ⊆ U := hWUV.trans inter_subset_left
  have hWV : W ⊆ V := hWUV.trans inter_subset_right
  have hdP : DifferentiableOn ℝ psiP W := hDP.mono hWU
  have hdQ : DifferentiableOn ℝ psiQ W := hDQ.mono hWV
  have hzero : W.EqOn (fderiv ℝ (fun z => psiP z-psiQ z)) 0 := by
    intro z hz
    change fderiv ℝ (fun z => psiP z-psiQ z) z = 0
    rw [fderiv_fun_sub (hdP.differentiableAt (hW.mem_nhds hz))
      (hdQ.differentiableAt (hW.mem_nhds hz)),hgrad z (hWUV hz),sub_self]
  have hphase : ∀ z ∈ W, psiP z-psiQ z = psiP x-psiQ x := by
    intro z hz
    exact hW.is_const_of_fderiv_eq_zero hWconn (hdP.sub hdQ) hzero hz hWx
  have hrel : ∀ c i z, z ∈ W →
      bP c i z = rootPhaseRotate (psiP x-psiQ x) (fun d => bQ d i z) c := by
    apply rootPhaseReadout_eqOn_of_ae W hW (psiP x-psiQ x) aP aQ bP bQ
      (fun c i => ae_restrict_of_ae_restrict_of_subset hWU (haP c i))
      (fun c i => ae_restrict_of_ae_restrict_of_subset hWV (haQ c i))
      (fun c i => (hcP c i).mono hWU)
      (fun c i => (hcQ c i).mono hWV)
    intro c i z hz
    rw [hraw c i z (hWUV hz),hphase z hz]
  have haffine : ∀ c z, z ∈ W →
      FP c z-rootPhaseRotate (psiP x-psiQ x) (fun d => FQ d z) c =
        FP c x-rootPhaseRotate (psiP x-psiQ x) (fun d => FQ d x) c :=
    rootPhasePotential_affineOn W hW hWconn (psiP x-psiQ x) bP bQ FP FQ
      (fun c z hz => hFP c z (hWU hz))
      (fun c z hz => hFQ c z (hWV hz)) hrel x hWx
  exact rootEndpointTransport_overlap W psiP psiQ FP FQ x hphase haffine x y hWx hWy

#print axioms rootEndpointTransport_eq_of_joinedIn
end KnotHolonomy.ContractRevision20261031.FixedRootEndpointPathOverlap
end
