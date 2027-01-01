import ViewColour036
import FrameFacts036
import FrameVolume036
import CapPrincipal036
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2700000
set_option maxRecDepth 13300
set_option synthInstance.maxHeartbeats 420000
namespace Knot036.Tail
open Set Filter Function MeasureTheory Topology
open scoped ContDiff Topology BigOperators Matrix
open Knot036.Chart Knot036.Cutoff
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013.ASDGeometry
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.P007I13.GaugeTrace KnotHolonomy.P007I13.OperatorNormalization
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open NativeFiniteJets NativeInvariantSmoothing P038Geometry


open SC01 Manifold
open scoped Manifold
universe u v w
variable {M : Type u} [TopologicalSpace M] [ChartedSpace Plane M] {k : ℕ}
local notation "eu" => 𝓘(ℝ,Plane)

variable [IsManifold (eu) ∞ M]
local notation "PS" => (Plane × ℝ)
local notation "euS" => 𝓘(ℝ,Plane × ℝ)
local notation "piH" => (eu).prod 𝓘(ℝ,ℝ)
local notation "PSC" n:arg => ((Plane × ℝ) [⋀^Fin n]→L[ℝ] ℂ)

open Knot036.Gaussian
local notation "bb" => (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
variable (U : Set Plane) (g : Plane → Metric4)
  (symm : ∀ z ∈ U, ∀ v w, g z v w = g z w v)
  (pos : ∀ z ∈ U, ∀ v, v ≠ 0 → 0 < g z v v)
local notation "R" => onFrame U g symm pos

theorem onFrame_facts (Γ : TangentConn) (f : Plane → ℝ) (c : ℝ) (hc : 0 < c)
    (hu : IsOpen U) (hg : ContDiffOn ℝ ∞ g U) (hγ : ContDiffOn ℝ ∞ Γ U)
    (ht : symmetricConn Γ U)
    (hmetric : ∀ z ∈ U, ∀ u v w, fderiv ℝ g z u v w = g z (Γ z u v) w + g z v (Γ z u w))
    (hf : ContDiffOn ℝ ∞ f U)
    (hh : ∀ z ∈ U, f z ^ 2 = c * density4 (g z))
    (hd : ∀ z ∈ U, 0 < ((bb).toMatrix (fun k => unitFrameField U g symm pos (bb) k z)).det) :
    FrameFacts U (R) Γ f := by
  have hF : ContDiffOn ℝ ∞ (frameMap (R)) U :=
    coframeField_inverse_smooth U g symm pos (bb) hg
  have hI : ContDiffOn ℝ ∞ (frameInv (R)) U := coframeField_smooth U g symm pos (bb) hg
  have hO : ∀ z ∈ U, ∀ v u, g z ((R) z v) ((R) z u) = inner ℝ v u := by
    intro z hz v u
    have he : inner ℝ (((R) z).symm ((R) z v)) (((R) z).symm ((R) z u)) =
        g z ((R) z v) ((R) z u) :=
      coframeField_pairing U g symm pos (bb) z hz ((R) z v) ((R) z u)
    rwa [ContinuousLinearEquiv.symm_apply_apply,ContinuousLinearEquiv.symm_apply_apply,eq_comm] at he
  refine ⟨hu,hF,hI,hγ,ht,frameConn_skew g Γ (R) U hu hg hγ hF hI hmetric hO,
    hf,?_,c,hc.ne',?_⟩
  · intro z hz hv
    have hp := mul_pos hc (density4_pos (g z) (symm z hz) (pos z hz))
    rw [← hh z hz,hv,zero_pow (by decide : 2 ≠ 0)] at hp
    exact (lt_irrefl _ hp)
  intro z hz
  have hm : 0 < ((bb).toMatrix (frameVector ((R) z))).det := by
    rw [show frameVector ((R) z) = _ from funext (onFrame_basis U g symm pos z hz)]
    exact hd z hz
  have hv := (frame_volume (g z) ((R) z) hm (onFrame_metric U g symm pos z hz)).2
  change _ * (planeMatrix ((R) z).toContinuousLinearMap).det = _
  rw [frame_det_matrix,hh z hz,mul_assoc]
  exact (congrArg (c * ·) hv).trans (mul_one _)

#print axioms onFrame_facts
end Knot036.Tail
end
