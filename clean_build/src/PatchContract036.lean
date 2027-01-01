import FlatPatch036
import ReadFour036
import FrameFactsCap036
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


open Knot036.Coh Knot036.Trivial Knot036.Gaussian
open P026LC
variable {d : ℕ} {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
local notation "OO" => NativeOrdered d 1 W
local notation "AA" => NativeAlternating d 2 W
local notation "TT" => W × NativeAlternating d 2 W
local notation "XX" => NativeE d

open KnotHolonomy.ContractRevision20261109 SourcePositiveMetricGram
local notation "bb" m:arg => (EuclideanSpace.basisFun (Fin m) ℝ).toBasis

def patch_contract (hd : d = 4) (U : Set XX) (g : XX → XX →L[ℝ] XX →L[ℝ] ℝ)
    (symm : ∀ z ∈ U, ∀ v w, g z v w = g z w v)
    (pos : ∀ z ∈ U, ∀ v, v ≠ 0 → 0 < g z v v)
    (Γ : XX → XX →L[ℝ] XX →L[ℝ] XX)
    (H : XX → AA →L[ℝ] AA) (P : (XX → OO) → XX → TT) (T : XX → TT →L[ℝ] Fibre) :
    Prop := by
  subst d
  exact flat_patch U (fun z => density4 (g z)) (onFrame U g symm pos) Γ H P T

variable (hd : d = 4) (U : Set (NativeE d))
    (g : NativeE d → NativeE d →L[ℝ] NativeE d →L[ℝ] ℝ)
    (symm : ∀ z ∈ U, ∀ v w, g z v w = g z w v)
    (pos : ∀ z ∈ U, ∀ v, v ≠ 0 → 0 < g z v v)
    (Γ : NativeE d → NativeE d →L[ℝ] NativeE d →L[ℝ] NativeE d)
    (H : NativeE d → NativeAlternating d 2 W →L[ℝ] NativeAlternating d 2 W)
    (P : (NativeE d → NativeOrdered d 1 W) → NativeE d → W × NativeAlternating d 2 W)
    (T : NativeE d → (W × NativeAlternating d 2 W) →L[ℝ] Fibre)
local notation "e₀" z:arg => fun j => unitFrameField U g symm pos (bb d) j z

theorem realize_patch [FiniteDimensional ℝ W] (hu : IsOpen U) (hg : ContDiffOn ℝ ∞ g U)
    (hγ : ContDiffOn ℝ ∞ Γ U)
    (ht : ∀ z ∈ U, ∀ u v, Γ z u v = Γ z v u)
    (hm : ∀ z ∈ U, ∀ u v w, fderiv ℝ g z u v w = g z (Γ z u v) w + g z v (Γ z u w))
    (hs : ContDiffOn ℝ ∞ (fun z => metricDensity (bb d) (g z)) U)
    (hor : ∀ z ∈ U, 0 < ((bb d).toMatrix (e₀ z)).det)
    (hstar : ∀ z ∈ U, ∀ t, H z t = starFour hd g z t)
    (h : ∀ z ∈ U, ∀ e, (∀ j, e j = (e₀ z) j) →
      (∀ j k, g z (e j) (e k) = if j = k then 1 else 0) →
      slot_law e (Γ z) (H z) (fun s => P s z) (T z) z) :
    patch_contract hd U g symm pos Γ H P T := by
  subst d
  let R := onFrame U g symm pos
  have hp (z : Plane) (hz : z ∈ U) := density4_pos _ (symm z hz) (pos z hz)
  refine ⟨onFrame_facts U g symm pos Γ _ 1 one_pos hu hg hγ ht hm
    (hs.sqrt (fun z hz => (hp z hz).ne')) (fun z hz => ?_) hor,?_⟩
  · rw [one_mul]
    exact Real.sq_sqrt (hp z hz).le
  intro z hz
  have he := onFrame_basis U g symm pos z hz
  have he' := onFrame_metric U g symm pos z hz
  have hd' : 0 < ((bb 4).toMatrix (frameVector (R z))).det := by
    rw [show frameVector (R z) = _ from funext he]
    exact hor z hz
  refine ⟨hp z hz,(frame_volume _ _ hd' he').2,h z hz _ he he',?_⟩
  intro t k
  rw [hstar z hz t]
  exact frame_star _ _ hd' he' t k

#print axioms patch_contract
#print axioms realize_patch
end Knot036.Tail
end
