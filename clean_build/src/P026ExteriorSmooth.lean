import P026ExteriorConnection

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter ContinuousAlternatingMap
open scoped Topology ContDiff BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P026ExteriorConnection
universe u v
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {V : Type v} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {r : ℕ}

local instance : NormedAddCommGroup (Form r E V) := ContinuousAlternatingMap.instNormedAddCommGroup
local instance : NormedSpace ℝ (Form r E V) := ContinuousAlternatingMap.instNormedSpace
local instance : NormedAddCommGroup (V →L[ℝ] V) := ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ (V →L[ℝ] V) := ContinuousLinearMap.toNormedSpace
local instance : NormedAddCommGroup ((V →L[ℝ] V) →L[ℝ] Form r E V) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ ((V →L[ℝ] V) →L[ℝ] Form r E V) :=
  ContinuousLinearMap.toNormedSpace
local instance : NormedAddCommGroup (Form r E V →L[ℝ] (V →L[ℝ] V) →L[ℝ] Form r E V) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ (Form r E V →L[ℝ] (V →L[ℝ] V) →L[ℝ] Form r E V) :=
  ContinuousLinearMap.toNormedSpace

theorem exterior_smoothAt (A : E → E →L[ℝ] V →L[ℝ] V)
    (s : E → Form r E V) (z : E)
    (hA : ContDiffAt ℝ ∞ A z) (hs : ContDiffAt ℝ ∞ s z) :
    ContDiffAt ℝ ∞ (exterior A s) z := by
  let K : Form r E V →L[ℝ] (V →L[ℝ] V) →L[ℝ] Form r E V :=
    (ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ E V V (Fin r)).flip
  have hb : IsBoundedLinearMap ℝ (fun η : Form r E V => K η) :=
    IsLinearMap.with_bound
      { map_add := by intro η τ; exact K.map_add η τ
        map_smul := by intro c η; exact K.map_smul c η }
      ‖K‖ (fun η => K.le_opNorm η)
  have hK : ContDiffAt ℝ ∞ (fun y => K (s y)) z :=
    hb.contDiff.contDiffAt.comp z hs
  have ha : ContDiffAt ℝ ∞ (action A s) z := hK.clm_comp hA
  have hd := (hs.fderiv_right (m := ∞) (by simp)).add ha
  exact ContDiffAt.comp (E := E) (F := E →L[ℝ] Form r E V) (G := Form (r+1) E V) z
    (ContinuousLinearMap.contDiff (E := E →L[ℝ] Form r E V) (F := Form (r+1) E V)
      (alternatizeUncurryFinCLM ℝ E V)).contDiffAt hd

theorem exterior_smoothOn (A : E → E →L[ℝ] V →L[ℝ] V)
    (s : E → Form r E V) (U : Set E) (hU : IsOpen U)
    (hA : ContDiffOn ℝ ∞ A U) (hs : ContDiffOn ℝ ∞ s U) :
    ContDiffOn ℝ ∞ (exterior A s) U := by
  intro z hz
  exact (exterior_smoothAt A s z (hA.contDiffAt (hU.mem_nhds hz))
    (hs.contDiffAt (hU.mem_nhds hz))).contDiffWithinAt

#print axioms exterior_smoothOn
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P026ExteriorConnection
end
