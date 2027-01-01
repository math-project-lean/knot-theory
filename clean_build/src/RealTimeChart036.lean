import Mathlib.Geometry.Manifold.LocalDiffeomorph
import LocalPair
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
open Knot036.Chart


open Manifold
open scoped Manifold
universe u v w
variable {M : Type u} [TopologicalSpace M] [ChartedSpace Plane M] {k : ℕ}
local notation "eu" => 𝓘(ℝ,Plane)

variable [IsManifold (eu) ∞ M]
local notation "PS" => (Plane × ℝ)
local notation "euS" => 𝓘(ℝ,Plane × ℝ)
local notation "piH" => (eu).prod 𝓘(ℝ,ℝ)
local notation "PSC" n:arg => ((Plane × ℝ) [⋀^Fin n]→L[ℝ] ℂ)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {Y : Type*}
  [TopologicalSpace Y] [ChartedSpace V Y] {γ : ℝ}
local notation "yv" => 𝓘(ℝ,V)
local notation "tr" => 𝓘(ℝ,ℝ)
local notation "yvP" => (yv).prod (tr)
local notation "Dr" => PartialDiffeomorph (yvP) (eu) (Y × ℝ) M ∞

def clampOpen (U : TopologicalSpace.Opens ℝ) (h : (0:ℝ) ∈ U) (t : ℝ) : U := by
  classical
  exact if a : t ∈ U then ⟨t,a⟩ else ⟨0,h⟩
theorem clampOpen_apply {U : TopologicalSpace.Opens ℝ} (h : (0:ℝ) ∈ U)
    {t : ℝ} (ht : t ∈ U) : (clampOpen U h t).val = t := by simp [clampOpen,ht]

def realTimeChart (Y : Type*) [TopologicalSpace Y] [ChartedSpace V Y]
    (U : TopologicalSpace.Opens ℝ) (h : (0:ℝ) ∈ U) :
    PartialDiffeomorph (yvP) (yvP) (Y × ℝ) (Y × U) ∞ where
  toFun p := (p.1,clampOpen U h p.2)
  invFun p := (p.1,p.2.val)
  source := {q | q.2 ∈ U}
  target := univ
  map_source' _ _ := mem_univ _
  map_target' p _ := p.2.property
  left_inv' p hp := Prod.ext rfl (clampOpen_apply h (show p.2 ∈ U from hp))
  right_inv' p _ := Prod.ext rfl (Subtype.ext (clampOpen_apply h p.2.property))
  open_source := U.isOpen.preimage continuous_snd
  open_target := isOpen_univ
  contMDiffOn_toFun := by
    intro p hp
    have h1 : ContMDiffAt (yvP) (yv) ∞ (@Prod.fst Y ℝ) p := contMDiff_fst.contMDiffAt
    have h2 : ContMDiffAt (yvP) (tr) ∞ (fun q : Y × ℝ => clampOpen U h q.2) p := by
      apply (ContMDiffAt.subtypeVal_comp_iff U _ p).mp
      apply contMDiff_snd.contMDiffAt.congr_of_eventuallyEq
      filter_upwards [(U.isOpen.preimage continuous_snd).mem_nhds hp] with q hq
      exact clampOpen_apply h hq
    exact (h1.prodMk h2).contMDiffWithinAt
  contMDiffOn_invFun := by
    have h1 : ContMDiff (yvP) (yv) ∞ (@Prod.fst Y U) := contMDiff_fst
    have h2 : ContMDiff (yvP) (tr) ∞ (fun q : Y × U => q.2.val) :=
      (contMDiff_subtype_val (U := U)).comp contMDiff_snd
    exact (h1.prodMk h2).contMDiffOn

def realCollar {U : TopologicalSpace.Opens ℝ} (h : (0:ℝ) ∈ U)
    (c : PartialDiffeomorph (yvP) (eu) (Y × U) M ∞) : Dr :=
  (realTimeChart Y U h).trans c

theorem realCollar_src {U : TopologicalSpace.Opens ℝ} (h : (0:ℝ) ∈ U)
    (c : PartialDiffeomorph (yvP) (eu) (Y × U) M ∞) (hc : c.source = univ) :
    (realCollar h c).source = {q | q.2 ∈ U} := by
  ext p
  exact ⟨fun h => h.1,fun hm => ⟨hm, hc.symm ▸ mem_univ _⟩⟩

theorem realCollar_value {U : TopologicalSpace.Opens ℝ} (h : (0:ℝ) ∈ U)
    (c : PartialDiffeomorph (yvP) (eu) (Y × U) M ∞) (q : Y × U) :
    realCollar h c (q.1,q.2.val) = c q := by
  change c (q.1,clampOpen U h q.2.val) = c q
  exact congrArg c (Prod.ext rfl (Subtype.ext (clampOpen_apply h q.2.property)))

#print axioms clampOpen
#print axioms clampOpen_apply
#print axioms realTimeChart
#print axioms realCollar
#print axioms realCollar_src
#print axioms realCollar_value
end Knot036.Tail
end
