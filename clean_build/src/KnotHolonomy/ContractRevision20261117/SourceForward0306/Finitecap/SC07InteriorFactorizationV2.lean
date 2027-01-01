import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC07ActualPushGeometryV2
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option quotPrecheck false
set_option maxHeartbeats 280000
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Topology
open scoped ContDiff Manifold Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC07
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapBranchedCarrier SourceCapFilledChartedSpace SourceActualCapInteriorModel
open SourceCapFilledSmoothManifold
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
local notation "Fc" => CapFilledCarrier x d n
local notation "Oc" => capInteriorOpen x d n hn
local notation "Mc" => ↥(capInteriorOpen x d n hn)
local notation "IF" => 𝓡∂ 4
local notation "IM" => 𝓘(ℝ,E4)
local notation "IR" => 𝓘(ℝ,ℝ)

theorem smooth_into_actualInterior {E H Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace Y] [ChartedSpace H Y] (J : ModelWithCorners ℝ E H)
    (f : Y → Fc) (hf : letI := capFilledChartedSpace x d n hn; ContMDiff J IF ∞ f)
    (hi : ∀ y, f y ∈ Oc) :
    letI := capInteriorEuclideanChartedSpace x d n hn
    ContMDiff J IM ∞ (fun y : Y => (⟨f y,hi y⟩ : Mc)) := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  letI := capInteriorEuclideanChartedSpace x d n hn
  let e := capInteriorModelDiffeomorph x d n hn
  let g : Y → Mc := fun y => ⟨f y,hi y⟩
  have hg : ContMDiff J IF ∞ g := (ContMDiff.subtypeVal_comp_iff (Oc) g).mp hf
  have he (p : Mc) : e.symm p = p := by
    have h1 : e (e.symm p) = e.symm p := capInteriorModelDiffeomorph_value x d n hn (e.symm p)
    exact h1.symm.trans (e.apply_symm_apply p)
  have h := e.symm.contMDiff.comp hg
  have heq : e.symm ∘ g = g := funext (fun y => he (g y))
  rw [heq] at h
  exact h

variable (G : ActualPushGeometryV2 x d n hn)

def endpointR (p : Fc) : Mc := ⟨G.push (1,p),G.endInside p⟩

def interiorPush (a : ℝ × Mc) : Mc :=
  ⟨G.push (a.1,a.2.val),G.staysInside a.2.val a.2.property a.1⟩

theorem endpointR_smooth :
    letI := capFilledChartedSpace x d n hn
    letI := capInteriorEuclideanChartedSpace x d n hn
    ContMDiff IF IM ∞ (endpointR x d n hn G) := by
  letI := capFilledChartedSpace x d n hn
  letI := capInteriorEuclideanChartedSpace x d n hn
  exact smooth_into_actualInterior x d n hn IF _ (G.smooth.comp (contMDiff_const.prodMk contMDiff_id))
    G.endInside

theorem interiorPush_smooth :
    letI := capInteriorEuclideanChartedSpace x d n hn
    ContMDiff ((IR).prod IM) IM ∞ (interiorPush x d n hn G) := by
  letI := capFilledChartedSpace x d n hn
  letI := capInteriorEuclideanChartedSpace x d n hn
  have hi := capInterior_inclusion_smooth x d n hn
  exact smooth_into_actualInterior x d n hn ((IR).prod IM) _
    (G.smooth.comp (contMDiff_fst.prodMk (hi.comp contMDiff_snd)))
    (fun a => G.staysInside a.2.val a.2.property a.1)

theorem endpointR_homotopy_end (p : Fc) : (endpointR x d n hn G p).val = G.push (1,p) := rfl

theorem interiorPush_start (p : Mc) : interiorPush x d n hn G (0,p) = p :=
  Subtype.ext (G.start p.val 0 le_rfl)

theorem interiorPush_end (p : Mc) : interiorPush x d n hn G (1,p) = endpointR x d n hn G p.val := rfl

#print axioms endpointR_smooth
#print axioms interiorPush_smooth
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC07
