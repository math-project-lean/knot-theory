import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC07CollarGlueSmoothV2
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Topology Filter
open scoped ContDiff Manifold Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC07
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapBranchedCarrier SourceCapFilledChartedSpace SourceActualCapInteriorModel
open GC01

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
local notation "Fc" => CapFilledCarrier x d n
local notation "Bc" => actualBoundary x d n hn
local notation "Oc" => capInteriorOpen x d n hn
local notation "IF" => 𝓡∂ 4
local notation "IR" => 𝓘(ℝ,ℝ)

def nativePushSmoothV2 (f : ℝ × Fc → Fc) : Prop := by
  letI := capFilledChartedSpace x d n hn
  exact ContMDiff ((IR).prod IF) IF ∞ f

def nativePushNormalV2 (f : ℝ × Fc → Fc) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∃ γ : Fc × ℝ → Fc,
    (∀ b : Fc, b ∈ Bc → γ (b,0) = b) ∧
    ∀ (b : Fc), b ∈ Bc → ∀ (t : ℝ), t ∈ Icc 0 (ε/8) → f (1,γ (b,t)) = γ (b,ε/4)

def nativePushLawsV2 (f : ℝ × Fc → Fc) : Prop :=
  nativePushSmoothV2 x d n hn f ∧
  (∀ (p : Fc) (s : ℝ), s ≤ 0 → f (s,p) = p) ∧
  (∀ (p : Fc) (s : ℝ), 1 ≤ s → f (s,p) = f (1,p)) ∧
  (∀ (p : Fc), p ∈ (Oc : Set Fc) → ∀ s : ℝ, f (s,p) ∈ (Oc : Set Fc)) ∧
  (∀ p : Fc, f (1,p) ∈ (Oc : Set Fc)) ∧ nativePushNormalV2 x d n hn f

abbrev ActualPushGeometryV2 := {f : ℝ × Fc → Fc // nativePushLawsV2 x d n hn f}

namespace ActualPushGeometryV2
variable {x d n hn}
abbrev push (G : ActualPushGeometryV2 x d n hn) := G.val
theorem smooth (G : ActualPushGeometryV2 x d n hn) :
    letI := capFilledChartedSpace x d n hn
    ContMDiff ((IR).prod IF) IF ∞ G.push := G.property.1
theorem start (G : ActualPushGeometryV2 x d n hn) (p : Fc) (s : ℝ) (hs : s ≤ 0) :
    G.push (s,p) = p := G.property.2.1 p s hs
theorem stop (G : ActualPushGeometryV2 x d n hn) (p : Fc) (s : ℝ) (hs : 1 ≤ s) :
    G.push (s,p) = G.push (1,p) := G.property.2.2.1 p s hs
theorem staysInside (G : ActualPushGeometryV2 x d n hn) (p : Fc)
    (hp : p ∈ (Oc : Set Fc)) (s : ℝ) : G.push (s,p) ∈ (Oc : Set Fc) :=
  G.property.2.2.2.1 p hp s
theorem endInside (G : ActualPushGeometryV2 x d n hn) (p : Fc) :
    G.push (1,p) ∈ (Oc : Set Fc) := G.property.2.2.2.2.1 p
theorem constantNormal (G : ActualPushGeometryV2 x d n hn) :
    nativePushNormalV2 x d n hn G.push := G.property.2.2.2.2.2
end ActualPushGeometryV2

theorem actualPushGeometryV2_exists : Nonempty (ActualPushGeometryV2 x d n hn) := by
  letI := capFilledChartedSpace x d n hn
  letI := SourceCapFilledHausdorff.capFilled_t2Space x d n
  obtain ⟨ε,hε,γ,H,hH,hU,hf,hi,hz,_,_⟩ := actualBoundary_bismooth_collar x d n hn
  have hzero (b : Bc) : (H ⟨(b.val,0),b.property,le_rfl,hε⟩).val = b.val :=
    (hH _).trans (hz b.val b.property)
  have hinside (p : Fc) : p ∉ Bc ↔ p ∈ Oc := by simp [actualBoundary]
  let f : ℝ × Fc → Fc := fun a => collarPush Bc ε H hε a.1 a.2
  have hsm : nativePushSmoothV2 x d n hn f :=
    collarPush_smoothV2 Bc ε γ H hε hH IF hU hf hi (actualBoundary_compact x d n hn)
  refine ⟨⟨f, hsm, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro p s hs
    exact collarPush_start Bc ε H hε hs p
  · intro p s hs
    exact collarPush_stop Bc ε H hε hs p
  · intro p hp s
    exact (hinside _).mp (collarPush_preserves_interior Bc ε H hε hzero s ((hinside _).mpr hp))
  · intro p
    exact (hinside _).mp (collarPush_end_interior Bc ε H hε hzero p)
  ·
    refine ⟨ε,hε,γ,hz,?_⟩
    intro b hb t ht
    let z : CollarDomain Bc ε := ⟨(b,t),hb,ht.1,ht.2.trans_lt (by linarith)⟩
    have ha : γ (b,t) = (H z).val := (hH z).symm
    change collarPush Bc ε H hε 1 (γ (b,t)) = _
    rw [ha,collarPush_read,hH]
    change γ (b,normalHomotopy ε (1,t)) = _
    rw [normalHomotopy_time_stop le_rfl,endpointNormal_constant hε ht.2]

def actualPushGeometryV2 : ActualPushGeometryV2 x d n hn :=
  Classical.choice (actualPushGeometryV2_exists x d n hn)

#print axioms actualPushGeometryV2
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC07
