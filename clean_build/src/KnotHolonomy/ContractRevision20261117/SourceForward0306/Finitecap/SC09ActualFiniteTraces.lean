import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC09ActualFilledTraceTerm
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC09ActualBoundaryTraceTerm
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Topology Filter MeasureTheory
open scoped Topology ContDiff Manifold BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC09
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapInteriorModel
open SourceCapBranchedCarrier SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open GC01 SC01
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
local notation "Fc" => CapFilledCarrier x d n
local notation "Bc" => (actualBoundary x d n hn : Type)
local notation "IF" => 𝓡∂ 4
local notation "IB" => 𝓘(ℝ,Fin 3 → ℝ)
local notation "AF" => OmegaF x d n hn 4
local notation "AB" => OmegaB x d n hn 3

def selectedCommonCut :
    letI := capFilledChartedSpace x d n hn
    Σ s : Finset (CommonLabel x d n hn), FiniteSmoothCut IF univ (actualCutCover x d n hn) s := by
  letI := capFilledChartedSpace x d n hn
  let h := actualCommonCut_exists x d n hn
  exact ⟨Classical.choose h,(Classical.choose_spec h).some⟩

def termCenter (a : CommonLabel x d n hn) : Fc := a.elim Subtype.val id

theorem termCenter_source (a : CommonLabel x d n hn) :
    letI := capFilledChartedSpace x d n hn
    actualCutCover x d n hn a ⊆ (extChartAt IF (termCenter x d n hn a)).source := by
  letI := capFilledChartedSpace x d n hn
  rw [extChartAt_source]
  cases a with
  | inl b => exact Subset.rfl
  | inr p => exact inter_subset_left

theorem boundaryCutSupport (b : Bc) (w : Fc → ℝ)
    (h : tsupport w ⊆ actualCutCover x d n hn (Sum.inl b)) :
    letI := actualBoundaryChartedSpace x d n hn
    tsupport (w ∘ (Subtype.val : Bc → Fc)) ⊆ (extChartAt IB b).source := by
  letI := actualBoundaryChartedSpace x d n hn
  letI := capFilledChartedSpace x d n hn
  rw [extChartAt_source]
  change tsupport (w ∘ Subtype.val) ⊆ (actualBoundaryPartialChart x d n hn b).source
  rw [actualBoundaryPartialChart_source]
  have hpre : tsupport (w ∘ (Subtype.val : Bc → Fc)) ⊆ Subtype.val ⁻¹' tsupport w :=
    closure_minimal (fun _ hp => subset_closure hp) (isClosed_closure.preimage continuous_subtype_val)
  exact fun p hp => h (hpre hp)

def traceAtCommonBoundaryLabel (a : CommonLabel x d n hn) (w : Fc → ℝ) (hw : Continuous w)
    (h : tsupport w ⊆ actualCutCover x d n hn a) : AB →ₗ[ℂ] ℂ := by
  cases a with
  | inl b =>
    exact boundaryTraceTerm x d n hn b (w ∘ Subtype.val)
      (hw.comp continuous_subtype_val) (boundaryCutSupport x d n hn b w h)
  | inr _ => exact 0

def actualTF : AF →ₗ[ℂ] ℂ := by
  letI := capFilledChartedSpace x d n hn
  let data := selectedCommonCut x d n hn
  exact ∑ i : data.1, filledTraceTerm x d n hn (termCenter x d n hn (data.2.label i))
    (data.2.weight i) (data.2.smooth i).continuous
    ((data.2.subordinate i).trans (termCenter_source x d n hn (data.2.label i)))

def actualTB : AB →ₗ[ℂ] ℂ := by
  letI := capFilledChartedSpace x d n hn
  let data := selectedCommonCut x d n hn
  exact ∑ i : data.1, traceAtCommonBoundaryLabel x d n hn (data.2.label i)
    (data.2.weight i) (data.2.smooth i).continuous (data.2.subordinate i)

#print axioms selectedCommonCut
#print axioms actualTF
#print axioms actualTB
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC09
