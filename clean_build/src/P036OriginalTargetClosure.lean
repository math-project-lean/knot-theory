import KnotHolonomy.ContractRevision20261021.DomainSubmodules
import Lean.Util.CollectAxioms

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option maxRecDepth 8192
open Set Function Filter
open scoped Topology

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P036OriginalTargetClosure
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ContractRevision20261021.DomainSubmodules

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)

/-- The original fixed target, with its original complement, measure and order. -/
abbrev target := revisedTargetSubmodule S.bundle S.adjoint S.atlas
  S.metricData.metric S.measure S.reference S.nativeAdjoint S.order

/-- Exactly the original scalar/genuine-SD jet generator submodule. -/
abbrev core := revisedTargetCoreSubmodule S.bundle S.adjoint S.atlas
  S.metricData.metric S.measure S.reference S.nativeAdjoint S.order

theorem target_closed : IsClosed (target S).carrier :=
  (core S).isClosed_topologicalClosure

/-- Inclusion retains every original generator and its original jet value. -/
def coreInclusion : core S →ₗ[ℝ] target S where
  toFun z := ⟨z.val, subset_closure z.property⟩
  map_add' x y := rfl
  map_smul' c x := rfl

@[simp] theorem coreInclusion_val (z : core S) : (coreInclusion S z).val = z.val := rfl

theorem coreInclusion_continuous : Continuous (coreInclusion S) :=
  continuous_subtype_val.subtype_mk _

theorem coreInclusion_isometry : Isometry (coreInclusion S) := by
  intro x y
  rfl

/-- Density is in the literal old target closure, not an assumed native density. -/
theorem coreInclusion_denseRange : DenseRange (coreInclusion S) := by
  intro y
  obtain ⟨v, hv, hlim⟩ := mem_closure_iff_seq_limit.mp
    (show y.val ∈ closure (core S).carrier from y.property)
  have hlim' : Tendsto (fun n => coreInclusion S ⟨v n,hv n⟩) atTop (𝓝 y) :=
    tendsto_subtype_rng.mpr hlim
  apply isClosed_closure.mem_of_tendsto hlim'
  exact Eventually.of_forall (fun n => subset_closure (mem_range_self (⟨v n,hv n⟩ : core S)))

/-- Each old target element admits a sequence of its actual old generators. -/
theorem exists_core_sequence (y : target S) :
    ∃ z : ℕ → core S, Tendsto (fun n => coreInclusion S (z n)) atTop (𝓝 y) := by
  obtain ⟨v, hv, hlim⟩ := mem_closure_iff_seq_limit.mp
    (show y.val ∈ closure (core S : Set _) from y.property)
  refine ⟨fun n => ⟨v n,hv n⟩, ?_⟩
  exact tendsto_subtype_rng.mpr hlim

def coreSequence (y : target S) : ℕ → core S := Classical.choose (exists_core_sequence S y)

theorem coreSequence_tendsto (y : target S) :
    Tendsto (fun n => coreInclusion S (coreSequence S y n)) atTop (𝓝 y) :=
  Classical.choose_spec (exists_core_sequence S y)

theorem coreSequence_cauchy (y : target S) :
    CauchySeq (fun n => coreInclusion S (coreSequence S y n)) :=
  (coreSequence_tendsto S y).cauchySeq

theorem coreSequence_raw_cauchy (y : target S) : CauchySeq (coreSequence S y) := by
  have h := coreSequence_cauchy S y
  rw [Metric.cauchySeq_iff] at h ⊢
  exact h

theorem coreSequence_original_membership (y : target S) (n : ℕ) :
    (coreSequence S y n).val ∈
      KnotHolonomy.ContractRevision20261021.ASDLinearization.TargetCoreSet
        S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference S.nativeAdjoint S.order :=
  (coreSequence S y n).property

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P036OriginalTargetClosure

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.P036OriginalTargetClosure.coreInclusion_denseRange
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.P036OriginalTargetClosure.coreSequence_tendsto
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.P036OriginalTargetClosure.coreSequence_raw_cauchy
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.P036OriginalTargetClosure.coreSequence_original_membership
