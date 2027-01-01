import KnotHolonomy.ContractRevision20261030.ActualFiniteOrbifoldPartition
import KnotHolonomy.ContractRevision20261020.PositiveWeightNativeCompactMiddle

/-! Actual full-orbifold compact scalar cutoffs for the original ambient space.
Every cutoff is constructed from the adopted native orbifold partition.
Its full normal lifts are smooth on the axes as well as off them.
This file does not yet assert uniform all-jet tail estimates. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter
open scoped Topology

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P036OriginalTargetDensity
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ContractRevision20261021.OrbifoldScalarPartition
open KnotHolonomy.ContractRevision20261030.ActualFiniteOrbifoldPartition

universe u v
private theorem compactSupport_finset_sum {X : Type u} [TopologicalSpace X]
    {ι : Type v} (I : Finset ι) (f : ι → X → ℝ)
    (h : ∀ i ∈ I, HasCompactSupport (f i)) :
    HasCompactSupport (fun x => ∑ i ∈ I, f i x) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
      convert (HasCompactSupport.zero : HasCompactSupport (0 : X → ℝ)) using 1
      funext x
      simp only [Finset.sum_empty]
      rfl
  | @insert i I hi ih =>
      have hfirst := h i (Finset.mem_insert_self i I)
      have hrest := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
      convert hfirst.add hrest using 1
      funext x
      simp only [Finset.sum_insert hi]
      rfl

variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)

/-- A compact native cutoff equal to one on an open neighborhood of any
specified actual ambient compact set. The scalar and all full normal lifts
are smooth. No cutoff family or full-axis smoothness is an input. -/
theorem exists_actualFullCompactCutoff
    (C : Set (Completion.Ambient d)) (hC : IsCompact C) :
    ∃ chi : Completion.Ambient d → ℝ,
      HasCompactSupport chi ∧ AmbientOrbifoldSmooth S.bundle S.atlas chi ∧
        ∃ V : Set (Completion.Ambient d), IsOpen V ∧ C ⊆ V ∧
          ∀ p ∈ V, chi p = 1 := by
  obtain ⟨ι,c,rho,I,V,hV,hCV,_hmeet,_hsub,hcompact,hsmooth,hone⟩ :=
    exists_actualFiniteOrbifoldPartition S.bundle S.atlas
      (fun _ => Set.univ) (fun _ => Filter.univ_mem) C hC
  exact ⟨fun p => ∑ i ∈ I, (rho i) p,
    compactSupport_finset_sum I (fun i p => (rho i) p) hcompact,
    AmbientOrbifoldSmooth.finset_sum S.bundle S.atlas I
      (fun i p => (rho i) p) hsmooth,
    V,hV,hCV,hone⟩

/-- The construction applies to the literal original attached-time
sublevels, whose compactness is an existing theorem of the fixed geometry. -/
theorem exists_actualFullCompactTimeCutoff (R : ℝ) :
    ∃ chi : Completion.Ambient d → ℝ,
      HasCompactSupport chi ∧ AmbientOrbifoldSmooth S.bundle S.atlas chi ∧
        ∃ V : Set (Completion.Ambient d), IsOpen V ∧
          {p | KnotHolonomy.ContractRevision20261020.PositiveWeightSupply.actualAttachedTime d p ≤ R} ⊆ V ∧
          ∀ p ∈ V, chi p = 1 :=
  exists_actualFullCompactCutoff S _
    (KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus.nativeAttachedTime_sublevel_isCompact d R)

#print axioms exists_actualFullCompactCutoff
#print axioms exists_actualFullCompactTimeCutoff
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P036OriginalTargetDensity
