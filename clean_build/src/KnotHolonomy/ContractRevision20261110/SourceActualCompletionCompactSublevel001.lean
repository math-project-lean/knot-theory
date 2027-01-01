import KnotHolonomy.ContractRevision20261109.SourceActualClosedEndBand

/-! Compact time sublevels of the SAME original completed blow-up, including
the full compact core, both seams and both complete sphere ends. This is the
actual compactness input needed when closing the two cap attachments. It
does not assert that the open cut, punctured end, or outgoing-only attachment
is already compact or closed. No compactness hypothesis is added to Input. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Topology
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261110.SourceActualCompletionCompactSublevel001
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply

variable {K : Representative} (d : ImmersedDisk K)

theorem originalAmbientBoundary_isCompact : IsCompact (Completion.AmbientBoundary d) := by
  change IsCompact ((𝓡∂ 4).boundary (GlobalBlowup d))
  rw [global_boundary_collar_ends]
  exact (isCompact_range ((globalOuterCollar_smooth d).continuous.comp
    (continuous_id.prodMk continuous_const))).union
      (isCompact_range ((globalInnerCollar_smooth d).continuous.comp
        (continuous_id.prodMk continuous_const)))

def originalClosedEndBand (T : ℝ) :
    Completion.AmbientBoundary d × Icc (0 : ℝ) T → Completion.Ambient d :=
  fun p => Completion.ambientEnd d (p.1,⟨p.2.val,p.2.property.1⟩)

theorem originalClosedEndBand_continuous (T : ℝ) :
    Continuous (originalClosedEndBand d T) :=
  (Completion.endMap_continuous (Completion.AmbientBoundary d)).comp
    (continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).subtype_mk _))

theorem originalClosedEndBand_isCompact (T : ℝ) :
    IsCompact (range (originalClosedEndBand d T)) := by
  letI : CompactSpace (Completion.AmbientBoundary d) :=
    isCompact_iff_compactSpace.mp (originalAmbientBoundary_isCompact d)
  exact isCompact_range (originalClosedEndBand_continuous d T)

theorem actualAttachedTime_sublevel_decomposition (T : ℝ) (hT : 0≤T) :
    {q : Completion.Ambient d | actualAttachedTime d q≤T}=
      range (Completion.ambientCore d) ∪ range (originalClosedEndBand d T) := by
  ext q
  constructor
  · intro hq
    revert hq
    refine Quotient.inductionOn q ?_
    rintro (z | ⟨a,t⟩) hq
    · exact Or.inl ⟨z,rfl⟩
    · change t.val≤T at hq
      exact Or.inr ⟨(a,⟨t.val,t.property,hq⟩),rfl⟩
  · rintro (⟨z,rfl⟩ | ⟨⟨a,t⟩,rfl⟩)
    · exact hT
    · exact t.property.2

theorem actualAttachedTime_sublevel_isCompact (T : ℝ) (hT : 0≤T) :
    IsCompact {q : Completion.Ambient d | actualAttachedTime d q≤T} := by
  rw [actualAttachedTime_sublevel_decomposition d T hT]
  exact (isCompact_range (Completion.core_continuous (Completion.AmbientBoundary d))).union
    (originalClosedEndBand_isCompact d T)

#print axioms actualAttachedTime_sublevel_isCompact
end KnotHolonomy.ContractRevision20261110.SourceActualCompletionCompactSublevel001
