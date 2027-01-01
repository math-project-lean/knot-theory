import P023OriginalLocalIntegrationNaturality

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 8192
open Set CategoryTheory CategoryTheory.Limits Manifold
open scoped Simplicial ContDiff Manifold Topology

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P023OriginalLocalIntegration
open SC20Actual SC22 P023LocalIntegration
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
variable (O : TopologicalSpace.Opens (SC01.Filled x d n))

/-- The local integral is a cochain-level restriction of the adopted original
SC22 producer whenever the local form is an actual restriction of a global form. -/
theorem absolute_global (k : ℕ) (a : SC01.OmegaF x d n hn k) :
    cochainPullback (intoCapPair x d n hn O).right k
      ((actualSC22Data x d n hn).absolute k a) =
      absolute x d n hn O k (DR01.restrictFilled x d n hn O k a) := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  change cochainPullback _ k (SC22.absoluteIntegration x d n hn k a) =
    originalAbsolute x d n hn O k (DR01.restrictFilled x d n hn O k a)
  unfold SC22.absoluteIntegration originalAbsolute
  erw [cochainOfValues_natural]
  apply cochainOfValues_congr
  intro s
  exact (localSimplex_restrict_global x d n hn O k s.val
    (((intoCapPair x d n hn O).right.app _ s).val)
    (originalSmoothWitness x d n hn O k s)
    (((intoCapPair x d n hn O).right.app _ s).property)
    (fun _ _ => rfl) a).symm

/-- Global-to-local compatibility for the exact original SC22 relative map,
proved using the original local and global quotient projections. -/
theorem relative_global (k : ℕ) (a : SC01.Erel x d n hn k) :
    (SSetPair.chainComplexMap (intoCapPair x d n hn O) rationalCoeff).f k ≫
      ((actualSC22Data x d n hn).relative k a) =
      relative x d n hn O k (DR01.restrictRelative x d n hn O k a) := by
  apply (cancel_epi ((pair x d n hn O).chainComplexπ rationalCoeff |>.f k)).mp
  have hπ := congrArg (fun g => g.f k) (intoCap_quotient x d n hn O)
  simp only [HomologicalComplex.comp_f] at hπ
  rw [← Category.assoc, ← hπ, Category.assoc]
  change (SSet.chainComplexMap (intoCapPair x d n hn O).right rationalCoeff).f k ≫
      relativeForget _ k (SC22.relativeIntegration x d n hn k a) =
    relativeForget _ k (relative x d n hn O k (DR01.restrictRelative x d n hn O k a))
  rw [SC22.relativeIntegration_forget, relative_forget]
  exact absolute_global x d n hn O k a.val

/-- Original AD01's literal comparison/quotient formula survives restriction
to this actual open intersection. -/
theorem quotient_AD01 :
    SSet.chainComplexMap (intoCapPair x d n hn O).right rationalCoeff ≫
      SSet.chainComplexMap (filledSmoothBoundaryInclusion x d n hn).right rationalCoeff ≫
      (TopPair.toSSetPair.obj (filledBoundaryPair x d n hn)).chainComplexπ rationalCoeff =
      (pair x d n hn O).chainComplexπ rationalCoeff ≫
        SSetPair.chainComplexMap (intoCapPair x d n hn O) rationalCoeff ≫
        (SC20.actual.carrier x d n hn).relativeComparison := by
  rw [AD01Data.actual.original_quotient x d n hn, ← Category.assoc,
    intoCap_quotient, Category.assoc]

/-- The same local quotient square calls the adopted SC20 producer itself. -/
theorem quotient_SC20 :
    SSet.chainComplexMap (intoCapPair x d n hn O).right rationalCoeff ≫
      SSet.chainComplexMap (filledSmoothBoundaryInclusion x d n hn).right rationalCoeff ≫
      (TopPair.toSSetPair.obj (filledBoundaryPair x d n hn)).chainComplexπ rationalCoeff =
      (pair x d n hn O).chainComplexπ rationalCoeff ≫
        SSetPair.chainComplexMap (intoCapPair x d n hn O) rationalCoeff ≫
        (SC20.actual.carrier x d n hn).relativeComparison := by
  rw [SC20.actual.smoothQuotient x d n hn, ← Category.assoc,
    intoCap_quotient, Category.assoc]

#print axioms absolute_global
#print axioms relative_global
#print axioms quotient_AD01
#print axioms quotient_SC20
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P023OriginalLocalIntegration
