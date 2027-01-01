import KnotHolonomy.ContractRevision20261021.DomainSubmodules

/-!
The exact E21 native graph lives in the exact E21 source and target
carriers. Passing to its literal closure preserves this containment because
both E21 carriers have already been proved closed. No operator realization
or vertical uniqueness is assumed in these carrier facts.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 80000
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261021.GraphCarriers
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261021.DomainSubmodules
universe u

variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : ASDSectors.FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
  {nu : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E nu omega)
  (g : ASDGeometry.Metric G) (mu : ASDGeometry.VolumeMeasure G)
  (Aref : ASDConfiguration.SmoothSU2Connection E)
  (Dref : ASDAdjoint.NativeAdjointConnection E J Aref.val.val)
  (m : ℕ) (phi : ASDGeometry.Complement G → ℝ)

/-- The original core-graph input is the actual jet map of its original
input core witness, while its output satisfies the original TargetSet field. -/
theorem revisedNativeCoreGraph_subset_source_target
    (a : ASDAdjoint.CovariantTensor E 1) :
    KnotHolonomy.ContractRevision20261021.ASDLinearization.CoreGraph E J atlas g mu Aref Dref m phi a ⊆
      (KnotHolonomy.ContractRevision20261021.ASDLinearization.SourceSet E J atlas g mu Aref Dref m) ×ˢ
        (KnotHolonomy.ContractRevision20261021.ASDLinearization.TargetSet E J atlas g mu Aref Dref m) := by
  rintro v ⟨b, u0, u2, r0, r2, F, hb, hu, ht, hr0, hr2, hF, htrace, hself⟩
  refine ⟨?_, ht⟩
  change v.1 ∈ closure (Set.range
    (KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap E J atlas g mu Aref.val.val Dref 1 m))
  exact subset_closure ⟨b, hb.symm⟩

/-- The same exact carrier containment holds for the entire canonical
native graph closure, not just for its original smooth-input core. -/
theorem revisedNativeClosedGraph_subset_source_target
    (a : ASDAdjoint.CovariantTensor E 1) :
    KnotHolonomy.ContractRevision20261021.ASDLinearization.ClosedGraph E J atlas g mu Aref Dref m phi a ⊆
      (KnotHolonomy.ContractRevision20261021.ASDLinearization.SourceSet E J atlas g mu Aref Dref m) ×ˢ
        (KnotHolonomy.ContractRevision20261021.ASDLinearization.TargetSet E J atlas g mu Aref Dref m) := by
  apply closure_minimal
    (revisedNativeCoreGraph_subset_source_target E J atlas g mu Aref Dref m phi a)
  exact (revisedSourceSubmodule_isClosed E J atlas g mu Aref Dref m).prod
    (revisedTargetSubmodule_isClosed E J atlas g mu Aref Dref m)

theorem revisedNativeClosedGraph_fst_mem
    (a : ASDAdjoint.CovariantTensor E 1)
    {v : KnotHolonomy.ContractRevision20261021.ASDLinearization.SourceSpace mu m × KnotHolonomy.ContractRevision20261021.ASDLinearization.TargetSpace mu m}
    (hv : v ∈ KnotHolonomy.ContractRevision20261021.ASDLinearization.ClosedGraph E J atlas g mu Aref Dref m phi a) :
    v.1 ∈ revisedSourceSubmodule E J atlas g mu Aref Dref m :=
  (revisedNativeClosedGraph_subset_source_target E J atlas g mu Aref Dref m phi a hv).1

theorem revisedNativeClosedGraph_snd_mem
    (a : ASDAdjoint.CovariantTensor E 1)
    {v : KnotHolonomy.ContractRevision20261021.ASDLinearization.SourceSpace mu m × KnotHolonomy.ContractRevision20261021.ASDLinearization.TargetSpace mu m}
    (hv : v ∈ KnotHolonomy.ContractRevision20261021.ASDLinearization.ClosedGraph E J atlas g mu Aref Dref m phi a) :
    v.2 ∈ revisedTargetSubmodule E J atlas g mu Aref Dref m :=
  (revisedNativeClosedGraph_subset_source_target E J atlas g mu Aref Dref m phi a hv).2


#print axioms revisedNativeCoreGraph_subset_source_target
#print axioms revisedNativeClosedGraph_subset_source_target
#print axioms revisedNativeClosedGraph_fst_mem
#print axioms revisedNativeClosedGraph_snd_mem

end KnotHolonomy.ContractRevision20261021.GraphCarriers
