import KnotHolonomy.ContractRevision20261021.CoreSubmodules
import KnotHolonomy.ContractRevision20261021.ASDLinearization
import KnotHolonomy.ContractRevision20261020.PositiveWeightNativeHodgeZero

/-!
The exact E21 deformation source and scalar-plus-self-dual target are
closed real submodules. Target addition/scaling uses one actual two-form
witness for each resulting core pair, with the original Hodge equation.
These are the precise P,Q carriers required by E21 Realizes.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 80000
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261021.DomainSubmodules
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261021.CoreSubmodules
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
universe u

variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : ASDSectors.FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
  {nu : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E nu omega)
  (g : ASDGeometry.Metric G) (mu : ASDGeometry.VolumeMeasure G)
  (Aref : ASDConfiguration.SmoothSU2Connection E)
  (Dref : ASDAdjoint.NativeAdjointConnection E J Aref.val.val) (m : ℕ)

theorem revisedTargetCoreSet_zero :
    (0 : KnotHolonomy.ContractRevision20261021.ASDLinearization.TargetSpace mu m) ∈
      KnotHolonomy.ContractRevision20261021.ASDLinearization.TargetCoreSet E J atlas g mu Aref Dref m := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  refine ⟨revisedOrbifoldCoreZero E atlas J g mu Aref.val.val Dref 0 (m - 1),
    revisedOrbifoldCoreZero E atlas J g mu Aref.val.val Dref 2 (m - 1),
    (0 : KnotHolonomy.ContractRevision20261021.ASDClosedGraph.TwoForm E), ?_, ?_⟩
  · rw [revisedJetMap_zero, revisedJetMap_zero]
    rfl
  · intro q
    constructor
    · rfl
    · exact nativeHodgeAt_zero G g q

theorem revisedTargetCoreSet_add
    {v w : KnotHolonomy.ContractRevision20261021.ASDLinearization.TargetSpace mu m}
    (hv : v ∈ KnotHolonomy.ContractRevision20261021.ASDLinearization.TargetCoreSet E J atlas g mu Aref Dref m)
    (hw : w ∈ KnotHolonomy.ContractRevision20261021.ASDLinearization.TargetCoreSet E J atlas g mu Aref Dref m) :
    v + w ∈ KnotHolonomy.ContractRevision20261021.ASDLinearization.TargetCoreSet E J atlas g mu Aref Dref m := by
  obtain ⟨a0, a2, F, ha, hF⟩ := hv
  obtain ⟨b0, b2, H, hb, hH⟩ := hw
  refine ⟨revisedOrbifoldCoreAdd E atlas J g mu Aref.val.val Dref 0 (m - 1) a0 b0,
    revisedOrbifoldCoreAdd E atlas J g mu Aref.val.val Dref 2 (m - 1) a2 b2,
    (fun q => F q + H q), ?_, ?_⟩
  · rw [revisedJetMap_add, revisedJetMap_add, ha, hb]
    rfl
  · intro q
    constructor
    · change a2.val.val q + b2.val.val q = (F q + H q).toContinuousMultilinearMap
      rw [(hF q).1, (hH q).1, ContinuousAlternatingMap.toContinuousMultilinearMap_add]
    · rw [nativeHodgeAt_add, (hF q).2, (hH q).2]

theorem revisedTargetCoreSet_smul (c : ℝ)
    {v : KnotHolonomy.ContractRevision20261021.ASDLinearization.TargetSpace mu m}
    (hv : v ∈ KnotHolonomy.ContractRevision20261021.ASDLinearization.TargetCoreSet E J atlas g mu Aref Dref m) :
    c • v ∈ KnotHolonomy.ContractRevision20261021.ASDLinearization.TargetCoreSet E J atlas g mu Aref Dref m := by
  obtain ⟨a0, a2, F, ha, hF⟩ := hv
  refine ⟨revisedOrbifoldCoreSmul E atlas J g mu Aref.val.val Dref 0 (m - 1) c a0,
    revisedOrbifoldCoreSmul E atlas J g mu Aref.val.val Dref 2 (m - 1) c a2,
    (fun q => c • F q), ?_, ?_⟩
  · rw [revisedJetMap_smul, revisedJetMap_smul, ha]
    rfl
  · intro q
    constructor
    · change c • a2.val.val q = (c • F q).toContinuousMultilinearMap
      rw [(hF q).1, ContinuousAlternatingMap.toContinuousMultilinearMap_smul]
    · rw [nativeHodgeAt_smul, (hF q).2]

def revisedTargetCoreSubmodule : Submodule ℝ (KnotHolonomy.ContractRevision20261021.ASDLinearization.TargetSpace mu m) where
  carrier := KnotHolonomy.ContractRevision20261021.ASDLinearization.TargetCoreSet E J atlas g mu Aref Dref m
  zero_mem' := revisedTargetCoreSet_zero E J atlas g mu Aref Dref m
  add_mem' := revisedTargetCoreSet_add E J atlas g mu Aref Dref m
  smul_mem' := revisedTargetCoreSet_smul E J atlas g mu Aref Dref m

theorem revisedTargetCoreSubmodule_carrier :
    (revisedTargetCoreSubmodule E J atlas g mu Aref Dref m :
      Set (KnotHolonomy.ContractRevision20261021.ASDLinearization.TargetSpace mu m)) =
    KnotHolonomy.ContractRevision20261021.ASDLinearization.TargetCoreSet E J atlas g mu Aref Dref m := rfl

/-- Exact closed source carrier, constructed from the actual E21 core. -/
def revisedSourceSubmodule : Submodule ℝ (KnotHolonomy.ContractRevision20261021.ASDLinearization.SourceSpace mu m) :=
  revisedSobolevSubmodule E atlas J g mu Aref.val.val Dref 1 m

/-- Exact closed scalar-plus-self-dual target carrier. -/
def revisedTargetSubmodule : Submodule ℝ (KnotHolonomy.ContractRevision20261021.ASDLinearization.TargetSpace mu m) :=
  (revisedTargetCoreSubmodule E J atlas g mu Aref Dref m).topologicalClosure

theorem revisedSourceSubmodule_carrier :
    (revisedSourceSubmodule E J atlas g mu Aref Dref m :
      Set (KnotHolonomy.ContractRevision20261021.ASDLinearization.SourceSpace mu m)) =
    KnotHolonomy.ContractRevision20261021.ASDLinearization.SourceSet E J atlas g mu Aref Dref m := rfl

theorem revisedTargetSubmodule_carrier :
    (revisedTargetSubmodule E J atlas g mu Aref Dref m :
      Set (KnotHolonomy.ContractRevision20261021.ASDLinearization.TargetSpace mu m)) =
    KnotHolonomy.ContractRevision20261021.ASDLinearization.TargetSet E J atlas g mu Aref Dref m := rfl

theorem revisedSourceSubmodule_isClosed :
    IsClosed (revisedSourceSubmodule E J atlas g mu Aref Dref m :
      Set (KnotHolonomy.ContractRevision20261021.ASDLinearization.SourceSpace mu m)) := isClosed_closure

theorem revisedTargetSubmodule_isClosed :
    IsClosed (revisedTargetSubmodule E J atlas g mu Aref Dref m :
      Set (KnotHolonomy.ContractRevision20261021.ASDLinearization.TargetSpace mu m)) := isClosed_closure

/-- Supplies the exact carrier/closedness conjuncts of E21 Realizes.
The bounded native graph realization remains a separate analytic obligation. -/
theorem revisedClosedDomainSubmodules :
    ∃ (P : Submodule ℝ (KnotHolonomy.ContractRevision20261021.ASDLinearization.SourceSpace mu m))
      (Q : Submodule ℝ (KnotHolonomy.ContractRevision20261021.ASDLinearization.TargetSpace mu m)),
      (P : Set (KnotHolonomy.ContractRevision20261021.ASDLinearization.SourceSpace mu m)) =
        KnotHolonomy.ContractRevision20261021.ASDLinearization.SourceSet E J atlas g mu Aref Dref m ∧
      (Q : Set (KnotHolonomy.ContractRevision20261021.ASDLinearization.TargetSpace mu m)) =
        KnotHolonomy.ContractRevision20261021.ASDLinearization.TargetSet E J atlas g mu Aref Dref m ∧
      IsClosed (P : Set (KnotHolonomy.ContractRevision20261021.ASDLinearization.SourceSpace mu m)) ∧
      IsClosed (Q : Set (KnotHolonomy.ContractRevision20261021.ASDLinearization.TargetSpace mu m)) :=
  ⟨revisedSourceSubmodule E J atlas g mu Aref Dref m,
    revisedTargetSubmodule E J atlas g mu Aref Dref m,
    revisedSourceSubmodule_carrier E J atlas g mu Aref Dref m,
    revisedTargetSubmodule_carrier E J atlas g mu Aref Dref m,
    revisedSourceSubmodule_isClosed E J atlas g mu Aref Dref m,
    revisedTargetSubmodule_isClosed E J atlas g mu Aref Dref m⟩

#print axioms revisedTargetCoreSet_zero
#print axioms revisedTargetCoreSet_add
#print axioms revisedTargetCoreSet_smul
#print axioms revisedClosedDomainSubmodules

end KnotHolonomy.ContractRevision20261021.DomainSubmodules
