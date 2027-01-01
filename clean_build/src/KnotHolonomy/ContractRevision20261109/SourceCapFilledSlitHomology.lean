import KnotHolonomy.ContractRevision20261109.SourceActualCapMembraneCycle
import KnotHolonomy.ContractRevision20261109.SourceActualCapSlitHomology

/-! The actual slit open set INSIDE the same filled cap. Its carrier is
homeomorphic to the entire original slit preimage, with every original
sheet retained. The actual positive-degree homology vanishes, and every
radial point with time strictly below1 lies in this exact open set. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology CategoryTheory Limits AlgebraicTopology
universe v u
namespace KnotHolonomy.ContractRevision20261109.SourceCapFilledSlitHomology
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapRadialCurtain SourceActualCapSlitContraction SourceActualCapCyclicCover
open SourceActualCapSlitSheets SourceActualCapSlitHomology SourceActualCapRadialMembrane
open SourceCapBranchedCarrier SourceCapBranchedTopology SourceCapRadialFilledExtension
open SourceGraphHigherHomology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

def capFilledSlitInclusion (n : ℕ) : C(capCoverSlitSet x d n,CapFilledCarrier x d n) :=
  ⟨fun e => capCoverInclusion x d n e.val,
    (capCoverInclusion_continuous x d n).comp continuous_subtype_val⟩

theorem capFilledSlitInclusion_isOpenEmbedding (n : ℕ) :
    IsOpenEmbedding (capFilledSlitInclusion x d n) :=
  (capCoverInclusion_isOpenEmbedding x d n).comp
    (capCoverSlitSet_isOpen x d n).isOpenEmbedding_subtypeVal

def capFilledSlitSet (n : ℕ) : Set (CapFilledCarrier x d n) :=
  range (capFilledSlitInclusion x d n)

theorem capFilledSlitSet_isOpen (n : ℕ) : IsOpen (capFilledSlitSet x d n) :=
  (capFilledSlitInclusion_isOpenEmbedding x d n).isOpen_range

def capFilledSlitHomeomorph (n : ℕ) :
    capCoverSlitSet x d n ≃ₜ capFilledSlitSet x d n :=
  (capFilledSlitInclusion_isOpenEmbedding x d n).isEmbedding.toHomeomorph

theorem capFilledSlitSet_projection_iff (n : ℕ) (z : CapFilledCarrier x d n) :
    z∈capFilledSlitSet x d n ↔
      (capBranchedProjection x d n z).val∉sourceRadialCurtain x d := by
  constructor
  · rintro ⟨e,rfl⟩
    have h := e.property
    change capCyclicCoverProjection x d n e.val∈range (sourceCapSlitInclusion x d) at h
    rw [sourceCapSlitInclusion_range] at h
    exact h
  · intro hz
    cases z with
    | inl e =>
      have he : e∈capCoverSlitSet x d n := by
        change capCyclicCoverProjection x d n e∈range (sourceCapSlitInclusion x d)
        rw [sourceCapSlitInclusion_range]
        exact hz
      exact ⟨⟨e,he⟩,rfl⟩
    | inr p =>
      exact False.elim (hz (sourceCapDivisor_subset_curtain x d ⟨p,rfl⟩))

theorem capRadialFilledMap_mem_slit (n : ℕ) (hn : 0<n) (e : CapSlitCoverFiber x d n)
    (p : CapSurface x) (t : unitInterval) (ht : t.val<1) :
    capRadialFilledMap x d n hn e (p,t)∈capFilledSlitSet x d n := by
  apply (capFilledSlitSet_projection_iff x d n _).mpr
  rw [capRadialFilledMap_projection]
  exact capRadialInterior_not_mem_curtain x d p t.val t.property.1 ht

def capFilledSlitDiscreteEquiv (n : ℕ) :
    ContinuousMap.HomotopyEquiv (capFilledSlitSet x d n) (CapSlitCoverFiber x d n) :=
  (capFilledSlitHomeomorph x d n).symm.toHomotopyEquiv.trans
    (capCoverSlitDiscreteEquiv x d n)

theorem capFilledSlitHomology_isZero
    {C : Type u} [Category.{v} C] [HasCoproducts.{0} C] [Abelian C]
    (R : C) (n j : ℕ) (hj : j≠0) :
    IsZero (homology R (capFilledSlitSet x d n) j) := by
  letI : DiscreteTopology (CapSlitCoverFiber x d n) :=
    (capCyclicCoverProjection_isCovering x d n _).discreteTopology_fiber
  exact homology_isZero_of_equiv_discrete R (capFilledSlitDiscreteEquiv x d n) j hj

#print axioms capFilledSlitSet_projection_iff
#print axioms capRadialFilledMap_mem_slit
#print axioms capFilledSlitHomology_isZero
end KnotHolonomy.ContractRevision20261109.SourceCapFilledSlitHomology
