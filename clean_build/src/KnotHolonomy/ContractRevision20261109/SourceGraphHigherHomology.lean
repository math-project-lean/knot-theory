import KnotHolonomy.Topology.FiniteMultigraphTreeCover
import KnotHolonomy.ContractRevision20261109.SourceSumHomotopyEquiv
import TauCeti.AlgebraicTopology.Singular.Contractible
import TauCeti.AlgebraicTopology.Singular.MayerVietoris.Basic
import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance
import TauCeti.Topology.Homotopy.HomotopyEquiv
import Mathlib.Analysis.Convex.Contractible

/-! Vanishing on the SAME original finite endpoint quotient, from its
actual cut-tree/middle open cover. No substituted graph topology. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open CategoryTheory Limits AlgebraicTopology Set
universe v u
namespace KnotHolonomy.ContractRevision20261109.SourceGraphHigherHomology
open KnotHolonomy.Topology.FiniteMultigraphRealization
open KnotHolonomy.Topology.FiniteMultigraphTreeCover
open SourceSumHomotopyEquiv

variable {C : Type u} [Category.{v} C] [HasCoproducts.{0} C] [Abelian C] (R : C)

abbrev homology (X : Type) [TopologicalSpace X] (n : ℕ) : C :=
  ((singularHomologyFunctor C n).obj R).obj (TopCat.of X)

theorem homology_isZero_of_equiv_discrete {X D : Type} [TopologicalSpace X]
    [TopologicalSpace D] [DiscreteTopology D]
    (e : ContinuousMap.HomotopyEquiv X D) (n : ℕ) (hn : n ≠ 0) :
    IsZero (homology R X n) :=
  (e.singularHomologyIso R n).isZero_iff.mpr
    (isZero_singularHomologyFunctor_of_totallyDisconnectedSpace C n R (TopCat.of D) hn)

variable {V E : Type} [TopologicalSpace V] [DiscreteTopology V]
  [TopologicalSpace E] [DiscreteTopology E] [DecidableEq V] [DecidableEq E]
  [Fintype V] [Fintype E]
  (src dst : E → V) (T : SpanningTree src dst)

def middleDiscreteEquiv :
    ContinuousMap.HomotopyEquiv (MiddleSet src dst T) (NonTreeEdge src dst T) := by
  letI : ContractibleSpace (Ioo (1/4 : ℝ) (3/4)) :=
    (convex_Ioo (𝕜 := ℝ) (1/4 : ℝ) (3/4)).contractibleSpace ⟨1/2, by norm_num⟩
  exact (middleHomeomorph src dst T).toHomotopyEquiv.trans
    (ContinuousMap.HomotopyEquiv.prodContractible _ _)

def armDiscreteEquiv : ContinuousMap.HomotopyEquiv ArmParameter (Unit ⊕ Unit) := by
  letI : ContractibleSpace LeftArmParameter :=
    (convex_Ioo (𝕜 := ℝ) (1/4 : ℝ) (2/5)).contractibleSpace ⟨13/40, by norm_num⟩
  letI : ContractibleSpace RightArmParameter :=
    (convex_Ioo (𝕜 := ℝ) (3/5 : ℝ) (3/4)).contractibleSpace ⟨27/40, by norm_num⟩
  exact sumHomotopyEquiv (ContractibleSpace.hequiv_unit LeftArmParameter).some
    (ContractibleSpace.hequiv_unit RightArmParameter).some

def intersectionDiscreteEquiv :
    ContinuousMap.HomotopyEquiv ↥(CutTreeSet src dst T ∩ MiddleSet src dst T)
      (NonTreeEdge src dst T × (Unit ⊕ Unit)) :=
  (intersectionHomeomorph src dst T).toHomotopyEquiv.trans
    ((ContinuousMap.HomotopyEquiv.refl (NonTreeEdge src dst T)).prodCongr armDiscreteEquiv)

theorem middle_homology_isZero (n : ℕ) (hn : n ≠ 0) :
    IsZero (homology R (MiddleSet src dst T) n) :=
  homology_isZero_of_equiv_discrete R (middleDiscreteEquiv src dst T) n hn

theorem intersection_homology_isZero (n : ℕ) (hn : n ≠ 0) :
    IsZero (homology R ↥(CutTreeSet src dst T ∩ MiddleSet src dst T) n) :=
  homology_isZero_of_equiv_discrete R (intersectionDiscreteEquiv src dst T) n hn

include T in
theorem graph_homologyTwo_isZero (r : V) :
    IsZero (homology R (Realization src dst) 2) := by
  letI : ContractibleSpace (CutTreeSet src dst T) := cutTree_contractible src dst T r
  have hU : IsZero (homology R (CutTreeSet src dst T) 2) :=
    TauCeti.isZero_singularHomologyFunctor_of_contractibleSpace R (TopCat.of (CutTreeSet src dst T))
      (by decide)
  have hV := middle_homology_isZero R src dst T 2 (by decide)
  have hI := intersection_homology_isZero R src dst T 1 (by decide)
  have hex := TopCat.mayerVietoris_exact₃ (X := TopCat.of (Realization src dst))
    (U := CutTreeSet src dst T) (V := MiddleSet src dst T) R (isOpen_cutTree src dst T)
    (isOpen_middle src dst T) (cut_middle_cover src dst T) 2 1 rfl
  apply hex.isZero_X₂
  · apply biprod.hom_ext'
    · exact hU.eq_of_src _ _
    · exact hV.eq_of_src _ _
  · exact hI.eq_of_tgt _ _

#print axioms graph_homologyTwo_isZero
end KnotHolonomy.ContractRevision20261109.SourceGraphHigherHomology
