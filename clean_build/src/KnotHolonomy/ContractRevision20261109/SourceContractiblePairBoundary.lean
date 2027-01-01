import TauCeti.AlgebraicTopology.Singular.Contractible
import KnotHolonomy.ContractRevision20261109.SourceActualCapExcision
import Mathlib.Analysis.Convex.Contractible

/-! The actual degree-two relative boundary isomorphism, with contractibility
of the original closed ball and the actual normal plane supplied internally. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open CategoryTheory Limits AlgebraicTopology

universe v u
namespace KnotHolonomy.ContractRevision20261109.SourceContractiblePairBoundary
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Geometry
open KnotHolonomy.FullContracts20261013.FloerObjects
open SourceEndpointContracts SourceActualCapExcision

variable {C : Type u} [Category.{v} C] [HasCoproducts.{0} C] [Abelian C]

theorem boundaryTwo_isIso (P : TopPair.{0}) [ContractibleSpace P.fst] (R : C) :
    IsIso (P.singularHomologyδ R 2 1 rfl) := by
  have h2 : IsZero ((TopCat.toSSet.obj P.fst).homology R 2) :=
    TauCeti.isZero_singularHomologyFunctor_of_contractibleSpace R P.fst (by decide)
  have h1 : IsZero ((TopCat.toSSet.obj P.fst).homology R 1) :=
    TauCeti.isZero_singularHomologyFunctor_of_contractibleSpace R P.fst (by decide)
  letI : Mono (P.singularHomologyδ R 2 1 rfl) :=
    (P.singularHomology_exact_relative R 2 1 rfl).mono_g (h2.eq_of_src _ _)
  letI : Epi (P.singularHomologyδ R 2 1 rfl) :=
    (P.singularHomology_exact_subspace R 2 1 rfl).epi_f (h1.eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

def boundaryTwoIso (P : TopPair.{0}) [ContractibleSpace P.fst] (R : C) :
    P.singularHomology R 2 ≅ (TopCat.toSSet.obj P.snd).homology R 1 := by
  exact @asIso C _ _ _ (P.singularHomologyδ R 2 1 rfl) (boundaryTwo_isIso P R)

theorem originalClosedBall4_contractible : ContractibleSpace SeifertRadialPushIn.ClosedBall4 :=
  (convex_closedBall (0 : E4) (1 : ℝ)).contractibleSpace ⟨0, by simp⟩

def originalBallBoundaryTwoIso (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (R : C) :
    (capBallPuncturedPair x d).singularHomology R 2 ≅
      (TopCat.toSSet.obj (capBallPuncturedPair x d).snd).homology R 1 := by
  letI : ContractibleSpace (capBallPuncturedPair x d).fst := originalClosedBall4_contractible
  exact boundaryTwoIso (capBallPuncturedPair x d) R

abbrev complexPuncturedPair : TopPair.{0} :=
  TopPair.ofSubset (X := TopCat.of ℂ) ({0}ᶜ : Set ℂ)

def complexBoundaryTwoIso (R : C) :
    complexPuncturedPair.singularHomology R 2 ≅
      (TopCat.toSSet.obj complexPuncturedPair.snd).homology R 1 := by
  letI : ContractibleSpace complexPuncturedPair.fst :=
    show ContractibleSpace ℂ from inferInstance
  exact boundaryTwoIso complexPuncturedPair R

#print axioms boundaryTwo_isIso
#print axioms originalBallBoundaryTwoIso
#print axioms complexBoundaryTwoIso
end KnotHolonomy.ContractRevision20261109.SourceContractiblePairBoundary
