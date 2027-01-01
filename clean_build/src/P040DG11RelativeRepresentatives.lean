import P040DG11SmallProductSupport

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 350000
open Set CategoryTheory CategoryTheory.Limits DifferentialGeometry.Topology
open scoped TensorProduct Simplicial
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG11
open DG01 DG01.RationalCap TE03.PureAW

def quotientCycleClass (X : TopCat.{0}) (A : Set X) (n : ℕ)
    (c : (awQChains X).X (n+1))
    (hc : (((qSubsetPair A).chainComplex coeff).d (n+1) n).hom
      (((qSubsetπ A).f (n+1)).hom c) = 0) :
    ((qSubsetPair A).chainComplex coeff).homology (n+1) :=
  (((qSubsetPair A).chainComplex coeff).homologyπ (n+1)).hom
    (((qSubsetPair A).chainComplex coeff).moduleCatCyclesMk
      (((qSubsetπ A).f (n+1)).hom c) n (by simp) hc)

/-- Equality in the actual relative homology group supplies an actual
absolute bounding chain and a chain in the original supporting subspace. -/
theorem relative_representatives_difference (X : TopCat.{0}) (A : Set X) (n : ℕ)
    (c c' : (awQChains X).X (n+1))
    (hc : (((qSubsetPair A).chainComplex coeff).d (n+1) n).hom
      (((qSubsetπ A).f (n+1)).hom c) = 0)
    (hc' : (((qSubsetPair A).chainComplex coeff).d (n+1) n).hom
      (((qSubsetπ A).f (n+1)).hom c') = 0)
    (same : quotientCycleClass X A n c hc = quotientCycleClass X A n c' hc') :
    ∃ (u : (awQChains X).X (n+2)) (v : (awQChains (TopCat.of A)).X (n+1)),
      c-c' = ((awQChains X).d (n+2) (n+1)).hom u +
        ((originalChainPush (originalSubspaceInclusion X A)).f (n+1)).hom v := by
  obtain ⟨u,hu⟩ := (((qSubsetPair A).chainComplex coeff).moduleCat_homologyπ_eq_iff
    (n:=n+1) (m:=n+2) (by simp) _ _).mp same
  simp only [HomologicalComplex.iCycles_moduleCatCyclesMk] at hu
  obtain ⟨w,hw⟩ := (ModuleCat.epi_iff_surjective ((qSubsetπ A).f (n+2))).mp inferInstance u
  have hn := ConcreteCategory.congr_hom ((qSubsetπ A).comm (n+2) (n+1)) w
  change (((qSubsetPair A).chainComplex coeff).d (n+2) (n+1)).hom
      (((qSubsetπ A).f (n+2)).hom w) =
    ((qSubsetπ A).f (n+1)).hom (((awQChains X).d (n+2) (n+1)).hom w) at hn
  rw [hw,hu] at hn
  have hz : ((qSubsetπ A).f (n+1)).hom
      (c-c'-((awQChains X).d (n+2) (n+1)).hom w) = 0 := by
    rw [map_sub,map_sub,←hn,sub_self]
  obtain ⟨v,hv⟩ := PD04.actual_q_rel_zero A (n+1) _ hz
  refine ⟨w,v,?_⟩
  change _ = _ + ((qPush (TopCat.ofHom (singularSubspaceInclusion A))).f (n+1)).hom v
  rw [hv]
  abel

#print axioms relative_representatives_difference
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG11
