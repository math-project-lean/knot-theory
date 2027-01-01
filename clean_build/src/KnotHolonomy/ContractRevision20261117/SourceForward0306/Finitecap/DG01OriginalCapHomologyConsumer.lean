import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG01RationalCapHomology
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG01.RationalCap

abbrev relCochainMap {P Q : TopPair.{0}} (f : P ⟶ Q) :=
  (TauCeti.ChainComplex.linearYonedaFunctor ℚ coeff).map (pairChainMap f).op

private theorem mapped_closed {K L : ChainComplex (ModuleCat.{0} ℚ) ℕ}
    (F : K ⟶ L) (i j : ℕ) (z : K.X i) (h : (K.d i j).hom z = 0) :
    (L.d i j).hom ((F.f i).hom z) = 0 := by
  have r := ConcreteCategory.congr_hom (F.comm i j) z
  change (L.d i j).hom ((F.f i).hom z) = (F.f j).hom ((K.d i j).hom z) at r
  simpa [h] using r

private theorem pulled_closed {P Q : TopPair.{0}} (f : P ⟶ Q)
    (a : (dualQ Q).X 2) (h : ((dualQ Q).d 2 3).hom a = 0) :
    ((dualQ P).d 2 3).hom (((relCochainMap f).f 2).hom a) = 0 := by
  have r := ConcreteCategory.congr_hom ((relCochainMap f).comm 2 3) a
  change ((dualQ P).d 2 3).hom (((relCochainMap f).f 2).hom a) = ((relCochainMap f).f 3).hom (((dualQ Q).d 2 3).hom a) at r
  exact r.trans ((congrArg (((relCochainMap f).f 3).hom) h).trans (map_zero _))

private theorem cyEq {K : qChains} (a b : K.X 2) (ha hb) (hh : a = b) : cyclass K a ha = cyclass K b hb := by subst b; rfl

theorem capH24_natural {P Q : TopPair.{0}} (f : P ⟶ Q) (A : (dualQ Q).homology 2) (Z : (relQ P).homology 4) :
    capH24 Q A ((HomologicalComplex.homologyMap (pairChainMap f) 4).hom Z) =
      (HomologicalComplex.homologyMap (qPush (f.right : P.right ⟶ Q.right)) 2).hom
        (capH24 P ((HomologicalComplex.homologyMap (relCochainMap f) 2).hom A) Z) := by
  obtain ⟨a,ha,rfl⟩ := (dualQ Q).exists_homologyπ_moduleCatCyclesMk_eq 3 (by simp) A
  obtain ⟨z,hz,rfl⟩ := (relQ P).exists_homologyπ_moduleCatCyclesMk_eq 3 (by simp) Z
  have hc := HomologicalComplex.homologyMap_homologyπ_moduleCatCyclesMk (relCochainMap f) a 3 (by simp) ha
  have hh := HomologicalComplex.homologyMap_homologyπ_moduleCatCyclesMk (pairChainMap f) z 3 (by simp) hz
  rw [hc,hh]
  let a' := ((relCochainMap f).f 2).hom a
  let z' := ((pairChainMap f).f 4).hom z
  have ha' := pulled_closed f a ha
  have hz' := mapped_closed (pairChainMap f) 4 3 z hz
  change capH24 Q (relCoclass Q a ha) (relCy4 Q z' hz') = (HomologicalComplex.homologyMap (qPush (f.right : P.right ⟶ Q.right)) 2).hom (capH24 P (relCoclass P a' ha') (relCy4 P z hz))
  rw [capH24_representatives,capH24_representatives]
  let c := relativeAWChains P 2 2 a' z
  have pc := cap22_cycle P a' ha' z hz
  have h := HomologicalComplex.homologyMap_homologyπ_moduleCatCyclesMk (qPush (f.right : P.right ⟶ Q.right)) c 1 (by simp) pc
  change _ = (HomologicalComplex.homologyMap (qPush (f.right : P.right ⟶ Q.right)) 2).hom (cyclass _ c pc)
  rw [show (HomologicalComplex.homologyMap (qPush (f.right : P.right ⟶ Q.right)) 2).hom (cyclass _ c pc) = _ from h]
  have hn := ConcreteCategory.congr_hom (relativeAWChains_natural f 2 2 a) z
  change relativeAWChains Q 2 2 a z' = ((qPush (f.right : P.right ⟶ Q.right)).f 2).hom c at hn
  exact cyEq _ _ _ _ hn

theorem originalCapH24_firstCopy
    (x : KnotHolonomy.FullContracts20261013.FloerObjects.TargetSpectralPoint)
    (d : KnotHolonomy.ContractRevision20261109.SourceEndpointContracts.SourceWorkingDisk x)
    (n : ℕ) (hn : 0 < n) (A : (dualQ (actualDoublePair x d n hn)).homology 2)
    (Z : (relQ (actualCapPair x d n hn)).homology 4) :
    capH24 (actualDoublePair x d n hn) A
      ((TopPair.singularHomologyMap (actualFirstCopyPair x d n hn) coeff 4).hom Z) =
      (HomologicalComplex.homologyMap (firstCopyChain x d n hn) 2).hom
        (capH24 (actualCapPair x d n hn)
          ((HomologicalComplex.homologyMap (relCochainMap (actualFirstCopyPair x d n hn)) 2).hom A) Z) :=
  capH24_natural (actualFirstCopyPair x d n hn) A Z
#print axioms capH24_natural
#print axioms originalCapH24_firstCopy
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG01.RationalCap
