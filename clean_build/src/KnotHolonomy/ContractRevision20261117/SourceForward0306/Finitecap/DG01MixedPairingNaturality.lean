import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG01OriginalCapHomologyConsumer
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG01
theorem actualKronecker_natural {K L : qChains} (f : K ⟶ L) (b : (dualC L).homology 2)
    (z : K.homology 2) :
    kroneckerH2 L b ((HomologicalComplex.homologyMap f 2).hom z) =
    kroneckerH2 K ((HomologicalComplex.homologyMap (cochainsOf.map f.op) 2).hom b) z := by
  obtain ⟨β,hβ,rfl⟩ := (dualC L).exists_homologyπ_moduleCatCyclesMk_eq 3 (by simp) b
  obtain ⟨c,hc,rfl⟩ := K.exists_homologyπ_moduleCatCyclesMk_eq 1 (by simp) z
  have hb := HomologicalComplex.homologyMap_homologyπ_moduleCatCyclesMk (cochainsOf.map f.op) β 3 (by simp) hβ
  have hz := HomologicalComplex.homologyMap_homologyπ_moduleCatCyclesMk f c 1 (by simp) hc
  rw [hb,hz]
  change kroneckerH2 L (coclass _ β hβ) (cyclass _ ((f.f 2).hom c) _) =
    kroneckerH2 K (coclass _ (((cochainsOf.map f.op).f 2).hom β) _) (cyclass _ c hc)
  rw [kroneckerH2_onReps,kroneckerH2_onReps]
  rfl

open RationalCap
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
/-- Original complex-valued extended observable, tested against the actual rational capped cycle.
No injectivity of absolute H2 from cap to double is needed. -/
theorem firstCopy_mixed_cap_evaluation
    (A : (dualQ (actualDoublePair x d n hn)).homology 2)
    (b : capRelativeH2 x d n hn) (Z : (relQ (actualCapPair x d n hn)).homology 4) :
    kroneckerH2 (awQChains (doubleTop x d n hn)) ((capExtensionH2 x d n hn).hom b)
      (capH24 (actualDoublePair x d n hn) A
        ((TopPair.singularHomologyMap (actualFirstCopyPair x d n hn) coeff 4).hom Z)) =
    kroneckerH2 (awQChains (capTop x d n)) ((forgetCapH2 x d n hn).hom b)
      (capH24 (actualCapPair x d n hn)
        ((HomologicalComplex.homologyMap (relCochainMap (actualFirstCopyPair x d n hn)) 2).hom A) Z) := by
  rw [originalCapH24_firstCopy,actualKronecker_natural]
  have h := ConcreteCategory.congr_hom (capExtensionH2_restrict x d n hn) b
  change (restrictionH2 x d n hn).hom ((capExtensionH2 x d n hn).hom b) = (forgetCapH2 x d n hn).hom b at h
  exact congrArg (fun B => kroneckerH2 _ B _) h

#print axioms actualKronecker_natural
#print axioms firstCopy_mixed_cap_evaluation
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG01
