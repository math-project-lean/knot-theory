import PD081057ClosedCycleSignV2
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
open DG01 DG01.RationalCap PD03Reentry1024

theorem original_absoluteRestriction_projection (X : TopCat.{0}) (K : Set X) (n : ℕ) :
    PD06.absoluteRestriction X n K =
      HomologicalComplex.homologyMap ((TopPair.toSSetPair.obj (PD05.supportPair K)).chainComplexπ coeff) n := by
  unfold PD06.absoluteRestriction
  rw [PD06.absoluteToUnivSupport_is_projection]
  change HomologicalComplex.homologyMap _ n ≫ HomologicalComplex.homologyMap _ n = _
  rw [← HomologicalComplex.homologyMap_comp]
  apply congrArg (fun f => HomologicalComplex.homologyMap f n)
  have h := SSetPair.chainComplexπ_naturality coeff
    (TopPair.toSSetPair.map (PD05.supportRestrictPair (subset_univ K)))
  change SSet.chainComplexMap (𝟙 (TopCat.toSSet.obj X)) coeff ≫
    (TopPair.toSSetPair.obj (PD05.supportPair K)).chainComplexπ coeff = _ at h
  have hid : SSet.chainComplexMap (𝟙 (TopCat.toSSet.obj X)) coeff = 𝟙 _ :=
    ((SSet.chainComplexFunctor (ModuleCat.{0} ℚ)).obj coeff).map_id _
  rw [hid,Category.id_comp] at h
  exact h.symm

/-- One actual absolute cycle represents all original PD06 support restrictions
simultaneously. No independent local fundamental-cycle choices. -/
theorem actual_one_cycle_all_supports (X : TopCat.{0}) (v : (awQChains X).homology 4) :
    ∃ c : (awQChains X).X 4, ∃ hc : (awQChains X).d 4 3 c = 0,
      (awQChains X).homologyπ 4 ((awQChains X).moduleCatCyclesMk c 3 (by simp) hc) = v ∧
      ∀ K : Set X, ∃ hK : (relQ (PD05.supportPair K)).d 4 3 (pairπ (PD05.supportPair K) 4 c) = 0,
        relCy4 (PD05.supportPair K) (pairπ (PD05.supportPair K) 4 c) hK =
          PD06.absoluteRestriction X 4 K v := by
  obtain ⟨c,hc,hv,_⟩ := actual_absolute_four_cycle X v
  refine ⟨c,hc,hv,?_⟩
  intro K
  have hm := HomologicalComplex.homologyMap_homologyπ_moduleCatCyclesMk
    ((TopPair.toSSetPair.obj (PD05.supportPair K)).chainComplexπ coeff) c 3 (by simp) hc
  change (HomologicalComplex.homologyMap
    ((TopPair.toSSetPair.obj (PD05.supportPair K)).chainComplexπ coeff) 4)
    ((awQChains X).homologyπ 4 ((awQChains X).moduleCatCyclesMk c 3 (by simp) hc)) =
    relCy4 (PD05.supportPair K) (pairπ (PD05.supportPair K) 4 c) _ at hm
  rw [hv, ← original_absoluteRestriction_projection] at hm
  exact ⟨_,hm.symm⟩
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
