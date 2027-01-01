import SC25Fundamental

/-! The retained PD11 relative class is precisely the original PD06 clip
of the same double class. These equalities expose the boundary readback
without changing any chosen fundamental class. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option warningAsError false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
open Set CategoryTheory

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts

variable {X : Type} [TopologicalSpace X]

theorem absoluteRestriction_projection (k : ℕ) (K : Set X) :
    PD06.absoluteRestriction X k K = (PD05.supportPair K).singularHomologyπ DG01.coeff k := by
  unfold PD06.absoluteRestriction
  rw [PD06.absoluteToUnivSupport_is_projection]
  have h := TopPair.singularHomologyπ_naturality
    (PD05.supportRestrictPair (show K ⊆ univ from subset_univ K)) DG01.coeff k
  change SSet.homologyMap (TopCat.toSSet.map (𝟙 (TopCat.of X))) DG01.coeff k ≫
      (PD05.supportPair K).singularHomologyπ DG01.coeff k = _ at h
  have hid : TopCat.toSSet.map (𝟙 (TopCat.of X)) = 𝟙 (TopCat.toSSet.obj (TopCat.of X)) :=
    TopCat.toSSet.map_id _
  rw [hid, SSet.homologyMap_id, Category.id_comp] at h
  exact h.symm

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

theorem originalAbsolute_clip :
    PD06.absoluteRestriction (GC01.ActualAuxiliaryDouble x d n hn) 4
        (range (GC01.inclusion (GC01.actualBoundary x d n hn) true)) ≫
      TopPair.singularHomologyMap (PD06.clipPairToDouble x d n hn) DG01.coeff 4 =
        (DG01.actualDoublePair x d n hn).singularHomologyπ DG01.coeff 4 := by
  rw [absoluteRestriction_projection]
  have h := TopPair.singularHomologyπ_naturality
    (PD06.clipPairToDouble x d n hn) DG01.coeff 4
  change SSet.homologyMap (TopCat.toSSet.map (𝟙
      (TopCat.of (GC01.ActualAuxiliaryDouble x d n hn)))) DG01.coeff 4 ≫
    (DG01.actualDoublePair x d n hn).singularHomologyπ DG01.coeff 4 = _ at h
  have hid : TopCat.toSSet.map (𝟙 (TopCat.of (GC01.ActualAuxiliaryDouble x d n hn))) =
      𝟙 (TopCat.toSSet.obj (TopCat.of (GC01.ActualAuxiliaryDouble x d n hn))) :=
    TopCat.toSSet.map_id _
  rw [hid, SSet.homologyMap_id, Category.id_comp] at h
  exact h.symm

theorem rationalFundamental_clip :
    rationalFundamental x d n hn =
      (PD06.clipToRelative x d n hn 4).hom
        ((PD06.absoluteRestriction (GC01.ActualAuxiliaryDouble x d n hn) 4
          (range (GC01.inclusion (GC01.actualBoundary x d n hn) true))).hom
            (PD11.originalDoubleFundamentalClass x d n hn)) := by
  have h := ConcreteCategory.congr_hom (originalAbsolute_clip x d n hn)
    (PD11.originalDoubleFundamentalClass x d n hn)
  exact congrArg (DG01.originalFirstCopyHomologyIso x d n hn 4).inv.hom h.symm

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25
