import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD11SupportColimit
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD11PositiveCopy

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
open Set Function CategoryTheory

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD11
open PD07Reentry1056 DG01

variable {X Y : TopCat.{0}} (e : X ≃ₜ Y)

def homeoSupportIndex : CompactSupportIndex X →o CompactSupportIndex Y where
  toFun K := ⟨e '' K.val,K.property.image e.continuous⟩
  monotone' := fun _ _ h => Set.image_mono h

theorem homeoSupportIndex_cofinal (K : CompactSupportIndex Y) :
    ∃ L : CompactSupportIndex X, K ≤ homeoSupportIndex e L := by
  refine ⟨⟨e.symm '' K.val,K.property.image e.symm.continuous⟩,?_⟩
  intro y hy
  exact ⟨e.symm y,⟨y,hy,rfl⟩,e.apply_symm_apply y⟩

def homeoSupportPairIso (K : CompactSupportIndex X) :
    TopPair.ofSubset (X := X) K.valᶜ ≅
      TopPair.ofSubset (X := Y) (homeoSupportIndex e K).valᶜ :=
  TopPair.ofSubsetIso e (fun p => by
    constructor
    · intro hp h
      obtain ⟨z,hz,he⟩ := h
      exact hp (e.injective he ▸ hz)
    · intro hp h
      exact hp ⟨p,h,rfl⟩)

def homeoSupportStageIso (q : ℕ) (K : CompactSupportIndex X) :
    supportCohomology X coeff K.val q ≅
      supportCohomology Y coeff (homeoSupportIndex e K).val q :=
  (TopPair.singularCohomologyFunctor coeff ℚ coeff q).mapIso (homeoSupportPairIso e K).symm.op

theorem homeoSupportStage_natural (q : ℕ)
    (K L : CompactSupportIndex X) (h : K ≤ L) :
    supportCohomologyMap coeff q h ≫ (homeoSupportStageIso e q L).hom =
      (homeoSupportStageIso e q K).hom ≫
        supportCohomologyMap coeff q ((homeoSupportIndex e).monotone h) := by
  change TopPair.singularCohomologyMap (supportPairMap h) q ≫
      TopPair.singularCohomologyMap (homeoSupportPairIso e L).inv q =
    TopPair.singularCohomologyMap (homeoSupportPairIso e K).inv q ≫
      TopPair.singularCohomologyMap (supportPairMap ((homeoSupportIndex e).monotone h)) q
  rw [← TopPair.singularCohomologyMap_comp, ← TopPair.singularCohomologyMap_comp]
  congr 1

def homeoSupportStageEquiv (q : ℕ) (K : CompactSupportIndex X) :
    SupportStage X coeff q K ≃ₗ[ℚ] SupportStage Y coeff q (homeoSupportIndex e K) :=
  (homeoSupportStageIso e q K).toLinearEquiv

theorem homeoSupportStageEquiv_natural (q : ℕ)
    (K L : CompactSupportIndex X) (h : K ≤ L) :
    (homeoSupportStageEquiv e q L).toLinearMap.comp (supportStageMap X coeff q K L h) =
      (reindexTransition (SupportStage Y coeff q) (supportStageMap Y coeff q)
        (homeoSupportIndex e) K L h).comp (homeoSupportStageEquiv e q K).toLinearMap := by
  apply LinearMap.ext
  intro a
  exact ConcreteCategory.congr_hom (homeoSupportStage_natural e q K L h) a

/-- Homeomorphism transport of the actual singular compact-support
direct limits, with the actual image of each compact support. -/
def compactHomeomorph (q : ℕ) :
    compactSupportCohomology X coeff q ≃ₗ[ℚ] compactSupportCohomology Y coeff q :=
  (Module.DirectLimit.congr
    (f := supportStageMap X coeff q)
    (f' := reindexTransition (SupportStage Y coeff q) (supportStageMap Y coeff q) (homeoSupportIndex e))
    (homeoSupportStageEquiv e q) (homeoSupportStageEquiv_natural e q)).trans
    (cofinalReindexEquiv (SupportStage Y coeff q) (supportStageMap Y coeff q)
      (homeoSupportIndex e) (homeoSupportIndex_cofinal e))

theorem compactHomeomorph_of (q : ℕ) (K : CompactSupportIndex X)
    (a : SupportStage X coeff q K) :
    compactHomeomorph e q (compactSupportOf X coeff q K a) =
      compactSupportOf Y coeff q (homeoSupportIndex e K) (homeoSupportStageEquiv e q K a) := by
  unfold compactHomeomorph
  rw [LinearEquiv.trans_apply]
  change cofinalReindexEquiv (SupportStage Y coeff q) (supportStageMap Y coeff q)
    (homeoSupportIndex e) (homeoSupportIndex_cofinal e)
    (Module.DirectLimit.map (fun K => (homeoSupportStageEquiv e q K).toLinearMap)
      (homeoSupportStageEquiv_natural e q) (compactSupportOf X coeff q K a)) = _
  rw [Module.DirectLimit.map_apply_of]
  exact cofinalReindexEquiv_of _ _ _ _ K _

open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

def originalPositiveCopyCompactIso (q : ℕ) :
    compactSupportCohomology (TopCat.of (OriginalInterior x d n hn)) coeff q ≃ₗ[ℚ]
      compactSupportCohomology (TopCat.of (originalPositiveCopyOpen x d n hn)) coeff q :=
  compactHomeomorph (originalPositiveCopyHomeomorph x d n hn) q

#print axioms compactHomeomorph
#print axioms compactHomeomorph_of
#print axioms originalPositiveCopyCompactIso

end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD11
