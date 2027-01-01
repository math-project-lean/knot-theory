import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD11Physical
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD11Interior

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD11
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapBranchedCarrier SourceActualCapInteriorModel
open GC01 DG01 DG01.RationalCap

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

def originalPositiveCopyOpen : TopologicalSpace.Opens (ActualAuxiliaryDouble x d n hn) :=
  ⟨range (actualInteriorInclusion x d n hn),actualInteriorInclusion_open_range x d n hn⟩

/-- The original first-copy map and the original folding projection.
This is the same topology on both sides, with pointwise inverse laws. -/
def originalPositiveCopyHomeomorph :
    OriginalInterior x d n hn ≃ₜ originalPositiveCopyOpen x d n hn := by
  let B := actualBoundary x d n hn
  let f : OriginalInterior x d n hn → originalPositiveCopyOpen x d n hn :=
    fun q => ⟨actualInteriorInclusion x d n hn q,mem_range_self q⟩
  let g : originalPositiveCopyOpen x d n hn → OriginalInterior x d n hn := fun y =>
    ⟨projection B y.val,by
      obtain ⟨p,hp⟩ := y.property
      rw [←hp]
      change projection B (inclusion B true p.val) ∈ capInteriorOpen x d n hn
      rw [projection_inclusion]
      exact p.property⟩
  refine ⟨⟨f,g,?_,?_⟩,?_,?_⟩
  · intro q
    apply Subtype.ext
    exact projection_inclusion B true q.val
  · intro y
    obtain ⟨p,hp⟩ := y.property
    apply Subtype.ext
    change inclusion B true (projection B y.val) = y.val
    rw [←hp]
    change inclusion B true (projection B (inclusion B true p.val)) = inclusion B true p.val
    rw [projection_inclusion]
  · exact (actualInteriorInclusion_continuous x d n hn).subtype_mk _
  · exact ((projection_continuous B).comp continuous_subtype_val).subtype_mk _

theorem originalPositiveCopyHomeomorph_value (p : OriginalInterior x d n hn) :
    (originalPositiveCopyHomeomorph x d n hn p).val = actualInteriorInclusion x d n hn p := rfl

def originalPositiveCopyHomologyMap (q : ℕ) :=
  SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom
    (originalPositiveCopyHomeomorph x d n hn).toHomotopyEquiv.toFun)) coeff q

theorem originalPositiveCopyHomologyMap_isIso (q : ℕ) :
    IsIso (originalPositiveCopyHomologyMap x d n hn q) :=
  absoluteSupportEquiv (originalPositiveCopyHomeomorph x d n hn).toHomotopyEquiv q

def originalPositiveCopyHomologyIso (q : ℕ) := by
  letI := originalPositiveCopyHomologyMap_isIso x d n hn q
  exact asIso (originalPositiveCopyHomologyMap x d n hn q)

def originalPositiveCopyInclusion :
    TopCat.of (originalPositiveCopyOpen x d n hn) ⟶ doubleTop x d n hn :=
  TopCat.ofHom ⟨Subtype.val,continuous_subtype_val⟩

theorem originalPositiveCopy_homology_factor (q : ℕ) :
    originalPositiveCopyHomologyMap x d n hn q ≫
        HomologicalComplex.homologyMap (qPush (originalPositiveCopyInclusion x d n hn)) q =
      originalInteriorHomologyMap x d n hn q ≫
        HomologicalComplex.homologyMap (firstCopyChain x d n hn) q := by
  let F := TopCat.toSSet ⋙ (SSet.chainComplexFunctor (ModuleCat.{0} ℚ)).obj coeff ⋙
    HomologicalComplex.homologyFunctor _ _ q
  change F.map (TopCat.ofHom (originalPositiveCopyHomeomorph x d n hn).toHomotopyEquiv.toFun) ≫
      F.map (originalPositiveCopyInclusion x d n hn) =
    F.map (TopCat.ofHom (originalInteriorInclusion x d n hn)) ≫ F.map (firstCopyTop x d n hn)
  rw [← F.map_comp, ← F.map_comp]
  rfl

def originalDoubleProjection : doubleTop x d n hn ⟶ capTop x d n :=
  TopCat.ofHom ⟨projection (actualBoundary x d n hn),projection_continuous _⟩

theorem originalFirstCopy_homology_leftInverse (q : ℕ) :
    HomologicalComplex.homologyMap (firstCopyChain x d n hn) q ≫
        HomologicalComplex.homologyMap (qPush (originalDoubleProjection x d n hn)) q = 𝟙 _ := by
  let F := TopCat.toSSet ⋙ (SSet.chainComplexFunctor (ModuleCat.{0} ℚ)).obj coeff ⋙
    HomologicalComplex.homologyFunctor _ _ q
  change F.map (firstCopyTop x d n hn) ≫ F.map (originalDoubleProjection x d n hn) = 𝟙 _
  rw [← F.map_comp]
  have hi : firstCopyTop x d n hn ≫ originalDoubleProjection x d n hn = 𝟙 _ := rfl
  rw [hi,F.map_id]

theorem originalFirstCopy_homology_injective (q : ℕ) :
    Injective (HomologicalComplex.homologyMap (firstCopyChain x d n hn) q).hom := by
  apply Function.LeftInverse.injective
    (g := (HomologicalComplex.homologyMap (qPush (originalDoubleProjection x d n hn)) q).hom)
  intro z
  exact ConcreteCategory.congr_hom (originalFirstCopy_homology_leftInverse x d n hn q) z

#print axioms originalPositiveCopyHomeomorph
#print axioms originalPositiveCopyHomologyIso
#print axioms originalFirstCopy_homology_injective

end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD11
