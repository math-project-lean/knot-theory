import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG01OriginalRelativeHomologyIso
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG01ActualLocalOrientationSquare
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD05PositiveSupportGluingStep
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
open GC01 DG01 PD05
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
local notation "B" => actualBoundary x d n hn
local notation "F" => range (inclusion (B) true)
theorem closedClip_avoidsFirst {q : ActualAuxiliaryDouble x d n hn} (hq : q ∉ (F)) :
    q ∈ actualSecondCopy (x:=x) (d:=d) (n:=n) (hn:=hn) := by
  obtain ⟨⟨b,p⟩,rfl⟩ := Quotient.exists_rep q
  cases b
  · exact ⟨p,rfl⟩
  · exact (hq ⟨p,rfl⟩).elim
def clipPairToDouble : supportPair (F) ⟶ actualDoublePair x d n hn :=
  TopPair.ofSubsetMap (𝟙 _) (fun _ h => closedClip_avoidsFirst x d n hn h)
/-- Pull the ACTUAL closed-support class through the collar-constructed first-copy excision isomorphism. -/
def clipToRelative (k : ℕ) : supportH k (F) ⟶ (actualCapPair x d n hn).singularHomology coeff k := by
  letI := original_relative_homology_iso x d n hn k
  exact TopPair.singularHomologyMap (clipPairToDouble x d n hn) coeff k ≫ inv (TopPair.singularHomologyMap (actualFirstCopyPair x d n hn) coeff k)
theorem clipToRelative_read (k : ℕ) :
    clipToRelative x d n hn k ≫ TopPair.singularHomologyMap (actualFirstCopyPair x d n hn) coeff k =
      TopPair.singularHomologyMap (clipPairToDouble x d n hn) coeff k := by
  letI := original_relative_homology_iso x d n hn k
  simp [clipToRelative]
theorem clipToRelative_point (k : ℕ) (p : CapFilledCarrier x d n) (hp : p ∉ (B)) :
    clipToRelative x d n hn k ≫ TopPair.singularHomologyMap (capLocalize x d n hn p hp ≫ firstCopyLocalPair x d n hn p) coeff k =
      supportRestrictH k (singleton_subset_iff.mpr (show inclusion (B) true p ∈ (F) from ⟨p,rfl⟩)) := by
  rw [pointSupportSquare,TopPair.singularHomologyMap_comp,←Category.assoc,clipToRelative_read,←TopPair.singularHomologyMap_comp]
  apply congrArg (fun f => TopPair.singularHomologyMap f coeff k)
  apply TopPair.hom_ext_of_fst;rfl
#print axioms clipToRelative_point
#print axioms clipToRelative_read
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
