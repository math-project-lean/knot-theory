import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06ClosedClipToCapPair
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
open PD05 GC01 DG01
section
variable {X Y : TopCat.{0}} (f : X ⟶ Y) (B : Set X) (N C : Set Y)
def smallLeftPair : TopPair := TopPair.ofSubset (X:=X) (B ∪ f ⁻¹' Cᶜ)
def smallRightPair : TopPair := TopPair.ofSubset (X:=Y) (N ∪ Cᶜ)
def smallFirstMap (hb : ∀ b ∈ B, f b ∈ N) : smallLeftPair f B C ⟶ smallRightPair N C :=
  TopPair.ofSubsetMap f (fun z hz => hz.elim (fun h => Or.inl (hb z h)) Or.inr)
def leftToSmall : TopPair.ofSubset (X:=X) B ⟶ smallLeftPair f B C := TopPair.ofSubsetMap (𝟙 _) (fun _ h => Or.inl h)
def rightToSmall : TopPair.ofSubset (X:=Y) N ⟶ smallRightPair N C := TopPair.ofSubsetMap (𝟙 _) (fun _ h => Or.inl h)
def supportToSmall : supportPair C ⟶ smallRightPair N C := TopPair.ofSubsetMap (𝟙 _) (fun _ h => Or.inr h)
end
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
local notation "ι" => firstCopyTop x d n hn
local notation "B" => actualBoundary x d n hn
local notation "N" => actualSecondCopy (x:=x) (d:=d) (n:=n) (hn:=hn)
variable (C : Set (doubleTop x d n hn))
def firstCopySmallCut : smallLeftPair (ι) (B) C ⟶ smallRightPair (N) C :=
  smallFirstMap (ι) (B) (N) C (fun z h => (inclusion_true_mem_actualSecondCopy_iff (hn:=hn) z).mpr h)
theorem firstCopyCutSquare : leftToSmall (ι) (B) C ≫ firstCopySmallCut x d n hn C =
    actualFirstCopyPair x d n hn ≫ rightToSmall (N) C := by apply TopPair.hom_ext_of_fst;rfl
theorem clipCutSquare (h : C ⊆ range (inclusion (B) true)) :
    clipPairToDouble x d n hn ≫ rightToSmall (N) C = supportRestrictPair h ≫ supportToSmall (N) C := by
  apply TopPair.hom_ext_of_fst;rfl
theorem actualRelative_commonCut (h : C ⊆ range (inclusion (B) true)) (k : ℕ) :
    clipToRelative x d n hn k ≫ TopPair.singularHomologyMap (leftToSmall (ι) (B) C ≫ firstCopySmallCut x d n hn C) coeff k =
    supportRestrictH k h ≫ TopPair.singularHomologyMap (supportToSmall (N) C) coeff k := by
  rw [firstCopyCutSquare,TopPair.singularHomologyMap_comp,←Category.assoc,clipToRelative_read,←TopPair.singularHomologyMap_comp,
    clipCutSquare x d n hn C h,TopPair.singularHomologyMap_comp] <;> rfl
#print axioms actualRelative_commonCut
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
