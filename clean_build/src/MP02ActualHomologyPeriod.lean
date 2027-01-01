import MP02ActualDeckPeriod
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.MP02
open KnotHolonomy.FullContracts20261013.FloerObjects KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceCapBranchedCarrier SourceCapFullDiskTransition
open CurrentCoefficients MP01Physical
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (p : ℕ)
local notation "N" => p+1
local notation "hn" => Nat.zero_lt_succ p
local notation "F" => CapFilledCarrier x d N
local notation "H" => currentH2CObject F

def actualDeckIterate (r : ℕ) : C(F,F) :=
  ⟨(capFilledPositiveDeckMap x d N hn)^[r],
    (capFilledPositiveDeckMap x d N hn).continuous.iterate r⟩

theorem homology_deck_power (r : ℕ) (z : H) :
    ((positiveDeckHom x d p)^r) z =
      (complexH 2).map (TopCat.ofHom (actualDeckIterate x d p r)) z := by
  induction r with
  | zero =>
    have h : TopCat.ofHom (actualDeckIterate x d p 0) = 𝟙 (TopCat.of F) := rfl
    rw [h,CategoryTheory.Functor.map_id]
    rfl
  | succ r ih =>
    have h : TopCat.ofHom (actualDeckIterate x d p (r+1)) =
        TopCat.ofHom (actualDeckIterate x d p r) ≫ TopCat.ofHom (capFilledPositiveDeckMap x d N hn) := by
      ext a
      exact Function.iterate_succ_apply' _ r a
    rw [h,Functor.map_comp]
    simp only [pow_succ',Module.End.mul_apply,ih]
    rfl

theorem actual_homology_period :
    (positiveDeckHom x d p)^(p+1) = 1 := by
  ext z
  rw [homology_deck_power]
  have h : TopCat.ofHom (actualDeckIterate x d p N) = 𝟙 (TopCat.of F) := by
    ext a
    exact PhysicalPeriod.capFilledPositiveDeck_iterate_period x d N a
  rw [h,CategoryTheory.Functor.map_id]
  rfl
#print axioms homology_deck_power
#print axioms actual_homology_period
end KnotHolonomy.ContractRevision20261117.SourceForward0306.MP02
