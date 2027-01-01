import MP02PositiveDeckExpansion
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory
open scoped BigOperators TensorProduct
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.MP02
open KnotHolonomy.FullContracts20261013.FloerObjects KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceCapBranchedCarrier SourceActualCapIntrinsicCollar
open CurrentCoefficients SC20Actual MP01Physical MP01Port MP01Port.SheetSum
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (p : ℕ)
local notation "N" => p+1
local notation "hn" => Nat.zero_lt_succ p
local notation "F" => CapFilledCarrier x d N
local notation "H" => currentH2CObject F
local notation "Q" => complexify.obj ((rationalH 2).obj (TopCat.of F))
local notation "C" => filledH2CoefficientExtension x d N

def scalarExtendedPositiveDeck : Module.End ℂ Q :=
  (complexify.map ((rationalH 2).map (TopCat.ofHom (capFilledPositiveDeckMap x d N hn)))).hom

/-- Explicit weighted average using the same positive left deck and eta^-r.
No historical native-projector identity or idempotence is asserted here. -/
def physicalFourierAverage (eta : ℂ) : Module.End ℂ H :=
  (N:ℂ)⁻¹ • ∑ r ∈ Finset.range N, (eta⁻¹ ^ r) • (positiveDeckHom x d p)^r

def preimageFourierAverage (eta : ℂ) : Module.End ℂ Q :=
  (N:ℂ)⁻¹ • ∑ r ∈ Finset.range N, (eta⁻¹ ^ r) • (scalarExtendedPositiveDeck x d p)^r

theorem coefficient_positiveDeck_power (r : ℕ) (z : Q) :
    ((positiveDeckHom x d p)^r) ((C).hom z) =
      (C).hom (((scalarExtendedPositiveDeck x d p)^r) z) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [pow_succ',Module.End.mul_apply]
    rw [ih]
    exact positiveDeck_coefficient x d p _

theorem coefficient_fourier_naturality (eta : ℂ) (z : Q) :
    physicalFourierAverage x d p eta ((C).hom z) =
      (C).hom (preimageFourierAverage x d p eta z) := by
  simp only [physicalFourierAverage,preimageFourierAverage,LinearMap.smul_apply,LinearMap.sum_apply,
    map_smul,map_sum,coefficient_positiveDeck_power]

theorem actual_preimage_fourier_commutes (eta : ℂ) (z : H) :
    (C).inv (physicalFourierAverage x d p eta z) =
      preimageFourierAverage x d p eta ((C).inv z) := by
  have h := coefficient_fourier_naturality x d p eta ((C).inv z)
  have e := congrArg (fun w => (C).inv w) h
  simpa using e

theorem actual_projected_named_expansion (eta : ℂ) (z : H) :
    physicalFourierAverage x d p eta z =
      ∑ j : Fin N, ∑ i : Fin 2, (actualComplexAdjacentCoordinates x d p z).val j i •
        physicalFourierAverage x d p eta (currentFilledComplexMembrane x d N hn j i) := by
  have e := (MP01.actual.originalPhysicalCoordinates x d N hn).1 z
  have h := congrArg (physicalFourierAverage x d p eta) e
  simpa only [map_sum,map_smul,MP01.coordinatesAt] using h.symm

theorem actual_preimage_projected_named_expansion (eta : ℂ) (z : H) :
    preimageFourierAverage x d p eta ((C).inv z) =
      ∑ j : Fin N, ∑ i : Fin 2, (actualComplexAdjacentCoordinates x d p z).val j i •
        preimageFourierAverage x d p eta ((C).inv (currentFilledComplexMembrane x d N hn j i)) := by
  rw [←actual_preimage_fourier_commutes,actual_projected_named_expansion]
  simp only [map_sum,map_smul,actual_preimage_fourier_commutes]

#print axioms coefficient_positiveDeck_power
#print axioms coefficient_fourier_naturality
#print axioms actual_preimage_fourier_commutes
#print axioms actual_projected_named_expansion
#print axioms actual_preimage_projected_named_expansion
end KnotHolonomy.ContractRevision20261117.SourceForward0306.MP02
