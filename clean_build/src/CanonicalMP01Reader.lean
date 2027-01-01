import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.MP01
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
open CategoryTheory
open scoped TensorProduct BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.MP01Admission711
open KnotHolonomy.FullContracts20261013.FloerObjects KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceCapBranchedCarrier SourceActualCapIntrinsicCollar
open CurrentCoefficients SC20Actual MP01Physical MP01Port MP01Port.SheetSum
/-- Private reader of the existing isolated canonical-name candidate, not production adoption. -/
theorem currentSourceCandidate : MP01Data := MP01.actual

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (p : ℕ)
local notation "N" => p+1
local notation "hn" => Nat.zero_lt_succ p
theorem rowConsumesArchiveSpheres (w : ℝ) (hw : 0<w) (h : w<capCollarWidth x d)
    (eta : ℂ) (v : CapVector) :
    (∑ j : Fin N, ∑ i : Fin 2, ((eta⁻¹ ^ j.val - 1)*v i) •
      archiveComplexSphereValue x d p w hw h j i) = actualCapEigenClass x d p eta v := by
  have row := currentSourceCandidate.originalPhysicalCoordinates x d N hn
  have e := row.2 eta v
  simp_rw [archiveComplexSphereValue_actual]
  exact e.symm

theorem rowConsumesPositiveDeck :
    let f := TopCat.ofHom (capFilledPositiveDeckMap x d N hn)
    complexify.map ((rationalH 2).map f) ≫ (filledH2CoefficientExtension x d N).hom =
    (filledH2CoefficientExtension x d N).hom ≫ (complexH 2).map f :=
  (currentSourceCandidate.originalCapCoefficient x d N hn).2.2 _ _
#print axioms rowConsumesArchiveSpheres
#print axioms rowConsumesPositiveDeck
end KnotHolonomy.ContractRevision20261117.SourceForward0306.MP01Admission711
