import ActualEigenEquivalence
import MP02ActualCharacterDecomposition
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory
open scoped BigOperators TensorProduct
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.MP02.AcceptanceConsumer
open KnotHolonomy.FullContracts20261013.FloerObjects KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceCapBranchedCarrier SourceActualCapIntrinsicCollar
open CurrentCoefficients SC20Actual MP01Physical MP01Port MP01Port.SheetSum
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (p : ℕ)
local notation "N" => p+1
local notation "H" => currentH2CObject (CapFilledCarrier x d N)

def originalArchiveEigenSum (w : ℝ) (hw : 0<w) (h : w<capCollarWidth x d)
    (eta : ℂ) (v : CapVector) : H :=
  ∑ j : Fin N, ∑ i : Fin 2, ((eta⁻¹^j.val-1)*v i) • archiveComplexSphereValue x d p w hw h j i

theorem originalArchiveEigenSum_exact (w : ℝ) (hw : 0<w) (h : w<capCollarWidth x d)
    (eta : ℂ) (v : CapVector) :
    originalArchiveEigenSum x d p w hw h eta v = actualCapEigenClass x d p eta v :=
  originalWeightedArchiveSphereReceiver x d p w hw h eta v

theorem actual_original_sphere_roundtrip (hp : 0<p)
    (w : ℝ) (hw : 0<w) (h : w<capCollarWidth x d)
    (eta : ℂ) (root : eta^N=1) (v : CapVector) :
    actualCapEigenClass x d p eta
      (actualEigenPreimage x d p eta (originalArchiveEigenSum x d p w hw h eta v)) =
        originalArchiveEigenSum x d p w hw h eta v := by
  rw [originalArchiveEigenSum_exact]
  exact actual_eigen_class_surjective x d p hp eta root _
    (actual_all_root_eigen x d p eta root v)

theorem actual_original_sphere_preimage (hp : 0<p)
    (w : ℝ) (hw : 0<w) (h : w<capCollarWidth x d)
    (eta : ℂ) (root : eta^N=1) (hne : eta≠1) (v : CapVector) :
    actualEigenPreimage x d p eta (originalArchiveEigenSum x d p w hw h eta v) = v := by
  apply actual_eigen_class_injective x d p hp eta hne
  change actualCapEigenClass x d p eta _ = actualCapEigenClass x d p eta v
  rw [actual_original_sphere_roundtrip x d p hp w hw h eta root v,originalArchiveEigenSum_exact]

theorem actual_original_sphere_projector_and_preimage (hp : 0<p)
    (w : ℝ) (hw : 0<w) (h : w<capCollarWidth x d)
    (eta : ℂ) (root : eta^N=1) (hne : eta≠1) (v : CapVector) :
    physicalFourierAverage x d p eta (originalArchiveEigenSum x d p w hw h eta v) =
      originalArchiveEigenSum x d p w hw h eta v ∧
    actualEigenPreimage x d p eta (originalArchiveEigenSum x d p w hw h eta v) = v := by
  refine ⟨?_,actual_original_sphere_preimage x d p hp w hw h eta root hne v⟩
  rw [originalArchiveEigenSum_exact]
  exact actual_fourier_fixes_root_class x d p eta root v

#print axioms actual_original_sphere_roundtrip
#print axioms actual_original_sphere_preimage
#print axioms actual_original_sphere_projector_and_preimage
end KnotHolonomy.ContractRevision20261117.SourceForward0306.MP02.AcceptanceConsumer
