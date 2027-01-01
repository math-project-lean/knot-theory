import CanonicalMP01Reader
import MP02SC33OriginalSphereConsumer
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory
open scoped BigOperators TensorProduct
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.MP01Admission711
open KnotHolonomy.FullContracts20261013.FloerObjects KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceCapBranchedCarrier SourceActualCapIntrinsicCollar
open CurrentCoefficients SC20Actual MP01Physical MP01Port MP01Port.SheetSum
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (p : ℕ)
local notation "N" => p+1
local notation "H" => currentH2CObject (CapFilledCarrier x d N)


open MP02 MP02.AcceptanceConsumer
/-- Original archive sum is first rewritten by the candidate reader, then its actual inverse recovered. -/
theorem reader_original_roundtrip (hp : 0<p)
    (w : ℝ) (hw : 0<w) (h : w<capCollarWidth x d)
    (eta : ℂ) (root : eta^N=1) (hne : eta≠1) (v : CapVector) :
    actualEigenPreimage x d p eta (originalArchiveEigenSum x d p w hw h eta v) = v := by
  apply actual_eigen_class_injective x d p hp eta hne
  change actualCapEigenClass x d p eta _ = actualCapEigenClass x d p eta v
  have original := rowConsumesArchiveSpheres x d p w hw h eta v
  change originalArchiveEigenSum x d p w hw h eta v = actualCapEigenClass x d p eta v at original
  rw [original]
  exact actual_eigen_class_surjective x d p hp eta root _ (actual_all_root_eigen x d p eta root v)

end KnotHolonomy.ContractRevision20261117.SourceForward0306.MP01Admission711
