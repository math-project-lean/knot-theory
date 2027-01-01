import DG041024ActualReceiver
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG04Reentry1024
open DG01 DG01.RationalCap PD03Reentry1024
/-- The actual public cap tests: degree-(p+1) cochain replacement, degree-(p+1+q)
relative cycle replacement including arbitrary union chains, and literal support identification. -/
structure SupportPacket (Y : TopCat.{0}) (K L : Set Y)
    (hK : IsClosed K) (hL : IsClosed L) (p q : ℕ) : Prop where
  cochains : SupportCochainTest Y K L hK hL p q
  chains : SupportBoundaryTest Y K L hK hL (p+1) q
  support : fullUnionPair Y Kᶜ Lᶜ = qSubsetPair (K∩L)ᶜ

theorem actual_support_packet (Y : TopCat.{0}) (K L : Set Y)
    (hK : IsClosed K) (hL : IsClosed L) (p q : ℕ) :
    SupportPacket Y K L hK hL p q where
  cochains := support_cochain_test PD03Data.actual Y K L hK hL p q
  chains := support_boundary_test PD03Data.actual Y K L hK hL (p+1) q
  support := original_support_pair Y K L
#print axioms actual_support_packet
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG04Reentry1024
