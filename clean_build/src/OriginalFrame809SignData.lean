import OriginalBeta809C0Finite
import OriginalWeight809OutgoingV2
import OriginalFrame809Reframe
import Retained987BaseSign
import Deck986ConjugatedV5
noncomputable section
set_option autoImplicit false
open Set
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Registry809
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open Geometry.GG02.Reentry983
universe u
structure Native809SignData {M:Type u} [TopologicalSpace M]
 (C:Native949ChartData M) (w:Model 4→ℝ) (y:M) where
 center:Model 4
 mem:center∈C.domain
 hit:C.projection center=y
 base:TopologicalSpace.Opens M
 center_base:C.projection center∈base
 positive:∀z∈C.domain,C.projection z∈base→0<axis953Sign (w center)*w z
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Registry809
