import DG041025NormalMap
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
open DG04Reentry1025
/-- The same original rational cap at normal degrees 4-on-8 and 2-on-4.
Its actual maps, support targets and simultaneous representative laws are
fixed by NormalPacket; normalized class existence is NOT an input or a field. -/
structure DG04Data (D : SC20Data) (C : PD01Data D) (S : PD02Data D C) : Prop where
  normal_four : ∀ (Y : TopCat.{0}) (K L : Set Y) (hK : IsClosed K) (hL : IsClosed L),
    NormalPacket D C S Y K L hK hL 4
  normal_two : ∀ (Y : TopCat.{0}) (K L : Set Y) (hK : IsClosed K) (hL : IsClosed L),
    NormalPacket D C S Y K L hK hL 2
namespace DG04Data

theorem ofActual (D : SC20Data) (C : PD01Data D) (S : PD02Data D C)
    (Q : PD03Data D C S) : DG04Data D C S where
  normal_four := fun Y K L hK hL => normal_packet D C S Q Y K L hK hL 4
  normal_two := fun Y K L hK hL => normal_packet D C S Q Y K L hK hL 2

theorem actual : DG04Data SC20.actual PD01Data.actual PD02Data.actual :=
  ofActual SC20.actual PD01Data.actual PD02Data.actual PD03Data.actual
end DG04Data
#print axioms DG04Data.actual
end KnotHolonomy.ContractRevision20261117.SourceForward0306
