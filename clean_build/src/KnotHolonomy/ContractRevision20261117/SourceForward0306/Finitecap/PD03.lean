import PD031024ContractV3
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
open PD03Reentry1024
/-- Original ordinary union-relative cap on ambient open pairs. The small pair
is genuinely C(Y)/(C(A)+C(B)); its comparison with the full union pair is inverted
only on homology. All maps are the original rational front/cochain/back cap. -/
structure PD03Data (D : SC20Data) (C : PD01Data D) (S : PD02Data D C) : Prop where
  pair : ∀ (Y : TopCat.{0}) (A B : Set Y) (hA : IsOpen A) (hB : IsOpen B),
    UnionCapCertificate D C S Y A B hA hB
  natural : NaturalCapLaw D C S
namespace PD03Data

theorem ofActual (D : SC20Data) (C : PD01Data D) (S : PD02Data D C) : PD03Data D C S where
  pair := unionCapCertificate D C S
  natural := naturalCapLaw D C S

theorem actual : PD03Data SC20.actual PD01Data.actual PD02Data.actual :=
  ofActual SC20.actual PD01Data.actual PD02Data.actual
end PD03Data
#print axioms PD03Data.actual
end KnotHolonomy.ContractRevision20261117.SourceForward0306
