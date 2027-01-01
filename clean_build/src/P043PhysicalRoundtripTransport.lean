/-! A roundtrip transported through two existing lift readbacks.
The proof is purely equational and uses no geometric or algebraic instances. -/
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043PhysicalRoundtripTransport
universe uP uQ uA uB uV

theorem transport_roundtrip
    {P : Sort uP} {Q : Sort uQ} {A : Sort uA} {B : Sort uB} {V : Sort uV}
    (forward : P → Q) (backward : Q → P)
    (liftLeft : P → A) (liftRight : Q → B)
    (nativeForward : A → B) (nativeBackward : B → A)
    (evaluate : A → V) (outputTransform : V → V) (s : P)
    (outer_read : liftLeft (backward (forward s)) =
      nativeBackward (liftRight (forward s)))
    (inner_read : liftRight (forward s) = nativeForward (liftLeft s))
    (signed_read : evaluate (nativeBackward (nativeForward (liftLeft s))) =
      outputTransform (evaluate (liftLeft s))) :
    evaluate (liftLeft (backward (forward s))) =
      outputTransform (evaluate (liftLeft s)) :=
  (congrArg evaluate outer_read).trans
    ((congrArg (fun b => evaluate (nativeBackward b)) inner_read).trans signed_read)

#print axioms transport_roundtrip
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043PhysicalRoundtripTransport
