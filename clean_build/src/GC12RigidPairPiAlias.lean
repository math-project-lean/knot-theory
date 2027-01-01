import TauCeti.AlgebraicTopology.Singular.Relative
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG01CompatibleRelativeCap
import Lean.Elab.Command

set_option autoImplicit false

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC12

/-- The original DG01 and TauCeti names denote the same rational quotient
projection component. This gate has no concrete topology or homotopy input. -/
theorem rigidPairπ_alias (P : TopPair.{0}) (i : ℕ) :
    DG01.RationalCap.pairπ P i = (P.singularChainComplexπ DG01.coeff).f i := by
  rfl

#print axioms rigidPairπ_alias

end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC12

open Lean Lean.Elab.Command in
elab "#exact_gc12_rigid_pairπ_alias_owners" : command => do
  let env ← getEnv
  for (decl, owner) in #[
    (`TopPair.singularChainComplexπ, `TauCeti.AlgebraicTopology.Singular.Relative),
    (`KnotHolonomy.ContractRevision20261117.SourceForward0306.DG01.RationalCap.pairπ,
      `KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG01CompatibleRelativeCap),
    (`KnotHolonomy.ContractRevision20261117.SourceForward0306.DG01.coeff,
      `KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG01FirstCopySingularPullback)] do
    let some idx := env.getModuleIdxFor? decl | throwError "Missing pinned declaration {decl}"
    let actual := env.header.modules[idx.toNat]!.module
    unless actual == owner do throwError "Unexpected module owner for {decl}: {actual}"
    logInfo m!"EXACT_GC12_RIGID_PAIR_PI_ALIAS_OWNER {decl} {actual}"

#exact_gc12_rigid_pairπ_alias_owners
