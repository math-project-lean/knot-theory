import P029AbsoluteRows

universe uRaw36

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 16384
open Set Function CategoryTheory CategoryTheory.Limits Manifold
open scoped Simplicial ContDiff Manifold Topology BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P029Absolute
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapBranchedCarrier GC01 SC01 DR01
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open DR02OriginalRelativeZeroActualConsumer DR02RelativeWeightedOpenExtension
open DR02RelativeWeightRestriction DR02ActualRelativeHorizontal
open DR02ActualOrdinaryWeighted DR02ActualOrdinaryHorizontal
open DR02ActualEmptyCellReceiver

attribute [local irreducible] rawSelected
attribute [local instance] Classical.propDecidable
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
variable (raw : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{uRaw36} d.disk n x.omega)

/-- References the existing V001 identity-pullback proof, without generating
or admitting any new proof principle. -/
elab "frozenPullbackIdentity" : term => do
  let privatePrefix := Lean.Name.num (Lean.Name.str (Lean.Name.str .anonymous "_private")
    "DR02ActualEmptyCellReceiver") 0
  Lean.Meta.mkConstWithFreshMVarLevels (privatePrefix ++
    `KnotHolonomy.ContractRevision20261117.SourceForward0306.DR02ActualEmptyCellReceiver.pullback_identity)

abbrev intoEmpty (q : ℕ) := restrictFilled x d n hn (W x d n hn raw ∅) q
abbrev outOfEmpty (q : ℕ) := returnFilled x d n hn raw q

theorem out_into (q : ℕ) (a : OmegaF x d n hn q) :
    outOfEmpty x d n hn raw q (intoEmpty x d n hn raw q a) = a := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  unfold outOfEmpty intoEmpty returnFilled restrictFilled
  rw [←LinearMap.comp_apply, nativeSmoothPullback_comp,
    frozenPullbackIdentity _ _ (by funext p; rfl), LinearMap.id_apply]

theorem into_out (q : ℕ) (a : localForms x d n hn (W x d n hn raw ∅) q) :
    intoEmpty x d n hn raw q (outOfEmpty x d n hn raw q a) = a := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  unfold outOfEmpty intoEmpty returnFilled restrictFilled
  rw [←LinearMap.comp_apply, nativeSmoothPullback_comp,
    frozenPullbackIdentity _ _ (by funext p; apply Subtype.ext; rfl), LinearMap.id_apply]

def emptyEquiv (q : ℕ) : OmegaF x d n hn q ≃ₗ[ℂ]
    localForms x d n hn (W x d n hn raw ∅) q :=
  LinearEquiv.ofLinear (intoEmpty x d n hn raw q) (outOfEmpty x d n hn raw q)
    (by apply LinearMap.ext; intro a; exact into_out x d n hn raw q a)
    (by apply LinearMap.ext; intro a; exact out_into x d n hn raw q a)

theorem intoEmpty_chain (q : ℕ) (a : OmegaF x d n hn q) :
    localD x d n hn (W x d n hn raw ∅) q (intoEmpty x d n hn raw q a) =
      intoEmpty x d n hn raw (q+1) (dFilled x d n hn q a) :=
  LinearMap.congr_fun (restrictFilled_chain x d n hn (W x d n hn raw ∅) q) a

theorem outOfEmpty_chain (q : ℕ) (a : localForms x d n hn (W x d n hn raw ∅) q) :
    outOfEmpty x d n hn raw (q+1) (localD x d n hn (W x d n hn raw ∅) q a) =
      dFilled x d n hn q (outOfEmpty x d n hn raw q a) := by
  apply (emptyEquiv x d n hn raw (q+1)).injective
  change intoEmpty x d n hn raw (q+1) (outOfEmpty x d n hn raw (q+1) _) =
    intoEmpty x d n hn raw (q+1) (dFilled x d n hn q (outOfEmpty x d n hn raw q a))
  rw [into_out, ←intoEmpty_chain, into_out]

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P029Absolute
