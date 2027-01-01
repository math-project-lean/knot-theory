import SC24MiddleComparison
import SC25TopEvaluation

universe uRaw36

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC24
open SC20Actual SC22
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)

theorem first_wedge_cup_on_cycle22 (a : SC01.Erel x d n hn 2)
    (b : SC01.OmegaF x d n hn 2)
    (ha : SC01.dFilled x d n hn 2 a.val = 0) (hb : SC01.dFilled x d n hn 2 b = 0)
    (c : ((filledSmoothBoundaryPair x d n hn).chainComplex rationalCoeff).X 4)
    (hc : (((filledSmoothBoundaryPair x d n hn).chainComplex rationalCoeff).d 4 3).hom c = 0) :
    (relativeIntegration x d n hn 4
      (SC25.topRelative x d n hn (SC10.originalFilledFirstProduct x d n hn (2:Fin 5) a.val b))).hom c =
        (firstIntegrationCup x d n hn 2 2 a b).hom c := by
  have h := ConcreteCategory.congr_hom (first_wedge_cup_coboundary22 x d n hn a b ha hb) c
  change (firstPrismCochain x d n hn (2:Fin 5) a b).hom
      ((((filledSmoothBoundaryPair x d n hn).chainComplex rationalCoeff).d 4 3).hom c) =
        _ - _ at h
  rw [hc,map_zero] at h
  exact sub_eq_zero.mp h.symm

theorem first_wedge_cup_same_fundamental
    (raw : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{uRaw36} d.disk n x.omega)
    (a : SC01.Erel x d n hn 2) (b : SC01.OmegaF x d n hn 2)
    (ha : SC01.dFilled x d n hn 2 a.val = 0) (hb : SC01.dFilled x d n hn 2 b = 0) :
    SC25.topEvaluation x d n hn raw
      (SC25.topRelative x d n hn (SC10.originalFilledFirstProduct x d n hn (2:Fin 5) a.val b)) =
        (firstIntegrationCup x d n hn 2 2 a b).hom (SC25.admissibleFundamentalChain x d n hn raw) :=
  first_wedge_cup_on_cycle22 x d n hn a b ha hb
    (SC25.admissibleFundamentalChain x d n hn raw)
    (SC25.admissibleFundamentalChain_closed x d n hn raw)

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC24
