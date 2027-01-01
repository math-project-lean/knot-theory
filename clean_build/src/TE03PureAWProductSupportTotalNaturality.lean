import TE03PureAWProductSupportTotalPush

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open CategoryTheory
open scoped DirectSum

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE03.PureAW
open KnotHolonomy.Geometry.SurfaceHomology
open KnotHolonomy.Topology.SingularLoopClass

/-- Actual total AW commutes with the original rational singular
pushforwards along the literal topological product map. -/
theorem awTotalMap_naturality {X X' Y Y' : TopCat.{0}}
    (f : X ⟶ X') (g : Y ⟶ Y') (n : ℕ) :
    (originalChainPush (actualProductMap f g)).f n ≫ awTotalMap X' Y' n =
      awTotalMap X Y n ≫ originalTotalTensorPush f g n := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  apply DFinsupp.ext
  intro c
  change awTotalComponent X' Y' n c
      (awTotalMap X' Y' n ((originalChainPush (actualProductMap f g)).f n z)) =
    awTotalComponent X' Y' n c (originalTotalTensorPush f g n (awTotalMap X Y n z))
  rw [originalTotalTensorPush_component]
  rcases c with ⟨⟨p,q⟩, hc⟩
  change p+q=n at hc
  subst n
  rw [awTotalMap_component_canonical X' Y' p q, awTotalMap_component_canonical X Y p q]
  exact congrArg
    (fun k : (chainComplexQ (actualProduct X Y)).X (p+q) ⟶ awTarget X' Y' p q => k z)
    (actualAWBidegree_naturality f g p q)

end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE03.PureAW
