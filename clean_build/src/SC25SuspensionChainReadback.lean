import SC25ThreeSuspension

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
open CategoryTheory CategoryTheory.Limits DifferentialGeometry.Topology
open scoped Simplicial BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25

theorem integralSimplexChain_sigmaMap {X Y : TopCat.{0}} (p q : ℕ)
    (h : (TopCat.toSSet.obj X) _⦋p⦌ → (TopCat.toSSet.obj Y) _⦋q⦌)
    (s : (TopCat.toSSet.obj X) _⦋p⦌) :
    ((sigmaConst.obj integralSingularCoefficients).map (TypeCat.ofHom h)).hom
      (integralSimplexChain p s) = integralSimplexChain q (h s) := by
  change (Sigma.ι (fun _ : (TopCat.toSSet.obj X) _⦋p⦌ => integralSingularCoefficients) s ≫
    (sigmaConst.obj integralSingularCoefficients).map (TypeCat.ofHom h)).hom
      (ULift.up (1 : ℤ)) = _
  simp only [sigmaConst,Sigma.ι_comp_map',Category.id_comp]
  rfl

/-- The literal negative alternating staircase convention of the original
singular chain homotopy, evaluated on the original integral generator. -/
theorem integralHomotopy_simplex {X Y : TopCat.{0}} {f g : X ⟶ Y}
    (H : TopCat.Homotopy f g) (k : ℕ) (s : integralSingularSimplex k X) :
    ((H.singularChainComplexFunctorObjMap integralSingularCoefficients).hom k (k+1)).hom
      (integralSimplexChain k s) =
        -∑ i : Fin (k+1), (-1 : ℤ)^i.val • integralSimplexChain (k+1)
          (H.toSSet.toSimplicialObjectHomotopy.h i s) := by
  change ((H.toSSet.toSimplicialObjectHomotopy.sSetChainComplexMap
    integralSingularCoefficients).hom k (k+1)).hom (integralSimplexChain k s) = _
  rw [P013Admissible.chainHomotopy_hom_succ]
  simp only [ModuleCat.hom_neg,LinearMap.neg_apply,ModuleCat.hom_sum,LinearMap.sum_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  change (-1 : ℤ)^i.val •
    ((sigmaConst.obj integralSingularCoefficients).map
      (H.toSSet.toSimplicialObjectHomotopy.h i)).hom (integralSimplexChain k s) = _
  exact congrArg (fun z => (-1 : ℤ)^i.val • z)
    (integralSimplexChain_sigmaMap k (k+1)
      (fun t => H.toSSet.toSimplicialObjectHomotopy.h i t) s)

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25
