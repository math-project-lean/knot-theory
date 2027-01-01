import TE06OriginalProductPunctureSupport

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open CategoryTheory Limits

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE06
open TE03.PureAW TE04.UniversalProduct
open KnotHolonomy.Topology.SingularLoopClass

abbrev originalProductPunctureInclusion (X Y : TopCat.{0}) (x : X) (y : Y) :=
  originalSubspaceInclusion (actualProduct X Y) (puncture (actualProduct X Y) (x,y))

abbrev originalProductPunctureCokernel (X Y : TopCat.{0}) (x : X) (y : Y) :=
  cokernel (originalChainPush (originalProductPunctureInclusion X Y x y))

private theorem originalProductPunctureπ_kills_piece (X Y : TopCat.{0}) (x : X) (y : Y) (n : ℕ) :
    originalProductPieceSupport X Y (puncture X x) (puncture Y y) n ≤
      LinearMap.ker ((cokernel.π (originalChainPush (originalProductPunctureInclusion X Y x y))).f n).hom := by
  intro z hz
  have h := originalProductPieceSupport_le_productPuncture X Y x y n hz
  rcases h with ⟨u,rfl⟩
  apply LinearMap.mem_ker.mpr
  let j := originalChainPush (originalProductPunctureInclusion X Y x y)
  have he := congrArg (fun F : _ ⟶ originalProductPunctureCokernel X Y x y => F.f n u)
    (cokernel.condition j)
  exact he

def originalRelativeProduct_to_productPuncture (X Y : TopCat.{0}) (x : X) (y : Y) :
    originalRelativeProduct X Y (puncture X x) (puncture Y y) ⟶
      originalProductPunctureCokernel X Y x y where
  f n := ModuleCat.ofHom ((originalProductPieceSupport X Y (puncture X x) (puncture Y y) n).liftQ
    ((cokernel.π (originalChainPush (originalProductPunctureInclusion X Y x y))).f n).hom
    (originalProductPunctureπ_kills_piece X Y x y n))
  comm' i j _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    rintro ⟨z⟩
    let π := cokernel.π (originalChainPush (originalProductPunctureInclusion X Y x y))
    change (originalProductPunctureCokernel X Y x y).d i j (π.f i z) =
      π.f j ((chainComplexQ (actualProduct X Y)).d i j z)
    exact congrArg (fun F : (chainComplexQ (actualProduct X Y)).X i ⟶
      (originalProductPunctureCokernel X Y x y).X j => F z) (π.comm i j)

theorem originalRelativeProduct_to_productPuncture_π (X Y : TopCat.{0}) (x : X) (y : Y) :
    originalRelativeProductπ X Y (puncture X x) (puncture Y y) ≫
        originalRelativeProduct_to_productPuncture X Y x y =
      cokernel.π (originalChainPush (originalProductPunctureInclusion X Y x y)) := by
  apply HomologicalComplex.Hom.ext
  funext i
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  rfl

#print axioms originalRelativeProduct_to_productPuncture
#print axioms originalRelativeProduct_to_productPuncture_π

end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE06
