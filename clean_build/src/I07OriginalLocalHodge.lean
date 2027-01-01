import I07OriginalFullCoverHodge
import I07OriginalLocalAtlas

/-! The Hodge producer on the literal original local uniformizer. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open scoped ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.I07OriginalLocalHodge
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.ContractRevision20261020.NativeNormalCoverHodge

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (s : Completion.Surface disk)

def hodge (hS : S.GeometryConditions) :
    NativeHodgeTwoData (I07OriginalLocalAtlas.atlas S s) (fun _ => AdjointModel) where
  star _ := I07OriginalFullCoverHodge.star S s AdjointModel
  smooth _ := I07OriginalFullCoverHodge.star_smooth S s AdjointModel hS
  involution _ := I07OriginalFullCoverHodge.star_involution S s AdjointModel

theorem star_coefficients (hS : S.GeometryConditions)
    (i : (I07OriginalLocalAtlas.atlas S s).Chart) (z : Model 4)
    (T : NativeAlternating 4 2 AdjointModel) (k : Fin 6) :
    I07OriginalFullCoverHodge.coefficients AdjointModel ((hodge S s hS).star i z T) k =
      ∑ l : Fin 6, actualNormalCoverHodgeCoefficient S s z k l •
        I07OriginalFullCoverHodge.coefficients AdjointModel T l :=
  congrFun (I07OriginalFullCoverHodge.coefficients_star S s AdjointModel z T) k

end KnotHolonomy.ContractRevision20261117.SourceForward0306.I07OriginalLocalHodge
