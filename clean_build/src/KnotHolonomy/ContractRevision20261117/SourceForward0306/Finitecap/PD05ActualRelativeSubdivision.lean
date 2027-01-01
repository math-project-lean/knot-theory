import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD05ActualSmallSupportPair
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD05NativePairLES
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory Limits TopCat
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD05
open DG01
variable {X : Type} [TopologicalSpace X]

theorem smallToFullSupportChains_quasiIso (K L : Set X) (hK : IsClosed K) (hL : IsClosed L) :
    QuasiIso (smallToFullSupportChains K L) := by
  apply nativePair_map_quasiIso
  · constructor
    intro n
    apply (quasiIsoAt_iff_isIso_homologyMap _ n).mpr
    change IsIso (HomologicalComplex.homologyMap
      (SSet.chainComplexMap (smallUnionDenominator K L).ι coeff) n)
    rw [←denominatorHomologyIso_hom K L hK hL n]
    infer_instance
  · let p := smallToFullIntersection K L
    change QuasiIso (QF.map (𝟙 (fullIntersectionPair K L).right))
    rw [QF.map_id]
    infer_instance

def actualRelativeSubdivisionIso (K L : Set X) (hK : IsClosed K) (hL : IsClosed L) (n : ℕ) :
    ((smallIntersectionPair K L).chainComplex coeff).homology n ≅ supportH n (K ∩ L) := by
  letI := smallToFullSupportChains_quasiIso K L hK hL
  exact asIso (HomologicalComplex.homologyMap (smallToFullSupportChains K L) n)

#print axioms smallToFullSupportChains_quasiIso
#print axioms actualRelativeSubdivisionIso
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD05
