import P032TE05CrossProduct
import P032TE05SingularQuotient
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.TE04OriginalLateInput

/-! Full TE05 on the same original Raw surface. Finiteness is obtained
from TE02; the actual AW/shuffle maps and late topology conditions are kept. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000
set_option backward.isDefEq.respectTransparency false
open CategoryTheory
open scoped TensorProduct
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109.SourceEndpointContracts

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE05
open TE03.PureAW TE03.OriginalSurface
open TE04.CohomologyReceiver
open KnotHolonomy.Topology.SingularLoopClass

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega)
local notation "Σ₀" => SigmaTop x d n S
local notation "C₀" => chainComplexQ Σ₀
local notation "P₀" => SurfaceProduct x d n S

theorem actualCohomology_finite (q : ℕ) :
    FiniteDimensional ℚ (originalCohomology C₀ q) := by
  letI : FiniteDimensional ℚ (chainProjectionImage Σ₀ q) := surface_projection_finite x d n S q
  exact FiniteDimensional.of_surjective
    (originalProjectionRationalDual C₀ q).symm.toLinearMap
    (originalProjectionRationalDual C₀ q).symm.surjective

/-- The complete original degree-two cross-product isomorphism on the
same Raw, with all three summands and no extra Kunneth hypothesis. -/
def actualFullTwoCrossProduct :
    originalTwoCohomologySummands Σ₀ Σ₀ ≃ₗ[ℚ]
      OriginalCohomologyTwo (SurfaceChains x d n S) := by
  letI : ∀ q, FiniteDimensional ℚ ((C₀).homology q) := surface_chainHomology_finite x d n S
  exact originalFullTwoCrossProduct Σ₀ Σ₀

theorem actualProductCohomologyTwo_finite :
    FiniteDimensional ℚ (OriginalCohomologyTwo (SurfaceChains x d n S)) := by
  letI : ∀ q, FiniteDimensional ℚ (originalCohomology C₀ q) := actualCohomology_finite x d n S
  exact FiniteDimensional.of_surjective (actualFullTwoCrossProduct x d n S).toLinearMap
    (actualFullTwoCrossProduct x d n S).surjective

abbrev actualOrdinaryCohomology (Y : TopCat.{0}) (q : ℕ) :=
  TopCat.singularCohomology DG01.coeff ℚ DG01.coeff Y q

abbrev actualOrdinaryTwoSummands :=
  (actualOrdinaryCohomology Σ₀ 2 ⊗[ℚ] actualOrdinaryCohomology Σ₀ 0) ×
    ((actualOrdinaryCohomology Σ₀ 1 ⊗[ℚ] actualOrdinaryCohomology Σ₀ 1) ×
      (actualOrdinaryCohomology Σ₀ 0 ⊗[ℚ] actualOrdinaryCohomology Σ₀ 2))

def actualOrdinaryTwoSummandsEquiv :
    actualOrdinaryTwoSummands x d n S ≃ₗ[ℚ] originalTwoCohomologySummands Σ₀ Σ₀ :=
  (TensorProduct.congr (singularCohomologyQuotientEquiv Σ₀ 2)
    (singularCohomologyQuotientEquiv Σ₀ 0)).prodCongr
      ((TensorProduct.congr (singularCohomologyQuotientEquiv Σ₀ 1)
        (singularCohomologyQuotientEquiv Σ₀ 1)).prodCongr
          (TensorProduct.congr (singularCohomologyQuotientEquiv Σ₀ 0)
            (singularCohomologyQuotientEquiv Σ₀ 2)))

/-- The same isomorphism in the ordinary singular cohomology groups used
by the original PD and receiving diagonal calculation. -/
def actualOrdinaryTwoCrossProduct :
    actualOrdinaryTwoSummands x d n S ≃ₗ[ℚ] actualOrdinaryCohomology P₀ 2 :=
  (actualOrdinaryTwoSummandsEquiv x d n S).trans
    ((actualFullTwoCrossProduct x d n S).trans (singularCohomologyTwoEquiv P₀).symm)

theorem actualOrdinaryCohomology_finite (q : ℕ) :
    FiniteDimensional ℚ (actualOrdinaryCohomology Σ₀ q) := by
  letI := actualCohomology_finite x d n S q
  exact FiniteDimensional.of_surjective (singularCohomologyQuotientEquiv Σ₀ q).symm.toLinearMap
    (singularCohomologyQuotientEquiv Σ₀ q).symm.surjective

theorem actualOrdinaryProductTwo_finite :
    FiniteDimensional ℚ (actualOrdinaryCohomology P₀ 2) := by
  letI : FiniteDimensional ℚ (OriginalCohomologyTwo (chainComplexQ P₀)) :=
    actualProductCohomologyTwo_finite x d n S
  exact FiniteDimensional.of_surjective (singularCohomologyTwoEquiv P₀).symm.toLinearMap
    (singularCohomologyTwoEquiv P₀).symm.surjective

theorem actualFullTwoCrossProduct_bijective :
    Function.Bijective (actualFullTwoCrossProduct x d n S) :=
  (actualFullTwoCrossProduct x d n S).bijective

/-- A real invocation with the original late topology conditions and the
unchanged actual TE04 maps, now carrying the whole TE05 equivalence. -/
def actualLateFullCrossProduct (T : TopologyData d.disk) (hT : T.Conditions)
    (hn : 0 < n) (D7 : GG07Data x d n S hn) :=
  (TE04.actualTE05_original_late_input x d n S T hT hn D7,
    actualFullTwoCrossProduct x d n S)

theorem actualLateFullCrossProduct_original (T : TopologyData d.disk) (hT : T.Conditions)
    (hn : 0 < n) (D7 : GG07Data x d n S hn) :
    (actualLateFullCrossProduct x d n S T hT hn D7).2 = actualFullTwoCrossProduct x d n S := rfl

#print axioms actualFullTwoCrossProduct
#print axioms actualProductCohomologyTwo_finite
#print axioms actualOrdinaryTwoCrossProduct
#print axioms actualLateFullCrossProduct
end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE05
