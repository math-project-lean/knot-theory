import P023LocalIntegrationOriginal
import P013ActualLocalToGlobal

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 8192
open Set Function CategoryTheory CategoryTheory.Limits Manifold
open scoped Simplicial ContDiff Manifold Topology

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P023LocalIntegration
open SC20Actual SC22 P013Actual
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)

abbrev originalTopPair (O : TopologicalSpace.Opens (SC01.Filled x d n)) : TopPair.{0} :=
  TopPair.ofSubset (X := TopCat.of O) (localFace x d n hn O)

abbrev originalOrdinaryPair (O : TopologicalSpace.Opens (SC01.Filled x d n)) : SSetPair.{0} :=
  TopPair.toSSetPair.obj (originalTopPair x d n hn O)

def originalIntoCapTopPair (O : TopologicalSpace.Opens (SC01.Filled x d n)) :
    originalTopPair x d n hn O ⟶ filledBoundaryPair x d n hn :=
  TopPair.ofSubsetMap (TopCat.ofHom (openIntoCap x d n O)) (fun _ hy => hy)

def originalIntoCapOrdinary (O : TopologicalSpace.Opens (SC01.Filled x d n)) :
    originalOrdinaryPair x d n hn O ⟶ TopPair.toSSetPair.obj (filledBoundaryPair x d n hn) :=
  TopPair.toSSetPair.map (originalIntoCapTopPair x d n hn O)

def originalIntoCap (O : TopologicalSpace.Opens (SC01.Filled x d n)) :
    originalPair x d n hn O ⟶ filledSmoothBoundaryPair x d n hn :=
  SSetPair.restrictMap (originalIntoCapOrdinary x d n hn O) (le_refl _)

def originalAdmissibleInclusion (O : TopologicalSpace.Opens (SC01.Filled x d n)) :
    originalPair x d n hn O ⟶ originalOrdinaryPair x d n hn O :=
  (originalOrdinaryPair x d n hn O).restrictι
    (P013Actual.localSmooth x d n hn (openIntoCap x d n O))

def originalRestrictionTopPair (U V : TopologicalSpace.Opens (SC01.Filled x d n))
    (h : V ≤ U) : originalTopPair x d n hn V ⟶ originalTopPair x d n hn U :=
  TopPair.ofSubsetMap
    (TopCat.ofHom ⟨P023Forms.inclusion x d n U V h, continuous_subtype_val.subtype_mk _⟩)
    (fun _ hy => hy)

def originalRestrictionOrdinary (U V : TopologicalSpace.Opens (SC01.Filled x d n))
    (h : V ≤ U) : originalOrdinaryPair x d n hn V ⟶ originalOrdinaryPair x d n hn U :=
  TopPair.toSSetPair.map (originalRestrictionTopPair x d n hn U V h)

theorem originalRestriction_preserves (U V : TopologicalSpace.Opens (SC01.Filled x d n))
    (h : V ≤ U) :
    P013Actual.localSmooth x d n hn (openIntoCap x d n V) ≤
      (P013Actual.localSmooth x d n hn (openIntoCap x d n U)).preimage
        (originalRestrictionOrdinary x d n hn U V h).right := by
  intro k s hs
  exact hs

def originalRestriction (U V : TopologicalSpace.Opens (SC01.Filled x d n))
    (h : V ≤ U) : originalPair x d n hn V ⟶ originalPair x d n hn U :=
  SSetPair.restrictMap (originalRestrictionOrdinary x d n hn U V h)
    (originalRestriction_preserves x d n hn U V h)

theorem originalRestriction_inclusion (U V : TopologicalSpace.Opens (SC01.Filled x d n))
    (h : V ≤ U) :
    originalRestriction x d n hn U V h ≫ originalAdmissibleInclusion x d n hn U =
      originalAdmissibleInclusion x d n hn V ≫ originalRestrictionOrdinary x d n hn U V h :=
  SSetPair.restrictMap_comp_restrictι _ _

theorem originalIntoCap_inclusion (O : TopologicalSpace.Opens (SC01.Filled x d n)) :
    originalIntoCap x d n hn O ≫ filledSmoothBoundaryInclusion x d n hn =
      originalAdmissibleInclusion x d n hn O ≫ originalIntoCapOrdinary x d n hn O :=
  SSetPair.restrictMap_comp_restrictι _ _

theorem originalRestriction_quotient (U V : TopologicalSpace.Opens (SC01.Filled x d n))
    (h : V ≤ U) :
    SSet.chainComplexMap (originalRestriction x d n hn U V h).right rationalCoeff ≫
      (originalPair x d n hn U).chainComplexπ rationalCoeff =
      (originalPair x d n hn V).chainComplexπ rationalCoeff ≫
        SSetPair.chainComplexMap (originalRestriction x d n hn U V h) rationalCoeff :=
  SSetPair.chainComplexπ_naturality rationalCoeff _

theorem originalIntoCap_quotient (O : TopologicalSpace.Opens (SC01.Filled x d n)) :
    SSet.chainComplexMap (originalIntoCap x d n hn O).right rationalCoeff ≫
      (filledSmoothBoundaryPair x d n hn).chainComplexπ rationalCoeff =
      (originalPair x d n hn O).chainComplexπ rationalCoeff ≫
        SSetPair.chainComplexMap (originalIntoCap x d n hn O) rationalCoeff :=
  SSetPair.chainComplexπ_naturality rationalCoeff _

theorem originalComparison_quotient (O : TopologicalSpace.Opens (SC01.Filled x d n)) :
    SSet.chainComplexMap (originalAdmissibleInclusion x d n hn O).right rationalCoeff ≫
      (originalOrdinaryPair x d n hn O).chainComplexπ rationalCoeff =
      (originalPair x d n hn O).chainComplexπ rationalCoeff ≫
        SSetPair.chainComplexMap (originalAdmissibleInclusion x d n hn O) rationalCoeff :=
  SSetPair.chainComplexπ_naturality rationalCoeff _

theorem originalRestriction_comparison (U V : TopologicalSpace.Opens (SC01.Filled x d n))
    (h : V ≤ U) :
    SSetPair.chainComplexMap (originalRestriction x d n hn U V h) rationalCoeff ≫
      SSetPair.chainComplexMap (originalAdmissibleInclusion x d n hn U) rationalCoeff =
      SSetPair.chainComplexMap (originalAdmissibleInclusion x d n hn V) rationalCoeff ≫
        SSetPair.chainComplexMap (originalRestrictionOrdinary x d n hn U V h) rationalCoeff := by
  change ((SSetPair.chainComplexFunctor (ModuleCat ℚ)).obj rationalCoeff).map _ ≫
      ((SSetPair.chainComplexFunctor (ModuleCat ℚ)).obj rationalCoeff).map _ =
    ((SSetPair.chainComplexFunctor (ModuleCat ℚ)).obj rationalCoeff).map _ ≫
      ((SSetPair.chainComplexFunctor (ModuleCat ℚ)).obj rationalCoeff).map _
  rw [← Functor.map_comp,originalRestriction_inclusion,Functor.map_comp]

theorem originalIntoCap_comparison (O : TopologicalSpace.Opens (SC01.Filled x d n)) :
    SSetPair.chainComplexMap (originalIntoCap x d n hn O) rationalCoeff ≫
      (SC20.actual.carrier x d n hn).relativeComparison =
      SSetPair.chainComplexMap (originalAdmissibleInclusion x d n hn O) rationalCoeff ≫
        SSetPair.chainComplexMap (originalIntoCapOrdinary x d n hn O) rationalCoeff := by
  change ((SSetPair.chainComplexFunctor (ModuleCat ℚ)).obj rationalCoeff).map _ ≫
      ((SSetPair.chainComplexFunctor (ModuleCat ℚ)).obj rationalCoeff).map _ =
    ((SSetPair.chainComplexFunctor (ModuleCat ℚ)).obj rationalCoeff).map _ ≫
      ((SSetPair.chainComplexFunctor (ModuleCat ℚ)).obj rationalCoeff).map _
  rw [← Functor.map_comp,originalIntoCap_inclusion,Functor.map_comp]

#print axioms originalRestriction_comparison
#print axioms originalIntoCap_comparison
#print axioms originalRestriction_quotient
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P023LocalIntegration
