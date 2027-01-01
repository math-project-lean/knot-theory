import P040DG03DoubleOrientation

/-! Global Thom class on the tangent bundle of the actual auxiliary
double, using the same original AD08 normalized model class and the
orientation just derived from its original PD11 generators. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000
open Set Function Filter Bundle Manifold CategoryTheory
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG03
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open GC01 GC02 DG01 DG01.RationalCap

abbrev rawDoublePuncturedPair :=
  TopPair.ofSubset (X:=TopCat.of DoubleCoordinates) ({0}ᶜ)

def originalRawModelClass :
    (rawDoublePuncturedPair.singularCohomology AD08.R ℚ AD08.R 4) :=
  (TopPair.singularCohomologyMap tangentNormalSplit4.symm.complZeroPairIso.hom 4).hom
    (AD08.normalizedClass AD08.retainedCocycle)

def originalRawModelClassAtRank :
    (rawDoublePuncturedPair.singularCohomology AD08.R ℚ AD08.R
      (Module.finrank ℝ DoubleCoordinates)) := by
  simpa [DoubleCoordinates,Module.finrank_prod] using originalRawModelClass

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
local instance originalDoubleThomAtlas :
    ChartedSpace DoubleCoordinates (ActualAuxiliaryDouble x d n hn) :=
  (actualGC01Data x d n hn).atlas
local instance originalDoubleThomManifold :
    IsManifold DoubleModel ∞ (ActualAuxiliaryDouble x d n hn) :=
  originalDoubleManifold x d n hn
local instance originalDoubleThomCompact : CompactSpace (ActualAuxiliaryDouble x d n hn) :=
  actualAuxiliaryDouble_compact x d n hn

abbrev originalDoubleTangentPair :=
  TauCeti.thomPair DoubleCoordinates
    (TangentSpace DoubleModel : ActualAuxiliaryDouble x d n hn → Type)

/-- The global choice is exactly the existing compact oriented Thom
constructor applied to the original normalized model class. -/
def originalDoubleTangentClassAtRank :
    ((originalDoubleTangentPair x d n hn).singularCohomology AD08.R ℚ AD08.R
      (Module.finrank ℝ DoubleCoordinates)) :=
  SourceRationalCompactOrientedThom.compactOrientedClass
    (by norm_num [DoubleCoordinates,Module.finrank_prod])
    (originalDoubleSmoothOrientation x d n hn).toVectorBundleOrientation
    originalDoubleModelOrientation originalRawModelClassAtRank

def originalDoubleTangentClass :
    ((originalDoubleTangentPair x d n hn).singularCohomology AD08.R ℚ AD08.R 4) := by
  simpa [DoubleCoordinates,Module.finrank_prod] using originalDoubleTangentClassAtRank x d n hn

theorem originalDoubleTangentClass_fiber
    (p : ActualAuxiliaryDouble x d n hn) :
    (TopPair.singularCohomologyMap
      (TauCeti.fiberThomPairMap DoubleCoordinates (TangentSpace DoubleModel) p)
      (Module.finrank ℝ DoubleCoordinates)).hom (originalDoubleTangentClassAtRank x d n hn) =
    SourceOrientedFiberModel.orientedFiberClass
      (by norm_num [DoubleCoordinates,Module.finrank_prod])
      (originalDoubleSmoothOrientation x d n hn).toVectorBundleOrientation
      originalDoubleModelOrientation originalRawModelClassAtRank p :=
  SourceRationalCompactOrientedThom.compactOrientedClass_fiber _ _ _ _ p

theorem originalDoubleTangentClass_positive_coordinates
    (p : ActualAuxiliaryDouble x d n hn)
    (a : TangentSpace DoubleModel p ≃L[ℝ] DoubleCoordinates)
    (ha : Orientation.map (Fin 4) a.toLinearEquiv
      ((originalDoubleSmoothOrientation x d n hn).toVectorBundleOrientation p) =
      originalDoubleModelOrientation) :
    (TopPair.singularCohomologyMap
      (TauCeti.fiberThomPairMap DoubleCoordinates (TangentSpace DoubleModel) p)
      (Module.finrank ℝ DoubleCoordinates)).hom (originalDoubleTangentClassAtRank x d n hn) =
    (TopPair.singularCohomologyMap a.complZeroPairIso.hom
      (Module.finrank ℝ DoubleCoordinates)).hom originalRawModelClassAtRank :=
  SourceRationalCompactOrientedThom.compactOrientedClass_positive_coordinates _ _ _ _ p a ha

#print axioms originalRawModelClass
#print axioms originalDoubleTangentClass
#print axioms originalDoubleTangentClass_positive_coordinates
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG03
