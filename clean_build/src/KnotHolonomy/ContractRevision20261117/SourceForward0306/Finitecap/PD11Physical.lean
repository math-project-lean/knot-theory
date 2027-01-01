import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD11
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open DG01 DG01.RationalCap

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

theorem originalPhysicalInput : PD06.PhysicalCapAndDouble x d n hn :=
  PD06.actual.{0}.capAndClosedDouble x d n hn

/-- All choices are consecutive witnesses of the single retained PD06
physical package. In particular the class is not chosen independently of
the native charts, their signed calibrations, or the outward cap readback. -/
def originalPhysicalGenerators := Classical.choose (originalPhysicalInput x d n hn)
def originalPhysicalGenerators_spec := Classical.choose_spec (originalPhysicalInput x d n hn)
def originalPhysicalOrientation := Classical.choose (originalPhysicalGenerators_spec x d n hn)
def originalPhysicalOrientation_spec := Classical.choose_spec (originalPhysicalGenerators_spec x d n hn)
def originalPhysicalChartIndex := Classical.choose (originalPhysicalOrientation_spec x d n hn)
def originalPhysicalChartIndex_spec := Classical.choose_spec (originalPhysicalOrientation_spec x d n hn)
def originalPhysicalChartCenters := Classical.choose (originalPhysicalChartIndex_spec x d n hn)
def originalPhysicalChartCenters_spec := Classical.choose_spec (originalPhysicalChartIndex_spec x d n hn)

def originalDoubleFundamentalClass :
    (awQChains (doubleTop x d n hn)).homology 4 :=
  Classical.choose (originalPhysicalChartCenters_spec x d n hn)

/-- Includes the original positive point/cube readback, cofinal signed
hulls, and outward boundary comparison for this very same double class. -/
def originalDoubleFundamentalClass_spec :=
  Classical.choose_spec (originalPhysicalChartCenters_spec x d n hn)

/-- The physical cap class is the original first-copy/collar excision of
the actual PD06 double class, with its original orientation. -/
def originalRelativeFundamentalClass :
    (relQ (actualCapPair x d n hn)).homology 4 :=
  (originalFirstCopyHomologyIso x d n hn 4).inv.hom
    ((HomologicalComplex.homologyMap
      (forgetChain (actualDoublePair x d n hn)) 4).hom
        (originalDoubleFundamentalClass x d n hn))

def originalPhysicalCap
    (A : (dualQ (actualCapPair x d n hn)).homology 2) :
    (awQChains (capTop x d n)).homology 2 :=
  capH24 (actualCapPair x d n hn) A (originalRelativeFundamentalClass x d n hn)

theorem originalPhysicalCap_class
    (A : (dualQ (actualCapPair x d n hn)).homology 2) :
    originalPhysicalCap x d n hn A =
      capH24 (actualCapPair x d n hn) A (originalRelativeFundamentalClass x d n hn) := rfl

theorem originalPhysicalCap_firstCopy
    (A : (dualQ (actualDoublePair x d n hn)).homology 2) :
    Absolute.capH24 (doubleTop x d n hn)
      ((HomologicalComplex.homologyMap (forgetQ (actualDoublePair x d n hn)) 2).hom A)
      (originalDoubleFundamentalClass x d n hn) =
    (HomologicalComplex.homologyMap (firstCopyChain x d n hn) 2).hom
      (originalPhysicalCap x d n hn
        ((HomologicalComplex.homologyMap
          (relCochainMap (actualFirstCopyPair x d n hn)) 2).hom A)) :=
  original_double_abs_cap_excised x d n hn A (originalDoubleFundamentalClass x d n hn)

#print axioms originalDoubleFundamentalClass
#print axioms originalDoubleFundamentalClass_spec
#print axioms originalPhysicalCap_firstCopy

end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD11
