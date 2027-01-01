import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualCollarChoice
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01DoubleSeamChartSource
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
open Set Function Topology Filter
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceCapBranchedCarrier SourceActualCapInteriorModel

def actualCollarRegion (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n) :
    Set (CapFilledCarrier x d n) :=
  range (fun z : ↥(actualBoundary x d n hn ×ˢ Set.Ico 0 (actualNativeCollarData x d n hn).time) =>
    (actualNativeCollarData x d n hn).flow z.val)

def actualChosenCollarProduct (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n) :
    BoundedHalfProduct (actualBoundary x d n hn) (actualNativeCollarData x d n hn).time ≃ₜ
      actualCollarRegion x d n hn :=
  collarProductHomeomorph (actualBoundary x d n hn) (actualNativeCollarData x d n hn).time
    (actualNativeCollarData x d n hn).flow (actualNativeCollarData x d n hn).homeomorph

theorem actualChosenCollarProduct_boundary (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (z : BoundedHalfProduct (actualBoundary x d n hn) (actualNativeCollarData x d n hn).time) :
    actualChosenCollarProduct x d n hn z ∈
      subsetBoundary (actualBoundary x d n hn) (actualCollarRegion x d n hn) ↔
        z ∈ boundedHalfBoundary (actualBoundary x d n hn) (actualNativeCollarData x d n hn).time :=
  collarProductHomeomorph_boundary (actualBoundary x d n hn) _ _ _
    (actualNativeCollarData x d n hn).readback (actualNativeCollarData x d n hn).initial
    (actualBoundaryDefiningCandidate x d n hn)
    (actualBoundaryDefiningCandidate_zero x d n hn) (actualNativeCollarData x d n hn).clock z

/-- Canonical signed seam chart family uses ONE produced collar, with its
proved forward/inverse smoothness retained in actualNativeCollarData. -/
def actualDoubleSeamChart (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (p : actualBoundary x d n hn) :
    OpenPartialHomeomorph (ActualAuxiliaryDouble x d n hn) ((Fin 3 → ℝ) × ℝ) :=
  collarDoubleEuclideanSeam (actualBoundary x d n hn) (actualCollarRegion x d n hn)
    (actualNativeCollarData x d n hn).time (actualNativeCollarData x d n hn).image_open
    (actualChosenCollarProduct x d n hn) (actualChosenCollarProduct_boundary x d n hn) p
    (actualBoundaryPartialChart x d n hn p)

theorem actualDoubleSeamChart_copy (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (p b : actualBoundary x d n hn) (side : Bool) (t : ℝ)
    (ht : t ∈ Set.Ico 0 (actualNativeCollarData x d n hn).time) :
    (inclusion (actualBoundary x d n hn) side ((actualNativeCollarData x d n hn).flow (b.val,t)) ∈
        (actualDoubleSeamChart x d n hn p).source ↔
      b ∈ (actualBoundaryPartialChart x d n hn p).source) ∧
    actualDoubleSeamChart x d n hn p
      (inclusion (actualBoundary x d n hn) side ((actualNativeCollarData x d n hn).flow (b.val,t))) =
      (actualBoundaryPartialChart x d n hn p b,signedNormal side t) := by
  let D := actualNativeCollarData x d n hn
  let B := actualBoundary x d n hn
  let U := actualCollarRegion x d n hn
  let e := actualChosenCollarProduct x d n hn
  let he := actualChosenCollarProduct_boundary x d n hn
  let z : BoundedHalfProduct B D.time := (b,⟨t,ht⟩)
  have hw : (collarDoubleHomeomorph B U D.time D.image_open e he
      (inclusion (boundedHalfBoundary B D.time) side z)).val =
        inclusion B side (D.flow (b.val,t)) := by
    refine (collarDoubleHomeomorph_copy B U D.time D.image_open e he side z).trans ?_
    exact congrArg (inclusion B side)
      (collarProductHomeomorph_readback B D.time D.flow D.homeomorph D.readback z)
  rw [← hw]
  exact ⟨collarDoubleEuclideanSeam_source_copy B U D.time D.image_open e he p
      (actualBoundaryPartialChart x d n hn p) side z,
    collarDoubleEuclideanSeam_readback B U D.time D.image_open e he p
      (actualBoundaryPartialChart x d n hn p) side z⟩

theorem actualDoubleSeamChart_center (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (p : actualBoundary x d n hn) (side : Bool) :
    inclusion (actualBoundary x d n hn) side p.val ∈ (actualDoubleSeamChart x d n hn p).source := by
  have h := (actualDoubleSeamChart_copy x d n hn p p side 0
    ⟨le_rfl,(actualNativeCollarData x d n hn).time_pos⟩).1.mpr
      (actualBoundaryPartialChart_center x d n hn p)
  rwa [(actualNativeCollarData x d n hn).initial p.val p.property] at h

#print axioms actualDoubleSeamChart
#print axioms actualDoubleSeamChart_copy
#print axioms actualDoubleSeamChart_center
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
