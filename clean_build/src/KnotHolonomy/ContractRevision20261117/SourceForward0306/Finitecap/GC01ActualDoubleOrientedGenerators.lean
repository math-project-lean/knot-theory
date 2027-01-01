import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualDoubleRawCalibration
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
open Set Function Topology Filter
open scoped ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceCapBranchedCarrier SourceActualCapInteriorModel

/-- Mixed seam to original-interior transition uses the actual native collar
forward map and a fixed copy's signed time. The original boundary inverse,
all overlap domains and the exact resulting native map are matched here. -/






def ActualDoubleGenerator (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n) :=
  (Bool × CapFilledCarrier x d n) ⊕ actualBoundary x d n hn

def actualDoubleGeneratorChart (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (U : Set (CapFilledCarrier x d n)) (ε : ℝ) (hU : IsOpen U)
    (e : BoundedHalfProduct (actualBoundary x d n hn) ε ≃ₜ U)
    (he : ∀ z, e z ∈ subsetBoundary (actualBoundary x d n hn) U ↔
      z ∈ boundedHalfBoundary (actualBoundary x d n hn) ε) :
    ActualDoubleGenerator x d n hn →
      OpenPartialHomeomorph (ActualAuxiliaryDouble x d n hn) ((Fin 3 → ℝ) × ℝ) :=
  Sum.elim (fun q => actualDoubleInteriorChart x d n hn q.1 q.2)
    (fun p => collarDoubleEuclideanSeam (actualBoundary x d n hn) U ε hU e he p
      (actualBoundaryPartialChart x d n hn p))

def actualDoubleGeneratorCalibration (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n) :
    ActualDoubleGenerator x d n hn → ((Fin 3 → ℝ) × ℝ) → ℝ :=
  Sum.elim (fun q => actualDoubleRawInteriorCalibration x d n q.1 q.2)
    (fun p => actualSeamCoordinateCalibration x d n hn p)

theorem actualDoubleGeneratorCalibration_sq (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (i : ActualDoubleGenerator x d n hn) (u : (Fin 3 → ℝ) × ℝ) :
    actualDoubleGeneratorCalibration x d n hn i u ^ 2 = 1 := by
  cases i with
  | inl q => exact actualDoubleRawInteriorCalibration_sq x d n q.1 q.2 u
  | inr p => exact actualSeamCoordinateCalibration_sq x d n hn p u

theorem actualDoubleGeneratorChart_range (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (U : Set (CapFilledCarrier x d n)) (ε : ℝ) (hU : IsOpen U)
    (e : BoundedHalfProduct (actualBoundary x d n hn) ε ≃ₜ U)
    (he : ∀ z, e z ∈ subsetBoundary (actualBoundary x d n hn) U ↔
      z ∈ boundedHalfBoundary (actualBoundary x d n hn) ε) :
    range (actualDoubleGeneratorChart x d n hn U ε hU e he) =
      doubleAtlasFromSeam x d n hn (fun p => collarDoubleEuclideanSeam
        (actualBoundary x d n hn) U ε hU e he p (actualBoundaryPartialChart x d n hn p)) := by
  ext c
  constructor
  · rintro ⟨i,rfl⟩
    cases i with
    | inl q => exact Or.inr ⟨q,rfl⟩
    | inr p => exact Or.inl ⟨p,rfl⟩
  · intro hc
    rcases hc with ⟨p,rfl⟩ | ⟨q,rfl⟩
    · exact ⟨Sum.inr p,rfl⟩
    · exact ⟨Sum.inl q,rfl⟩

#print axioms actualDoubleGeneratorCalibration_sq
#print axioms actualDoubleGeneratorChart_range
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
