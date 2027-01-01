import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01SeamRegionReadback
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01BoundaryCoordinateSmoothness
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
open Set Function Topology Filter
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceCapBranchedCarrier SourceActualCapInteriorModel

theorem collarProduct_inverse_native {M : Type*} [TopologicalSpace M]
    (B : Set M) (ε : ℝ) (γ : M × ℝ → M)
    (H : ↥(B ×ˢ Set.Ico 0 ε) ≃ₜ ↥(range (fun z : ↥(B ×ˢ Set.Ico 0 ε) => γ z.val)))
    (y : range (fun z : ↥(B ×ˢ Set.Ico 0 ε) => γ z.val)) :
    collarInverseMap B ε γ H y.val =
      (((collarProductHomeomorph B ε γ H).symm y).1.val,
        ((collarProductHomeomorph B ε γ H).symm y).2.val) := by
  classical
  simp only [collarInverseMap,dif_pos y.property]
  rfl

/-- On each original copy, the actual seam coordinates are the original
boundary chart applied to the SAME native collar inverse, with the actual
copy sign on time. This is a proved matching dictionary for mixed overlaps. -/
theorem actualSeam_nativeInverse_dictionary (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (ε : ℝ) (γ : CapFilledCarrier x d n × ℝ → CapFilledCarrier x d n)
    (H : ↥(actualBoundary x d n hn ×ˢ Set.Ico 0 ε) ≃ₜ
      ↥(range (fun z : ↥(actualBoundary x d n hn ×ˢ Set.Ico 0 ε) => γ z.val)))
    (hU : IsOpen (range (fun z : ↥(actualBoundary x d n hn ×ˢ Set.Ico 0 ε) => γ z.val)))
    (he : ∀ z, collarProductHomeomorph (actualBoundary x d n hn) ε γ H z ∈
      subsetBoundary (actualBoundary x d n hn)
        (range (fun z : ↥(actualBoundary x d n hn ×ˢ Set.Ico 0 ε) => γ z.val)) ↔
      z ∈ boundedHalfBoundary (actualBoundary x d n hn) ε)
    (p : actualBoundary x d n hn) (side : Bool)
    (y : range (fun z : ↥(actualBoundary x d n hn ×ˢ Set.Ico 0 ε) => γ z.val)) :
    letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
    let B := actualBoundary x d n hn
    let U := range (fun z : ↥(B ×ˢ Set.Ico 0 ε) => γ z.val)
    let C := collarDoubleEuclideanSeam B U ε hU (collarProductHomeomorph B ε γ H) he p
      (actualBoundaryPartialChart x d n hn p)
    inclusion B side y.val ∈ C.source →
      (collarInverseMap B ε γ H y.val).1 ∈ (chartAt (EuclideanHalfSpace 4) p.val).source ∧
      C (inclusion B side y.val) =
        (tangentialProjectCLM4 (extChartAt (modelWithCornersEuclideanHalfSpace 4) p.val
          (collarInverseMap B ε γ H y.val).1),signedNormal side (collarInverseMap B ε γ H y.val).2) := by
  letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  let B := actualBoundary x d n hn
  let U := range (fun z : ↥(B ×ˢ Set.Ico 0 ε) => γ z.val)
  let e := collarProductHomeomorph B ε γ H
  let z := e.symm y
  have hr := collarDoubleEuclideanSeam_region_copy B U ε hU e he p
    (actualBoundaryPartialChart x d n hn p) side y
  have hβ := collarProduct_inverse_native B ε γ H y
  have hb : (collarInverseMap B ε γ H y.val).1 = z.1.val := congrArg Prod.fst hβ
  have ht : (collarInverseMap B ε γ H y.val).2 = z.2.val := congrArg Prod.snd hβ
  dsimp only
  intro hw
  have hz : z.1 ∈ (actualBoundaryPartialChart x d n hn p).source := hr.1.mp hw
  constructor
  · rw [hb]
    exact hz
  · rw [hr.2,hb,ht]
    apply Prod.ext
    · funext i
      exact actualBoundaryPartialChart_forward x d n hn p z.1 hz i
    · rfl

#print axioms collarProduct_inverse_native
#print axioms actualSeam_nativeInverse_dictionary
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
