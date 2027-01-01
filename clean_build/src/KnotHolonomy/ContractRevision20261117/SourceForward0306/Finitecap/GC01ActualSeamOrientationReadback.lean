import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualSeamPairSmooth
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


theorem compatibleSeamTransition_readback {Z B : Type*} [TopologicalSpace Z] [TopologicalSpace B]
    (P Q : OpenPartialHomeomorph Z (B × ℝ)) (hQP : Set.EqOn Q P P.source)
    (a b : OpenPartialHomeomorph B (Fin 3 → ℝ)) (u : (Fin 3 → ℝ) × ℝ)
    (hu : u ∈ ((P.trans (a.prod (Homeomorph.refl ℝ).toOpenPartialHomeomorph)).symm.trans
      (Q.trans (b.prod (Homeomorph.refl ℝ).toOpenPartialHomeomorph))).source) :
    u.1 ∈ (a.symm.trans b).source ∧
      (Q.trans (b.prod (Homeomorph.refl ℝ).toOpenPartialHomeomorph))
        ((P.trans (a.prod (Homeomorph.refl ℝ).toOpenPartialHomeomorph)).symm u) =
        (b (a.symm u.1),u.2) := by
  let A := a.prod (Homeomorph.refl ℝ).toOpenPartialHomeomorph
  let B' := b.prod (Homeomorph.refl ℝ).toOpenPartialHomeomorph
  have hpt : A.symm u ∈ P.target := hu.1.2
  have hcancel : Q (P.symm (A.symm u)) = A.symm u :=
    (hQP (P.map_target hpt)).trans (P.right_inv hpt)
  have hB : Q (P.symm (A.symm u)) ∈ B'.source := hu.2.2
  have hb : A.symm u ∈ B'.source := (congrArg (fun w => w ∈ B'.source) hcancel).mp hB
  refine ⟨⟨hu.1.1.1,hb.1⟩,?_⟩
  exact congrArg B' hcancel

/-- Literal signed seam transition for SAME original collar: actual original
boundary chart transition times unchanged signed normal, with exact source. -/
theorem actualOriginalSeamPair_readback (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (U : Set (CapFilledCarrier x d n)) (ε : ℝ) (hU : IsOpen U)
    (e : BoundedHalfProduct (actualBoundary x d n hn) ε ≃ₜ U)
    (he : ∀ z, e z ∈ subsetBoundary (actualBoundary x d n hn) U ↔
      z ∈ boundedHalfBoundary (actualBoundary x d n hn) ε)
    (p q : actualBoundary x d n hn) (u : (Fin 3 → ℝ) × ℝ) :
    let C := collarDoubleEuclideanSeam (actualBoundary x d n hn) U ε hU e he p
      (actualBoundaryPartialChart x d n hn p)
    let D := collarDoubleEuclideanSeam (actualBoundary x d n hn) U ε hU e he q
      (actualBoundaryPartialChart x d n hn q)
    u ∈ (C.symm.trans D).source →
      u.1 ∈ ((actualBoundaryPartialChart x d n hn p).symm.trans
        (actualBoundaryPartialChart x d n hn q)).source ∧
      D (C.symm u) = (actualBoundaryPartialChart x d n hn q
        ((actualBoundaryPartialChart x d n hn p).symm u.1),u.2) := by
  dsimp only
  intro hu
  exact compatibleSeamTransition_readback
    (collarDoublePartialSeam (actualBoundary x d n hn) U ε hU e he p)
    (collarDoublePartialSeam (actualBoundary x d n hn) U ε hU e he q)
    (collarDoublePartialSeam_eqOn (actualBoundary x d n hn) U ε hU e he p q)
    (actualBoundaryPartialChart x d n hn p) (actualBoundaryPartialChart x d n hn q) u hu

#print axioms compatibleSeamTransition_readback
#print axioms actualOriginalSeamPair_readback
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
