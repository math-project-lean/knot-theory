import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG08LiteralPositiveCyclePrism
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG08CurrentComplexPositiveSource
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Metric CategoryTheory
open scoped ContDiff Topology Manifold unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open KnotHolonomy.Geometry.SurfaceHomology
open KnotHolonomy.Topology.SingularLoopNaturality
open SourceEndpointContracts SourceCapBranchedCarrier SourceActualCapInteriorModel SourceCapFilledChartedSpace
open SourceActualCapIntrinsicCollar CurrentSphereGeometry CurrentSphereCycle GC01

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
variable (j : Fin n) (i : Fin 2)
variable (w : ℝ) (hw : 0 < w) (h : w < capCollarWidth x d)


open CurrentCoefficients KnotHolonomy.Topology.SingularLoopClass
open scoped TensorProduct
theorem physicalArchiveWidth_prism_positiveComplex :
    letI := capFilledChartedSpace x d n hn
    let IC := modelWithCornersEuclideanHalfSpace 4
    let W := actualGC01Data x d n hn
    let f := currentArchiveFormulaSphere x d n hn w hw h j i
    let A := forgetActualInterior x d n hn
    ∃ (k : C(Sphere2,ActualCapInterior x d n hn)) (P : f.Homotopy k),
      ContMDiff (𝓡 2) IC ∞ (fun q => (k q).val) ∧ IsCompact (range P) ∧
      (∀ t : I,P (t,Sphere2.north)=f Sphere2.north ∧ P (t,Sphere2.south)=f Sphere2.south) ∧
      (∀ z,W.firstCopy (P z).val ∉ range (inclusion (actualBoundary x d n hn) false)) ∧
      (let c := ((chainComplexQ Sphere2).iCycles 2).hom positiveRationalSphereCycle
       ((chainComplexQ (ActualCapInterior x d n hn)).d 3 2).hom (positiveSpherePrism P) =
         ((chainMap k).f 2).hom c - ((chainMap f).f 2).hom c) ∧
      (complexH 2).map (TopCat.ofHom (A.comp k)) (currentComplexSpherePositiveIso.hom (ULift.up (1:ℂ))) =
        currentFilledComplexMembrane x d n hn j i ∧
      (j.val=0 → (complexH 2).map (TopCat.ofHom (A.comp k)) currentComplexSpherePositive = 0) := by
  letI := capFilledChartedSpace x d n hn
  dsimp only
  obtain ⟨k,P,smoothK,comp,fix,avoid,rat,_⟩ := archiveWidthOrdered_smooth_relative_poles x d n hn j i w hw h
  refine ⟨k,P,smoothK,comp,fix,avoid,positiveSpherePrism_boundary P,?_⟩
  let A := forgetActualInterior x d n hn
  have cc : (complexH 2).map (TopCat.ofHom (A.comp k)) currentComplexSpherePositive =
      currentFilledComplexMembrane x d n hn j i := by
    unfold currentComplexSpherePositive currentFilledComplexMembrane
    rw [tensorSingular_naturality_on_classes]
    congr 1
    unfold currentFilledRationalMembrane
    have hh : TopCat.ofHom (A.comp k) = TopCat.ofHom k ≫ TopCat.ofHom A := rfl
    rw [hh,Functor.map_comp]
    exact congrArg (fun v => (1:ℂ) ⊗ₜ[ℚ] (rationalH 2).map (TopCat.ofHom A) v) rat
  refine ⟨?_,?_⟩
  · rw [currentComplexSpherePositiveIso_unit]; exact cc
  · intro hz
    have j0 : j = ⟨0,hn⟩ := Fin.ext hz
    exact cc.trans (j0 ▸ currentFilledComplexMembrane_zero x d n hn i)
#print axioms physicalArchiveWidth_prism_positiveComplex
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08
