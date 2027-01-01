import DG08961Joint
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory
open scoped ContDiff Topology Manifold unitInterval TensorProduct
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08961
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open KnotHolonomy.Geometry.SurfaceHomology
open KnotHolonomy.Topology.SingularLoopClass KnotHolonomy.Topology.SingularLoopNaturality
open SourceEndpointContracts SourceCapBranchedCarrier SourceActualCapInteriorModel SourceCapFilledChartedSpace
open SourceActualCapIntrinsicCollar DG08 DG08.NativeCut CurrentSphereGeometry CurrentSphereInterpolation CurrentSphereCycle
open CurrentCoefficients SC20Actual MP01Port MP01Physical
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (p : ℕ)
/-- Original positive oriented sphere generator, inclusion into SAME filled
cap, followed by the SAME physical H2 coefficient extension. -/
def smoothPhysicalClass (f : C(Sphere2,ActualCapInterior x d (p+1) (Nat.zero_lt_succ p))) :=
  (filledH2CoefficientExtension x d (p+1)).hom
    ((1:ℂ) ⊗ₜ[ℚ] (((sphereMembraneClass ≫
      HomologicalComplex.homologyMap (chainMap f) 2) ≫
      HomologicalComplex.homologyMap (chainMap (forgetActualInterior x d (p+1) (Nat.zero_lt_succ p))) 2).hom
        (ULift.up (1:ℚ))))
theorem smoothPhysicalClass_homotopy
    (f g : C(Sphere2,ActualCapInterior x d (p+1) (Nat.zero_lt_succ p)))
    (Q : f.Homotopy g) : smoothPhysicalClass x d p f = smoothPhysicalClass x d p g := by
  unfold smoothPhysicalClass
  rw [sphereMembraneClass_eq_of_homotopy Q]
/-- Actual archived-formula sphere, not a freely chosen homologous map.
Finite native-chart smoothing fixes both original poles and preserves its
literal named physical adjacent membrane. -/
theorem original_archive_smooth_same_class
    (w : ℝ) (hw : 0<w) (h : w<capCollarWidth x d) (j : Fin (p+1)) (i : Fin 2) :
    letI := capFilledChartedSpace x d (p+1) (Nat.zero_lt_succ p)
    let f := currentArchiveFormulaSphere x d (p+1) (Nat.zero_lt_succ p) w hw h j i
    ∃ (g : C(Sphere2,ActualCapInterior x d (p+1) (Nat.zero_lt_succ p))) (Q : f.Homotopy g),
      ContMDiff (𝓡 2) (modelWithCornersEuclideanHalfSpace 4) ∞ (fun z => (g z).val) ∧
      IsCompact (range Q) ∧
      (∀ t : I, Q (t,Sphere2.north)=f Sphere2.north ∧ Q (t,Sphere2.south)=f Sphere2.south) ∧
      smoothPhysicalClass x d p g = actualAdjacentMembrane x d p j i := by
  letI := capFilledChartedSpace x d (p+1) (Nat.zero_lt_succ p)
  let f := currentArchiveFormulaSphere x d (p+1) (Nat.zero_lt_succ p) w hw h j i
  dsimp only
  obtain ⟨g,Q,hg,hcomp,hpole⟩ := actualSphere_finite_smooth_fix_poles x d (p+1) (Nat.zero_lt_succ p) f
  refine ⟨g,Q,hg,hcomp,hpole,?_⟩
  exact (smoothPhysicalClass_homotopy x d p f g Q).symm.trans
    (archiveComplexSphereValue_actual x d p w hw h j i)
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08961
