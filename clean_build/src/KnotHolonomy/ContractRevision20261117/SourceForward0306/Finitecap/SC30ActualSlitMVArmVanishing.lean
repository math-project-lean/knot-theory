import TauCeti.AlgebraicTopology.Singular.Contractible
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC30TrueSlitLiftToOriginFiber
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set Function Topology CategoryTheory
open scoped unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.Geometry KnotHolonomy.ContractRevision20261109
open KnotHolonomy.Geometry.SurfaceHomology
open KnotHolonomy.Topology.SingularLoopClass KnotHolonomy.Topology.SingularLoopNaturality
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapSlitContraction SourceActualCapCyclicCover SourceCapBranchedCarrier
open SourceActualCapIntrinsicCollar
open CurrentSphereGeometry CurrentSphereCycle CurrentFreeMembrane CurrentLoopCircle


open SourceActualCapInteriorModel SourceCapFilledChartedSpace GC01 CurrentCoefficients
open scoped ContDiff Manifold
open SourceActualCapRadialCurtain SourceCapBranchedTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
open AlgebraicTopology CategoryTheory.Limits
universe v u
variable {C : Type u} [Category.{v} C] [HasCoproducts.{0} C] [Abelian C]
/-- Not a sheet-kernel rank argument: this establishes an actual open arm vanishing
in the Mayer--Vietoris sequence of the same filled cap. -/
theorem trueSlitOpenHigherZero (R : C) (k : ℕ) (hk : k ≠ 0) :
    IsZero (((singularHomologyFunctor C k).obj R).obj (TopCat.of (slitOpenPart x d n))) := by
  let U := TopCat.of (slitUpstairs x d n)
  let D := TopCat.of (CurrentRadialOriginFiber x d n)
  let F := (singularHomologyFunctor C k).obj R
  let r : U ⟶ D := TopCat.ofHom (slitRetractToActualFiber x d n)
  let i : D ⟶ U := TopCat.ofHom (actualFiberInWholeSlit x d n)
  letI : DiscreteTopology (CurrentRadialOriginFiber x d n) :=
    (capCyclicCoverProjection_isCovering x d n _).discreteTopology_fiber
  have zeroD : IsZero (F.obj D) := isZero_singularHomologyFunctor_of_totallyDisconnectedSpace C k R
    (TopCat.of (CurrentRadialOriginFiber x d n)) hk
  have h : F.map (𝟙 U) = F.map (r ≫ i) :=
    TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor
      (C := C) (X := U) (Y := U) (f := 𝟙 U) (g := r ≫ i) (trueSlitRetractionHomotopy x d n) R k
  have zeroU : IsZero (F.obj U) := by
    apply (IsZero.iff_id_eq_zero _).mpr
    rw [←F.map_id,h,F.map_comp,zeroD.eq_of_tgt (F.map r) 0,zero_comp]
  let e : slitUpstairs x d n ≃ₜ slitOpenPart x d n := (slitUpInFilled_openEmbedding x d n).isEmbedding.toHomeomorph
  exact zeroU.of_iso (F.mapIso (TopCat.isoOfHomeo (X:=U) (Y:=TopCat.of (slitOpenPart x d n)) e)).symm
#print axioms trueSlitOpenHigherZero
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08
