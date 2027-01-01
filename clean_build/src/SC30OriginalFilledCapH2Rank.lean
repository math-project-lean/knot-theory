import SC30OriginalOverlapBandExhaustion
import SC30OriginalWholeVRetraction
import SC30OriginalSurfaceHigher
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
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
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) 
open KnotHolonomy.ContractRevision20261117.SourceForward0306 CategoryTheory.Limits AlgebraicTopology
open CurrentMVShortExact SC30OriginalWholeVRetraction
attribute [local instance] preservesBinaryBiproduct_of_preservesBiproduct
variable (p : ℕ)
private abbrev N := p+1
private abbrev hn := Nat.zero_lt_succ p
private abbrev U := slitOpenPart x d (N p)
private abbrev V := originalWholeV x d (N p)
private abbrev capH := (chainComplexQ (CapFilledCarrier x d (N p))).homology 2
private abbrev seq := originalMVSeq x d (N p)
private abbrev H := HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.down ℕ) 2
private abbrev E := currentSmallCoverChainShortExact (X := TopCat.of (CapFilledCarrier x d (N p))) (U x d p) (V x d p)
private abbrev K := LinearMap.ker (physicalSheetTotal x d p (Fin 2 → ℚ))
theorem originalWholeV_H2Zero : IsZero ((chainComplexQ (V x d p)).homology 2) := by
  let e := curtainFilledSurfaceEquiv x d (N p) (hn p)
  let f := SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom e.toFun)) rationalCoefficient 2
  letI : IsIso f := DG01.absoluteSupportEquiv e 2
  exact (Geometry.GP03.sc30_actual_original_surface_higher_zero x 2 (by decide)).of_iso (asIso f)
theorem originalFilledBoundaryInjective : Function.Injective (originalWholeCoverδ x d (N p)).hom := by
  let M := seq x d p
  have zu : IsZero (H.obj (chainComplexQ (U x d p))) := trueSlitOpenHigherZero x d (N p) rationalCoefficient 2 (by decide)
  have zv := originalWholeV_H2Zero x d p
  have zm : IsZero (M.X₂.homology 2) := by
    refine IsZero.of_iso ?_ (H.mapBiprod (chainComplexQ (U x d p)) (chainComplexQ (V x d p)))
    apply (IsZero.iff_id_eq_zero _).mpr
    apply biprod.hom_ext
    · exact zu.eq_of_tgt _ _
    · exact zv.eq_of_tgt _ _
  letI : Mono ((E x d p).δ 2 1 rfl) := ((E x d p).homology_exact₃ 2 1 rfl).mono_g (zm.eq_of_src _ _)
  letI : Mono (originalWholeCoverδ x d (N p)) := by unfold originalWholeCoverδ; infer_instance
  exact (ModuleCat.mono_iff_injective _).mp inferInstance
theorem balancedBandLift_surjective : Function.Surjective (balancedBandLift x d p) := by
  intro z
  obtain ⟨a,ha⟩ := physicalOverlapBandCycle_surjective x d p ((originalWholeCoverδ x d (N p)).hom z)
  let b : K x d p := ⟨a,actualCapBoundaryBandBalance x d p a z ha.symm⟩
  refine ⟨b,originalFilledBoundaryInjective x d p ?_⟩
  have h := DFunLike.congr_fun (balancedBandLift_boundary x d p) b
  exact h.trans ha
def actualFilledCapH2Equiv : K x d p ≃ₗ[ℚ] capH x d p :=
  LinearEquiv.ofBijective (balancedBandLift x d p) ⟨balancedBandLift_injective x d p,balancedBandLift_surjective x d p⟩
theorem actualFilledCapH2Finrank : Module.finrank ℚ (capH x d p) = p*2 := by
  rw [← (actualFilledCapH2Equiv x d p).finrank_eq]
  exact physicalTwoBandSheetNullity x d p
#print axioms originalWholeV_H2Zero
#print axioms originalFilledBoundaryInjective
#print axioms actualFilledCapH2Equiv
#print axioms actualFilledCapH2Finrank
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08
