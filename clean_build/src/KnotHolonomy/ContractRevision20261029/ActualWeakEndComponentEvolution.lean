import KnotHolonomy.ContractRevision20261029.ActualWeakCurvatureTimeDerivative
import KnotHolonomy.ContractRevision20261029.ActualWeakEndBianchiTimeForcing

/-! Distributional evolution of the SAME actual curvature components on
the original product end. The temporal derivative comes from the one
original curvature core sequence; intrinsic Bianchi supplies the exact
spatial derivative and nonlinear forcing. This is a component identity,
not an identification of the maximal Hessian domain or a spectral theorem. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold InnerProductSpace Matrix

namespace KnotHolonomy.ContractRevision20261029.ActualWeakEndComponentEvolution
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint
open KnotHolonomy.ContractRevision20261020
open NativeProductEndSmoothOneForm NativeEndParameterGeometry
open KnotHolonomy.ContractRevision20261021.ActualProductEndMeasure
open KnotHolonomy.ContractRevision20261021.ActualProductEndCoordinateChart
open KnotHolonomy.ContractRevision20261021.ActualContinuousCurvature
open ActualEndTensorReadout ActualEndTensorTests ActualWeakCurvatureFirstJet
open ActualWeakEndFirstJetL2 ActualWeakCurvatureTimeDerivative L2WeakPairingLimit

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)

/-- The literal spatial terms in intrinsic Bianchi, including the SAME
nonlinear commutator. No evolution equation is put into this definition. -/
def actualWeakEndSpatialEvolutionSource
    (hAbelian : EndpointIndexContracts.AbelianBoundary S)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (z0 : Circle) (side : Bool) (i j : Fin 4) (p : NativeEndProduct K side) :
    SU2HilbertTrace.HilbertSU2 :=
  actualEndTensorComponent S (actualWeakCurvatureDerivative S hS hAbelian u)
      z0 side ![i,0,j] p -
    actualEndTensorComponent S (actualWeakCurvatureDerivative S hS hAbelian u)
      z0 side ![j,0,i] p -
    actualEndBianchiCommutator S hS u z0 side 0 i j p

/-- The spatial source equals the time slot of the SAME canonical weak
covariant derivative, on the genuine product-tail measure. -/
theorem actualWeakEndSpatialEvolutionSource_eq_time_ae
    (hAbelian : EndpointIndexContracts.AbelianBoundary S)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (z0 : Circle) (side : Bool) (i j : Fin 4) :
    actualWeakEndSpatialEvolutionSource S hS hAbelian u z0 side i j =ᵐ[
      nativeProductEndTailMeasure K (nu : ℝ) side]
      actualEndTensorComponent S (actualWeakCurvatureDerivative S hS hAbelian u)
        z0 side ![0,i,j] := by
  filter_upwards [actualEndBianchiCommutator_eq_neg_firstJet_ae S hS hAbelian u z0 side 0 i j]
    with p hp
  unfold actualWeakEndSpatialEvolutionSource
  rw [hp]
  simp only [Pi.neg_apply,Pi.sub_apply,Pi.add_apply]
  abel

theorem actualWeakEndSpatialEvolutionSource_memLp_two
    (hAbelian : EndpointIndexContracts.AbelianBoundary S)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (z0 : Circle) (side : Bool) (i j : Fin 4) :
    MemLp (actualWeakEndSpatialEvolutionSource S hS hAbelian u z0 side i j) 2
      (nativeProductEndTailMeasure K (nu : ℝ) side) :=
  (memLp_congr_ae
    (actualWeakEndSpatialEvolutionSource_eq_time_ae S hS hAbelian u z0 side i j)).mpr
    (actualWeakEndCurvatureDerivativeComponent_memLp_two S hS hAbelian u z0 side ![0,i,j])

theorem actualWeakEnd_component_evolution_pairings_integrable
    (hAbelian : EndpointIndexContracts.AbelianBoundary S)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (z0 : Circle) (side : Bool) (i j : Fin 4)
    (g : KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) side) × ℝ →
      SU2HilbertTrace.HilbertSU2)
    (hg : ContMDiff ((𝓡 3).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,SU2HilbertTrace.HilbertSU2) ∞ g)
    (hc : HasCompactSupport g) :
    Integrable (fun p : NativeEndProduct K side => inner ℝ
      (actualWeakEndSpatialEvolutionSource S hS hAbelian u z0 side i j p)
      (g (p.1,p.2.val))) (nativeProductEndTailMeasure K (nu : ℝ) side) ∧
    Integrable (fun p : NativeEndProduct K side => inner ℝ
      (actualEndTensorComponent S
        (fun q => (actualRegularCurvature S hS u q).toContinuousMultilinearMap)
        z0 side ![i,j] p)
      (actualTensorTestTimeDerivative (ASDGeometry.endKnot (K := K) side) g (p.1,p.2.val)))
      (nativeProductEndTailMeasure K (nu : ℝ) side) := by
  have hnu : (0 : ℝ) < nu := by exact_mod_cast hS.metric.1
  exact ⟨memLp_two_inner_integrable _
      (actualWeakEndSpatialEvolutionSource_memLp_two S hS hAbelian u z0 side i j)
      (actualTensorTest_tail_memLp _ hnu g hg hc),
    memLp_two_inner_integrable _
      (actualWeakEndCurvatureComponent_memLp_two S hS hAbelian u z0 side ![i,j])
      (actualTensorTest_time_tail_memLp _ hnu g hg hc)⟩

set_option maxHeartbeats 200000 in
/-- Genuine distributional time evolution for all curvature components,
retaining the SAME spatial weak derivatives and full nonlinear Bianchi
source. No C1, temporal gauge, spectral gap or extra input is assumed. -/
theorem actualWeakEnd_component_time_evolution
    (hAbelian : EndpointIndexContracts.AbelianBoundary S)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (z0 : Circle) (side : Bool) (i j : Fin 4)
    (g : KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) side) × ℝ →
      SU2HilbertTrace.HilbertSU2)
    (hg : ContMDiff ((𝓡 3).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,SU2HilbertTrace.HilbertSU2) ∞ g)
    (hc : HasCompactSupport g) (hTail : tsupport g ⊆ {p | 1 < p.2}) :
    (∫ p : NativeEndProduct K side, inner ℝ
      (actualWeakEndSpatialEvolutionSource S hS hAbelian u z0 side i j p)
      (g (p.1,p.2.val)) ∂nativeProductEndTailMeasure K (nu : ℝ) side) =
      -(∫ p : NativeEndProduct K side, inner ℝ
        (actualEndTensorComponent S
          (fun q => (actualRegularCurvature S hS u q).toContinuousMultilinearMap)
          z0 side ![i,j] p)
        (actualTensorTestTimeDerivative (ASDGeometry.endKnot (K := K) side) g (p.1,p.2.val))
        ∂nativeProductEndTailMeasure K (nu : ℝ) side) := by
  have htime := actualWeakCurvature_time_test_identity S hS hAbelian u z0 side ![i,j]
    g hg hc hTail
  have hindex : (Fin.cases (0 : Fin 4) ![i,j] : Fin 3 → Fin 4) = ![0,i,j] := by
    funext k
    fin_cases k <;> rfl
  rw [hindex] at htime
  refine (integral_congr_ae ?_).trans htime
  filter_upwards [actualWeakEndSpatialEvolutionSource_eq_time_ae S hS hAbelian u z0 side i j]
    with p hp
  rw [hp]

#print axioms actualWeakEndSpatialEvolutionSource_eq_time_ae
#print axioms actualWeakEndSpatialEvolutionSource_memLp_two
#print axioms actualWeakEnd_component_evolution_pairings_integrable
#print axioms actualWeakEnd_component_time_evolution
end KnotHolonomy.ContractRevision20261029.ActualWeakEndComponentEvolution
end
