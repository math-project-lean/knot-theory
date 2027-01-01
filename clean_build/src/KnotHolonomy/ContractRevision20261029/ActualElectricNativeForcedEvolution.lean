import KnotHolonomy.ContractRevision20261029.ActualWeakElectricScalarBianchi
import KnotHolonomy.ContractRevision20261029.ActualElectricNativeTimeEquation

/-! Full weak native evolution with its actual nonlinear source.
Spatial Bianchi supplies the scalar row.  The output V is the SAME
already proved adjoint graph output of the original closed Hessian;
minimal/maximal domain equality and a spectral gap remain separate.
No component of that output is discarded. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Manifold MeasureTheory Bundle
open scoped Topology Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise LinearPMap BigOperators ENNReal

namespace KnotHolonomy.ContractRevision20261029.ActualElectricNativeForcedEvolution
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development
open SphereIntegration GaugeGeometry ManifoldConnections SingularAnalysis
open SU2HilbertTrace SU2OneForm FixedCone
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint CovariantSobolev
open KnotHolonomy.ContractRevision20261020.NativeFredholm
open KnotHolonomy.ContractRevision20261020.NativeProductEndSmoothOneForm
open KnotHolonomy.ContractRevision20261021.ActualProductEndCoordinateChart
open KnotHolonomy.ContractRevision20261021.ActualProductEndMeasure
open ActualEndTensorReadout ActualEndTensorTests ActualWeakEndFirstJetL2
open ActualElectricNativeMaximal ActualElectricNativeTimeEquation
open ActualWeakElectricFullHessianCore ActualWeakElectricScalarBianchi L2WeakPairingLimit

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)

/-- The full forcing consists only of the actual reference Bianchi
commutator, hence only of the SAME physical a and F. Its scalar sign
is fixed by spatial Bianchi and the square of the original seam sign. -/
def actualNativeElectricBianchiForcing
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (z0 : Circle) (side : Bool) (p : NativeEndProduct K side) : RealForm :=
  WithLp.toLp 2 (Fin.cases (actualEndBianchiCommutator S hS u z0 side 1 2 3 p)
    (fun i => (if side then (1 : ℝ) else -1) •
      actualEndBianchiCommutator S hS u z0 side 0
        (coneHodgeFirst i).succ (coneHodgeSecond i).succ p))

theorem actualNativeElectricBianchiForcing_memLp_two
    (hAbelian : EndpointIndexContracts.AbelianBoundary S)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (z0 : Circle) (side : Bool) :
    MemLp (actualNativeElectricBianchiForcing S hS u z0 side) 2
      (nativeProductEndTailMeasure K (nu : ℝ) side) := by
  apply memLp_piLp_iff.mpr
  intro j
  refine Fin.cases (actualEndBianchiCommutator_memLp_two S hS hAbelian u z0 side 1 2 3)
    (fun i => ?_) j
  exact (actualEndBianchiCommutator_memLp_two S hS hAbelian u z0 side 0
    (coneHodgeFirst i).succ (coneHodgeSecond i).succ).const_smul (if side then (1 : ℝ) else -1)

theorem actualNativeElectricBianchiForcing_eq_residual_ae
    (hAbelian : EndpointIndexContracts.AbelianBoundary S)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (z0 : Circle) (side : Bool) :
    actualNativeElectricBianchiForcing S hS u z0 side =ᵐ[nativeProductEndTailMeasure K (nu : ℝ) side]
      fun p => (if side then (1 : ℝ) else -1) •
        actualNativeElectricTimeResidual S hS hAbelian u z0 side p := by
  filter_upwards [actualWeakElectricDivergence_eq_spatialBianchi_ae S hS hAbelian u z0 side]
    with p hp
  apply WithLp.ofLp_injective 2
  funext j
  refine Fin.cases ?_ (fun i => ?_) j
  · change actualEndBianchiCommutator S hS u z0 side 1 2 3 p =
      (if side then (1 : ℝ) else -1) • actualWeakElectricDivergence S hS hAbelian u z0 side p
    rw [hp,smul_smul]
    cases side <;> norm_num
  · rfl

set_option maxHeartbeats 400000 in
/-- The original full native electric field obeys its time-distribution
equation with the SAME actual nonlinear source in all four rows. Its
operator output is the one already admitted to the original T† graph.
Every test is an arbitrary original smooth compact RealForm test and
the test derivative is the true ordinary time derivative. -/
theorem actualWeakElectric_full_native_forced_evolution
    (hAbelian : EndpointIndexContracts.AbelianBoundary S)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (z0 : Circle) (side : Bool)
    (g : Complement (ASDGeometry.endKnot (K := K) side) × ℝ → RealForm)
    (hg : ContMDiff ((𝓡 3).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,RealForm) ∞ g)
    (hc : HasCompactSupport g) (hTail : tsupport g ⊆ {p | 1 < p.2}) :
    let coordinates := fieldCoordinates (ASDGeometry.endKnot (K := K) side) (nu : ℝ) z0
    let U := fun p : NativeEndProduct K side =>
      coordinates (actualWeakNativeElectricField S hS u side p.2) p.1
    let V := fun p : NativeEndProduct K side =>
      coordinates (actualWeakNativeElectricHessianField S hS hAbelian u z0 side p.2) p.1
    let Q := actualNativeElectricBianchiForcing S hS u z0 side
    let testD := fun p : NativeEndProduct K side =>
      actualTensorTestTimeDerivative (ASDGeometry.endKnot (K := K) side) g (p.1,p.2.val)
    let test := fun p : NativeEndProduct K side => g (p.1,p.2.val)
    let mu := nativeProductEndTailMeasure K (nu : ℝ) side
    Integrable (fun p => inner ℝ (U p) (testD p)) mu ∧
      Integrable (fun p => inner ℝ (V p) (test p)) mu ∧
      Integrable (fun p => inner ℝ (Q p) (test p)) mu ∧
      -(∫ p, inner ℝ (U p) (testD p) ∂mu) +
        (if side then (1 : ℝ) else -1) * (∫ p, inner ℝ (V p) (test p) ∂mu) =
        ∫ p, inner ℝ (Q p) (test p) ∂mu := by
  dsimp only
  have h := actualWeakElectric_full_native_time_equation S hS hAbelian u z0 side g hg hc hTail
  dsimp only at h
  have hQ := actualNativeElectricBianchiForcing_memLp_two S hS hAbelian u z0 side
  have htest := actualTensorTest_tail_memLp (ASDGeometry.endKnot (K := K) side)
    (Nat.cast_pos.mpr hS.metric.1) g hg hc
  refine ⟨h.1,h.2.1,memLp_two_inner_integrable _ hQ htest,?_⟩
  have hsource : (∫ p : NativeEndProduct K side,
      inner ℝ (actualNativeElectricBianchiForcing S hS u z0 side p) (g (p.1,p.2.val))
        ∂nativeProductEndTailMeasure K (nu : ℝ) side) =
      (if side then (1 : ℝ) else -1) *
        (∫ p : NativeEndProduct K side,
          inner ℝ (actualNativeElectricTimeResidual S hS hAbelian u z0 side p) (g (p.1,p.2.val))
            ∂nativeProductEndTailMeasure K (nu : ℝ) side) := by
    calc
      _ = ∫ p : NativeEndProduct K side, inner ℝ
          ((if side then (1 : ℝ) else -1) • actualNativeElectricTimeResidual S hS hAbelian u z0 side p)
          (g (p.1,p.2.val)) ∂nativeProductEndTailMeasure K (nu : ℝ) side := by
        apply integral_congr_ae
        filter_upwards [actualNativeElectricBianchiForcing_eq_residual_ae S hS hAbelian u z0 side]
          with p hp
        rw [hp]
      _ = _ := by simp only [real_inner_smul_left,integral_const_mul]
  exact h.2.2.2.trans hsource.symm

#print axioms actualNativeElectricBianchiForcing_memLp_two
#print axioms actualNativeElectricBianchiForcing_eq_residual_ae
#print axioms actualWeakElectric_full_native_forced_evolution
end KnotHolonomy.ContractRevision20261029.ActualElectricNativeForcedEvolution
end
