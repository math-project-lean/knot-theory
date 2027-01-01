import KnotHolonomy.ContractRevision20261029.ActualElectricNativeMaximal

set_option maxHeartbeats 8000000

set_option maxRecDepth 8192

/-! The actual full native maximal output and the genuine weak time
derivative occur in one equation against every original smooth compact
RealForm test.  The scalar residual is retained explicitly as div E;
identifying it with spatial Bianchi forcing is a separate obligation.
The operator graph remains the adjoint of the SAME closed native Hessian.
No equality of its minimal and maximal domains is asserted. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Manifold MeasureTheory Bundle
open scoped Topology Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise LinearPMap BigOperators ENNReal

namespace KnotHolonomy.ContractRevision20261029.ActualElectricNativeTimeEquation
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development
open SphereIntegration GaugeGeometry ManifoldConnections SingularAnalysis
open SU2HilbertTrace SU2OneForm FixedCone
open KnotHolonomy.ContractRevision20261020.NativeFredholm
open ActualEndTensorTests ActualElectricNativeMaximal L2WeakPairingLimit

section Tests
variable (K : Representative)

theorem nativeTest_coordinate_contMDiff
    (g : Complement K × ℝ → RealForm)
    (hg : ContMDiff ((𝓡 3).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,RealForm) ∞ g) (j : Fin 4) :
    ContMDiff ((𝓡 3).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,HilbertSU2) ∞ (fun p => g p j) := by
  exact (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => HilbertSU2) j).contMDiff.comp hg

theorem nativeTest_coordinate_tsupport (g : Complement K × ℝ → RealForm) (j : Fin 4) :
    tsupport (fun p => g p j) ⊆ tsupport g := by
  apply closure_minimal ?_ (isClosed_tsupport g)
  intro p hp
  apply subset_closure
  intro hzero
  exact hp (congrArg (fun v : RealForm => v j) hzero)

theorem nativeTest_coordinate_timeDerivative
    (g : Complement K × ℝ → RealForm)
    (hg : ContMDiff ((𝓡 3).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,RealForm) ∞ g)
    (p : Complement K × ℝ) (j : Fin 4) :
    actualTensorTestTimeDerivative K (fun q => g q j) p =
      actualTensorTestTimeDerivative K g p j := by
  let P := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => HilbertSU2) j
  have h := P.hasFDerivAt.comp_hasDerivAt p.2
    (actualTensorTestTimeDerivative_hasDerivAt K g hg p.1 p.2)
  exact h.deriv
end Tests

open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint CovariantSobolev
open KnotHolonomy.ContractRevision20261020.NativeProductEndSmoothOneForm
open KnotHolonomy.ContractRevision20261021.ActualProductEndCoordinateChart
open KnotHolonomy.ContractRevision20261021.ActualProductEndMeasure
open ActualEndTensorReadout ActualWeakEndFirstJetL2 ActualWeakElectricHessianCore
open ActualWeakElectricFullHessianCore ActualWeakElectricTimeEvolution

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)

/-- The full residual: its scalar component is the proved actual scalar
Hessian output. Its one-form component is the SAME Bianchi commutator. -/
def actualNativeElectricTimeResidual
    (hAbelian : EndpointIndexContracts.AbelianBoundary S)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (z0 : Circle) (side : Bool) (p : NativeEndProduct K side) : RealForm :=
  WithLp.toLp 2 (Fin.cases (actualWeakElectricDivergence S hS hAbelian u z0 side p)
    (fun i => actualEndBianchiCommutator S hS u z0 side 0
      (coneHodgeFirst i).succ (coneHodgeSecond i).succ p))

theorem actualNativeElectricTime_fields_memLp
    (hAbelian : EndpointIndexContracts.AbelianBoundary S)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (z0 : Circle) (side : Bool) :
    MemLp (fun p : NativeEndProduct K side => fieldCoordinates
        (ASDGeometry.endKnot (K := K) side) (nu : ℝ) z0
        (actualWeakNativeElectricField S hS u side p.2) p.1) 2
        (nativeProductEndTailMeasure K (nu : ℝ) side) ∧
    MemLp (fun p : NativeEndProduct K side => fieldCoordinates
        (ASDGeometry.endKnot (K := K) side) (nu : ℝ) z0
        (actualWeakNativeElectricHessianField S hS hAbelian u z0 side p.2) p.1) 2
        (nativeProductEndTailMeasure K (nu : ℝ) side) ∧
    MemLp (actualNativeElectricTimeResidual S hS hAbelian u z0 side) 2
        (nativeProductEndTailMeasure K (nu : ℝ) side) := by
  constructor
  · apply memLp_piLp_iff.mpr
    intro j
    simp_rw [actualWeakNativeElectricField_coordinate]
    refine Fin.cases MemLp.zero (fun i => ?_) j
    exact actualWeakEndCurvatureComponent_memLp_two S hS hAbelian u z0 side ![0,i.succ]
  constructor
  · apply memLp_piLp_iff.mpr
    intro j
    simp_rw [actualWeakNativeElectricHessianField_coordinate]
    refine Fin.cases (actualWeakElectricDivergence_memLp_two S hS hAbelian u z0 side)
      (fun i => ?_) j
    exact actualWeakElectricCurlComponent_memLp_two S hS hAbelian u z0 side i
  · apply memLp_piLp_iff.mpr
    intro j
    refine Fin.cases (actualWeakElectricDivergence_memLp_two S hS hAbelian u z0 side)
      (fun i => ?_) j
    exact actualEndBianchiCommutator_memLp_two S hS hAbelian u z0 side 0
      (coneHodgeFirst i).succ (coneHodgeSecond i).succ

set_option maxHeartbeats 500000 in
/-- A genuine full native time-distribution equation. The SAME V is the
output in the proved original maximal graph, and the time derivative is
the ordinary derivative of every original smooth compact test. The
scalar residual is explicit, not set to zero or claimed to be nonlinear
forcing before spatial Bianchi supplies that identification. -/
theorem actualWeakElectric_full_native_time_equation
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
    let R := actualNativeElectricTimeResidual S hS hAbelian u z0 side
    let testD := fun p : NativeEndProduct K side =>
      actualTensorTestTimeDerivative (ASDGeometry.endKnot (K := K) side) g (p.1,p.2.val)
    let test := fun p : NativeEndProduct K side => g (p.1,p.2.val)
    let mu := nativeProductEndTailMeasure K (nu : ℝ) side
    Integrable (fun p => inner ℝ (U p) (testD p)) mu ∧
      Integrable (fun p => inner ℝ (V p) (test p)) mu ∧
      Integrable (fun p => inner ℝ (R p) (test p)) mu ∧
      -(∫ p, inner ℝ (U p) (testD p) ∂mu) +
        (if side then (1 : ℝ) else -1) * (∫ p, inner ℝ (V p) (test p) ∂mu) =
        (if side then (1 : ℝ) else -1) * (∫ p, inner ℝ (R p) (test p) ∂mu) := by
  dsimp only
  let Kside := ASDGeometry.endKnot (K := K) side
  let mu := nativeProductEndTailMeasure K (nu : ℝ) side
  let sigma : ℝ := if side then 1 else -1
  let coordinates := fieldCoordinates Kside (nu : ℝ) z0
  let U := fun p : NativeEndProduct K side =>
    coordinates (actualWeakNativeElectricField S hS u side p.2) p.1
  let V := fun p : NativeEndProduct K side =>
    coordinates (actualWeakNativeElectricHessianField S hS hAbelian u z0 side p.2) p.1
  let R := actualNativeElectricTimeResidual S hS hAbelian u z0 side
  let testD := fun p : NativeEndProduct K side => actualTensorTestTimeDerivative Kside g (p.1,p.2.val)
  let test := fun p : NativeEndProduct K side => g (p.1,p.2.val)
  obtain ⟨hU,hV,hR⟩ := actualNativeElectricTime_fields_memLp S hS hAbelian u z0 side
  have hnu : (0 : ℝ) < nu := Nat.cast_pos.mpr hS.metric.1
  have htest := actualTensorTest_tail_memLp Kside hnu g hg hc
  have htestD := actualTensorTest_time_tail_memLp Kside hnu g hg hc
  refine ⟨memLp_two_inner_integrable mu hU htestD,
    memLp_two_inner_integrable mu hV htest,
    memLp_two_inner_integrable mu hR htest,?_⟩
  have hUc (p : NativeEndProduct K side) (j : Fin 4) : U p j =
      Fin.cases (0 : HilbertSU2)
        (fun i => actualWeakElectricComponent S hS u z0 side i p) j :=
    actualWeakNativeElectricField_coordinate S hS u z0 side p.2 p.1 j
  have hVc (p : NativeEndProduct K side) (j : Fin 4) : V p j =
      Fin.cases (actualWeakElectricDivergence S hS hAbelian u z0 side p)
        (fun i => actualWeakElectricCurlComponent S hS hAbelian u z0 side i p) j :=
    actualWeakNativeElectricHessianField_coordinate S hS hAbelian u z0 side p.2 p.1 j
  have hRc (p : NativeEndProduct K side) (j : Fin 4) : R p j =
      Fin.cases (actualWeakElectricDivergence S hS hAbelian u z0 side p)
        (fun i => actualEndBianchiCommutator S hS u z0 side 0
          (coneHodgeFirst i).succ (coneHodgeSecond i).succ p) j := rfl
  have hDc (p : NativeEndProduct K side) (j : Fin 4) : testD p j =
      actualTensorTestTimeDerivative Kside (fun q => g q j) (p.1,p.2.val) :=
    (nativeTest_coordinate_timeDerivative Kside g hg (p.1,p.2.val) j).symm
  have hcoord (j : Fin 4) :
      -(∫ p, inner ℝ (U p j) (testD p j) ∂mu) +
        sigma * (∫ p, inner ℝ (V p j) (test p j) ∂mu) =
        sigma * (∫ p, inner ℝ (R p j) (test p j) ∂mu) := by
    refine Fin.cases ?_ (fun i => ?_) j
    · simp only [hUc,hVc,hRc,Fin.cases_zero,inner_zero_left,integral_zero,neg_zero,zero_add]
    · have hg' := nativeTest_coordinate_contMDiff Kside g hg i.succ
      have hc' : HasCompactSupport (fun p => g p i.succ) :=
        hc.of_isClosed_subset (isClosed_tsupport _) (nativeTest_coordinate_tsupport Kside g i.succ)
      have ht' : tsupport (fun p => g p i.succ) ⊆ {p | 1 < p.2} :=
        (nativeTest_coordinate_tsupport Kside g i.succ).trans hTail
      have he := actualWeakElectric_oneForm_time_evolution S hS hAbelian u z0 side i
        (fun p => g p i.succ) hg' hc' ht'
      simp only [hUc,hVc,hRc,hDc,Fin.cases_succ]
      exact he
  have hUD (j : Fin 4) : Integrable (fun p => inner ℝ (U p j) (testD p j)) mu :=
    memLp_two_inner_integrable mu (hU.eval_piLp j) (htestD.eval_piLp j)
  have hVT (j : Fin 4) : Integrable (fun p => inner ℝ (V p j) (test p j)) mu :=
    memLp_two_inner_integrable mu (hV.eval_piLp j) (htest.eval_piLp j)
  have hRT (j : Fin 4) : Integrable (fun p => inner ℝ (R p j) (test p j)) mu :=
    memLp_two_inner_integrable mu (hR.eval_piLp j) (htest.eval_piLp j)
  change -(∫ p, inner ℝ (U p) (testD p) ∂mu) +
    sigma * (∫ p, inner ℝ (V p) (test p) ∂mu) =
    sigma * (∫ p, inner ℝ (R p) (test p) ∂mu)
  simp_rw [PiLp.inner_apply]
  rw [integral_finsetSum Finset.univ (fun j _ => hUD j),
    integral_finsetSum Finset.univ (fun j _ => hVT j),
    integral_finsetSum Finset.univ (fun j _ => hRT j)]
  simpa only [Finset.sum_add_distrib,Finset.sum_neg_distrib,← Finset.mul_sum] using
    Finset.sum_congr rfl (fun j _ => hcoord j)

#print axioms nativeTest_coordinate_timeDerivative
#print axioms actualNativeElectricTime_fields_memLp
#print axioms actualWeakElectric_full_native_time_equation
end KnotHolonomy.ContractRevision20261029.ActualElectricNativeTimeEquation
end
