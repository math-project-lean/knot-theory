import KnotHolonomy.ProofExecution20261113.B2900ActualCommonArcDoubledMatrixSupport
import KnotHolonomy.ProofExecution20261113.OriginalBoundaryInteriorTraceExactGeometricSupportB2885
import KnotHolonomy.ProofExecution20261113.OriginalBoundarySignedHolonomyAtomHasItsActualBanachDerivative
import KnotHolonomy.ProofExecution20261113.OriginalBoundaryIntrinsicGeneratorHasItsActualCompactObservableStability
import KnotHolonomy.ProofExecution20261113.OriginalBoundaryInteriorDiskCutoffCatalogueHasItsActualFullDensity

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 550000

open Set Filter Function Matrix MeasureTheory
open scoped Topology Manifold ContDiff Matrix Matrix.Norms.Elementwise unitInterval BigOperators
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.ProofExecution20261113.OriginalBoundaryInteriorSignedTraceAtomHasItsActualSmoothPhysicalGradient

attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
attribute [local instance] LieRing.ofAssociativeRing

open private actualInteriorSliceCoefficient_continuous actualNativeMatrixHolonomy_congr
  from KnotHolonomy.ProofExecution20261113.OriginalBoundaryInteriorTraceExactGeometricSupportB2885

namespace KnotHolonomy.ProofExecution20261113.B2900ActualCommonArcPhysicalGeometry

/-- Restrict to the original geometric slot, without changing its map, parameter,
period, tangent, open germ, or immersion. -/
def nativeSlot {K : Representative} {r : ℕ} (q : IntrinsicTori K r) (i : Fin r) :
    IntrinsicTori K 1 where
  q := fun _ => q.q i
  smooth_at := fun _ => q.smooth_at i
  periodic := fun _ => q.periodic i
  immersion := fun _ => q.immersion i
  eta := q.eta
  eta_pos := q.eta_pos
  common_base_arc := fun _ _ _ _ _ _ => rfl

theorem on_the_genuine_open_arc_all_physical_coefficients_agree
    {K : Representative} {r : ℕ} (q : IntrinsicTori K r) (A : SmoothConnection K)
    (i j : Fin r) (t : ℝ) (z : ℂ) (ht : |t| < q.eta) (hz : ‖z‖ ≤ 1) :
    actualInteriorCurveCoefficient (nativeSlot q i) A (t,z) =
      actualInteriorCurveCoefficient (nativeSlot q j) A (t,z) := by
  have htU : {s : ℝ | |s| < q.eta} ∈ 𝓝 t :=
    (isOpen_lt continuous_abs continuous_const).mem_nhds ht
  have h : q.curve i z =ᶠ[𝓝 t] q.curve j z :=
    mem_of_superset htU fun s hs => q.common_base_arc i j s z hs hz
  change coordinatePullback (𝓡 3) A.val (q.curve i z) t 1 =
    coordinatePullback (𝓡 3) A.val (q.curve j z) t 1
  exact DFunLike.congr_fun (coordinatePullback_congr_of_eventuallyEq (𝓡 3) A.val h) 1

def physicalCoefficient {K : Representative} {r : ℕ} (q : IntrinsicTori K r)
    (A : SmoothConnection K) (i : Fin r) (z : ℂ) (t : ℝ) : Matrix2 :=
  actualInteriorCurveCoefficient (nativeSlot q i) A (t,z)

theorem physicalCoefficient_continuous {K : Representative} {r : ℕ} (q : IntrinsicTori K r)
    (A : SmoothConnection K) (i : Fin r) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    Continuous (physicalCoefficient q A i z) :=
  actualInteriorSliceCoefficient_continuous (nativeSlot q i) A z hz

theorem physicalCoefficient_mem_su2 {K : Representative} {r : ℕ} (q : IntrinsicTori K r)
    (A : SmoothConnection K) (i : Fin r) (z : ℂ) (t : ℝ) :
    physicalCoefficient q A i z t ∈ su2 := A.2.1 _ _

theorem actual_unshifted_endpoint_is_the_original_intrinsic_tuple
    {K : Representative} (G : IntrinsicGenerator K) (A : SmoothConnection K)
    (z : ℂ) (hz : ‖z‖ ≤ 1) (i : Fin G.arity) :
    let B := physicalCoefficient G.tori A i z
    let hB := physicalCoefficient_continuous G.tori A i z hz
    let hSu := physicalCoefficient_mem_su2 G.tori A i z
    (nonflatMatrixHolonomy (actualShiftedNativeMatrixPath B hB 0)
      (actualShiftedNativeMatrixPath_mem B hB hSu 0) : Matrix2) =
      (intrinsicHolonomyTuple G A z hz i : Matrix2) := by
  dsimp only
  let q := nativeSlot G.tori i
  let γ := G.tori.curve i z
  have hγ := G.tori.curve_smooth i z hz
  let B := actualShiftedNativeMatrixPath (physicalCoefficient G.tori A i z)
    (physicalCoefficient_continuous G.tori A i z hz) 0
  let C := curveCoefficientPath (𝓡 3) A.val A.2.2 γ hγ
  let hB : ∀ t, B t ∈ su2 := fun t => A.2.1 _ _
  let hC : ∀ t, C t ∈ su2 := fun t => A.2.1 _ _
  change (nonflatMatrixHolonomy B hB : Matrix2) = (nonflatMatrixHolonomy C hC : Matrix2)
  have h : B = C := by
    apply ContinuousMap.ext
    intro t
    change physicalCoefficient G.tori A i z (0+(t:ℝ)) =
      A.val (γ (t:ℝ)) (KnotHolonomy.Dots.Development.GaugeGeometry.realCurveTangent (𝓡 3) γ (t:ℝ))
    simp only [zero_add] <;> rfl
  exact actualNativeMatrixHolonomy_congr B C hB hC h

def ExpectedB2900OriginalCommonArcPhysicalGeometry : Prop :=
  ∀ {K : Representative} (G : IntrinsicGenerator K) (A : SmoothConnection K)
    (z : ℂ) (hz : ‖z‖ ≤ 1) (i j : Fin G.arity) (t : ℝ), |t| < G.tori.eta →
      G.tori.q i (t,z) = G.tori.q j (t,z) ∧
      G.tori.q i (t+1,z) = G.tori.q i (t,z) ∧
      physicalCoefficient G.tori A i z t = physicalCoefficient G.tori A j z t ∧
      physicalCoefficient G.tori A i z (t+1) = physicalCoefficient G.tori A i z t ∧
      let B := physicalCoefficient G.tori A i z
      let hB := physicalCoefficient_continuous G.tori A i z hz
      let hSu := physicalCoefficient_mem_su2 G.tori A i z
      (nonflatMatrixHolonomy (actualShiftedNativeMatrixPath B hB 0)
        (actualShiftedNativeMatrixPath_mem B hB hSu 0) : Matrix2) =
        (intrinsicHolonomyTuple G A z hz i : Matrix2)

theorem the_actual_common_arc_has_its_original_physical_germ_and_endpoint :
    ExpectedB2900OriginalCommonArcPhysicalGeometry := by
  intro K G A z hz i j t ht
  exact ⟨G.tori.common_base_arc i j t z ht hz,G.tori.periodic i t z hz,
    on_the_genuine_open_arc_all_physical_coefficients_agree G.tori A i j t z ht hz,
    actualOriginalCoefficient_is_periodic (nativeSlot G.tori i) A z hz t,
    actual_unshifted_endpoint_is_the_original_intrinsic_tuple G A z hz i⟩

end KnotHolonomy.ProofExecution20261113.B2900ActualCommonArcPhysicalGeometry

run_cmd do
  IO.eprintln "B2900_ORIGINAL_WHOLE_STAGE NATIVE_REAL_GEOMETRY_ELABORATED"

namespace KnotHolonomy.ProofExecution20261113.B2900ActualCommonArcTransport

open KnotHolonomy.ProofExecution20261113.B2900ActualCommonArcPhysicalGeometry
open KnotHolonomy.ProofExecution20261113.B2900ActualCommonArcDoubledMatrixSupport

def nativeSlotSeamTransport {K : Representative} (G : IntrinsicGenerator K)
    (A : SmoothConnection K) (z : ℂ) (hz : ‖z‖ ≤ 1) (δ : ℝ) (i : Fin G.arity)
    (t : ℝ) : Matrix2 :=
  physicalSeamTransport (physicalCoefficient G.tori A i z)
    (physicalCoefficient_continuous G.tori A i z hz)
    (physicalCoefficient_mem_su2 G.tori A i z) δ t

def ExpectedB2900OriginalCommonOpenArcTransport : Prop :=
  ∀ {K : Representative} (G : IntrinsicGenerator K) (A B : SmoothConnection K)
    (z : ℂ) (hz : ‖z‖ ≤ 1) (δ : ℝ), 0 < δ → δ < G.tori.eta → δ ≤ 1/4 →
    ∀ (t : ℝ), |t| < δ → ∀ (i j : Fin G.arity),
      G.tori.q i (t,z) = G.tori.q j (t,z) ∧
      G.tori.q i (t+1,z) = G.tori.q i (t,z) ∧
      physicalCoefficient G.tori B i z t = physicalCoefficient G.tori B j z t ∧
      physicalCoefficient G.tori B i z (t+1) = physicalCoefficient G.tori B i z t ∧
      nativeSlotSeamTransport G A z hz δ i t = nativeSlotSeamTransport G A z hz δ j t ∧
      nativeSlotSeamTransport G A z hz δ i t ∈ SU2 ∧
      nativeSlotSeamTransport G A z hz δ i (t+1) =
        nativeSlotSeamTransport G A z hz δ i t * (intrinsicHolonomyTuple G A z hz i : Matrix2)

theorem the_original_common_arc_has_its_actual_synchronized_signed_transport :
    ExpectedB2900OriginalCommonOpenArcTransport := by
  intro K G A B z hz δ hδ hη hQuarter t ht i j
  have hp := the_actual_common_arc_has_its_original_physical_germ_and_endpoint G B z hz i j t (ht.trans hη)
  have hEq : EqOn (physicalCoefficient G.tori A i z) (physicalCoefficient G.tori A j z) (Icc (-δ) δ) := by
    intro s hs
    have ht' : |s| < G.tori.eta := abs_lt.mpr ⟨by linarith [hs.1],by linarith [hs.2]⟩
    exact on_the_genuine_open_arc_all_physical_coefficients_agree G.tori A i j s z ht' hz
  have hM := actual_doubled_matrix_transport_constructs_the_two_sided_seam
    (physicalCoefficient G.tori A i z) (physicalCoefficient G.tori A j z)
    (physicalCoefficient_continuous G.tori A i z hz) (physicalCoefficient_continuous G.tori A j z hz)
    (physicalCoefficient_mem_su2 G.tori A i z) (physicalCoefficient_mem_su2 G.tori A j z)
    δ hδ hQuarter hEq t ht
  refine ⟨hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.1,hM.1,hM.2.1,?_⟩
  have hEnd := actual_unshifted_endpoint_is_the_original_intrinsic_tuple G A z hz i
  have hPeriod := hM.2.2.2 (actualOriginalCoefficient_is_periodic (nativeSlot G.tori i) A z hz)
  exact hPeriod.trans (congrArg (fun m : Matrix2 => nativeSlotSeamTransport G A z hz δ i t * m) hEnd)

end KnotHolonomy.ProofExecution20261113.B2900ActualCommonArcTransport

run_cmd do
  IO.eprintln "B2900_ORIGINAL_WHOLE_STAGE A1_NO_LITERAL_CHANGE_ASSEMBLED"


noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

open Set Filter Function Matrix MeasureTheory
open scoped Topology Manifold ContDiff Matrix Matrix.Norms.Elementwise unitInterval BigOperators
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.ProofExecution20261113.OriginalBoundaryInteriorSignedTraceAtomHasItsActualSmoothPhysicalGradient
open KnotHolonomy.ProofExecution20261113.OriginalBoundaryIntrinsicGeneratorHasItsActualCompactObservableStability
open KnotHolonomy.ProofExecution20261113.OriginalBoundaryInteriorDiskCutoffCatalogueHasItsActualFullDensity
open KnotHolonomy.ProofExecution20261113.B2900ActualCommonArcTransport
open KnotHolonomy.ProofExecution20261113.B2900ActualCommonArcDoubledMatrixSupport KnotHolonomy.ProofExecution20261113.B2900ActualCommonArcPhysicalGeometry
open KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Family.KnotComplement (Complement)
open KnotHolonomy.FullContracts20261013.CobordismPerturbations
open KnotHolonomy.ProofExecution20261113.OriginalSignedNativeTransportDuhamel

attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
attribute [local instance] LieRing.ofAssociativeRing

open private actualNativeSU2_inverse_is_star actualNativeInteriorTangentBank_contMDiffOn
  actualPhysicalRowTest actualPhysicalRowTest_apply actualPhysicalRowTest_is_tracePairingDensity
  actualSupportedBank_contDiff actualSupportedBank_tsupport actualCutoffProduct_tsupport actualConeSheetPhysicalRowPush
  from KnotHolonomy.ProofExecution20261113.OriginalBoundaryInteriorTraceExactGeometricSupportB2885

namespace KnotHolonomy.ProofExecution20261113.OriginalBoundaryJointClassHasItsActualSummedCommonArcSeam

private theorem original_star_mul_adjoint_mem_su2 (g : SU2) (Y : Matrix2) (hY : Y ∈ su2) :
    (g : Matrix2)ᴴ * Y * (g : Matrix2) ∈ su2 := by
  obtain ⟨hs,ht⟩ := (mem_su2 Y).mp hY
  have hg : (g : Matrix2) * (g : Matrix2)ᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp (Matrix.mem_specialUnitaryGroup_iff.mp g.property).1
  refine (mem_su2 _).mpr ⟨?_,?_⟩
  · simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hs,
      neg_mul, mul_neg, mul_assoc]
  · calc
      Matrix.trace ((g : Matrix2)ᴴ * Y * (g : Matrix2)) =
          Matrix.trace ((g : Matrix2) * ((g : Matrix2)ᴴ * Y)) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace Y := by rw [← mul_assoc,hg,one_mul]
      _ = 0 := ht

private def shortGenerator (X : Matrix2) : MatrixTimePath :=
  ContinuousMap.const _ (-X)

private theorem shortGenerator_mem (X : Matrix2) (hX : X ∈ su2) :
    ∀ t, shortGenerator X t ∈ su2 := fun _ => su2.neg_mem hX

private theorem nativeConjugatingPath_deriv (X : Matrix2) (hX : X ∈ su2) :
    HasDerivWithinAt (nonflatMatrixTransport (shortGenerator X) (shortGenerator_mem X hX))
      X (Icc (0:ℝ) 1) 0 := by
  let b := shortGenerator X
  let h := shortGenerator_mem X hX
  have hz : (0:ℝ) ∈ Icc (0:ℝ) 1 := by norm_num
  have hd := nonflatMatrixTransport_hasDerivWithinAt b h hz
  rw [nonflatMatrixTransport_initial b h] at hd
  have he : matrixTimeExtend b 0 = -X := matrixTimeExtend_coe b ⟨0,hz⟩
  rwa [he,mul_one,neg_neg] at hd

/-- There is one common infinitesimal simultaneous conjugation. The proof
takes the derivative of an actual SU2 curve and does not differentiate an
identity at off-group points of an arbitrary ambient realization. -/
theorem actual_diagonal_class_derivative_kills_the_common_commutator
    {r : ℕ} (f : AmbientClassFunction r) (H : Fin r → SU2) (X : Matrix2) (hX : X ∈ su2) :
    fderiv ℝ f.scalar (fun i => (H i : Matrix2)) (fun i => X * (H i : Matrix2) - (H i : Matrix2) * X) = 0 := by
  let V := nonflatMatrixTransport (shortGenerator X) (shortGenerator_mem X hX)
  let U : ℝ → Fin r → Matrix2 := fun s i => V s * (H i : Matrix2) * (V s)ᴴ
  let W : Fin r → Matrix2 := fun i => X * (H i : Matrix2) - (H i : Matrix2) * X
  let A : Fin r → Matrix2 := fun i => (H i : Matrix2)
  have hV0 : V 0 = 1 := nonflatMatrixTransport_initial _ _
  have hU0 : U 0 = A := by funext i; simp only [U,A,hV0,one_mul,Matrix.conjTranspose_one,mul_one]
  have hd : HasDerivWithinAt V X (Icc (0:ℝ) 1) 0 := nativeConjugatingPath_deriv X hX
  have hskew : Xᴴ = -X := ((mem_su2 X).mp hX).1
  have hUd : HasDerivWithinAt U W (Icc (0:ℝ) 1) 0 := by
    apply hasDerivWithinAt_pi.mpr
    intro i
    have hH : HasDerivWithinAt (fun _ : ℝ => (H i : Matrix2)) 0 (Icc (0:ℝ) 1) 0 :=
      (hasDerivAt_const 0 (H i : Matrix2)).hasDerivWithinAt
    have h := matrix_hasDerivWithinAt_mul (matrix_hasDerivWithinAt_mul hd hH)
      (matrix_hasDerivWithinAt_conjTranspose hd)
    simpa only [U,W,hV0,hskew,Matrix.conjTranspose_one,mul_one,one_mul,mul_zero,add_zero,mul_neg,sub_eq_add_neg] using h
  have hDiff : DifferentiableAt ℝ f.scalar (U 0) := (f.smooth.differentiable (by simp)).differentiableAt
  have hD := hDiff.hasFDerivAt.comp_hasDerivWithinAt 0 hUd
  have hConst : EqOn (fun s => f.scalar (U s)) (fun _ => f.scalar A) (Icc (0:ℝ) 1) := by
    intro s hs
    let g : SU2 := ⟨V s,nonflatMatrixTransport_mem_SU2 _ _ hs⟩
    have hU : U s = fun i => ((g * H i * g⁻¹ : SU2) : Matrix2) := by
      funext i
      change V s * (H i : Matrix2) * (V s)ᴴ =
        (g : Matrix2) * (H i : Matrix2) * ((g⁻¹ : SU2) : Matrix2)
      rw [actualNativeSU2_inverse_is_star g] <;> rfl
    change f.scalar (U s) = f.scalar A
    rw [hU]; exact f.diagonal_invariant g H
  have hz : (0:ℝ) ∈ Icc (0:ℝ) 1 := by norm_num
  have hC : HasDerivWithinAt (fun s => f.scalar (U s)) 0 (Icc (0:ℝ) 1) 0 :=
    (hasDerivAt_const 0 (f.scalar A)).hasDerivWithinAt.congr hConst (hConst hz)
  have hdU : UniqueDiffWithinAt ℝ (Icc (0:ℝ) 1) 0 := (uniqueDiffOn_Icc (show (0:ℝ) < 1 by norm_num)) 0 hz
  have he := (hD.derivWithin hdU).symm.trans (hC.derivWithin hdU)
  change fderiv ℝ f.scalar (U 0) W = 0 at he
  rwa [hU0] at he

def nativeJointProfile {K : Representative} (G : IntrinsicGenerator K) :
    AmbientClassFunction G.arity := (captureActualFixedArityCylinder G).profileRealization

def originalEndpointDuhamelRow {K : Representative} (G : IntrinsicGenerator K)
    (A B : SmoothConnection K) (z : ℂ) (hz : ‖z‖ ≤ 1) (δ t : ℝ)
    (i : Fin G.arity) : Matrix2 :=
  -((intrinsicHolonomyTuple G A z hz i : Matrix2) *
      ((nativeSlotSeamTransport G A z hz δ i t)ᴴ * physicalCoefficient G.tori B i z t *
        nativeSlotSeamTransport G A z hz δ i t))

def nativeJointScalarRead {K : Representative} (G : IntrinsicGenerator K)
    (A B : SmoothConnection K) (z : ℂ) (hz : ‖z‖ ≤ 1) (δ t : ℝ) : ℝ :=
  fderiv ℝ (nativeJointProfile G).scalar (fun i => (intrinsicHolonomyTuple G A z hz i : Matrix2))
    (originalEndpointDuhamelRow G A B z hz δ t)

def ExpectedB2900OriginalActualSummedSignedSeam : Prop :=
  ∀ {K : Representative} (G : IntrinsicGenerator K) (A B : SmoothConnection K)
    (z : ℂ) (hz : ‖z‖ ≤ 1) (δ : ℝ), 0 < δ → δ < G.tori.eta → δ ≤ 1/4 →
    ∀ (t : ℝ), |t| < δ →
      let H := intrinsicHolonomyTuple G A z hz
      let j : Fin G.arity := ⟨0,G.arity_pos⟩
      let W := nativeSlotSeamTransport G A z hz δ j t
      let X := Wᴴ * physicalCoefficient G.tori B j z t * W
      X ∈ su2 ∧
      (nativeJointProfile G).scalar (fun i => (H i : Matrix2)) = G.class_function.scalar H ∧
      (∀ i, originalEndpointDuhamelRow G A B z hz δ t i = -((H i : Matrix2) * X) ∧
        originalEndpointDuhamelRow G A B z hz δ (t+1) i = -(X * (H i : Matrix2))) ∧
      nativeJointScalarRead G A B z hz δ t = nativeJointScalarRead G A B z hz δ (t+1) ∧
      G.disk_density.density z * nativeJointScalarRead G A B z hz δ t =
        G.disk_density.density z * nativeJointScalarRead G A B z hz δ (t+1)

theorem the_original_joint_class_has_its_actual_summed_signed_overlap :
    ExpectedB2900OriginalActualSummedSignedSeam := by
  intro K G A B z hz δ hδ hη hsmall t ht
  dsimp only
  let H := intrinsicHolonomyTuple G A z hz
  let j : Fin G.arity := ⟨0,G.arity_pos⟩
  let W := nativeSlotSeamTransport G A z hz δ j t
  let X := Wᴴ * physicalCoefficient G.tori B j z t * W
  have hh (i : Fin G.arity) :=
    the_original_common_arc_has_its_actual_synchronized_signed_transport G A B z hz δ hδ hη hsmall t ht i j
  let w : SU2 := ⟨W,(hh j).2.2.2.2.2.1⟩
  have hX : X ∈ su2 :=
    original_star_mul_adjoint_mem_su2 w _ (physicalCoefficient_mem_su2 G.tori B j z t)
  have hVals := actual_captured_profile_realizes_the_native_class K G.arity (captureActualFixedArityCylinder G) H
  have hMat (i : Fin G.arity) :
      originalEndpointDuhamelRow G A B z hz δ t i = -((H i : Matrix2) * X) ∧
      originalEndpointDuhamelRow G A B z hz δ (t+1) i = -(X * (H i : Matrix2)) := by
    rcases hh i with ⟨_,_,hD,hDp,hU,_,hUp⟩
    constructor
    · simp only [originalEndpointDuhamelRow,hD,hU,H,X,W]
    · have hH : (H i : Matrix2) * (H i : Matrix2)ᴴ = 1 :=
        Matrix.mem_unitaryGroup_iff.mp (Matrix.mem_specialUnitaryGroup_iff.mp (H i).property).1
      unfold originalEndpointDuhamelRow
      rw [hDp,hUp,hU,hD]
      change -((H i : Matrix2) * ((W * (H i : Matrix2))ᴴ *
        physicalCoefficient G.tori B j z t * (W * (H i : Matrix2)))) = _
      rw [Matrix.conjTranspose_mul]
      congr 1
      calc
        (H i : Matrix2) * (((H i : Matrix2)ᴴ * Wᴴ) * physicalCoefficient G.tori B j z t *
            (W * (H i : Matrix2))) = ((H i : Matrix2) * (H i : Matrix2)ᴴ) * (X * (H i : Matrix2)) := by
          simp only [X,mul_assoc]
        _ = _ := by rw [hH,one_mul]
  have hEq : nativeJointScalarRead G A B z hz δ t = nativeJointScalarRead G A B z hz δ (t+1) := by
    let d := fderiv ℝ (nativeJointProfile G).scalar (fun i => (H i : Matrix2))
    let left := originalEndpointDuhamelRow G A B z hz δ t
    let right := originalEndpointDuhamelRow G A B z hz δ (t+1)
    have he : left - right = fun i => X * (H i : Matrix2) - (H i : Matrix2) * X := by
      funext i
      change originalEndpointDuhamelRow G A B z hz δ t i -
        originalEndpointDuhamelRow G A B z hz δ (t+1) i = _
      rw [(hMat i).1,(hMat i).2]
      abel
    have h0 : d (left - right) = 0 := by
      rw [he]
      exact actual_diagonal_class_derivative_kills_the_common_commutator (nativeJointProfile G) H X hX
    rw [map_sub] at h0
    exact sub_eq_zero.mp h0
  exact ⟨hX,hVals,hMat,hEq,congrArg (fun v : ℝ => G.disk_density.density z * v) hEq⟩


/-- The analytic row above is not just analogous to the original variation:
its unit interval integral is literally the published original signed endpoint
Duhamel operator, with the exact original curve coefficients. -/
theorem actual_slot_row_integrates_to_the_original_signed_endpoint_Duhamel
    {K : Representative} (G : IntrinsicGenerator K) (A B : SmoothConnection K)
    (z : ℂ) (hz : ‖z‖ ≤ 1) (δ : ℝ) (hδ : δ ∈ Icc (0:ℝ) 1) (i : Fin G.arity) :
    let a := actualShiftedNativeMatrixPath (physicalCoefficient G.tori A i z)
      (physicalCoefficient_continuous G.tori A i z hz) 0
    let b := actualShiftedNativeMatrixPath (physicalCoefficient G.tori B i z)
      (physicalCoefficient_continuous G.tori B i z hz) 0
    let ha := actualShiftedNativeMatrixPath_mem (physicalCoefficient G.tori A i z)
      (physicalCoefficient_continuous G.tori A i z hz)
      (physicalCoefficient_mem_su2 G.tori A i z) 0
    actualSignedEndpointDuhamel a ha b =
      ∫ t in Icc (0:ℝ) 1, originalEndpointDuhamelRow G A B z hz δ t i := by
  let a := actualShiftedNativeMatrixPath (physicalCoefficient G.tori A i z)
    (physicalCoefficient_continuous G.tori A i z hz) 0
  let b := actualShiftedNativeMatrixPath (physicalCoefficient G.tori B i z)
    (physicalCoefficient_continuous G.tori B i z hz) 0
  let ha := actualShiftedNativeMatrixPath_mem (physicalCoefficient G.tori A i z)
    (physicalCoefficient_continuous G.tori A i z hz) (physicalCoefficient_mem_su2 G.tori A i z) 0
  let U := nonflatMatrixTransport a ha
  let Y := actualOrderedInsertion (actualCompactTransportAdjoint a ha) (actualCompactTransport a ha) b
  let L : Matrix2 →L[ℝ] Matrix2 := -(matrixLeftMultiplication (U 1))
  let I₁ := Icc (0:ℝ) 1
  have hInt : IntegrableOn (matrixTimeExtend Y) I₁ :=
    (matrixTimeExtend Y).continuous.continuousOn.integrableOn_compact isCompact_Icc
  have hFormula : actualSignedEndpointDuhamel a ha b =
      -(U 1 * (∫ t in I₁, matrixTimeExtend Y t)) := by
    rw [actualSignedEndpointDuhamel_apply,matrixTimePrimitive_apply]
    change -(U 1 * (∫ t in (0:ℝ)..1, matrixTimeExtend Y t)) = _
    rw [intervalIntegral.integral_of_le zero_le_one,← integral_Icc_eq_integral_Ioc]
  change actualSignedEndpointDuhamel a ha b = _
  rw [hFormula]
  change L (∫ t in I₁, matrixTimeExtend Y t) = _
  rw [← L.integral_comp_comm hInt]
  apply setIntegral_congr_fun measurableSet_Icc
  intro t ht
  let τ : I := ⟨t,ht⟩
  have hY : matrixTimeExtend Y t = (U t)ᴴ * physicalCoefficient G.tori B i z t * U t := by
    change matrixTimeExtend Y (τ:ℝ) = _
    rw [matrixTimeExtend_coe,actualOrderedInsertion_apply]
    change (U t)ᴴ * physicalCoefficient G.tori B i z (0+t) * U t = _
    rw [zero_add]
  have hH : U 1 = (intrinsicHolonomyTuple G A z hz i : Matrix2) :=
    actual_unshifted_endpoint_is_the_original_intrinsic_tuple G A z hz i
  have hU : nativeSlotSeamTransport G A z hz δ i t = U t :=
    actual_shift_back_path _ _ _ δ hδ ht
  change -(U 1 * matrixTimeExtend Y t) = originalEndpointDuhamelRow G A B z hz δ t i
  rw [hY,hH]
  unfold originalEndpointDuhamelRow
  rw [hU]

/-- Finite joint differentiation is exactly the sum of actual slot reads,
without requiring the scalar class to split as a sum of independent classes. -/
theorem actual_tuple_derivative_is_the_sum_of_its_single_slot_reads
    {r : ℕ} (d : (Fin r → Matrix2) →L[ℝ] ℝ) (v : Fin r → Matrix2) :
    d v = ∑ i : Fin r, d (Pi.single i (v i)) := by
  classical
  rw [← map_sum]
  congr 1
  funext i
  simp [Finset.sum_apply,Pi.single_apply]

theorem native_signed_slot_sums_have_the_same_value_on_the_full_open_arc
    {K : Representative} (G : IntrinsicGenerator K) (A B : SmoothConnection K)
    (z : ℂ) (hz : ‖z‖ ≤ 1) (δ : ℝ) (hδ : 0 < δ) (hη : δ < G.tori.eta) (hsmall : δ ≤ 1/4)
    (t : ℝ) (ht : |t| < δ) :
    let f := nativeJointProfile G
    let H := intrinsicHolonomyTuple G A z hz
    let d := fderiv ℝ f.scalar (fun i => (H i : Matrix2))
    let L := originalEndpointDuhamelRow G A B z hz δ t
    let R := originalEndpointDuhamelRow G A B z hz δ (t+1)
    G.disk_density.density z * (∑ i : Fin G.arity, d (Pi.single i (L i))) =
      G.disk_density.density z * (∑ i : Fin G.arity, d (Pi.single i (R i))) := by
  dsimp only
  rw [← actual_tuple_derivative_is_the_sum_of_its_single_slot_reads,
      ← actual_tuple_derivative_is_the_sum_of_its_single_slot_reads]
  exact (the_original_joint_class_has_its_actual_summed_signed_overlap G A B z hz δ hδ hη hsmall t ht).2.2.2.2

/-- The same actual cutoff chosen by B2896, applied to the same tori and
class, not a hypothetical density. No convergence at the closed boundary
and no unrestricted infinite sum assertion are used. -/
theorem actual_normalized_interior_replacements_keep_the_original_summed_seam
    {K : Representative} (G : IntrinsicGenerator K) :
    ∃ (R : ℕ → ℝ) (D : ℕ → IntrinsicDiskForm), ∀ n,
      0 < R n ∧ R n < 1 ∧ ContDiff ℝ ∞ (D n).density ∧ HasCompactSupport (D n).density ∧
      (∀ z : ℂ, R n ≤ ‖z‖ → (D n).density z = 0) ∧
      (∫ z in Metric.closedBall (0:ℂ) 1, (D n).density z) = 1 ∧
      ∀ (A B : SmoothConnection K) (z : ℂ) (hz : ‖z‖ ≤ 1)
        (δ : ℝ), 0 < δ → δ < G.tori.eta → δ ≤ 1/4 → ∀ t : ℝ, |t| < δ →
          let G' := {G with disk_density := D n}
          (D n).density z * nativeJointScalarRead G' A B z hz δ t =
            (D n).density z * nativeJointScalarRead G' A B z hz δ (t+1) := by
  obtain ⟨_,R,D,hR,_,_,_,_,hD,_⟩ :=
    actual_normalized_interior_cutoffs_with_their_original_signed_multiplier K G
  refine ⟨R,D,?_⟩
  intro n
  rcases hD n with ⟨hSm,hCp,_,h0,hNorm⟩
  refine ⟨(hR n).1,(hR n).2.1,hSm,hCp,h0,hNorm,?_⟩
  intro A B z hz δ hd hη hSmall t ht
  let G' := {G with disk_density := D n}
  exact (the_original_joint_class_has_its_actual_summed_signed_overlap G' A B z hz δ hd hη hSmall t ht).2.2.2.2


run_cmd do
  IO.eprintln "B2900_ORIGINAL_WHOLE_STAGE SIGNED_JOINT_CLASS_BEFORE_PHYSICAL"


/-- Covariance of the *actual intrinsic directional derivative* under one
fixed simultaneous conjugation. Both compared curves stay in SU2. -/
private theorem original_class_derivative_left_conjugation
    {r : ℕ} (f : AmbientClassFunction r) (h : Fin r → SU2) (g : SU2)
    (X : Matrix2) (hX : X ∈ su2) :
    let H := fun i => (h i : Matrix2)
    let Q := fun i => (g : Matrix2) * H i * (g : Matrix2)ᴴ
    let Y := (g : Matrix2) * X * (g : Matrix2)ᴴ
    fderiv ℝ f.scalar H (fun i => -(H i * X)) =
      fderiv ℝ f.scalar Q (fun i => -(Q i * Y)) := by
  dsimp only
  let H : Fin r → Matrix2 := fun i => (h i : Matrix2)
  let Q : Fin r → Matrix2 := fun i => (g : Matrix2) * H i * (g : Matrix2)ᴴ
  let Y := (g : Matrix2) * X * (g : Matrix2)ᴴ
  let c := shortGenerator (-X)
  let hc := shortGenerator_mem (-X) (su2.neg_mem hX)
  let V := nonflatMatrixTransport c hc
  let U : ℝ → Fin r → Matrix2 := fun s i => H i * V s
  let W : ℝ → Fin r → Matrix2 := fun s i => (g : Matrix2) * U s i * (g : Matrix2)ᴴ
  let S := Icc (0:ℝ) 1
  have h0 : V 0 = 1 := nonflatMatrixTransport_initial c hc
  have hU0 : U 0 = H := by funext i; simp only [U,h0,mul_one]
  have hW0 : W 0 = Q := by funext i; simp only [W,hU0,Q]
  have hd : HasDerivWithinAt V (-X) S 0 := nativeConjugatingPath_deriv (-X) (su2.neg_mem hX)
  have hUd : HasDerivWithinAt U (fun i => -(H i * X)) S 0 := by
    apply hasDerivWithinAt_pi.mpr
    intro i
    have hh : HasDerivWithinAt (fun _ : ℝ => H i) 0 S 0 :=
      (hasDerivAt_const 0 (H i)).hasDerivWithinAt
    simpa only [U,mul_neg,zero_mul,zero_add] using matrix_hasDerivWithinAt_mul hh hd
  have hgU : (g : Matrix2)ᴴ * (g : Matrix2) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp (Matrix.mem_specialUnitaryGroup_iff.mp g.property).1
  have hWd : HasDerivWithinAt W (fun i => -(Q i * Y)) S 0 := by
    apply hasDerivWithinAt_pi.mpr
    intro i
    have hL : HasDerivWithinAt (fun _ : ℝ => (g : Matrix2)) 0 S 0 :=
      (hasDerivAt_const 0 (g : Matrix2)).hasDerivWithinAt
    have hR : HasDerivWithinAt (fun _ : ℝ => (g : Matrix2)ᴴ) 0 S 0 :=
      (hasDerivAt_const 0 ((g : Matrix2)ᴴ)).hasDerivWithinAt
    have hh := matrix_hasDerivWithinAt_mul
      (matrix_hasDerivWithinAt_mul hL (hasDerivWithinAt_pi.mp hUd i)) hR
    apply hh.congr_deriv
    simp only [mul_zero,zero_mul,zero_add,add_zero,mul_neg,neg_mul,Q,Y]
    congr 1
    calc
      (g : Matrix2) * (H i * X) * (g : Matrix2)ᴴ =
        (g : Matrix2) * (H i * (1 * (X * (g : Matrix2)ᴴ))) := by simp only [one_mul,mul_assoc]
      _ = _ := by
        rw [← hgU]
        simp only [mul_assoc]
  have hF := ((f.smooth.differentiable (by simp)).differentiableAt
     (x := U 0)).hasFDerivAt.comp_hasDerivWithinAt 0 hUd
  have hE := ((f.smooth.differentiable (by simp)).differentiableAt
     (x := W 0)).hasFDerivAt.comp_hasDerivWithinAt 0 hWd
  have eqOn : EqOn (fun s => f.scalar (U s)) (fun s => f.scalar (W s)) S := by
    intro s hs
    let q : SU2 := ⟨V s,nonflatMatrixTransport_mem_SU2 c hc hs⟩
    let P : Fin r → SU2 := fun i => h i * q
    have pEq : U s = fun i => (P i : Matrix2) := rfl
    have qEq : W s = fun i => ((g * P i * g⁻¹ : SU2) : Matrix2) := by
      funext i
      change (g : Matrix2) * (P i : Matrix2) * (g : Matrix2)ᴴ =
        (g : Matrix2) * (P i : Matrix2) * ((g⁻¹ : SU2) : Matrix2)
      rw [actualNativeSU2_inverse_is_star g] <;> rfl
    change f.scalar (U s) = f.scalar (W s)
    rw [pEq,qEq]
    exact (f.diagonal_invariant g P).symm
  have hz : (0:ℝ) ∈ S := by norm_num [S]
  have hdU : UniqueDiffWithinAt ℝ S 0 := (uniqueDiffOn_Icc (show (0:ℝ) < 1 by norm_num)) 0 hz
  have eq := (hF.derivWithin hdU).symm.trans ((hE.congr eqOn (eqOn hz)).derivWithin hdU)
  rwa [hU0,hW0] at eq

local notation "D3" => ℝ × ℂ
local notation "Rows" => ActualPhysicalMatrixRows

def nativeRebasedTuple {K : Representative} (G : IntrinsicGenerator K)
    (A : SmoothConnection K) (x : D3) : Fin G.arity → Matrix2 :=
  fun i => actualOriginalInteriorRebasedHolonomy (nativeSlot G.tori i) A x

private theorem actual_rebased_tuple_reads_the_same_common_transport
    {K : Representative} (G : IntrinsicGenerator K) (A : SmoothConnection K)
    (z : ℂ) (hz : ‖z‖ ≤ 1) (δ : ℝ) (hδ : 0 < δ) (hη : δ < G.tori.eta)
    (hsmall : δ ≤ 1/4) (t : ℝ) (ht : |t| < δ) :
    let H := intrinsicHolonomyTuple G A z hz
    let j : Fin G.arity := ⟨0,G.arity_pos⟩
    let U := nativeSlotSeamTransport G A z hz δ j t
    nativeRebasedTuple G A (t,z) = fun i => U * (H i : Matrix2) * Uᴴ := by
  dsimp only
  let H := intrinsicHolonomyTuple G A z hz
  let j : Fin G.arity := ⟨0,G.arity_pos⟩
  let U := nativeSlotSeamTransport G A z hz δ j t
  have hδ' : δ ∈ Icc (0:ℝ) 1 := ⟨hδ.le,by linarith⟩
  funext i
  let q := nativeSlot G.tori i
  let Q := physicalCoefficient G.tori A i z
  let hQ := physicalCoefficient_continuous G.tori A i z hz
  let hSQ := physicalCoefficient_mem_su2 G.tori A i z
  have hNative (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
      actualOriginalInteriorRebasedHolonomy q A (s,z) =
        nativeSlotSeamTransport G A z hz δ i s * (H i : Matrix2) *
          (nativeSlotSeamTransport G A z hz δ i s)ᴴ := by
    change (if h : ‖z‖ ≤ 1 then actualRebasedMatrixHolonomy Q hQ hSQ s else 0) = _
    rw [dif_pos hz]
    have h := actualOriginalRebasedMatrixHolonomy_is_its_chronological_insertion Q hQ hSQ
      (actualOriginalCoefficient_is_periodic q A z hz) hs
    have h1 : nonflatMatrixTransport (actualShiftedNativeMatrixPath Q hQ 0)
        (actualShiftedNativeMatrixPath_mem Q hQ hSQ 0) 1 = (H i : Matrix2) :=
      actual_unshifted_endpoint_is_the_original_intrinsic_tuple G A z hz i
    have hS := actual_shift_back_path Q hQ hSQ δ hδ' hs
    change actualRebasedMatrixHolonomy Q hQ hSQ s =
      physicalSeamTransport Q hQ hSQ δ s * (H i : Matrix2) * (physicalSeamTransport Q hQ hSQ δ s)ᴴ
    simpa only [← hS,h1] using h
  have hArc := the_original_common_arc_has_its_actual_synchronized_signed_transport G A A z hz δ hδ hη hsmall t ht i j
  have hCommon : nativeSlotSeamTransport G A z hz δ i t = U := hArc.2.2.2.2.1
  change actualOriginalInteriorRebasedHolonomy q A (t,z) = _
  by_cases hpos : 0 ≤ t
  · exact (hNative t ⟨hpos,by linarith [(abs_lt.mp ht).2]⟩).trans
      (by rw [hCommon])
  · have hs : t+1 ∈ Icc (0:ℝ) 1 := ⟨by linarith [(abs_lt.mp ht).1],by linarith⟩
    have hu : (H i : Matrix2) * (H i : Matrix2)ᴴ = 1 :=
      Matrix.mem_unitaryGroup_iff.mp (Matrix.mem_specialUnitaryGroup_iff.mp (H i).property).1
    calc
      actualOriginalInteriorRebasedHolonomy q A (t,z) =
          actualOriginalInteriorRebasedHolonomy q A (t+1,z) :=
        (actualOriginalInteriorRebasedHolonomy_periodic_on_closed_disk q A z hz t).symm
      _ = (U * (H i : Matrix2)) * (H i : Matrix2) * (U * (H i : Matrix2))ᴴ := by
        rw [hNative _ hs,hArc.2.2.2.2.2.2,hCommon]
      _ = U * (H i : Matrix2) * Uᴴ := by
        rw [Matrix.conjTranspose_mul]
        calc
          _ = (U * (H i : Matrix2)) * (((H i : Matrix2) * (H i : Matrix2)ᴴ) * Uᴴ) := by
            simp only [mul_assoc]
          _ = _ := by rw [hu,one_mul]

private def nativeLocalRebasedDuhamelCLM {r : ℕ} (Q : Fin r → Matrix2) :
    Matrix2 →L[ℝ] (Fin r → Matrix2) :=
  ContinuousLinearMap.pi fun i => -(matrixLeftMultiplication (Q i))

def nativeCommonPhysicalScalarDifferential {K : Representative} (G : IntrinsicGenerator K)
    (A : SmoothConnection K) (x : D3) : Matrix2 →L[ℝ] ℝ :=
  (fderiv ℝ (nativeJointProfile G).scalar (nativeRebasedTuple G A x)).comp
    (nativeLocalRebasedDuhamelCLM (nativeRebasedTuple G A x))

private theorem actual_native_common_physical_scalar_reads_the_same_seam
    {K : Representative} (G : IntrinsicGenerator K) (A B : SmoothConnection K)
    (z : ℂ) (hz : ‖z‖ ≤ 1) (δ : ℝ) (hδ : 0 < δ) (hη : δ < G.tori.eta)
    (hsmall : δ ≤ 1/4) (t : ℝ) (ht : |t| < δ) :
    let j : Fin G.arity := ⟨0,G.arity_pos⟩
    nativeJointScalarRead G A B z hz δ t =
      nativeCommonPhysicalScalarDifferential G A (t,z) (physicalCoefficient G.tori B j z t) := by
  dsimp only
  let H := intrinsicHolonomyTuple G A z hz
  let j : Fin G.arity := ⟨0,G.arity_pos⟩
  let U := nativeSlotSeamTransport G A z hz δ j t
  let D := physicalCoefficient G.tori B j z t
  let X := Uᴴ * D * U
  let g : SU2 := ⟨U,(the_original_common_arc_has_its_actual_synchronized_signed_transport
    G A B z hz δ hδ hη hsmall t ht j j).2.2.2.2.2.1⟩
  have hUX : U * X * Uᴴ = D := by
    have hUnit : U * Uᴴ = 1 :=
      Matrix.mem_unitaryGroup_iff.mp (Matrix.mem_specialUnitaryGroup_iff.mp g.property).1
    calc
      U * X * Uᴴ = (U * Uᴴ) * D * (U * Uᴴ) := by simp only [X,mul_assoc]
      _ = D := by rw [hUnit,one_mul,mul_one]
  obtain ⟨hX,_,hRow,_,_⟩ := the_original_joint_class_has_its_actual_summed_signed_overlap G A B z hz δ hδ hη hsmall t ht
  have hCov := original_class_derivative_left_conjugation (nativeJointProfile G) H g X hX
  have hR : nativeRebasedTuple G A (t,z) = fun i => U * (H i : Matrix2) * Uᴴ :=
    actual_rebased_tuple_reads_the_same_common_transport G A z hz δ hδ hη hsmall t ht
  have hL : originalEndpointDuhamelRow G A B z hz δ t = fun i => -((H i : Matrix2) * X) :=
    funext fun i => (hRow i).1
  unfold nativeJointScalarRead nativeCommonPhysicalScalarDifferential
  rw [hL,hR]
  change fderiv ℝ (nativeJointProfile G).scalar (fun i => (H i : Matrix2))
        (fun i => -((H i : Matrix2) * X)) =
    fderiv ℝ (nativeJointProfile G).scalar (fun i => U * (H i : Matrix2) * Uᴴ)
        (fun i => -((U * (H i : Matrix2) * Uᴴ) * D))
  change fderiv ℝ (nativeJointProfile G).scalar (fun i => (H i : Matrix2))
        (fun i => -((H i : Matrix2) * X)) =
    fderiv ℝ (nativeJointProfile G).scalar (fun i => U * (H i : Matrix2) * Uᴴ)
        (fun i => -((U * (H i : Matrix2) * Uᴴ) * (U * X * Uᴴ))) at hCov
  rwa [hUX] at hCov

run_cmd do
  IO.eprintln "B2900_ORIGINAL_WHOLE_STAGE SAME_REBASED_COMMON_CLASS_READ"


private def traceDualOfActualLieRead (L : Matrix2 →L[ℝ] ℝ) : Matrix2 :=
  coordinateMatrix (L H, (L (X 1) : ℂ) + Complex.I * (L (X Complex.I) : ℂ))

private theorem negative_half_trace_of_two_actual_coordinate_matrices (p q : ℝ × ℂ) :
    -actualHalfRealTrace (coordinateMatrix p * coordinateMatrix q) =
      p.1*q.1 + p.2.re*q.2.re + p.2.im*q.2.im := by
  simp [actualHalfRealTrace_apply,coordinateMatrix, Matrix.trace, Matrix.mul_apply,
    Fin.sum_univ_two, Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.neg_re,
    Complex.neg_im, Complex.star_def]
  ring

private theorem coordinateMatrix_splits_into_the_actual_three_generators (p : ℝ × ℂ) :
    coordinateMatrix p = p.1 • H + p.2.re • X 1 + p.2.im • X Complex.I := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [coordinateMatrix,H,X,Complex.real_smul,Complex.mul_re,Complex.mul_im,Complex.star_def] <;>
    ring

private theorem traceDualOfActualLieRead_reads_exactly
    (L : Matrix2 →L[ℝ] ℝ) (Y : Matrix2) (hY : Y ∈ su2) :
    -actualHalfRealTrace (traceDualOfActualLieRead L * Y) = L Y := by
  let q := matrixCoordinates Y
  have hq : coordinateMatrix q = Y := coordinateMatrix_matrixCoordinates (⟨Y,hY⟩ : su2)
  rw [← hq,traceDualOfActualLieRead,negative_half_trace_of_two_actual_coordinate_matrices,
      coordinateMatrix_splits_into_the_actual_three_generators q]
  simp [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im] <;> ring

private theorem actual_canonical_trace_dual_smooth {U : Set D3} {L : D3 → (Matrix2 →L[ℝ] ℝ)}
    (h0 : ContDiffOn ℝ ∞ (fun x => L x H) U)
    (h1 : ContDiffOn ℝ ∞ (fun x => L x (X 1)) U)
    (h2 : ContDiffOn ℝ ∞ (fun x => L x (X Complex.I)) U) :
    ContDiffOn ℝ ∞ (fun x => traceDualOfActualLieRead (L x)) U := by
  have h : (fun x => traceDualOfActualLieRead (L x)) =
      (fun x => (L x H) • H + (L x (X 1)) • X 1 + (L x (X Complex.I)) • X Complex.I) := by
    funext x
    unfold traceDualOfActualLieRead
    rw [coordinateMatrix_splits_into_the_actual_three_generators]
    simp [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im]
  rw [h]
  exact ((h0.smul contDiffOn_const).add (h1.smul contDiffOn_const)).add (h2.smul contDiffOn_const)

private theorem actual_native_common_spatial_class_direction_contDiffOn
    {K : Representative} (G : IntrinsicGenerator K) (A : SmoothConnection K) (E : Matrix2) :
    ContDiffOn ℝ ∞ (fun x => nativeCommonPhysicalScalarDifferential G A x E)
      ((Set.univ : Set ℝ) ×ˢ Metric.ball (0:ℂ) 1) := by
  have hQ : ContDiffOn ℝ ∞ (nativeRebasedTuple G A) ((Set.univ : Set ℝ) ×ˢ Metric.ball (0:ℂ) 1) :=
    contDiffOn_pi.mpr (fun i => actualOriginalInteriorRebasedHolonomy_contDiffOn (nativeSlot G.tori i) A)
  have hφ : ContDiff ℝ ∞ (nativeJointProfile G).scalar := (nativeJointProfile G).smooth
  have hL := (hφ.fderiv_right (m := ∞) (by simp)).comp_contDiffOn hQ
  let T : Matrix2 →L[ℝ] Matrix2 := (ContinuousLinearMap.apply ℝ Matrix2 E).comp matrixLeftMultiplication
  have hR : ContDiffOn ℝ ∞
    (fun x => nativeLocalRebasedDuhamelCLM (nativeRebasedTuple G A x) E)
      ((Set.univ : Set ℝ) ×ˢ Metric.ball (0:ℂ) 1) := by
    apply contDiffOn_pi.mpr
    intro i
    have hi := T.contDiff.comp_contDiffOn (actualOriginalInteriorRebasedHolonomy_contDiffOn (nativeSlot G.tori i) A)
    simpa only [nativeLocalRebasedDuhamelCLM,ContinuousLinearMap.pi_apply,ContinuousLinearMap.neg_apply,
      nativeRebasedTuple,T,Function.comp_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.apply_apply] using hi.neg
  exact hL.clm_apply hR

def nativeCommonSeamPackedDirection {K : Representative} (ν : ℕ) (G : IntrinsicGenerator K)
    (A : SmoothConnection K) (x : D3) : Rows :=
  let j : Fin G.arity := ⟨0,G.arity_pos⟩
  let u := actualNativeInteriorTangentBank (nativeSlot G.tori j) x
  fun i => patchedConeCoframe K (ν:ℝ) 1 u.proj i u.2 •
    traceDualOfActualLieRead (nativeCommonPhysicalScalarDifferential G A x)

private theorem nativeCommonSeamPackedDirection_mem_su2
    {K : Representative} (ν : ℕ) (G : IntrinsicGenerator K) (A : SmoothConnection K) (x : D3) (i : Fin 3) :
    nativeCommonSeamPackedDirection ν G A x i ∈ su2 := by
  unfold nativeCommonSeamPackedDirection traceDualOfActualLieRead
  exact su2.smul_mem _ (coordinateMatrix_mem_su2 _)

private theorem nativeCommonSeamPackedDirection_contDiffOn
    {K : Representative} (ν : ℕ) (hν : (ν:ℝ) ≠ 0) (G : IntrinsicGenerator K) (A : SmoothConnection K) :
    ContDiffOn ℝ ∞ (nativeCommonSeamPackedDirection ν G A)
      ((Set.univ : Set ℝ) ×ˢ Metric.ball (0:ℂ) 1) := by
  let j : Fin G.arity := ⟨0,G.arity_pos⟩
  apply contDiffOn_pi.mpr
  intro i
  have hc := contMDiffOn_iff_contDiffOn.mp
    ((patchedConeCoframe_contMDiff K hν 1 i).comp_contMDiffOn
      (actualNativeInteriorTangentBank_contMDiffOn (nativeSlot G.tori j)))
  have hE := actual_native_common_spatial_class_direction_contDiffOn G A
  have hs := actual_canonical_trace_dual_smooth (hE H) (hE (X 1)) (hE (X Complex.I))
  exact hc.smul hs

private theorem nativeCommonSeamPackedDirection_reads_original_test
    {K : Representative} (ν : ℕ) (hν : (ν:ℝ) ≠ 0) (G : IntrinsicGenerator K)
    (A B : SmoothConnection K) (x : D3) :
    let j : Fin G.arity := ⟨0,G.arity_pos⟩
    let q := nativeSlot G.tori j
    actualPhysicalRowTest ν B (q.q 0 x) (nativeCommonSeamPackedDirection ν G A x) =
      nativeCommonPhysicalScalarDifferential G A x (physicalCoefficient G.tori B j x.2 x.1) := by
  dsimp only
  let j : Fin G.arity := ⟨0,G.arity_pos⟩
  let q := nativeSlot G.tori j
  let Y := traceDualOfActualLieRead (nativeCommonPhysicalScalarDifferential G A x)
  rw [actualPhysicalRowTest_apply]
  exact (actualPairedFramePack_is_original_spatial_trace ν hν B (q.curve 0 x.2 x.1)
      (realCurveTangent (𝓡 3) (q.curve 0 x.2) x.1) Y).trans
    (traceDualOfActualLieRead_reads_exactly _ _ (physicalCoefficient_mem_su2 G.tori B j x.2 x.1))

private theorem originalSeamCutoffDisks_preserve_support
    (ρ : IntrinsicDiskForm) (R : ℝ) (hR0 : ∀ z : ℂ, R ≤ ‖z‖ → ρ.density z = 0) :
    tsupport ρ.density ⊆ Metric.closedBall (0:ℂ) R := by
  apply closure_minimal _ Metric.isClosed_closedBall
  intro z hz
  rw [Metric.mem_closedBall,dist_zero_right]
  apply le_of_not_ge
  exact fun h => hz (hR0 z h)

run_cmd do
  IO.eprintln "B2900_ORIGINAL_WHOLE_STAGE PHYSICAL_DUAL_SIGNED_COFRAME_READY"


def actualLocalizedSignedSeamRow {K : Representative} (G : IntrinsicGenerator K)
    (A B : SmoothConnection K) (δ : ℝ) (ζ : ℝ → ℝ) (late : Bool) (x : D3) : ℝ :=
  if hz : ‖x.2‖ ≤ 1 then ζ x.1 * G.disk_density.density x.2 *
    nativeJointScalarRead G A B x.2 hz δ (if late then x.1+1 else x.1)
  else 0

def ExpectedB2900OriginalCommonSeamPhysicalPush : Prop :=
  ∀ {K : Representative} (G : IntrinsicGenerator K) (A : SmoothConnection K)
    (ν : ℕ), (ν:ℝ) ≠ 0 → ∀ (R : ℝ), 0 < R → R < 1 →
      ContDiff ℝ ∞ G.disk_density.density → (∀ z : ℂ, R ≤ ‖z‖ → G.disk_density.density z = 0) →
    ∀ (δ : ℝ), 0 < δ → δ < G.tori.eta → δ ≤ 1/4 →
    ∀ (ζ : ℝ → ℝ), ContDiff ℝ ∞ ζ → tsupport ζ ⊆ Ioo (-δ) δ →
    ∃ F : SmoothConnection K,
      (∀ p : Complement K,
        p ∉ G.tori.q ⟨0,G.arity_pos⟩ '' (Icc (-1:ℝ) 1 ×ˢ Metric.closedBall (0:ℂ) R) →
        ∀ u : TangentSpace (𝓡 3) p, F.val p u = 0) ∧
      ∀ B : SmoothConnection K,
        actualLocalizedSignedSeamRow G A B δ ζ false = actualLocalizedSignedSeamRow G A B δ ζ true ∧
        Integrable (actualLocalizedSignedSeamRow G A B δ ζ false) volume ∧
        Integrable (tracePairingDensity ν F B) (patchedConeMeasure K (ν:ℝ)) ∧
        (∫ x : D3, actualLocalizedSignedSeamRow G A B δ ζ false x) =
          ∫ p, tracePairingDensity ν F B p ∂patchedConeMeasure K (ν:ℝ)

theorem the_native_joint_common_seam_has_its_actual_local_physical_push :
    ExpectedB2900OriginalCommonSeamPhysicalPush := by
  intro K G A ν hν R hR hR1 hρ hρ0 δ hδ hη hSmall ζ hζ hSuppζ
  let j : Fin G.arity := ⟨0,G.arity_pos⟩
  let q := nativeSlot G.tori j
  let C := Icc (-1:ℝ) 1 ×ˢ Metric.closedBall (0:ℂ) R
  let S := (Set.univ : Set ℝ) ×ˢ Metric.ball (0:ℂ) 1
  let μ := patchedConeMeasure K (ν:ℝ)
  let c : D3 → ℝ := fun x => ζ x.1 * G.disk_density.density x.2
  let Bk : D3 → Rows := fun x => c x • nativeCommonSeamPackedDirection ν G A x
  have hc : ContDiff ℝ ∞ c := (hζ.comp contDiff_fst).mul (hρ.comp contDiff_snd)
  have hSUP := actualCutoffProduct_tsupport ζ G.disk_density.density
  have hSupportC : tsupport c ⊆ C := by
    intro x hx
    have ht := hSuppζ (hSUP hx).1
    exact ⟨⟨by linarith [ht.1],by linarith [ht.2]⟩,
      originalSeamCutoffDisks_preserve_support G.disk_density R hρ0 (hSUP hx).2⟩
  have hSupportS : tsupport c ⊆ S := by
    intro x hx
    have hm := (hSupportC hx).2
    rw [Metric.mem_closedBall,dist_zero_right] at hm
    refine ⟨mem_univ _,?_⟩
    rw [Metric.mem_ball,dist_zero_right]
    exact hm.trans_lt hR1
  have hSmooth : ContDiff ℝ ∞ Bk :=
    actualSupportedBank_contDiff c hc _ (isOpen_univ.prod Metric.isOpen_ball) hSupportS
      (nativeCommonSeamPackedDirection_contDiffOn ν hν G A)
  have hSupport : tsupport Bk ⊆ C :=
    (actualSupportedBank_tsupport c (nativeCommonSeamPackedDirection ν G A)).trans hSupportC
  have hsu : ∀ x i, Bk x i ∈ su2 := fun x i =>
    su2.smul_mem (c x) (nativeCommonSeamPackedDirection_mem_su2 ν G A x i)
  obtain ⟨push,_,hPush⟩ := actualConeSheetPhysicalRowPush q G.disk_density ν hν R hR.le hR1
  let W : Complement K → Rows := push Bk
  obtain ⟨hW,hWsup,hLieAndPair⟩ := hPush Bk hSmooth hSupport
  obtain ⟨hWs,hAll⟩ := hLieAndPair hsu
  let F := actualFramePackedPhysicalOneForm ν hν W hW hWs
  refine ⟨F,?_,?_⟩
  · intro p hp u
    have hwz : W p = 0 := image_eq_zero_of_notMem_tsupport (fun hw => hp (hWsup hw))
    rw [actualFramePackedPhysicalOneForm_apply ν hν W hW hWs p u,hwz]
    simp
  · intro B
    have hRow0 : (fun x => actualPhysicalRowTest ν B (q.q 0 x) (Bk x)) =
        actualLocalizedSignedSeamRow G A B δ ζ false := by
      funext x
      change actualPhysicalRowTest ν B (q.q 0 x) (c x • nativeCommonSeamPackedDirection ν G A x) = _
      rw [map_smul,smul_eq_mul,nativeCommonSeamPackedDirection_reads_original_test ν hν G A B x]
      unfold actualLocalizedSignedSeamRow
      by_cases hz : ‖x.2‖ ≤ 1
      · rw [dif_pos hz]
        by_cases ht : |x.1| < δ
        · have he : nativeJointScalarRead G A B x.2 hz δ x.1 =
              nativeCommonPhysicalScalarDifferential G A x (physicalCoefficient G.tori B j x.2 x.1) :=
            actual_native_common_physical_scalar_reads_the_same_seam G A B x.2 hz δ hδ hη hSmall x.1 ht
          simpa only [Bool.false_eq_true,if_false,c] using
            congrArg (fun y : ℝ => c x * y) he.symm
        · have hm : x.1 ∉ tsupport ζ := fun hh =>
            ht (abs_lt.mpr (hSuppζ hh))
          simp [c,image_eq_zero_of_notMem_tsupport hm]
      · rw [dif_neg hz]
        have hNil : G.disk_density.density x.2 = 0 := hρ0 _ (by
          linarith [lt_of_not_ge hz,hR1])
        simp [c,hNil]
    have hRowEq : actualLocalizedSignedSeamRow G A B δ ζ false =
        actualLocalizedSignedSeamRow G A B δ ζ true := by
      funext x
      unfold actualLocalizedSignedSeamRow
      by_cases hz : ‖x.2‖ ≤ 1
      · rw [dif_pos hz,dif_pos hz]
        by_cases ht : |x.1| < δ
        · have e := (the_original_joint_class_has_its_actual_summed_signed_overlap
              G A B x.2 hz δ hδ hη hSmall x.1 ht).2.2.2.1
          simpa only [Bool.false_eq_true,if_false,if_true] using congrArg (fun w : ℝ => c x * w) e
        · have hm : x.1 ∉ tsupport ζ := fun hh => ht (abs_lt.mpr (hSuppζ hh))
          simp [image_eq_zero_of_notMem_tsupport hm]
      · simp [hz]
    have hPhys : (fun p => actualPhysicalRowTest ν B p (W p)) = tracePairingDensity ν F B :=
      funext fun p => actualPhysicalRowTest_is_tracePairingDensity ν hν B p W hW hWs
    have hh := hAll B
    change Integrable (fun x => actualPhysicalRowTest ν B (q.q 0 x) (Bk x)) volume ∧
      Integrable (fun p => actualPhysicalRowTest ν B p (W p)) μ ∧ _ at hh
    rw [hRow0,hPhys] at hh
    exact ⟨hRowEq,hh.1,hh.2.1,hh.2.2⟩

run_cmd do
  IO.eprintln "B2900_ORIGINAL_WHOLE_STAGE LOCAL_PHYSICAL_SHEET_PUSH_ASSEMBLED"

end KnotHolonomy.ProofExecution20261113.OriginalBoundaryJointClassHasItsActualSummedCommonArcSeam

open KnotHolonomy.ProofExecution20261113.OriginalBoundaryJointClassHasItsActualSummedCommonArcSeam

namespace KnotHolonomy.ProofExecution20261113.B2900ActualNoncommutativeJointClassDiagnostic

private def U₁ : Matrix2 := H
private def U₂ : Matrix2 := X 1
private def Q : Matrix2 := X Complex.I

private theorem U₁_mem_SU2 : U₁ ∈ SU2 := by
  refine Matrix.mem_specialUnitaryGroup_iff.mpr ⟨Matrix.mem_unitaryGroup_iff.mpr ?_,?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      norm_num [U₁,H,Matrix.mul_apply,Matrix.star_apply,Fin.sum_univ_two,Complex.star_def,Complex.mul_re,Complex.mul_im]
  · apply Complex.ext <;>
      norm_num [U₁,H,Matrix.det_fin_two,Complex.mul_re,Complex.mul_im]

private theorem U₂_mem_SU2 : U₂ ∈ SU2 := by
  refine Matrix.mem_specialUnitaryGroup_iff.mpr ⟨Matrix.mem_unitaryGroup_iff.mpr ?_,?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      norm_num [U₂,X,Matrix.mul_apply,Matrix.star_apply,Fin.sum_univ_two,Complex.star_def,Complex.mul_re,Complex.mul_im]
  · apply Complex.ext <;>
      norm_num [U₂,X,Matrix.det_fin_two,Complex.star_def,Complex.mul_re,Complex.mul_im]

def traceProductJointScalar (M : Fin 2 → Matrix2) : ℝ :=
  (2:ℝ) * actualHalfRealTrace (M 0 * M 1)

private theorem traceProductJointScalar_smooth : ContDiff ℝ ∞ traceProductJointScalar := by
  have h0 : ContDiff ℝ ∞ (fun M : Fin 2 → Matrix2 => M 0) :=
    contDiff_apply ℝ Matrix2 (0:Fin 2)
  have h1 : ContDiff ℝ ∞ (fun M : Fin 2 → Matrix2 => M 1) :=
    contDiff_apply ℝ Matrix2 (1:Fin 2)
  have hm := (matrixLeftMultiplication.contDiff.comp h0).clm_apply h1
  have hMat : ContDiff ℝ ∞ (fun M : Fin 2 → Matrix2 => M 0 * M 1) := by
    simpa only [Function.comp_apply,matrixLeftMultiplication_apply] using hm
  have hTrace : ContDiff ℝ ∞ (fun M : Fin 2 → Matrix2 => actualHalfRealTrace (M 0 * M 1)) := by
    have he : ((actualHalfRealTrace : Matrix2 → ℝ) ∘ (fun M : Fin 2 → Matrix2 => M 0 * M 1)) =
        (fun M : Fin 2 → Matrix2 => actualHalfRealTrace (M 0 * M 1)) :=
      funext (fun _ => rfl)
    exact Eq.mp (congrArg (fun f : (Fin 2 → Matrix2) → ℝ => ContDiff ℝ ∞ f) he)
      (actualHalfRealTrace.contDiff.comp hMat)
  have hTwo : ContDiff ℝ ∞ (fun _ : Fin 2 → Matrix2 => (2:ℝ)) := contDiff_const
  change ContDiff ℝ ∞ (fun M : Fin 2 → Matrix2 => (2:ℝ) * actualHalfRealTrace (M 0 * M 1))
  exact hTwo.mul hTrace

def traceProductJointClass : AmbientClassFunction 2 where
  scalar := traceProductJointScalar
  smooth := traceProductJointScalar_smooth
  diagonal_invariant := by
    intro g U
    have hg : ((g⁻¹ : SU2) : Matrix2) * (g : Matrix2) = 1 := by
      change ((g⁻¹ * g : SU2) : Matrix2) = ((1 : SU2) : Matrix2)
      rw [inv_mul_cancel]
    change (2:ℝ) * actualHalfRealTrace (((g : Matrix2) * (U 0:Matrix2) * ((g⁻¹ : SU2) : Matrix2)) *
      ((g : Matrix2) * (U 1:Matrix2) * ((g⁻¹ : SU2) : Matrix2))) =
      (2:ℝ) * actualHalfRealTrace ((U 0:Matrix2) * (U 1:Matrix2))
    have e :
        ((g : Matrix2) * (U 0:Matrix2) * ((g⁻¹ : SU2) : Matrix2)) *
          ((g : Matrix2) * (U 1:Matrix2) * ((g⁻¹ : SU2) : Matrix2)) =
        ((g : Matrix2) * ((U 0:Matrix2) * (U 1:Matrix2))) * ((g⁻¹ : SU2) : Matrix2) := by
      simp only [mul_assoc]
      rw [← mul_assoc ((g⁻¹ : SU2) : Matrix2) (g : Matrix2),hg,one_mul]
    rw [e,actualHalfRealTrace_apply,actualHalfRealTrace_apply,Matrix.trace_mul_comm]
    rw [← mul_assoc ((g⁻¹ : SU2) : Matrix2) (g : Matrix2),hg,one_mul]

private theorem traceProductJointClass_derivative (M W : Fin 2 → Matrix2) :
    fderiv ℝ traceProductJointClass.scalar M W =
      (2:ℝ) * actualHalfRealTrace (W 0 * M 1 + M 0 * W 1) := by
  let L : ℝ → Fin 2 → Matrix2 := fun t i => M i + t • W i
  let S := Icc (0:ℝ) 1
  have h0 : L 0 = M := by funext i; simp [L]
  have hL : HasDerivWithinAt L W S 0 := by
    apply hasDerivWithinAt_pi.mpr
    intro i
    simpa [L] using ((hasDerivAt_id (0:ℝ)).smul_const (W i)).const_add (M i) |>.hasDerivWithinAt
  have hJ : HasDerivWithinAt (fun t => L t 0 * L t 1)
      (W 0 * M 1 + M 0 * W 1) S 0 := by
    simpa only [h0] using matrix_hasDerivWithinAt_mul (hasDerivWithinAt_pi.mp hL 0) (hasDerivWithinAt_pi.mp hL 1)
  let Tr : Matrix2 →L[ℝ] ℝ := (2:ℝ) • actualHalfRealTrace
  have hR := Tr.hasFDerivAt.comp_hasDerivWithinAt 0 hJ
  have hleft : HasDerivWithinAt (fun t => traceProductJointClass.scalar (L t))
      (fderiv ℝ traceProductJointClass.scalar (L 0) W) S 0 :=
    ((traceProductJointScalar_smooth.differentiable (by simp)).differentiableAt
      (x:=L 0)).hasFDerivAt.comp_hasDerivWithinAt 0 hL
  have hz : (0:ℝ) ∈ S := by norm_num [S]
  have hdU : UniqueDiffWithinAt ℝ S 0 := (uniqueDiffOn_Icc (show (0:ℝ) < 1 by norm_num)) 0 hz
  have e := (hleft.derivWithin hdU).symm.trans (hR.derivWithin hdU)
  rw [h0] at e
  exact e

def ExpectedB2900ActualJointClassNoncommutativeTwoSlotWitness : Prop :=
  ∃ (f : AmbientClassFunction 2) (U : Fin 2 → SU2) (Y : Matrix2), Y ∈ su2 ∧
    f.scalar = traceProductJointScalar ∧
    let M := fun i => (U i : Matrix2)
    let c := fun i => Y * (M i) - (M i) * Y
    let d := fderiv ℝ f.scalar M
    d (Pi.single 0 (c 0)) = -4 ∧ d (Pi.single 1 (c 1)) = 4 ∧ d c = 0

theorem the_actual_joint_class_needs_both_noncommuting_slots :
    ExpectedB2900ActualJointClassNoncommutativeTwoSlotWitness := by
  let U : Fin 2 → SU2 := ![⟨U₁,U₁_mem_SU2⟩,⟨U₂,U₂_mem_SU2⟩]
  refine ⟨traceProductJointClass,U,Q,X_mem_su2 Complex.I,rfl,?_⟩
  dsimp only
  let W : Fin 2 → Matrix2 := fun i => Q*(U i:Matrix2)-(U i:Matrix2)*Q
  refine ⟨?_,?_,actual_diagonal_class_derivative_kills_the_common_commutator
     traceProductJointClass U Q (X_mem_su2 Complex.I)⟩
  · rw [traceProductJointClass_derivative]
    simp only [Pi.single_eq_same,Pi.single_eq_of_ne (show (1:Fin 2) ≠ 0 by decide),mul_zero,add_zero]
    norm_num [U,U₁,U₂,Q,X,H,actualHalfRealTrace_apply,Matrix.trace,Matrix.mul_apply,Fin.sum_univ_two,
      Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.star_def]
  · rw [traceProductJointClass_derivative]
    simp only [Pi.single_eq_same,Pi.single_eq_of_ne (show (0:Fin 2) ≠ 1 by decide),zero_mul,zero_add]
    norm_num [U,U₁,U₂,Q,X,H,actualHalfRealTrace_apply,Matrix.trace,Matrix.mul_apply,Fin.sum_univ_two,
      Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.star_def]

end KnotHolonomy.ProofExecution20261113.B2900ActualNoncommutativeJointClassDiagnostic


set_option maxHeartbeats 2000000 in
open Lean in
run_cmd do
  let homes : Array Name := #[`KnotHolonomy.ProofExecution20261113.OriginalBoundaryJointClassHasItsActualSummedCommonArcSeam,`KnotHolonomy.ProofExecution20261113.B2900ActualCommonArcPhysicalGeometry,`KnotHolonomy.ProofExecution20261113.B2900ActualCommonArcTransport,`KnotHolonomy.ProofExecution20261113.B2900ActualNoncommutativeJointClassDiagnostic]
  let permittedOriginalExpectedAliases : Array Name := #[`KnotHolonomy.ProofExecution20261113.B2900ActualCommonArcDoubledMatrixSupport.ExpectedB2900OriginalDoubledMatrixSeam,`KnotHolonomy.ProofExecution20261113.OriginalBoundaryInteriorDiskCutoffCatalogueHasItsActualFullDensity.ExpectedB2896OriginalSignedNormalizedInteriorCutoffs]
  let roots : Array Name := #[`KnotHolonomy.ProofExecution20261113.B2900ActualCommonArcTransport.the_original_common_arc_has_its_actual_synchronized_signed_transport,`KnotHolonomy.ProofExecution20261113.OriginalBoundaryJointClassHasItsActualSummedCommonArcSeam.the_original_joint_class_has_its_actual_summed_signed_overlap,`KnotHolonomy.ProofExecution20261113.OriginalBoundaryJointClassHasItsActualSummedCommonArcSeam.actual_slot_row_integrates_to_the_original_signed_endpoint_Duhamel,`KnotHolonomy.ProofExecution20261113.OriginalBoundaryJointClassHasItsActualSummedCommonArcSeam.native_signed_slot_sums_have_the_same_value_on_the_full_open_arc,`KnotHolonomy.ProofExecution20261113.OriginalBoundaryJointClassHasItsActualSummedCommonArcSeam.actual_normalized_interior_replacements_keep_the_original_summed_seam,`KnotHolonomy.ProofExecution20261113.OriginalBoundaryJointClassHasItsActualSummedCommonArcSeam.the_native_joint_common_seam_has_its_actual_local_physical_push,`KnotHolonomy.ProofExecution20261113.B2900ActualNoncommutativeJointClassDiagnostic.the_actual_joint_class_needs_both_noncommuting_slots]
  let expected : Array (Name × String × Nat) := #[
    (`KnotHolonomy.ProofExecution20261113.B2900ActualCommonArcDoubledMatrixSupport, "actual_doubled_matrix_transport_constructs_the_two_sided_seam", 12),
    (`KnotHolonomy.Dots.Development.ManifoldConnections.TangentForms, "coordinatePullback_congr_of_eventuallyEq", 17),
    (`KnotHolonomy.ProofExecution20261113.OriginalBoundaryInteriorTraceExactGeometricSupportB2885, "actualNativeMatrixHolonomy_congr", 5),
    (`KnotHolonomy.ProofExecution20261113.OriginalBoundaryInteriorTraceExactGeometricSupportB2885, "actualInteriorSliceCoefficient_continuous", 5),
    (`KnotHolonomy.ProofExecution20261113.OriginalBoundaryIntrinsicGeneratorHasItsActualCompactObservableStability, "actual_captured_profile_realizes_the_native_class", 4),
    (`KnotHolonomy.ProofExecution20261113.OriginalBoundarySignedHolonomyAtomHasItsActualBanachDerivative, "actualSignedEndpointDuhamel_apply", 3),
    (`KnotHolonomy.ProofExecution20261113.OriginalBoundaryInteriorDiskCutoffCatalogueHasItsActualFullDensity, "actual_normalized_interior_cutoffs_with_their_original_signed_multiplier", 2),
    (`KnotHolonomy.ProofExecution20261113.OriginalBoundaryInteriorTraceExactGeometricSupportB2885, "actualOriginalRebasedMatrixHolonomy_is_its_chronological_insertion", 6),
    (`KnotHolonomy.ProofExecution20261113.OriginalBoundaryInteriorTraceExactGeometricSupportB2885, "actualOriginalInteriorRebasedHolonomy_contDiffOn", 3),
    (`KnotHolonomy.ProofExecution20261113.OriginalBoundaryInteriorTraceExactGeometricSupportB2885, "actualPairedFramePack_is_original_spatial_trace", 7),
    (`KnotHolonomy.ProofExecution20261113.OriginalBoundaryInteriorTraceExactGeometricSupportB2885, "actualConeSheetPhysicalRowPush", 8),
    (`KnotHolonomy.ProofExecution20261113.OriginalBoundaryInteriorTraceExactGeometricSupportB2885, "actualPhysicalRowTest_is_tracePairingDensity", 8)]
  let env ← getEnv
  let seen ← IO.mkRef roots
  let work ← IO.mkRef roots
  let hits ← IO.mkRef (#[] : Array (Name × Nat))
  for _ in List.range 1000 do
    let entries ← work.get
    if entries.isEmpty then break
    let n := entries.back!
    work.set entries.pop
    let some item := env.find? n | throwError "B2900_ORIGINAL_WHOLE_ROOT_MISSING {n}"
    let some proof := item.value? (allowOpaque := true) | continue
    let walk : BaseIO Unit := proof.forEach fun t => do
      if let .const child _ := t then
        let s := child.toString
        if homes.any (fun home => s.startsWith home.toString || s.startsWith ("_private." ++ home.toString ++ ".")) then
          unless (← seen.get).contains child do
            seen.modify (·.push child)
            work.modify (·.push child)
      if t.isApp then
        if let .const head _ := t.getAppFn then
          if expected.any (fun z => head.toString.endsWith ("." ++ z.2.1)) then
            hits.modify (·.push (head,t.getAppNumArgs'))
    liftM walk
  unless (← work.get).isEmpty do throwError "B2900_ORIGINAL_WHOLE_PROOF_WALK_INCOMPLETE"
  let h ← hits.get
  for (owner,leaf,wanted) in expected do
    let hh := h.filter (fun t => t.1.toString.endsWith ("." ++ leaf))
    unless !hh.isEmpty do throwError "B2900_ORIGINAL_WHOLE_NO_ACTUAL_CALL {leaf}"
    let applied := hh.foldl (fun n row => max n row.2) 0
    for (name,argc) in hh.filter (fun z => z.2 == applied) do
      let some v := env.find? name | throwError "B2900_ORIGINAL_WHOLE_ACTUAL_HEAD_MISSING {name}"
      let mut known := 0
      let mut cursor := v.type
      let mut stopped := false
      for _ in List.range 400 do
        match cursor with
        | .forallE _ _ b _ => known := known + 1; cursor := b
        | .letE _ _ v b _ => cursor := b.instantiate1 v
        | .mdata _ b => cursor := b
        | .const n _ =>
          if permittedOriginalExpectedAliases.contains n then
            let some ci := env.find? n | throwError "B2900_ORIGINAL_WHOLE_EXPECTED_ALIAS_UNAVAILABLE {n}"
            let some q := ci.value? (allowOpaque := false) | throwError "B2900_ORIGINAL_WHOLE_EXPECTED_ALIAS_HAS_NO_VALUE {n}"
            cursor := q
          else
            stopped := true; break
        | _ => stopped := true; break
      unless stopped do throwError "B2900_ORIGINAL_WHOLE_ACTUAL_TYPE_CENSUS_INCOMPLETE {name}"
      let origin := (env.getModuleIdxFor? name).map (fun i => env.header.moduleNames[i]!)
      unless origin == some owner && known == wanted && argc == known do
        throwError "B2900_ORIGINAL_WHOLE_ACTUAL_BAD_ARITY {name} expected {known} applied {argc} owner {origin}"
    logInfo m!"B2900_ORIGINAL_WHOLE_ORIGINAL_ACTUAL {leaf} argv={applied} module={owner}"
  for root in roots do
    let aa ← Lean.collectAxioms root
    unless aa.all (fun a => [`propext,`Classical.choice,`Quot.sound].contains a) do
      throwError "B2900_ORIGINAL_WHOLE_NONSTANDARD_AXIOMS {root} {aa}"
    logInfo m!"B2900_ORIGINAL_WHOLE_STD3 {root} {aa}"

