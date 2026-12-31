import KnotHolonomy.ProofExecution20261113.B2822OrderedVolterraSecondInsertion
import KnotHolonomy.ProofExecution20261113.OriginalBoundaryIntrinsicGeneratorHasItsActualIntegratedFirstVariation

noncomputable section
open Set Filter Function Bundle Manifold MeasureTheory unitInterval
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.HolonomyPerturbation KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Family.KnotComplement KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.ProofExecution20261113.B2822OrderedVolterraSecondInsertion
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise _root_.Topology
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 7000000
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
local instance b2822CoefficientPathNormedGroup : NormedAddCommGroup MatrixCoefficientPath :=
  inferInstance
local instance b2822CoefficientPathNormedSpace : NormedSpace ℝ MatrixCoefficientPath :=
  inferInstance

namespace KnotHolonomy.ProofExecution20261113.B2822ExplicitDiskSecondRow

abbrev UnitDisk := {z : ℂ // ‖z‖ ≤ 1}
abbrev coefficientDomain (h : ℝ) : Set MatrixCoefficientPath :=
  {B | |h| * ‖B‖ < 1}

/-- The norm-continuous, CLM-valued second endpoint derivative on the original
open coefficient domain. It is later evaluated by the explicit ordered formula. -/
def endpointSecondField (h : ℝ) (n : ℕ) (B : MatrixCoefficientPath) :
    MatrixCoefficientPath →L[ℝ] (MatrixCoefficientPath →L[ℝ] Matrix2) :=
  fderiv ℝ (fderiv ℝ (fun C => subdivisionEndpoint h C n)) B

theorem endpointSecondField_continuousOn (h : ℝ) (n : ℕ) :
    ContinuousOn (endpointSecondField h n) (coefficientDomain h) := by
  intro B hb
  have hs := subdivisionEndpoint_contDiffAt h B hb n
  exact ((hs.fderiv_right (m := 2) (by simp)).continuousAt_fderiv (by simp)).continuousWithinAt

theorem fixed_endpoint_first_test_has_true_ordered_derivative (h : ℝ) (n : ℕ)
    (B H : MatrixCoefficientPath) (hB : B ∈ coefficientDomain h) :
    let J := (ContinuousLinearMap.apply ℝ Matrix2 H).comp (endpointSecondField h n B)
    HasFDerivAt (fun C => subdivisionEndpointDerivative h C n H) J B ∧
    ∀ K, J K = subdivisionDoubleInsertion h B n H K := by
  intro J
  have hd := ((subdivisionEndpoint_contDiffAt h B hB n).fderiv_right (m := 1) (by simp)).differentiableAt
    (by simp)
  have hc := (ContinuousLinearMap.apply ℝ Matrix2 H).hasFDerivAt.comp B hd.hasFDerivAt
  have he : (fun C => subdivisionEndpointDerivative h C n H) =ᶠ[𝓝 B]
      (fun C => fderiv ℝ (fun C' => subdivisionEndpoint h C' n) C H) := by
    filter_upwards [(isOpen_subdivisionCoefficientDomain h).mem_nhds hB] with C hC
    exact DFunLike.congr_fun (subdivisionEndpoint_hasFDerivAt h C hC n).fderiv.symm H
  have hh : HasFDerivAt (fun C => subdivisionEndpointDerivative h C n H) J B :=
    hc.congr_of_eventuallyEq he
  obtain ⟨L, hL, hLval⟩ :=
    actual_chronological_subdivision_second_variation_is_four_ordered_terms h B hB n H
  exact ⟨hh, fun K => by rw [hh.unique hL]; exact hLval K⟩

private def assembleRows {m k : ℕ} :
    (Fin k → ((Fin m → ℝ) →L[ℝ] Matrix2)) →L[ℝ]
      ((Fin m → ℝ) →L[ℝ] (Fin k → Matrix2)) :=
  ({ toFun := fun T => ContinuousLinearMap.pi T
     map_add' := fun T U => by ext v i; rfl
     map_smul' := fun a T => by ext v i; rfl } :
      (Fin k → ((Fin m → ℝ) →L[ℝ] Matrix2)) →ₗ[ℝ]
        ((Fin m → ℝ) →L[ℝ] (Fin k → Matrix2))).mkContinuous 1 <| by
    intro T
    rw [one_mul]
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro v
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg (norm_nonneg T) (norm_nonneg v))).2
    intro i
    exact ((T i).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (norm_le_pi_norm T i) (norm_nonneg v))

/-- On the original coefficients this uses the actual derivative of the first
tested endpoint CLM; the evaluated output has the ordered resolvent formula. -/
def jointEndpointSecondTest {m k : ℕ} (h : ℝ) (n : ℕ)
    (B : Fin k → MatrixCoefficientPath)
    (E : Fin k → ((Fin m → ℝ) →L[ℝ] MatrixCoefficientPath))
    (H : Fin m → ℝ) : (Fin m → ℝ) →L[ℝ] (Fin k → Matrix2) :=
  ContinuousLinearMap.pi (fun i =>
    ((ContinuousLinearMap.apply ℝ Matrix2 (E i H)).comp (endpointSecondField h n (B i))).comp (E i))

theorem jointEndpointSecondTest_apply {m k : ℕ} (h : ℝ) (n : ℕ)
    (B : Fin k → MatrixCoefficientPath)
    (E : Fin k → ((Fin m → ℝ) →L[ℝ] MatrixCoefficientPath))
    (hB : ∀ i, B i ∈ coefficientDomain h) (H K : Fin m → ℝ) (i : Fin k) :
    jointEndpointSecondTest h n B E H K i =
      subdivisionDoubleInsertion h (B i) n (E i H) (E i K) :=
  (fixed_endpoint_first_test_has_true_ordered_derivative h n (B i) (E i H) (hB i)).2 (E i K)

theorem jointEndpointSecondTest_hasFDerivAt {m k : ℕ} (h : ℝ) (n : ℕ)
    (B : (Fin m → ℝ) → Fin k → MatrixCoefficientPath)
    (E : Fin k → ((Fin m → ℝ) →L[ℝ] MatrixCoefficientPath))
    (c H : Fin m → ℝ)
    (hB : ∀ i, B c i ∈ coefficientDomain h)
    (hDeriv : ∀ i, HasFDerivAt (fun a => B a i) (E i) c) :
    HasFDerivAt (fun a i => subdivisionEndpointDerivative h (B a i) n (E i H))
      (jointEndpointSecondTest h n (B c) E H) c := by
  apply hasFDerivAt_pi.mpr
  intro i
  exact (fixed_endpoint_first_test_has_true_ordered_derivative h n (B c i) (E i H) (hB i)).1.comp
    c (hDeriv i)

theorem jointEndpointSecondTest_continuousOn {X : Type*} [TopologicalSpace X] {m k : ℕ}
    (h : ℝ) (n : ℕ) (B : X → Fin k → MatrixCoefficientPath)
    (E : X → Fin k → ((Fin m → ℝ) →L[ℝ] MatrixCoefficientPath))
    (Q : Set X) (hb : ContinuousOn B Q) (he : ContinuousOn E Q)
    (hs : ∀ p ∈ Q, ∀ i, B p i ∈ coefficientDomain h) (H : Fin m → ℝ) :
    ContinuousOn (fun p => jointEndpointSecondTest h n (B p) (E p) H) Q := by
  let slots (p : X) (i : Fin k) : (Fin m → ℝ) →L[ℝ] Matrix2 :=
    ((ContinuousLinearMap.apply ℝ Matrix2 (E p i H)).comp (endpointSecondField h n (B p i))).comp (E p i)
  have hslots : ContinuousOn slots Q := by
    apply continuousOn_pi.mpr
    intro i
    have hB := (continuousOn_pi.mp hb i)
    have hE := (continuousOn_pi.mp he i)
    have hG := (endpointSecondField_continuousOn h n).comp hB (fun p hp => hs p hp i)
    let ev : MatrixCoefficientPath →L[ℝ]
        ((MatrixCoefficientPath →L[ℝ] Matrix2) →L[ℝ] Matrix2) :=
      ContinuousLinearMap.apply ℝ Matrix2
    have hA : ContinuousOn (fun p => ContinuousLinearMap.apply ℝ Matrix2 (E p i H)) Q :=
      ev.continuous.comp_continuousOn (hE.clm_apply continuous_const.continuousOn)
    exact ContinuousOn.clm_comp (𝕜 := ℝ) (ContinuousOn.clm_comp (𝕜 := ℝ) hA hG) hE
  exact (assembleRows (m := m) (k := k)).continuous.comp_continuousOn hslots

/-- The exact scalar Hessian rule for a fixed test H, not a third derivative. -/
def scalarSecondTest {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (F : Y → ℝ) (U : Y) (D J : X →L[ℝ] Y) (H : X) (ρ : ℝ) : X →L[ℝ] ℝ :=
  ρ • ((ContinuousLinearMap.apply ℝ ℝ (D H)).comp ((fderiv ℝ (fderiv ℝ F) U).comp D) +
    (fderiv ℝ F U).comp J)

theorem scalarSecondTest_hasFDerivAt {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (F : Y → ℝ) (U : X → Y) (L : X → X →L[ℝ] Y) (c H : X) (ρ : ℝ)
    (D J : X →L[ℝ] Y) (hF : ContDiff ℝ ∞ F) (hU : HasFDerivAt U D c)
    (hL : L c = D) (hJ : HasFDerivAt (fun a => L a H) J c) :
    HasFDerivAt (fun a => ρ * (fderiv ℝ F (U a)) (L a H))
      (scalarSecondTest F (U c) D J H ρ) c := by
  have hFd := ((hF.fderiv_right (m := 1) (by simp)).differentiable (by simp) (U c)).hasFDerivAt.comp c hU
  have hh := (hFd.clm_apply hJ).const_smul ρ
  have hLinear : scalarSecondTest F (U c) D J H ρ =
      ρ • ((fderiv ℝ F (U c)).comp J + ((fderiv ℝ (fderiv ℝ F) (U c)).comp D).flip (L c H)) := by
    apply ContinuousLinearMap.ext
    intro v
    change ρ * ((fderiv ℝ (fderiv ℝ F) (U c)) (D v) (D H) + (fderiv ℝ F (U c)) (J v)) =
      ρ * ((fderiv ℝ F (U c)) (J v) + (fderiv ℝ (fderiv ℝ F) (U c)) (D v) (L c H))
    rw [hL, add_comm]
  rw [hLinear]
  exact hh

theorem scalarSecondTest_continuousOn {Z X Y : Type*} [TopologicalSpace Z]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (F : Y → ℝ) (U : Z → Y) (D J : Z → X →L[ℝ] Y) (H : X) (ρ : Z → ℝ) (Q : Set Z)
    (hF : ContDiff ℝ ∞ F) (hU : ContinuousOn U Q) (hD : ContinuousOn D Q)
    (hJ : ContinuousOn J Q) (hρ : ContinuousOn ρ Q) :
    ContinuousOn (fun p => scalarSecondTest F (U p) (D p) (J p) H (ρ p)) Q := by
  have ha := (hF.continuous_fderiv (by simp)).comp_continuousOn hU
  have hb := ((hF.fderiv_right (m := 1) (by simp)).continuous_fderiv (by simp)).comp_continuousOn hU
  let ev : Y →L[ℝ] ((Y →L[ℝ] ℝ) →L[ℝ] ℝ) := ContinuousLinearMap.apply ℝ ℝ
  have hEval : ContinuousOn (fun p => ContinuousLinearMap.apply ℝ ℝ (D p H)) Q :=
    ev.continuous.comp_continuousOn (hD.clm_apply continuous_const.continuousOn)
  exact hρ.smul ((ContinuousOn.clm_comp (𝕜 := ℝ) hEval
    (ContinuousOn.clm_comp (𝕜 := ℝ) hb hD)).add (ContinuousOn.clm_comp (𝕜 := ℝ) ha hJ))

end KnotHolonomy.ProofExecution20261113.B2822ExplicitDiskSecondRow


noncomputable section
open Set Filter Function Bundle Manifold MeasureTheory unitInterval
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.HolonomyPerturbation KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Family.KnotComplement KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.ProofExecution20261113.B2822OrderedVolterraSecondInsertion
open KnotHolonomy.ProofExecution20261113.B2822ExplicitDiskSecondRow
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise _root_.Topology
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 7000000
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
local instance b2822RealCoefficientPathGroup : NormedAddCommGroup MatrixCoefficientPath :=
  inferInstance
local instance b2822RealCoefficientPathSpace : NormedSpace ℝ MatrixCoefficientPath :=
  inferInstance

namespace KnotHolonomy.ProofExecution20261113.OriginalBoundaryIntrinsicGeneratorHasItsActualIntegratedSecondVariation

def actualOriginalDiskCurve (K : Representative) (P : IntrinsicGenerator K)
    (A : SmoothConnection K) (i : Fin P.arity) (z : UnitDisk) : MatrixTimePath :=
  curveCoefficientPath (𝓡 3) A.1 A.2.2 (P.tori.curve i z.val)
    (P.tori.curve_smooth i z.val z.property)

def actualOriginalDiskOperatorCoefficient (K : Representative) (P : IntrinsicGenerator K)
    {m : ℕ} (A : SmoothConnection K) (V : Fin m → SmoothConnection K)
    (p : (Fin m → ℝ) × UnitDisk) (i : Fin P.arity) : MatrixCoefficientPath :=
  matrixMultiplicationPath (actualOriginalDiskCurve K P (affineConnection A V p.1) i p.2)

def actualOriginalDiskOperatorDirection (K : Representative) (P : IntrinsicGenerator K)
    {m : ℕ} (V : Fin m → SmoothConnection K) (z : UnitDisk) (i : Fin P.arity) :
    (Fin m → ℝ) →L[ℝ] MatrixCoefficientPath :=
  matrixMultiplicationPathCLM.comp
    (finitePathCombinationCLM (fun j : Fin m => actualOriginalDiskCurve K P (V j) i z))

def actualOriginalDiskMatrixHolonomy (K : Representative) (P : IntrinsicGenerator K)
    {m : ℕ} (A : SmoothConnection K) (V : Fin m → SmoothConnection K)
    (p : (Fin m → ℝ) × UnitDisk) (i : Fin P.arity) : Matrix2 :=
  (intrinsicHolonomyTuple P (affineConnection A V p.1) p.2.val p.2.property i : Matrix2)

def actualOriginalDiskFirstCLM (K : Representative) (P : IntrinsicGenerator K)
    {m : ℕ} (A : SmoothConnection K) (V : Fin m → SmoothConnection K)
    (h : ℝ) (n : ℕ) (p : (Fin m → ℝ) × UnitDisk) :
      (Fin m → ℝ) →L[ℝ] (Fin P.arity → Matrix2) :=
  ContinuousLinearMap.pi (fun i =>
    (subdivisionEndpointDerivative h (actualOriginalDiskOperatorCoefficient K P A V p i) n).comp
     (actualOriginalDiskOperatorDirection K P V p.2 i))

private theorem actualDiskOperatorCoefficient_hasFDerivAt
    (K : Representative) (P : IntrinsicGenerator K)
    {m : ℕ} (A : SmoothConnection K) (V : Fin m → SmoothConnection K)
    (c : Fin m → ℝ) (z : UnitDisk) (i : Fin P.arity) :
    HasFDerivAt (fun d => actualOriginalDiskOperatorCoefficient K P A V (d,z) i)
      (actualOriginalDiskOperatorDirection K P V z i) c :=
  curveOperatorCoefficient_affine_hasFDerivAt (𝓡 3) A.1 (fun j => (V j).1) A.2.2
    (fun j => (V j).2.2) (P.tori.curve i z.val) (P.tori.curve_smooth i z.val z.property) c

private theorem actualDiskEndpoint_hasFDerivAt
    (K : Representative) (P : IntrinsicGenerator K)
    {m : ℕ} (A : SmoothConnection K) (V : Fin m → SmoothConnection K)
    (c : Fin m → ℝ) (z : UnitDisk) (n : ℕ) {h : ℝ} (hh : 0 < h)
    (hend : (n : ℝ) * h = 1)
    (hS : ∀ i, |h| * ‖actualOriginalDiskOperatorCoefficient K P A V (c,z) i‖ < 1) :
    HasFDerivAt (fun d => actualOriginalDiskMatrixHolonomy K P A V (d,z))
      (actualOriginalDiskFirstCLM K P A V h n (c,z)) c := by
  apply hasFDerivAt_pi.mpr
  intro i
  exact curveHolonomy_affine_hasFDerivAt (𝓡 3) A.1 (fun j => (V j).1) A.2.1
    (fun j => (V j).2.1) A.2.2 (fun j => (V j).2.2)
    (P.tori.curve i z.val) (P.tori.curve_smooth i z.val z.property)
    c hh (hS i) n hend

private theorem actual_intrinsic_row_eq_signed_ambient_class
    (K : Representative) (P : IntrinsicGenerator K) (F : AmbientClassFunction P.arity)
    (hAgree : ∀ U : Fin P.arity → SU2, F.scalar (fun i => (U i : Matrix2)) = P.class_function.scalar U)
    {m : ℕ} (A : SmoothConnection K) (V : Fin m → SmoothConnection K)
    (c : Fin m → ℝ) (z : UnitDisk) :
    intrinsicIntegrand P (affineConnection A V c) z.val =
      P.disk_density.density z.val * F.scalar (actualOriginalDiskMatrixHolonomy K P A V (c,z)) := by
  unfold intrinsicIntegrand
  rw [dif_pos z.property]
  exact congrArg (fun t : ℝ => P.disk_density.density z.val * t)
    (hAgree (intrinsicHolonomyTuple P (affineConnection A V c) z.val z.property)).symm

private def diskSet : Set ℂ := {z | ‖z‖ ≤ 1}

private theorem diskSet_compact : IsCompact diskSet := by
  have he : diskSet = Metric.closedBall (0 : ℂ) 1 := by
    ext z
    simp [diskSet, Metric.mem_closedBall, dist_zero_right]
  rw [he]
  exact isCompact_closedBall _ _

private theorem disk_trace_integrable {Y : Type*} [NormedAddCommGroup Y] (f : ℂ → Y)
    (hCont : Continuous (fun z : UnitDisk => f z.val)) (hOutside : ∀ z ∉ diskSet, f z = 0) :
    Integrable f volume := by
  have hOn : ContinuousOn f diskSet := continuousOn_iff_continuous_domRestrict.mpr hCont
  have hInd : diskSet.indicator f = f := by
    funext z
    by_cases hz : z ∈ diskSet
    · exact indicator_of_mem hz f
    · rw [indicator_of_notMem hz f, hOutside z hz]
  rw [← hInd]
  exact (ContinuousOn.integrableOn_compact (μ := volume) diskSet_compact hOn).integrable_indicator
    diskSet_compact.measurableSet

private theorem same_closed_disk_slice_continuous {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X × UnitDisk → Y} {s : Set X} {x : X} (hx : x ∈ s)
    (hf : ContinuousOn f (s ×ˢ univ)) :
    Continuous (fun z : UnitDisk => f (x,z)) :=
  continuousOn_univ.mp (hf.comp (continuous_const.prodMk continuous_id).continuousOn
    (fun _ _ => ⟨hx, mem_univ _⟩))

theorem the_same_original_boundary_intrinsic_generator_has_its_actual_integrated_second_variation :
  ∀ (K : Representative) (P : IntrinsicGenerator K),
    ∃ F : AmbientClassFunction P.arity,
      (∀ U : Fin P.arity → SU2, F.scalar (fun i => (U i : Matrix2)) = P.class_function.scalar U) ∧
      ∀ (m : ℕ) (A : SmoothConnection K) (V : Fin m → SmoothConnection K),
        let X := Fin m → ℝ
        let row := fun (c : X) (z : ℂ) => intrinsicIntegrand P (affineConnection A V c) z
        let drow := fun (c : X) (z : ℂ) =>
          if ‖z‖ ≤ 1 then fderiv ℝ (fun a => row a z) c else 0
        let value := fun c : X => intrinsicValue P (affineConnection A V c)
        ∀ (c₀ : X) (r : ℝ), 0 ≤ r →
          let Q : Set (X × UnitDisk) := Metric.closedBall c₀ r ×ˢ univ
          let B := actualOriginalDiskOperatorCoefficient K P A V
          let E := actualOriginalDiskOperatorDirection K P V
          let U := actualOriginalDiskMatrixHolonomy K P A V
          ∃ (n : ℕ) (h : ℝ), 0 < h ∧ (n : ℝ) * h = 1 ∧
            (∀ p ∈ Q, ∀ i : Fin P.arity, |h| * ‖B p i‖ < 1) ∧
            (∀ p ∈ Q, ∀ i : Fin P.arity, U p i = subdivisionEndpoint h (B p i) n) ∧
            let D := fun p => actualOriginalDiskFirstCLM K P A V h n p
            let J := fun p (H L : X) (i : Fin P.arity) =>
              subdivisionDoubleInsertion h (B p i) n (E p.2 i H) (E p.2 i L)
            let W := fun (p : X × UnitDisk) (H : X) =>
              scalarSecondTest F.scalar (U p) (D p)
                (jointEndpointSecondTest h n (B p) (E p.2) H) H (P.disk_density.density p.2.val)
            (∀ H, ContinuousOn (fun p => W p H) Q ∧
              ∃ M > (0 : ℝ), ∀ p ∈ Q, ‖W p H‖ ≤ M) ∧
            (∀ p ∈ Q, ∀ H,
                HasFDerivAt (fun a => drow a p.2.val H) (W p H) p.1 ∧
                ∀ L, W p H L = P.disk_density.density p.2.val *
                  ((fderiv ℝ (fderiv ℝ F.scalar) (U p)) (D p L) (D p H) +
                    fderiv ℝ F.scalar (U p) (J p H L))) ∧
            (∀ c ∈ Metric.closedBall c₀ r, ∀ H,
              HasFDerivAt (fun a => fderiv ℝ value a H)
                (∫ z : ℂ, if hz : ‖z‖ ≤ 1 then W (c, ⟨z, hz⟩) H else 0) c ∧
              ∀ L, fderiv ℝ (fun a => fderiv ℝ value a H) c L =
                ∫ z : ℂ, if hz : ‖z‖ ≤ 1 then
                  let p : X × UnitDisk := (c, ⟨z, hz⟩)
                  P.disk_density.density z *
                    ((fderiv ℝ (fderiv ℝ F.scalar) (U p)) (D p L) (D p H) +
                      fderiv ℝ F.scalar (U p) (J p H L))
                else 0) := by
  classical
  intro K P
  obtain ⟨F, _, _, hAgree, _, hModel⟩ :=
    OriginalBoundaryIntrinsicGeneratorHasItsActualJointDiskDerivative.the_same_original_boundary_intrinsic_generator_has_its_actual_joint_disk_derivative K P
  obtain ⟨_, hρ, hJoint⟩ :=
    OriginalBoundaryIntrinsicGeneratorHasItsActualJointCoefficientPaths.the_same_original_boundary_intrinsic_generator_has_its_actual_joint_coefficient_paths K P
  refine ⟨F, hAgree, ?_⟩
  intro m A V X row drow value
  obtain ⟨_, hInt₁, _, hFirst, _⟩ :=
    OriginalBoundaryIntrinsicGeneratorHasItsActualIntegratedFirstVariation.the_same_original_boundary_intrinsic_generator_has_its_actual_integrated_first_variation K P m A V
  obtain ⟨hB, hE, _⟩ := hJoint m A V
  let B := actualOriginalDiskOperatorCoefficient K P A V
  let E := actualOriginalDiskOperatorDirection K P V
  let U := actualOriginalDiskMatrixHolonomy K P A V
  let D := fun (n : ℕ) (h : ℝ) => actualOriginalDiskFirstCLM K P A V h n
  let W := fun (n : ℕ) (h : ℝ) (p : X × UnitDisk) (H : X) =>
    scalarSecondTest F.scalar (U p) (D n h p)
      (jointEndpointSecondTest h n (B p) (E p.2) H) H (P.disk_density.density p.2.val)
  let patch := fun (c₀ : X) (r : ℝ) => Metric.closedBall c₀ r ×ˢ (univ : Set UnitDisk)
  have hOpen (n : ℕ) (h : ℝ) (c : X) (z : UnitDisk) (hh : 0 < h) (hend : (n : ℝ) * h = 1)
      (hs : ∀ i, |h| * ‖B (c,z) i‖ < 1) (H : X) :
      HasFDerivAt (fun a => drow a z.val H) (W n h (c,z) H) c := by
    have hU := actualDiskEndpoint_hasFDerivAt K P A V c z n hh hend hs
    have hJ : HasFDerivAt (fun a => D n h (a,z) H)
        (jointEndpointSecondTest h n (B (c,z)) (E z) H) c := by
      exact jointEndpointSecondTest_hasFDerivAt h n (fun a => B (a,z)) (E z) c H hs
        (actualDiskOperatorCoefficient_hasFDerivAt K P A V c z)
    have hrule := scalarSecondTest_hasFDerivAt F.scalar (fun a => U (a,z))
      (fun a => D n h (a,z)) c H (P.disk_density.density z.val) (D n h (c,z))
      (jointEndpointSecondTest h n (B (c,z)) (E z) H) F.smooth hU rfl hJ
    have hSmallN : ∀ᶠ a in 𝓝 c, ∀ i, |h| * ‖B (a,z) i‖ < 1 := by
      rw [Filter.eventually_all]
      intro i
      have hCi : Continuous (fun a => B (a,z) i) :=
        (continuous_apply i).comp (hB.comp (continuous_id.prodMk continuous_const))
      exact (isOpen_subdivisionCoefficientDomain h).preimage hCi |>.mem_nhds (hs i)
    apply hrule.congr_of_eventuallyEq
    filter_upwards [hSmallN] with a ha
    have hEa := actualDiskEndpoint_hasFDerivAt K P A V a z n hh hend ha
    have hFa : HasFDerivAt F.scalar (fderiv ℝ F.scalar (U (a,z))) (U (a,z)) :=
      (F.smooth.differentiable (by simp) _).hasFDerivAt
    have hd : HasFDerivAt (fun t => P.disk_density.density z.val * F.scalar (U (t,z)))
        (P.disk_density.density z.val • (fderiv ℝ F.scalar (U (a,z))).comp (D n h (a,z))) a :=
      (hFa.comp a hEa).const_smul (P.disk_density.density z.val)
    have hLiteral : (fun t => row t z.val) =
        fun t => P.disk_density.density z.val * F.scalar (U (t,z)) :=
      funext fun t => actual_intrinsic_row_eq_signed_ambient_class K P F hAgree A V t z
    rw [show drow a z.val = fderiv ℝ (fun t => row t z.val) a from ite_eq_left z.property,
      hLiteral, hd.fderiv]
    rfl
  let : CompactSpace UnitDisk := isCompact_iff_compactSpace.mp diskSet_compact
  have hPatch (c₀ : X) (r : ℝ) (hr : 0 ≤ r) :
      ∃ (n : ℕ) (h : ℝ), 0 < h ∧ (n : ℝ) * h = 1 ∧
        (∀ p ∈ patch c₀ r, ∀ i, |h| * ‖B p i‖ < 1) ∧
        (∀ p ∈ patch c₀ r, ∀ i, U p i = subdivisionEndpoint h (B p i) n) ∧
        (∀ H, ContinuousOn (fun p => W n h p H) (patch c₀ r) ∧
          ∃ M > (0 : ℝ), ∀ p ∈ patch c₀ r, ‖W n h p H‖ ≤ M) := by
    obtain ⟨n,h,hh,hend,hs,hUC,hDC,_,_,hpoints,_,_,_⟩ := hModel m A V c₀ r hr
    refine ⟨n,h,hh,hend,hs,fun p hp => (hpoints p hp).1,?_⟩
    intro H
    have hJ := jointEndpointSecondTest_continuousOn h n B (fun p => E p.2)
      (patch c₀ r) hB.continuousOn (hE.comp continuous_snd).continuousOn hs H
    have hW : ContinuousOn (fun p => W n h p H) (patch c₀ r) :=
      scalarSecondTest_continuousOn F.scalar U (D n h)
        (fun p => jointEndpointSecondTest h n (B p) (E p.2) H) H
        (fun p => P.disk_density.density p.2.val) (patch c₀ r) F.smooth hUC hDC hJ
        (hρ.comp continuous_snd).continuousOn
    have hcomp : IsCompact (patch c₀ r) := (isCompact_closedBall c₀ r).prod isCompact_univ
    obtain ⟨M,hM⟩ := hcomp.exists_bound_of_continuousOn hW
    exact ⟨hW,max M 0+1,by positivity,fun p hp =>
      (hM p hp).trans ((le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one))⟩
  let T := fun (c : X) (z : ℂ) (H : X) => fderiv ℝ (fun a => drow a z H) c
  have hOff (z : ℂ) (hz : z ∉ diskSet) (H : X) :
      (fun a => drow a z H) = fun _ => 0 := by
    funext a
    rw [show drow a z = 0 from ite_eq_right (show ¬ ‖z‖ ≤ 1 from hz)]
    rfl
  have hOff₂ (c : X) (z : ℂ) (hz : z ∉ diskSet) (H : X) : T c z H = 0 :=
    ((hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) c).congr_of_eventuallyEq
      (Eventually.of_forall (congrFun (hOff z hz H)))).fderiv
  have hIntegral (c : X) (H : X) :
      HasFDerivAt (fun a => fderiv ℝ value a H) (∫ z : ℂ, T c z H) c ∧
      Integrable (fun z => T c z H) volume := by
    obtain ⟨n,h,hh,he,hs,_,hW⟩ := hPatch c 1 zero_le_one
    obtain ⟨hCont,M,hM,hNorm⟩ := hW H
    have hc : c ∈ Metric.closedBall c 1 := Metric.mem_closedBall_self zero_le_one
    have hAt (a : X) (ha : a ∈ Metric.closedBall c 1) (z : UnitDisk) :
        HasFDerivAt (fun d => drow d z.val H) (W n h (a,z) H) a :=
      hOpen n h a z hh he (hs (a,z) ⟨ha,mem_univ _⟩) H
    have hTC : Continuous (fun z : UnitDisk => T c z.val H) := by
      have heq : (fun z : UnitDisk => T c z.val H) = fun z => W n h (c,z) H :=
        funext fun z => (hAt c hc z).fderiv
      rw [heq]
      exact same_closed_disk_slice_continuous hc hCont
    have hInt := disk_trace_integrable (fun z => T c z H) hTC (fun z hz => hOff₂ c z hz H)
    let bound := diskSet.indicator (fun _ => M)
    have hb : Integrable bound volume :=
      (ContinuousOn.integrableOn_compact (μ := volume) diskSet_compact
        continuous_const.continuousOn).integrable_indicator diskSet_compact.measurableSet
    have hi (a : X) : Integrable (fun z => drow a z H) volume :=
      (ContinuousLinearMap.apply ℝ ℝ H).integrable_comp (hInt₁ a).2
    have hTb (a : X) (ha : a ∈ Metric.ball c 1) (z : ℂ) : ‖T a z H‖ ≤ bound z := by
      change ‖T a z H‖ ≤ diskSet.indicator (fun _ => M) z
      by_cases hz : z ∈ diskSet
      · have hhT : T a z H = W n h (a,⟨z,hz⟩) H :=
          (hAt a (Metric.ball_subset_closedBall ha) ⟨z,hz⟩).fderiv
        rw [indicator_of_mem hz, hhT]
        exact hNorm (a,⟨z,hz⟩) ⟨Metric.ball_subset_closedBall ha,mem_univ _⟩
      · rw [indicator_of_notMem hz, hOff₂ a z hz H, norm_zero]
    have hTD (a : X) (ha : a ∈ Metric.ball c 1) (z : ℂ) :
        HasFDerivAt (fun d => drow d z H) (T a z H) a := by
      by_cases hz : z ∈ diskSet
      · have hloc := hAt a (Metric.ball_subset_closedBall ha) ⟨z,hz⟩
        exact hloc.differentiableAt.hasFDerivAt
      · rw [hOff z hz H, hOff₂ a z hz H]
        exact hasFDerivAt_const 0 a
    have hd := hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F := fun a z => drow a z H) (F' := fun a z => T a z H) (μ := volume) (bound := bound)
      (Metric.ball_mem_nhds c zero_lt_one)
      (Eventually.of_forall fun a => (hi a).aestronglyMeasurable)
      (hi c) hInt.aestronglyMeasurable
      (Eventually.of_forall fun z a ha => hTb a ha z) hb
      (Eventually.of_forall fun z a ha => hTD a ha z)
    exact ⟨hd.congr_of_eventuallyEq (Eventually.of_forall fun a => hFirst a H),hInt⟩
  intro c₀ r hr Q B' E' U'
  obtain ⟨n,h,hh,he,hs,hu,hW⟩ := hPatch c₀ r hr
  refine ⟨n,h,hh,he,hs,hu,hW,?_⟩
  let D' := D n h
  let J' := fun (p : X × UnitDisk) (H L : X) (i : Fin P.arity) =>
    subdivisionDoubleInsertion h (B p i) n (E p.2 i H) (E p.2 i L)
  let W' := W n h
  have hEval (p : X × UnitDisk) (hp : p ∈ Q) (H L : X) :
      W' p H L = P.disk_density.density p.2.val *
        ((fderiv ℝ (fderiv ℝ F.scalar) (U' p)) (D' p L) (D' p H) +
          fderiv ℝ F.scalar (U' p) (J' p H L)) := by
    have hJ : jointEndpointSecondTest h n (B p) (E p.2) H L = J' p H L := by
      funext i
      exact jointEndpointSecondTest_apply h n (B p) (E p.2) (hs p hp) H L i
    change P.disk_density.density p.2.val *
      ((fderiv ℝ (fderiv ℝ F.scalar) (U' p)) (D' p L) (D' p H) +
        fderiv ℝ F.scalar (U' p) (jointEndpointSecondTest h n (B p) (E p.2) H L)) = _
    rw [hJ]
  refine ⟨fun p hp H => ⟨hOpen n h p.1 p.2 hh he (hs p hp) H,hEval p hp H⟩,?_⟩
  intro c hc H
  have hFrozen (z : ℂ) : T c z H = if hz : ‖z‖ ≤ 1 then W' (c,⟨z,hz⟩) H else 0 := by
    by_cases hz : ‖z‖ ≤ 1
    · rw [dif_pos hz]
      exact (hOpen n h c ⟨z,hz⟩ hh he (hs (c,⟨z,hz⟩) ⟨hc,mem_univ _⟩) H).fderiv
    · rw [dif_neg hz]
      exact hOff₂ c z hz H
  refine ⟨?_,?_⟩
  · have hIntegralEq :
        (∫ z : ℂ, T c z H) = ∫ z : ℂ, if hz : ‖z‖ ≤ 1 then W' (c,⟨z,hz⟩) H else 0 := by
      exact congrArg (fun f : ℂ → (X →L[ℝ] ℝ) => ∫ z, f z) (funext hFrozen)
    change HasFDerivAt (fun a => fderiv ℝ value a H)
      (∫ z : ℂ, if hz : ‖z‖ ≤ 1 then W' (c,⟨z,hz⟩) H else 0) c
    rw [← hIntegralEq]
    exact (hIntegral c H).1
  · intro L
    rw [(hIntegral c H).1.fderiv, ContinuousLinearMap.integral_apply (hIntegral c H).2 L]
    apply congrArg (fun q : ℂ → ℝ => ∫ z, q z)
    funext z
    rw [hFrozen]
    by_cases hz : ‖z‖ ≤ 1
    · simp only [dif_pos hz]
      exact hEval (c,⟨z,hz⟩) ⟨hc,mem_univ _⟩ H L
    · simp only [dif_neg hz, ContinuousLinearMap.zero_apply]

#print axioms the_same_original_boundary_intrinsic_generator_has_its_actual_integrated_second_variation

end KnotHolonomy.ProofExecution20261113.OriginalBoundaryIntrinsicGeneratorHasItsActualIntegratedSecondVariation
