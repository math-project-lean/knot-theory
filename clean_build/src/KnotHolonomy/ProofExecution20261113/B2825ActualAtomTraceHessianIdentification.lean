import KnotHolonomy.ProofExecution20261113.OriginalBoundaryIntrinsicGeneratorHasItsActualIntegratedSecondVariation
import KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyAtomsKeepTheirActualPhysicalGradients

noncomputable section
open Set Topology Filter Function MeasureTheory Manifold Bundle Matrix KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane KnotHolonomy.Dots.Development.BoundaryTransport KnotHolonomy.Dots.Development.ManifoldConnections KnotHolonomy.Dots.Development.HolonomyPerturbation KnotHolonomy.Dots.Development.FlatCorrespondence KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.FullContracts20261013.FloerPerturbations KnotHolonomy.FullContracts20261013.CobordismPerturbations KnotHolonomy.ProofExecution20261113.OriginalBoundaryIntrinsicGeneratorHasItsActualIntegratedSecondVariation KnotHolonomy.ProofExecution20261113.B2822OrderedVolterraSecondInsertion KnotHolonomy.ProofExecution20261113.B2822ExplicitDiskSecondRow
open scoped Manifold ContDiff BigOperators Matrix Matrix.Norms.Elementwise _root_.Topology
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 7500000
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology

namespace KnotHolonomy.ProofExecution20261113.B2825ActualAtomTraceHessianIdentification

open private affineLine_eval from
  KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyGradientKeepsItsActualFiniteLinearity

abbrev TwoOriginalDirections := Fin 2 → ℝ
def firstCoordinate : TwoOriginalDirections := ![1,0]
def secondCoordinate : TwoOriginalDirections := ![0,1]

private theorem original_two_direction_rectangle {K : Representative}
    (A H W : SmoothConnection K) (s t : ℝ) :
    affineConnection A ![H,W] (s • firstCoordinate + t • secondCoordinate) =
      affineLine (affineLine A H s) W t := by
  apply Subtype.ext
  funext p
  apply ContinuousLinearMap.ext
  intro u
  rw [affineLine_eval,affineLine_eval]
  change affineTangentForm (𝓡 3) A.val (fun i => (![H,W] i).val)
    (s • firstCoordinate + t • secondCoordinate) p u = _
  rw [affineTangentForm_apply,Fin.sum_univ_two]
  simp [firstCoordinate,secondCoordinate,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_assoc]

private theorem original_two_direction_rectangle_flip {K : Representative}
    (A H W : SmoothConnection K) (s t : ℝ) :
    affineConnection A ![H,W] (t • firstCoordinate + s • secondCoordinate) =
      affineLine (affineLine A W s) H t := by
  rw [original_two_direction_rectangle]
  apply Subtype.ext
  funext p
  apply ContinuousLinearMap.ext
  intro v
  simp only [affineLine_eval,add_assoc]
  rw [add_comm (t • H.val p v) (s • W.val p v)]

private theorem actual_coordinate_line_hasDerivAt (Y : TwoOriginalDirections) :
    HasDerivAt (fun s : ℝ => s • Y) Y 0 := by
  let L : ℝ →L[ℝ] TwoOriginalDirections := (ContinuousLinearMap.id ℝ ℝ).smulRight Y
  have hL : HasFDerivAt (fun s : ℝ => L s) L (0:ℝ) :=
    ContinuousLinearMap.hasFDerivAt (𝕜 := ℝ) (E := ℝ) (F := TwoOriginalDirections) L
  have hc := hL.hasDerivAt
  change HasDerivAt (fun s : ℝ => s • Y) ((1:ℝ) • Y) 0 at hc
  simpa only [one_smul] using hc

theorem the_same_actual_boundary_atom_trace_pairs_differentiate_as_its_original_scalar_mixed_hessian :
  ∀ (K : Representative) (ν : ℕ), (ν:ℝ) ≠ 0 →
    ∀ (P : WeightedFamily K) (i : ℕ) (V : SmoothGradientOutput ν P)
      (A H W : SmoothConnection K),
      HasCompactSupport (testNormSquare ν H) →
      HasCompactSupport (testNormSquare ν W) →
    let μ := patchedConeMeasure K (ν:ℝ)
    let a : Perturbation := lp.single 1 i (P.weight i)
    let val := fun u : TwoOriginalDirections =>
      intrinsicValue (P.generator i) (affineConnection A ![H,W] u)
    let pair := fun (S T : SmoothConnection K) (s : ℝ) =>
      ∫ x, tracePairingDensity ν (V.gradient a (affineLine A S s)) T x ∂μ
    let m := fderiv ℝ (fun u => fderiv ℝ val u secondCoordinate) 0 firstCoordinate
    (∀ s : ℝ, pair H W s = fderiv ℝ val (s • firstCoordinate) secondCoordinate) ∧
    (∀ s : ℝ, pair W H s = fderiv ℝ val (s • secondCoordinate) firstCoordinate) ∧
    HasDerivAt (pair H W) m 0 ∧ HasDerivAt (pair W H) m 0 := by
  classical
  intro K ν hν P i V A H W hH hW μ a val pair m
  let Q := P.generator i
  have hFirst : ∀ u : TwoOriginalDirections, DifferentiableAt ℝ val u := by
    intro u
    obtain ⟨_,_,hDer,_,_⟩ :=
      OriginalBoundaryIntrinsicGeneratorHasItsActualIntegratedFirstVariation.the_same_original_boundary_intrinsic_generator_has_its_actual_integrated_first_variation K Q 2 A ![H,W]
    exact (hDer u).differentiableAt
  have hP (s : ℝ) : HasDerivAt (fun t => intrinsicValue Q (affineLine (affineLine A H s) W t))
      (pair H W s) 0 :=
    (((OriginalBoundaryHolonomyAtomsKeepTheirActualPhysicalGradients.the_same_boundary_holonomy_atoms_keep_their_actual_physical_gradients
      K ν hν (affineLine A H s)).2.1 P P i i V V rfl).2.2.2 W hW).2.1
  have hPflip (s : ℝ) : HasDerivAt (fun t => intrinsicValue Q (affineLine (affineLine A W s) H t))
      (pair W H s) 0 :=
    (((OriginalBoundaryHolonomyAtomsKeepTheirActualPhysicalGradients.the_same_boundary_holonomy_atoms_keep_their_actual_physical_gradients
      K ν hν (affineLine A W s)).2.1 P P i i V V rfl).2.2.2 H hH).2.1
  have hCoordinates (s : ℝ) (X Y : TwoOriginalDirections) :
      HasDerivAt (fun t : ℝ => s • X + t • Y) Y 0 := by
    exact (actual_coordinate_line_hasDerivAt Y).const_add (s • X)
  have hEq (s : ℝ) : pair H W s = fderiv ℝ val (s • firstCoordinate) secondCoordinate := by
    have hComp := (hFirst (s • firstCoordinate)).hasFDerivAt.comp_hasDerivAt_of_eq
      (0:ℝ) (hCoordinates s firstCoordinate secondCoordinate) (by simp)
    have hComp' : HasDerivAt (fun t => intrinsicValue Q (affineLine (affineLine A H s) W t))
        (fderiv ℝ val (s • firstCoordinate) secondCoordinate) 0 := by
      have he : (val ∘ fun t : ℝ => s • firstCoordinate + t • secondCoordinate) =
          fun t => intrinsicValue Q (affineLine (affineLine A H s) W t) :=
        funext (fun t => congrArg (intrinsicValue Q) (original_two_direction_rectangle A H W s t))
      rw [← he]
      exact hComp
    exact (hP s).unique hComp'
  have hEqflip (s : ℝ) : pair W H s = fderiv ℝ val (s • secondCoordinate) firstCoordinate := by
    have hComp := (hFirst (s • secondCoordinate)).hasFDerivAt.comp_hasDerivAt_of_eq
      (0:ℝ) (hCoordinates s secondCoordinate firstCoordinate) (by simp)
    have hComp' : HasDerivAt (fun t => intrinsicValue Q (affineLine (affineLine A W s) H t))
        (fderiv ℝ val (s • secondCoordinate) firstCoordinate) 0 := by
      have he : (val ∘ fun t : ℝ => s • secondCoordinate + t • firstCoordinate) =
          fun t => intrinsicValue Q (affineLine (affineLine A W s) H t) :=
        funext (fun t => congrArg (intrinsicValue Q) (by
          change affineConnection A ![H,W] (s • secondCoordinate + t • firstCoordinate) = _
          rw [add_comm]
          exact original_two_direction_rectangle_flip A H W s t))
      rw [← he]
      exact hComp
    exact (hPflip s).unique hComp'
  obtain ⟨F,_,hf⟩ :=
    the_same_original_boundary_intrinsic_generator_has_its_actual_integrated_second_variation K Q
  obtain ⟨n,h,hh,he,_,_,_,_,hInt⟩ := hf 2 A ![H,W] 0 1 zero_le_one
  have h0 : (0 : TwoOriginalDirections) ∈ Metric.closedBall 0 1 := Metric.mem_closedBall_self zero_le_one
  have hL := (hInt 0 h0 secondCoordinate)
  have hR := (hInt 0 h0 firstCoordinate)
  have hs :
      fderiv ℝ (fun u => fderiv ℝ val u firstCoordinate) 0 secondCoordinate =
        fderiv ℝ (fun u => fderiv ℝ val u secondCoordinate) 0 firstCoordinate := by
    rw [hR.2 secondCoordinate,hL.2 firstCoordinate]
    apply integral_congr_ae
    filter_upwards [] with z
    by_cases hz : ‖z‖ ≤ 1
    · simp only [dif_pos hz]
      let p : TwoOriginalDirections × UnitDisk := (0,⟨z,hz⟩)
      let U := actualOriginalDiskMatrixHolonomy K Q A ![H,W] p
      let D := actualOriginalDiskFirstCLM K Q A ![H,W] h n p
      let E := actualOriginalDiskOperatorDirection K Q ![H,W] p.2
      let B := actualOriginalDiskOperatorCoefficient K Q A ![H,W] p
      have hF := (F.smooth.contDiffAt (x := U)).isSymmSndFDerivAt (by simp)
      have hJ : (fun i => subdivisionDoubleInsertion h (B i) n (E i firstCoordinate) (E i secondCoordinate)) =
          (fun i => subdivisionDoubleInsertion h (B i) n (E i secondCoordinate) (E i firstCoordinate)) :=
        funext (fun i => same_chronological_second_insertion_accepts_swapped_directions h (B i) n (E i firstCoordinate) (E i secondCoordinate))
      change Q.disk_density.density z *
          ((fderiv ℝ (fderiv ℝ F.scalar) U) (D secondCoordinate) (D firstCoordinate) +
            (fderiv ℝ F.scalar U) (fun i => subdivisionDoubleInsertion h (B i) n (E i firstCoordinate) (E i secondCoordinate))) =
        Q.disk_density.density z *
          ((fderiv ℝ (fderiv ℝ F.scalar) U) (D firstCoordinate) (D secondCoordinate) +
            (fderiv ℝ F.scalar U) (fun i => subdivisionDoubleInsertion h (B i) n (E i secondCoordinate) (E i firstCoordinate)))
      rw [hJ,hF.eq (D secondCoordinate) (D firstCoordinate)]
    · simp only [dif_neg hz]
  have hAlong := actual_coordinate_line_hasDerivAt
  have hHline := hL.1.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq
    (0:ℝ) (hAlong firstCoordinate) (by simp)
  have hWline := hR.1.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq
    (0:ℝ) (hAlong secondCoordinate) (by simp)
  refine ⟨hEq,hEqflip, ?_, ?_⟩
  · exact hHline.congr_of_eventuallyEq (Filter.Eventually.of_forall hEq)
  · change HasDerivAt (pair W H)
      (fderiv ℝ (fun u => fderiv ℝ val u secondCoordinate) 0 firstCoordinate) 0
    rw [← hs]
    exact hWline.congr_of_eventuallyEq (Filter.Eventually.of_forall hEqflip)

end KnotHolonomy.ProofExecution20261113.B2825ActualAtomTraceHessianIdentification

namespace KnotHolonomy.ProofExecution20261113.B2825FixedOriginalDiskMixedModel

open private actualDiskOperatorCoefficient_hasFDerivAt actualDiskEndpoint_hasFDerivAt
  actual_intrinsic_row_eq_signed_ambient_class from
  KnotHolonomy.ProofExecution20261113.OriginalBoundaryIntrinsicGeneratorHasItsActualIntegratedSecondVariation

/-- The tested scalar second CLM, evaluated on one fixed native subdivision. -/
def originalFixedDiskSecondCLM (K : Representative) (P : IntrinsicGenerator K)
    (F : AmbientClassFunction P.arity) {m : ℕ}
    (A : SmoothConnection K) (V : Fin m → SmoothConnection K)
    (h : ℝ) (n : ℕ) (p : (Fin m → ℝ) × UnitDisk) (H : Fin m → ℝ) :
      (Fin m → ℝ) →L[ℝ] ℝ :=
  let U := actualOriginalDiskMatrixHolonomy K P A V p
  let D := actualOriginalDiskFirstCLM K P A V h n p
  let B := actualOriginalDiskOperatorCoefficient K P A V p
  let E := actualOriginalDiskOperatorDirection K P V p.2
  scalarSecondTest F.scalar U D (jointEndpointSecondTest h n B E H) H (P.disk_density.density p.2.val)

private theorem any_fixed_valid_subdivision_gives_same_second_row (K : Representative)
    (P : IntrinsicGenerator K) (F : AmbientClassFunction P.arity)
    (hAgree : ∀ U : Fin P.arity → SU2, F.scalar (fun i => (U i : Matrix2)) = P.class_function.scalar U)
    {m : ℕ} (A : SmoothConnection K) (V : Fin m → SmoothConnection K)
    (h : ℝ) (n : ℕ) (c : Fin m → ℝ) (z : UnitDisk) (H : Fin m → ℝ)
    (hh : 0 < h) (he : (n:ℝ)*h = 1)
    (hS : ∀ i, |h| * ‖actualOriginalDiskOperatorCoefficient K P A V (c,z) i‖ < 1) :
    HasFDerivAt (fun a => (fderiv ℝ (fun d => intrinsicIntegrand P (affineConnection A V d) z.val) a) H)
      (originalFixedDiskSecondCLM K P F A V h n (c,z) H) c := by
  let X := Fin m → ℝ
  let B := actualOriginalDiskOperatorCoefficient K P A V
  let E := actualOriginalDiskOperatorDirection K P V
  let U := fun a : X => actualOriginalDiskMatrixHolonomy K P A V (a,z)
  let D := fun a : X => actualOriginalDiskFirstCLM K P A V h n (a,z)
  obtain ⟨_,_,hC⟩ :=
    OriginalBoundaryIntrinsicGeneratorHasItsActualJointCoefficientPaths.the_same_original_boundary_intrinsic_generator_has_its_actual_joint_coefficient_paths K P
  obtain ⟨hB,_,_⟩ := hC m A V
  have hU := actualDiskEndpoint_hasFDerivAt K P A V c z n hh he hS
  have hJ : HasFDerivAt (fun a => D a H)
      (jointEndpointSecondTest h n (B (c,z)) (E z) H) c :=
    jointEndpointSecondTest_hasFDerivAt h n (fun a => B (a,z)) (E z) c H hS
      (actualDiskOperatorCoefficient_hasFDerivAt K P A V c z)
  have hhess := scalarSecondTest_hasFDerivAt F.scalar U D c H (P.disk_density.density z.val)
    (D c) (jointEndpointSecondTest h n (B (c,z)) (E z) H) F.smooth hU rfl hJ
  apply hhess.congr_of_eventuallyEq
  have hs : ∀ᶠ a in 𝓝 c, ∀ i, |h| * ‖B (a,z) i‖ < 1 := by
    rw [Filter.eventually_all]
    intro i
    have hCi : Continuous (fun a => B (a,z) i) :=
      (continuous_apply i).comp (hB.comp (continuous_id.prodMk continuous_const))
    exact (isOpen_subdivisionCoefficientDomain h).preimage hCi |>.mem_nhds (hS i)
  filter_upwards [hs] with a ha
  have hEa := actualDiskEndpoint_hasFDerivAt K P A V a z n hh he ha
  have hFa : HasFDerivAt F.scalar (fderiv ℝ F.scalar (U a)) (U a) :=
    (F.smooth.differentiable (by simp) _).hasFDerivAt
  have hd : HasFDerivAt (fun d => P.disk_density.density z.val * F.scalar (U d))
      (P.disk_density.density z.val • (fderiv ℝ F.scalar (U a)).comp (D a)) a :=
    (hFa.comp a hEa).const_smul (P.disk_density.density z.val)
  have hLiteral : (fun d => intrinsicIntegrand P (affineConnection A V d) z.val) =
      fun d => P.disk_density.density z.val * F.scalar (U d) :=
    funext (fun d => actual_intrinsic_row_eq_signed_ambient_class K P F hAgree A V d z)
  rw [hLiteral,hd.fderiv]
  rfl

theorem the_original_integrated_mixed_scalar_row_is_read_on_every_valid_fixed_native_subdivision :
  ∀ (K : Representative) (P : IntrinsicGenerator K),
    ∃ F : AmbientClassFunction P.arity,
      (∀ U : Fin P.arity → SU2, F.scalar (fun i => (U i : Matrix2)) = P.class_function.scalar U) ∧
      ∀ (m : ℕ) (A : SmoothConnection K) (V : Fin m → SmoothConnection K),
        let X := Fin m → ℝ
        let value := fun c : X => intrinsicValue P (affineConnection A V c)
        ∀ (c H L : X) (n : ℕ) (h : ℝ), 0 < h → (n:ℝ)*h = 1 →
          (∀ (z : UnitDisk) (i : Fin P.arity),
            |h| * ‖actualOriginalDiskOperatorCoefficient K P A V (c,z) i‖ < 1) →
          fderiv ℝ (fun a => fderiv ℝ value a H) c L =
            ∫ z : ℂ, if hz : ‖z‖ ≤ 1 then originalFixedDiskSecondCLM K P F A V h n (c,⟨z,hz⟩) H L else 0 := by
  classical
  intro K P
  obtain ⟨F,hAgree,hAll⟩ :=
    the_same_original_boundary_intrinsic_generator_has_its_actual_integrated_second_variation K P
  refine ⟨F,hAgree,?_⟩
  intro m A V X value c H L n h hh he hsmall
  obtain ⟨n₀,h₀,hh₀,he₀,_,_,_,hP,hI⟩ := hAll m A V c 1 zero_le_one
  have hc : c ∈ Metric.closedBall c 1 := Metric.mem_closedBall_self zero_le_one
  rw [(hI c hc H).2 L]
  apply integral_congr_ae
  filter_upwards [] with z
  by_cases hz : ‖z‖ ≤ 1
  · let z' : UnitDisk := ⟨z,hz⟩
    have hp := hP (c,z') ⟨hc,mem_univ _⟩ H
    have h1 := any_fixed_valid_subdivision_gives_same_second_row K P F hAgree A V h n c z' H hh he (hsmall z')
    have h2 := hp.1
    have hRow : (fun a : X =>
        (if ‖z'.val‖ ≤ 1 then fderiv ℝ (fun d => intrinsicIntegrand P (affineConnection A V d) z'.val) a else 0) H) =
      fun a => (fderiv ℝ (fun d => intrinsicIntegrand P (affineConnection A V d) z'.val) a) H := by
      funext a
      exact congrArg (fun L : X →L[ℝ] ℝ => L H) (ite_eq_left z'.property)
    rw [hRow] at h2
    have e := DFunLike.congr_fun (h2.unique h1) L
    simpa only [dif_pos hz] using (hp.2 L).symm.trans e
  · simp only [dif_neg hz]

end KnotHolonomy.ProofExecution20261113.B2825FixedOriginalDiskMixedModel
