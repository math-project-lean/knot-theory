import KnotHolonomy.Family.KnotTubeMap
import KnotHolonomy.Dots.Development.SingularAnalysis.NormalConeFrame
import TauCeti.KnotTheory.SmoothCircle

noncomputable section
open Set Filter Function Bundle Manifold Module KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotNormalFrame KnotHolonomy.Family.KnotNormalTwoFrame
open scoped Manifold ContDiff InnerProductSpace Topology BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.S3ActualIncomingUnknotComplexCoordinate

open KnotHolonomy.Dots.Development.SingularAnalysis

private abbrev actualUnknot : Representative := unknotRepresentative
private abbrev normalCoordinate := SingularReference.normalCoordinate
private abbrev normalReadCLM := KnotHolonomy.Dots.Development.ReferenceConnection.normalComplexCLM
private abbrev sphereCoordinate (p : S3) : ℂ := normalCoordinate (p : E4)
private abbrev nativePhase (s : Circle) : ℂ := normalCoordinate (unitNormal actualUnknot s)

local instance : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B701:{stage}:NOT_PASS {← IO.monoMsNow}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_4fea66f09148_B701_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

private theorem firstPlane_coordinates (z : ℂ) :
    (TauCeti.complexToEuclideanFour z) 0 = z.re ∧
    (TauCeti.complexToEuclideanFour z) 1 = z.im ∧
    (TauCeti.complexToEuclideanFour z) 2 = 0 ∧
    (TauCeti.complexToEuclideanFour z) 3 = 0 := by
  norm_num [TauCeti.complexToEuclideanFour_apply, PiLp.single_apply]

private theorem actual_position (s : Circle) :
    ambientPosition actualUnknot s = TauCeti.complexToEuclideanFour (s : ℂ) := by
  exact (TauCeti.coe_unknot_apply s).trans (TauCeti.complexToEuclideanFour_apply (s : ℂ)).symm

private theorem normalCoordinate_zero_iff (p : E4) :
    normalCoordinate p = 0 ↔ p 2 = 0 ∧ p 3 = 0 := by
  rw [SingularReference.normalCoordinate_apply]
  constructor
  · intro hp
    exact ⟨by simpa using congrArg Complex.re hp, by simpa using congrArg Complex.im hp⟩
  · rintro ⟨h2, h3⟩
    simp [h2, h3]

private theorem sphereCoordinate_zero_iff (p : S3) :
    sphereCoordinate p = 0 ↔ p ∈ Set.range (fun s : Circle => actualUnknot s) := by
  constructor
  · intro hp
    obtain ⟨h2, h3⟩ := (normalCoordinate_zero_iff (p : E4)).mp hp
    let c : ℂ := ⟨(p : E4) 0, (p : E4) 1⟩
    have hSphere : ‖(p : E4)‖ = 1 := norm_eq_of_mem_sphere p
    have hNormSq : ‖c‖ ^ 2 = 1 := by
      have h := EuclideanSpace.real_norm_sq_eq (p : E4)
      rw [hSphere] at h
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simpa [c, Fin.sum_univ_succ, h2, h3, pow_two] using h.symm
    have hNorm : ‖c‖ = 1 := by nlinarith [norm_nonneg c]
    let s : Circle := ⟨c, mem_sphere_zero_iff_norm.mpr hNorm⟩
    refine ⟨s, Subtype.ext ?_⟩
    change ambientPosition actualUnknot s = (p : E4)
    rw [actual_position]
    obtain ⟨hc0, hc1, hc2, hc3⟩ := firstPlane_coordinates c
    apply PiLp.ext
    intro i
    fin_cases i
    · exact hc0
    · exact hc1
    · exact hc2.trans h2.symm
    · exact hc3.trans h3.symm
  · rintro ⟨s, rfl⟩
    change normalCoordinate (ambientPosition actualUnknot s) = 0
    rw [actual_position, normalCoordinate_zero_iff]
    exact (firstPlane_coordinates (s : ℂ)).2.2

run_cmd recordBoundary "ACTUAL_UNKNOT_ZERO_SET_END"

private theorem actual_unit_tangent (s : Circle) :
    unitTangent actualUnknot s = TauCeti.complexToEuclideanFour ((s : ℂ) * Complex.I) := by
  have hd := TauCeti.complexToEuclideanFour.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
    0 (KnotHolonomy.Unknotting.DiagramEquivalence.DiagramReparametrization.angularCurve_coe_hasDerivAt s)
  have ha : angularTangent actualUnknot s =
      TauCeti.complexToEuclideanFour ((s : ℂ) * Complex.I) := by
    unfold angularTangent
    simp only [actual_position]
    exact hd.deriv
  have hn : ‖angularTangent actualUnknot s‖ = 1 := by
    rw [ha, TauCeti.complexToEuclideanFour.norm_map, norm_mul, Circle.norm_coe, Complex.norm_I,
      one_mul]
  rw [unitTangent, hn, inv_one, one_smul, ha]

private theorem inner_four (u v : E4) :
    ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + u 3 * v 3 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_succ]
  ring

private theorem oriented_normal_phase (s : Circle) :
    ‖nativePhase s‖ = 1 ∧
      normalCoordinate (secondNormal actualUnknot s) = nativePhase s * Complex.I := by
  let p := ambientPosition actualUnknot s
  let t := unitTangent actualUnknot s
  let w := unitNormal actualUnknot s
  let x := (s : ℂ).re
  let y := (s : ℂ).im
  have hUnit : x ^ 2 + y ^ 2 = 1 := by
    have h := Complex.normSq_eq_norm_sq (s : ℂ)
    rw [Circle.norm_coe] at h
    simpa [Complex.normSq_apply, x, y, pow_two] using h
  have hp : p 0 = x ∧ p 1 = y ∧ p 2 = 0 ∧ p 3 = 0 := by
    dsimp only [p, x, y]
    rw [actual_position]
    exact firstPlane_coordinates (s : ℂ)
  have ht : t 0 = -y ∧ t 1 = x ∧ t 2 = 0 ∧ t 3 = 0 := by
    dsimp only [t, x, y]
    rw [actual_unit_tangent]
    simp
  obtain ⟨hp0, hp1, hp2, hp3⟩ := hp
  obtain ⟨ht0, ht1, ht2, ht3⟩ := ht
  have determinant : p 0 * t 1 - p 1 * t 0 = 1 := by
    rw [hp0, hp1, ht0, ht1]
    nlinarith [hUnit]
  have hwp : ⟪p, w⟫_ℝ = 0 := unitNormal_inner_position actualUnknot s
  have hwt : ⟪t, w⟫_ℝ = 0 := inner_unitTangent_firstNormal actualUnknot s
  rw [inner_four, hp0, hp1, hp2, hp3, zero_mul, zero_mul, add_zero, add_zero] at hwp
  rw [inner_four, ht0, ht1, ht2, ht3, zero_mul, zero_mul, add_zero, add_zero] at hwt
  have hw0 : w 0 = 0 := by
    calc
      w 0 = (x ^ 2 + y ^ 2) * w 0 := by rw [hUnit, one_mul]
      _ = x * (x * w 0 + y * w 1) - y * (-y * w 0 + x * w 1) := by ring
      _ = 0 := by
        rw [hwp, hwt]
        ring
  have hw1 : w 1 = 0 := by
    calc
      w 1 = (x ^ 2 + y ^ 2) * w 1 := by rw [hUnit, one_mul]
      _ = y * (x * w 0 + y * w 1) + x * (-y * w 0 + x * w 1) := by ring
      _ = 0 := by
        rw [hwp, hwt]
        ring
  have hNorm : ‖normalCoordinate w‖ = 1 := by
    rw [SingularReference.normalCoordinate_norm]
    have hw : ‖w‖ = 1 := unitNormal_norm actualUnknot s
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    have h := EuclideanSpace.real_norm_sq_eq w
    rw [hw] at h
    simpa [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ, hw0, hw1] using h.symm
  have hc2 : (secondNormal actualUnknot s) 2 = -w 3 := by
    change -minor3 p t w 0 1 3 = -w 3
    calc
      -minor3 p t w 0 1 3 = -(p 0 * t 1 - p 1 * t 0) * w 3 := by
        simp only [minor3, ht3, hp3, zero_mul, sub_zero, add_zero]
        ring
      _ = -w 3 := by rw [determinant, neg_mul, one_mul]
  have hc3 : (secondNormal actualUnknot s) 3 = w 2 := by
    change minor3 p t w 0 1 2 = w 2
    calc
      minor3 p t w 0 1 2 = (p 0 * t 1 - p 1 * t 0) * w 2 := by
        simp only [minor3, ht2, hp2, zero_mul, sub_zero, add_zero]
        ring
      _ = w 2 := by rw [determinant, one_mul]
  refine ⟨hNorm, ?_⟩
  change normalCoordinate (secondNormal actualUnknot s) = normalCoordinate w * Complex.I
  rw [← SingularReference.normalCoordinate_angularVector]
  rw [SingularReference.normalCoordinate_apply, SingularReference.normalCoordinate_apply, hc2, hc3]
  rfl

run_cmd recordBoundary "ACTUAL_COFACTOR_POSITIVE_NORMAL_END"

private theorem actual_tube_coordinate (s : Circle) (v : E2) :
    sphereCoordinate (tubeMap actualUnknot (s,v)) = scale v • (nativePhase s * normalReadCLM v) := by
  have hp : normalCoordinate (ambientPosition actualUnknot s) = 0 :=
    (sphereCoordinate_zero_iff (actualUnknot s)).mpr ⟨s, rfl⟩
  have hn := (oriented_normal_phase s).2
  change normalCoordinate (tubeMap actualUnknot (s,v) : E4) = _
  rw [tubeMap_coe, ambientTube, map_smul, map_add, hp, zero_add, normalDirections_apply,
    map_add, map_smul, map_smul, hn, NormalCone.normalComplexCLM_coordinates]
  change scale v • (v 0 • nativePhase s + v 1 • (nativePhase s * Complex.I)) = _
  congr 1
  simp only [Complex.real_smul]
  ring

private theorem actual_tube_coordinate_norm (s : Circle) (v : E2) :
    ‖sphereCoordinate (tubeMap actualUnknot (s,v))‖ = scale v * ‖v‖ := by
  have hRead : ‖normalReadCLM v‖ = ‖v‖ := Complex.orthonormalBasisOneI.repr.symm.norm_map v
  rw [actual_tube_coordinate, norm_smul, Real.norm_of_nonneg (scale_pos v).le,
    norm_mul, (oriented_normal_phase s).1, hRead, one_mul]

run_cmd recordBoundary "ACTUAL_NATIVE_TUBE_VALUE_END"

private theorem actual_normal_derivative (s : Circle) :
    (∀ w : E2, fderiv ℝ (fun v : E2 => sphereCoordinate (tubeMap actualUnknot (s,v))) 0 w =
      nativePhase s * normalReadCLM w) ∧
    Function.Surjective (fderiv ℝ (fun v : E2 => sphereCoordinate (tubeMap actualUnknot (s,v))) 0) := by
  let L : E2 →L[ℝ] ℂ := (ContinuousLinearMap.mul ℝ ℂ (nativePhase s)).comp normalReadCLM
  have hFunction : (fun v : E2 => sphereCoordinate (tubeMap actualUnknot (s,v))) =
      fun v : E2 => scale v • L v := funext (actual_tube_coordinate s)
  have hScaleDiff : DifferentiableAt ℝ scale (0 : E2) :=
    scale_contDiff.differentiable (by simp) 0
  have hF := hScaleDiff.hasFDerivAt.smul (L.hasFDerivAt (x := (0 : E2)))
  have hScaleZero : scale (0 : E2) = 1 := by simp [scale, denominator]
  have hDerivative : fderiv ℝ (fun v : E2 => sphereCoordinate (tubeMap actualUnknot (s,v))) 0 =
      L := by
    rw [hFunction]
    change fderiv ℝ (scale • (L : E2 → ℂ)) 0 = L
    rw [hF.fderiv]
    ext w
    simp [hScaleZero]
  refine ⟨fun w => by rw [hDerivative]; rfl, ?_⟩
  rw [hDerivative]
  have hNonzero : nativePhase s ≠ 0 := by
    exact norm_ne_zero_iff.mp (by rw [(oriented_normal_phase s).1]; exact one_ne_zero)
  intro c
  refine ⟨Complex.orthonormalBasisOneI.repr ((nativePhase s)⁻¹ * c), ?_⟩
  change nativePhase s * (Complex.orthonormalBasisOneI.repr.symm
    (Complex.orthonormalBasisOneI.repr ((nativePhase s)⁻¹ * c))) = c
  rw [LinearIsometryEquiv.symm_apply_apply, ← mul_assoc, mul_inv_cancel₀ hNonzero, one_mul]

run_cmd recordBoundary "ACTUAL_NORMAL_DERIVATIVE_ONTO_END"

/-- The literal positive normal coordinate of the actual unknot and its native tube map. -/
theorem the_original_round_incoming_unknot_has_the_positive_complex_normal_and_its_actual_tube_phase :
  let E₂ := EuclideanSpace ℝ (Fin 2);
  let E₄ := EuclideanSpace ℝ (Fin 4);
  let U : Representative := unknotRepresentative;
  let complexNormal := fun p : E₄ => (p 2 : ℂ) + (p 3 : ℂ) * Complex.I;
  let zeta := fun p : S3 => complexNormal (p : E₄);
  let phase := fun s : Circle => complexNormal (unitNormal U s);
  let normalRead := KnotHolonomy.Dots.Development.ReferenceConnection.normalComplexCLM;
    ContMDiff (𝓡 3) 𝓘(ℝ,ℂ) ∞ zeta ∧
    (∀ p : S3, zeta p = 0 ↔ p ∈ Set.range (fun s : Circle => U s)) ∧
    ContMDiff (𝓡 1) 𝓘(ℝ,ℂ) ∞ phase ∧
    (∀ s : Circle, ‖phase s‖ = 1 ∧ complexNormal (secondNormal U s) = phase s * Complex.I) ∧
    (∀ (s : Circle) (v : E₂),
      zeta (tubeMap U (s,v)) = scale v • (phase s * normalRead v) ∧
      ‖zeta (tubeMap U (s,v))‖ = scale v * ‖v‖) ∧
    (∀ s : Circle,
      (∀ w : E₂, fderiv ℝ (fun v : E₂ => zeta (tubeMap U (s,v))) 0 w = phase s * normalRead w) ∧
      Function.Surjective (fderiv ℝ (fun v : E₂ => zeta (tubeMap U (s,v))) 0)) := by
  intro E₂ E₄ U complexNormal zeta phase normalRead
  have hNormal : complexNormal = normalCoordinate := by
    funext p
    exact (SingularReference.normalCoordinate_apply p).symm
  have hZeta : zeta = sphereCoordinate := by
    funext p
    exact (SingularReference.normalCoordinate_apply (p : E₄)).symm
  have hPhase : phase = nativePhase := by
    funext s
    exact (SingularReference.normalCoordinate_apply (unitNormal U s)).symm
  rw [hZeta, hPhase, hNormal]
  exact ⟨normalCoordinate.contMDiff.comp contMDiff_coe_sphere, sphereCoordinate_zero_iff,
    normalCoordinate.contMDiff.comp (unitNormal_contMDiff actualUnknot), oriented_normal_phase,
    fun s v => ⟨actual_tube_coordinate s v, actual_tube_coordinate_norm s v⟩,
    actual_normal_derivative⟩

run_cmd recordBoundary "EXACT_ACTUAL_UNKNOT_COORDINATE_END"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S3ActualIncomingUnknotComplexCoordinate
