import KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyFiniteGradientHasItsActualCompactSupport
import KnotHolonomy.FullContracts20261013.CobordismPerturbationData

/-! Compare the original smooth gradient and the original physical-L² gradient on the same core. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 3000000

open Set Function Filter Bundle Manifold MeasureTheory
open scoped Topology Manifold ContDiff BigOperators Matrix Matrix.Norms.Elementwise InnerProductSpace
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development
open BoundaryTransport HolonomyPerturbation ManifoldConnections SphereIntegration SingularAnalysis
open FixedCone SU2HilbertTrace SU2OneForm
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013
open BoundaryOrbifoldSobolev CobordismPerturbations FloerCriticalContracts
open FloerGeometricContracts FloerPerturbations

namespace KnotHolonomy.ProofExecution20261113.OriginalBoundarySmoothGradientAgreesWithItsActualHilbertGradient

attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
attribute [local instance] LieRing.ofAssociativeRing

def ExpectedWholeB2543 : Prop :=
  ∀ (K : Representative) (n ell : ℕ) (hn : (n : ℝ) ≠ 0)
    (A : SmoothConnection K) (k : ℕ)
    (B : BoundaryRealizationData K n ell hn A k)
    (P : BoundaryGradientOutput K n ell hn A k B)
    (N : NativePerturbationRealizationOutput K n ell hn A k B P)
    (V : SmoothGradientOutput n B.family),
    (∀ T : SmoothConnection K, HasCompactSupport (testNormSquare n T) →
      ∃ b : Core K n ell hn A k, ∀ p u, matrixOneForm b.val p u = T.val p u) →
    SmoothGradientBoundaryAgreement K n ell hn A k B P N V

section CoreComparison

variable {K : Representative} {n ell : ℕ} {hn : (n : ℝ) ≠ 0}
    {A : SmoothConnection K} {k : ℕ}

private theorem coreField_memL2 (a : Core K n ell hn A k) :
    NativeMemL2 K (n : ℝ) 1 (nativePerturbationField K a.val) :=
  regularCoverSmooth_memL2 K (by exact_mod_cast hn) ell 1 (oneAsExtended K a.val) a.property.1

private theorem physicalZeroJet_core (a : Core K n ell hn A k) :
    physicalZeroJet K n ell hn A k (coreToBanach K n ell hn A k a) =
      toH K (n : ℝ) 1 (nativePerturbationField K a.val) (coreField_memL2 a) := rfl

private theorem physicalZeroJet_completion (a : Configuration K n ell hn A k) :
    physicalZeroJet K n ell hn A k (completionToBanach K n ell hn A k a) =
      connectionRealization K n ell hn A.val A.property.1 k a := by
  refine UniformSpace.Completion.induction_on (p := fun x =>
    physicalZeroJet K n ell hn A k (completionToBanach K n ell hn A k x) =
      connectionRealization K n ell hn A.val A.property.1 k x) a ?_ ?_
  · exact isClosed_eq
      ((physicalZeroJet K n ell hn A k).continuous.comp
        (completionToBanach_isometry K n ell hn A k).continuous)
      (connectionRealization_continuous K n ell hn A.val A.property.1 k)
  · intro c
    rw [completionToBanach_core, connectionRealization_coe]
    rfl

private theorem physicalZeroJet_injective (B : BoundaryRealizationData K n ell hn A k) :
    Injective (physicalZeroJet K n ell hn A k) := by
  intro x y hxy
  obtain ⟨a, rfl⟩ := B.model_comparison.2.2.1 x
  obtain ⟨b, rfl⟩ := B.model_comparison.2.2.1 y
  rw [physicalZeroJet_completion, physicalZeroJet_completion] at hxy
  exact congrArg (completionToBanach K n ell hn A k) (B.model_comparison.2.2.2 hxy)

private theorem nativeCoordinates_affine (a b : ConeSmoothOneForm K HilbertSU2) (t : ℝ)
    (p : Complement K) :
    fieldCoordinates K (n : ℝ) 1 (nativePerturbationField K (a + t • b)) p =
      fieldCoordinates K (n : ℝ) 1 (nativePerturbationField K a) p +
        t • fieldCoordinates K (n : ℝ) 1 (nativePerturbationField K b) p := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [fieldCoordinates, nativePerturbationField, fiberCoordinates]

private theorem coreToBanach_affine (B : BoundaryRealizationData K n ell hn A k)
    (a b c : Core K n ell hn A k) (t : ℝ) (hc : c.val = a.val + t • b.val) :
    coreToBanach K n ell hn A k c =
      coreToBanach K n ell hn A k a + t • coreToBanach K n ell hn A k b := by
  apply physicalZeroJet_injective B
  rw [map_add, map_smul, physicalZeroJet_core, physicalZeroJet_core, physicalZeroJet_core]
  let ha := coreField_memL2 a
  let hb := coreField_memL2 b
  let hd := coreField_memL2 c
  let haLp := toH K (n : ℝ) 1 (nativePerturbationField K a.val) ha
  let hbLp := toH K (n : ℝ) 1 (nativePerturbationField K b.val) hb
  apply Lp.ext
  filter_upwards [toH_ae K (n : ℝ) 1 (nativePerturbationField K a.val) ha,
    toH_ae K (n : ℝ) 1 (nativePerturbationField K b.val) hb,
    toH_ae K (n : ℝ) 1 (nativePerturbationField K c.val) hd,
    Lp.coeFn_add haLp (t • hbLp), Lp.coeFn_smul t hbLp] with p hA hB hC hAdd hSmul
  change (toH K (n : ℝ) 1 (nativePerturbationField K c.val) hd) p = (haLp + t • hbLp) p
  rw [hC, hAdd]
  change fieldCoordinates K (n : ℝ) 1 (nativePerturbationField K c.val) p =
    haLp p + (t • hbLp) p
  rw [hSmul]
  change fieldCoordinates K (n : ℝ) 1 (nativePerturbationField K c.val) p =
    (toH K (n : ℝ) 1 (nativePerturbationField K a.val) ha) p +
      t • (toH K (n : ℝ) 1 (nativePerturbationField K b.val) hb) p
  rw [hA, hB, hc]
  exact nativeCoordinates_affine a.val b.val t p

private theorem coreConnection_affineLine (a b : ConeSmoothOneForm K HilbertSU2)
    (T : SmoothConnection K) (hb : ∀ p u, matrixOneForm b p u = T.val p u) (t : ℝ) :
    coreConnection A (a + t • b) = affineLine (coreConnection A a) T t := by
  apply Subtype.ext
  funext p
  apply ContinuousLinearMap.ext
  intro u
  change A.val p u + toMatrix ((a + t • b) p u) =
    affineTangentForm (𝓡 3) (coreConnection A a).val
      (fun _ : Fin 1 => T.val) (fun _ => t) p u
  rw [affineTangentForm_apply, Fin.sum_univ_one]
  change A.val p u + toMatrix (a p u + t • b p u) =
    A.val p u + toMatrix (a p u) + t • T.val p u
  rw [map_add, map_smul, ← add_assoc]
  rw [show toMatrix (b p u) = T.val p u from hb p u]

private theorem derivative_pairing (B : BoundaryRealizationData K n ell hn A k)
    (P : BoundaryGradientOutput K n ell hn A k B) (V : SmoothGradientOutput n B.family)
    (pi : Perturbation) (a b : Core K n ell hn A k) (T : SmoothConnection K)
    (hT : HasCompactSupport (testNormSquare n T))
    (hb : ∀ p u, matrixOneForm b.val p u = T.val p u) :
    ⟪(l2Gradient K n ell hn A k B P.exists_unique pi (coreToBanach K n ell hn A k a)).val,
      physicalZeroJet K n ell hn A k (coreToBanach K n ell hn A k b)⟫_ℝ =
        ∫ p, tracePairingDensity n (V.gradient pi (coreConnection A a.val)) T p
          ∂patchedConeMeasure K (n : ℝ) := by
  let a₀ := coreToBanach K n ell hn A k a
  let b₀ := coreToBanach K n ell hn A k b
  let F := banachPerturbationValue K n ell hn A k B.family B.perturbation_extension pi
  have hValue (t : ℝ) : F (a₀ + t • b₀) =
      seriesValue B.family pi (affineLine (coreConnection A a.val) T t) := by
    obtain ⟨bt, hbt⟩ := B.model_comparison.1.2.2 t b
    obtain ⟨c, hc⟩ := B.model_comparison.1.2.1 a bt
    have hc' : c.val = a.val + t • b.val := hc.trans (congrArg (fun w => a.val + w) hbt)
    change F (coreToBanach K n ell hn A k a + t • coreToBanach K n ell hn A k b) = _
    rw [← coreToBanach_affine B a b c t hc']
    unfold F
    rw [banachPerturbationValue_core, coreValue, hc', coreConnection_affineLine a.val b.val T hb]
  have hLine : HasDerivAt (fun t : ℝ => a₀ + t • b₀) b₀ 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (x := (0 : ℝ))).smul_const b₀).const_add a₀
  have hComp := HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
    (l2Gradient_derivative K n ell hn A k B P.exists_unique pi a₀) hLine (by simp)
  have hSmooth := V.derivative pi (coreConnection A a.val) T hT
  have hComp' := hComp.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t => (hValue t).symm)
  exact hComp'.unique hSmooth

end CoreComparison

private def nativeMatrixConnection {K : Representative} (a : ConeSmoothOneForm K HilbertSU2) :
    SmoothConnection K :=
  ⟨matrixOneForm a, matrixOneForm_mem_su2 a, matrixOneForm_smooth a⟩

private def scaledDifference {K : Representative} (scale : ℝ) (F G : SmoothConnection K) :
    SmoothConnection K := by
  have hScale : ContMDiff (𝓡 3).tangent 𝓘(ℝ, ℝ) ∞
      (fun _ : TangentBundle (𝓡 3) (Complement K) => scale) := contMDiff_const
  exact ⟨fun p => F.val p - scale • G.val p,
    fun p u => su2.sub_mem (F.property.1 p u) (su2.smul_mem scale (G.property.1 p u)),
    F.property.2.sub (hScale.smul G.property.2)⟩

private theorem tracePairing_scaledDifference {K : Representative} (n : ℕ) (scale : ℝ)
    (F G T : SmoothConnection K) (p : Complement K) :
    tracePairingDensity n (scaledDifference scale F G) T p =
      tracePairingDensity n F T p - scale * tracePairingDensity n G T p := by
  simp only [tracePairingDensity, scaledDifference, sub_apply, smul_apply,
    sub_mul, smul_mul_assoc, Matrix.trace_sub, Matrix.trace_smul,
    Complex.sub_re, Complex.smul_re, smul_eq_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

private theorem native_tracePairing {K : Representative} {n : ℕ} (hn : (n : ℝ) ≠ 0)
    (a b : ConeSmoothOneForm K HilbertSU2) (T : SmoothConnection K)
    (hb : ∀ p u, matrixOneForm b p u = T.val p u) (p : Complement K) :
    extendedInner K (n : ℝ) 1 p (nativePerturbationField K a p) (nativePerturbationField K b p) =
      tracePairingDensity n (nativeMatrixConnection a) T p := by
  change ⟪(0 : HilbertSU2), (0 : HilbertSU2)⟫_ℝ + coloredCometric K (n : ℝ) 1 p (a p) (b p) = _
  rw [inner_zero_left, zero_add, coloredCometric_frame K hn]
  simp only [inner_eq_neg_half_trace, tracePairingDensity, ← Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [← hb]
  rfl

theorem the_same_boundary_smooth_gradient_agrees_with_its_actual_hilbert_gradient :
    ExpectedWholeB2543 := by
  intro K n ell hn A k B P N V hAdmit pi c p u
  let a := N.value pi c
  let G := V.gradient pi (coreConnection A c.val)
  let scale : ℝ := 2 * Real.pi ^ 2
  let D := scaledDifference scale (nativeMatrixConnection a) G
  have hTests (T : SmoothConnection K) (hT : HasCompactSupport (testNormSquare n T)) :
      (∫ q, tracePairingDensity n D T q ∂patchedConeMeasure K (n : ℝ)) = 0 := by
    obtain ⟨b, hb⟩ := hAdmit T hT
    have hDirectional := derivative_pairing B P V pi c b T hT hb
    have haL2 : NativeMemL2 K (n : ℝ) 1 (nativePerturbationField K a) := N.mem_l2 pi c
    have hbL2 := coreField_memL2 b
    have hNative := native_pairing_integrable K hn 1 _ _ haL2 hbL2
    have hTrace : ∀ q, extendedInner K (n : ℝ) 1 q
        (nativePerturbationField K a q) (nativePerturbationField K b.val q) =
          tracePairingDensity n (nativeMatrixConnection a) T q :=
      native_tracePairing hn a b.val T hb
    have hTraceL2 : Integrable (tracePairingDensity n (nativeMatrixConnection a) T)
        (patchedConeMeasure K (n : ℝ)) :=
      hNative.congr (Filter.Eventually.of_forall hTrace)
    have hPair := toH_inner K hn 1 _ _ haL2 hbL2
    rw [show toH K (n : ℝ) 1 (nativePerturbationField K a) haL2 =
      normalizedPerturbationValue K n ell hn A k B P pi (coreToBanach K n ell hn A k c)
        from N.agreement pi c, ← physicalZeroJet_core b] at hPair
    change ⟪scale • (l2Gradient K n ell hn A k B P.exists_unique pi
      (coreToBanach K n ell hn A k c)).val, physicalZeroJet K n ell hn A k
      (coreToBanach K n ell hn A k b)⟫_ℝ = _ at hPair
    rw [real_inner_smul_left, hDirectional] at hPair
    have hIntegral :
        (∫ q, tracePairingDensity n (nativeMatrixConnection a) T q
          ∂patchedConeMeasure K (n : ℝ)) =
          scale * ∫ q, tracePairingDensity n G T q ∂patchedConeMeasure K (n : ℝ) :=
      (integral_congr_ae (Filter.Eventually.of_forall hTrace)).symm.trans hPair.symm
    have hSmoothL2 := V.integrable pi (coreConnection A c.val) T hT
    have hDiff := funext (tracePairing_scaledDifference n scale (nativeMatrixConnection a) G T)
    change (∫ q, tracePairingDensity n (scaledDifference scale (nativeMatrixConnection a) G) T q
      ∂patchedConeMeasure K (n : ℝ)) = 0
    rw [hDiff, integral_sub hTraceL2 (hSmoothL2.const_mul scale), integral_const_mul, hIntegral, sub_self]
  have hZero :=
    @KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyFiniteGradientHasItsActualCompactSupport.smoothForm_eval_zero_of_compact_tracePairings
      K n hn D Set.univ isOpen_univ (fun T hT _ => hTests T hT) p (Set.mem_univ p) u
  change matrixOneForm a p u - scale • G.val p u = 0 at hZero
  exact (sub_eq_zero.mp hZero).symm

end KnotHolonomy.ProofExecution20261113.OriginalBoundarySmoothGradientAgreesWithItsActualHilbertGradient
