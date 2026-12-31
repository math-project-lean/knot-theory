import KnotHolonomy.ProofExecution20261113.OriginalTargetCoreHasItsActualIntegrableChernSimonsStrip
import KnotHolonomy.ProofExecution20261113.NativeTensorComponents
import KnotHolonomy.ProofExecution20261113.LeviCivitaKoszul
import KnotHolonomy.ProofExecution20261113.OriginalBoundaryCompactAtomsHaveTheirNativeSobolevCoefficientTrace
import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
import Mathlib.Geometry.Manifold.PartitionOfUnity
import KnotHolonomy.Dots.Development.SphereIntegration.TubeArclengthSpatialChart
import KnotHolonomy.Dots.Development.SphereIntegration.PatchedConeVolumeCoordinates

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
open Bundle Manifold Set Function
open scoped Topology ContDiff Manifold BigOperators InnerProductSpace
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofExecution20261113.ChartLeviCivita
open KnotHolonomy.ProofExecution20261113.FirstCovariantTensor
open KnotHolonomy.ProofExecution20261113.NativeTensorComponents
open KnotHolonomy.FullContracts20261013.CovariantSobolev

namespace KnotHolonomy.ProofExecution20261113.OriginalTargetCoreHasItsActualPhysicalL4

/-- No coordinate frame is substituted for the actual orthonormal cone frame. -/
theorem actual_frame_connection_coefficients_skew
    (K : Representative) (nu : ℝ) (hnu : nu ≠ 0)
    (p : Complement K) (i j l : Fin 3) :
    correctionCoefficient K nu hnu i j l p + correctionCoefficient K nu hnu i l j p = 0 := by
  let e (a : Fin 3) (q : Complement K) := patchedConeFrame K nu (1 : Circle) q a
  let g := BoundaryConeMetric.metric K nu hnu
  have hd (a : Fin 3) :
      MDifferentiableAt (𝓡 3) (𝓡 3).tangent
        (fun q => (⟨q, e a q⟩ : TangentBundle (𝓡 3) (Complement K))) p :=
    (patchedConeFrame_contMDiff K hnu (1 : Circle) a).contMDiffAt.mdifferentiableAt (by simp)
  let c : ℝ := if j = l then 1 else 0
  have hc : (fun q => g.tensor q (e j q) (e l q)) = fun _ => c := by
    funext q
    change patchedConeInner K nu q (patchedConeFrame K nu (1 : Circle) q j)
      (patchedConeFrame K nu (1 : Circle) q l) = c
    exact patchedConeFrame_inner K hnu (1 : Circle) q j l
  have h := KnotHolonomy.ProofExecution20261113.LeviCivitaKoszul.metric_compatible
    g p (e i) (e j) (e l) (hd i) (hd j) (hd l)
  rw [hc, mvfderiv_const, ContinuousLinearMap.zero_apply] at h
  change 0 = patchedConeInner K nu p (leviCivitaFormula g (e j) (e i) p) (e l p) +
    patchedConeInner K nu p (e j p) (leviCivitaFormula g (e l) (e i) p) at h
  rw [correctionCoefficient_full_value K nu hnu i j l,
    correctionCoefficient_full_value K nu hnu i l j]
  change patchedConeFlat K nu (1 : Circle) p (e l p) (leviCivitaFormula g (e j) (e i) p) +
    patchedConeFlat K nu (1 : Circle) p (e j p) (leviCivitaFormula g (e l) (e i) p) = 0
  rw [patchedConeFlat_apply, patchedConeFlat_apply,
    patchedConeInner_symmetric K nu p (e l p) (leviCivitaFormula g (e j) (e i) p)]
  exact h.symm

/-- Finite cancellation used in the squared-norm derivative of the actual form. -/
private theorem sum_skew_times_symmetric
    (G H : Fin 3 → Fin 3 → ℝ)
    (hG : ∀ j l, G j l + G l j = 0)
    (hH : ∀ j l, H j l = H l j) :
    ∑ j, ∑ l, G j l * H j l = 0 := by
  have hs : (∑ j, ∑ l, G j l * H j l) = - (∑ j, ∑ l, G j l * H j l) := by
    calc
      (∑ j, ∑ l, G j l * H j l) = (∑ j, ∑ l, G l j * H l j) := Finset.sum_comm
      _ = ∑ j, ∑ l, -(G j l * H j l) := by
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro l _
        rw [← hH j l]
        have h : G l j = - G j l := by linarith [hG j l]
        rw [h, neg_mul]
      _ = - (∑ j, ∑ l, G j l * H j l) := by simp only [Finset.sum_neg_distrib]
  linarith

/-- The cancellation is in the same frame and for its real fibre metric. -/
theorem actual_frame_connection_term_cancels
    (K : Representative) (nu : ℝ) (hnu : nu ≠ 0)
    (p : Complement K) (i : Fin 3)
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (w : Fin 3 → E) :
    ∑ j : Fin 3, ∑ l : Fin 3,
      correctionCoefficient K nu hnu i j l p * ⟪w j, w l⟫_ℝ = 0 := by
  exact sum_skew_times_symmetric _ _
    (actual_frame_connection_coefficients_skew K nu hnu p i)
    (fun j l => real_inner_comm (w l) (w j))

#print axioms actual_frame_connection_coefficients_skew
#print axioms actual_frame_connection_term_cancels

example : ∀ (K : Representative) (ν : ℝ) (hν : ν ≠ 0) (p : Complement K) (i j l : Fin 3),
  correctionCoefficient K ν hν i j l p + correctionCoefficient K ν hν i l j p = 0 :=
  actual_frame_connection_coefficients_skew

example : ∀ (K : Representative) (ν : ℝ) (hν : ν ≠ 0) (p : Complement K) (i : Fin 3)
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (w : Fin 3 → E),
  ∑ j : Fin 3, ∑ l : Fin 3, correctionCoefficient K ν hν i j l p * ⟪w j, w l⟫_ℝ = 0 :=
  actual_frame_connection_term_cancels

end KnotHolonomy.ProofExecution20261113.OriginalTargetCoreHasItsActualPhysicalL4

open KnotHolonomy.Dots.Development
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.FullContracts20261013.FloerGeometricContracts
open KnotHolonomy.ProofExecution20261113.SourceHigherJetReadout
open KnotHolonomy.ProofExecution20261113.OriginalBoundaryNativeCompactJetCoordinates
open KnotHolonomy.ProofExecution20261113.OriginalTargetCoreHasItsActualIntegrableChernSimonsStrip
open KnotHolonomy.ProofExecution20261113.OriginalTargetCoreHasItsActualIntegrableChernSimonsStrip.FirstOrderCoverage

namespace KnotHolonomy.ProofExecution20261113.OriginalTargetCoreHasItsActualPhysicalL4

def zeroComponent (s : TargetSetup) (a : TargetCore s) (j : Fin 3) :
    KnotHolonomy.Dots.Development.SphereIntegration.ConeSmoothSection s.x.representative HilbertSU2 :=
  nativeComponent s.x.representative s.degree s.degree_ne_zero (targetReference s.x)
    a.val 0 (fun _ => j)

def oneComponent (s : TargetSetup) (a : TargetCore s) (i j : Fin 3)
    (q : Complement s.x.representative) : HilbertSU2 :=
  nativeComponent s.x.representative s.degree s.degree_ne_zero (targetReference s.x)
    a.val 1 (Fin.cons i (fun _ : Fin (tensorRank 1 0) => j)) q

def squaredPhysicalValue (s : TargetSetup) (a : TargetCore s)
    (q : Complement s.x.representative) : ℝ :=
  ∑ j : Fin 3, ‖zeroComponent s a j q‖ ^ 2

theorem zeroComponent_is_original_form (s : TargetSetup) (a : TargetCore s) (j : Fin 3)
    (q : Complement s.x.representative) :
    zeroComponent s a j q = a.val q (targetConeFrame s q j) := by
  let K := s.x.representative
  let A := targetReference s.x
  let W := BoundaryOrbifoldSobolev.oneAsExtended K a.val
  let v : Fin (tensorRank 1 0) → TangentSpace (𝓡 3) q := fun _ => targetConeFrame s q j
  change oneJetTensor K s.degree s.degree_ne_zero A.val A.property.1 A.property.2 W 0 q v = _
  refine (congrFun (oneJetTensor_full_value K s.degree s.degree_ne_zero A.val
    A.property.1 A.property.2 W 0 q) v).trans ?_
  simp only [CovariantSobolev.jetAt, CovariantSobolev.iteratedCovariantJet,
    SourceSmoothTensorAdmission.oneTensor_apply, FiberBundle.extend_apply_self] <;> rfl

private theorem smooth_zeroComponent (s : TargetSetup) (a : TargetCore s) (j : Fin 3) :
    ContMDiff (𝓡 3) 𝓘(ℝ, HilbertSU2) ∞ (zeroComponent s a j) := by
  intro p
  exact (Bundle.contMDiffAt_totalSpace.mp ((zeroComponent s a j).contMDiff p)).2

private theorem derivative_zeroComponent (s : TargetSetup) (a : TargetCore s)
    (q : Complement s.x.representative) (i j : Fin 3) :
    mvfderiv (𝓡 3) (zeroComponent s a j) q (targetConeFrame s q i) =
      oneComponent s a i j q +
      (∑ l : Fin 3, correctionCoefficient s.x.representative (s.degree : ℝ)
        s.degree_ne_zero i j l q • zeroComponent s a l q) -
      adjoint (tangentFormToSU2 (𝓡 3) (targetReference s.x).val (targetReference s.x).property.1
        q (targetConeFrame s q i)) (zeroComponent s a j q) := by
  let β : JetIndex 0 := fun _ => j
  have h := frame_derivative_actual_native_component s.x.representative s.degree
    s.degree_ne_zero (targetReference s.x) a.val 0 β i q
  have hβ (r : Fin (tensorRank 1 0)) (l : Fin 3) :
      Function.update β r l = (fun _ : Fin (tensorRank 1 0) => l) := by
    funext k
    have hk : k = r := @Subsingleton.elim (Fin 1) inferInstance k r
    subst k
    simp
  simp only [tensorRank, hβ, Fin.sum_univ_one] at h
  exact h

private theorem native_normSq_derivative
    {K : Representative} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (w : Complement K → E) (p : Complement K) (v : TangentSpace (𝓡 3) p)
    (hw : MDifferentiableAt (𝓡 3) 𝓘(ℝ, E) w p) :
    mvfderiv (𝓡 3) (fun q => ‖w q‖ ^ 2) p v =
      2 * ⟪w p, mvfderiv (𝓡 3) w p v⟫_ℝ := by
  have hd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ)
      (fun (x : E) => ‖x‖ ^ 2) (w p) :=
    (hasStrictFDerivAt_norm_sq (w p)).hasFDerivAt.differentiableAt.mdifferentiableAt
  have hc := mvfderiv_comp_apply p hd hw v
  change mvfderiv (𝓡 3) (fun q => ‖w q‖ ^ 2) p v = _ at hc
  rw [hc, mvfderiv_eq_fderiv, fderiv_norm_sq_apply]
  simp only [mvfderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply,
    innerSL_apply_apply, two_nsmul, two_mul]

private theorem native_real_sum_derivative {K : Representative} (p : Complement K)
    (v : TangentSpace (𝓡 3) p) (f : Fin 3 → Complement K → ℝ)
    (hf : ∀ j, MDifferentiableAt (𝓡 3) 𝓘(ℝ) (f j) p) :
    mvfderiv (𝓡 3) (fun q => ∑ j, f j q) p v =
      ∑ j, mvfderiv (𝓡 3) (f j) p v := by
  have h := HasMFDerivAt.sum (t := (Finset.univ : Finset (Fin 3)))
    (fun j _ => (hf j).hasMFDerivAt)
  have he : (∑ j, f j) = (fun q => ∑ j, f j q) := by
    funext q
    rw [Finset.sum_apply]
  rw [he] at h
  change (mfderiv (𝓡 3) 𝓘(ℝ) (fun q => ∑ j, f j q) p) v =
    ∑ j, (mfderiv (𝓡 3) 𝓘(ℝ) (f j) p) v
  rw [h.mfderiv, ContinuousLinearMap.sum_apply]
  exact Finset.sum_congr rfl (fun j _ => rfl)

/-- Differentiation of the actual positive physical form norm. Both connection
terms cancel in their own actual fibre metric. -/
theorem actual_squared_norm_has_its_first_jet_derivative
    (s : TargetSetup) (a : TargetCore s) (q : Complement s.x.representative) (i : Fin 3) :
    mvfderiv (𝓡 3) (squaredPhysicalValue s a) q (targetConeFrame s q i) =
      2 * ∑ j : Fin 3, ⟪zeroComponent s a j q, oneComponent s a i j q⟫_ℝ := by
  let w := zeroComponent s a
  let v := targetConeFrame s q i
  let A := tangentFormToSU2 (𝓡 3) (targetReference s.x).val (targetReference s.x).property.1 q v
  have hs (j : Fin 3) : MDifferentiableAt (𝓡 3) 𝓘(ℝ, HilbertSU2) (w j) q :=
    (smooth_zeroComponent s a j).contMDiffAt.mdifferentiableAt (by simp)
  have hd (j : Fin 3) :
      MDifferentiableAt (𝓡 3) 𝓘(ℝ) (fun p => ‖w j p‖ ^ 2) q :=
    by
      have ho : MDifferentiableAt 𝓘(ℝ, HilbertSU2) 𝓘(ℝ)
          (fun (x : HilbertSU2) => ‖x‖ ^ 2) (w j q) :=
        (hasStrictFDerivAt_norm_sq (w j q)).hasFDerivAt.differentiableAt.mdifferentiableAt
      exact ho.comp q (hs j)
  unfold squaredPhysicalValue
  rw [native_real_sum_derivative q v (fun j p => ‖w j p‖ ^ 2) hd]
  have hrow (j : Fin 3) :
      mvfderiv (𝓡 3) (fun p => ‖w j p‖ ^ 2) q v =
        2 * ⟪w j q, mvfderiv (𝓡 3) (w j) q v⟫_ℝ :=
    native_normSq_derivative (w j) q v (hs j)
  simp_rw [hrow]
  have hz (j : Fin 3) : ⟪w j q, adjoint A (w j q)⟫_ℝ = 0 := by
    have h := adjoint_inner_skew A (w j q) (w j q)
    rw [real_inner_comm (w j q) (adjoint A (w j q))] at h
    linarith
  let G (j l : Fin 3) := correctionCoefficient s.x.representative (s.degree : ℝ)
    s.degree_ne_zero i j l q
  have hr (j : Fin 3) :
      ⟪w j q, mvfderiv (𝓡 3) (w j) q v⟫_ℝ =
        ⟪w j q, oneComponent s a i j q⟫_ℝ +
          ∑ l : Fin 3, G j l * ⟪w j q, w l q⟫_ℝ := by
    change ⟪w j q, mvfderiv (𝓡 3) (zeroComponent s a j) q (targetConeFrame s q i)⟫_ℝ = _
    rw [derivative_zeroComponent]
    change ⟪w j q, oneComponent s a i j q + (∑ l : Fin 3, G j l • w l q) -
      adjoint A (w j q)⟫_ℝ = _
    rw [inner_sub_right, hz, sub_zero, inner_add_right, inner_sum]
    simp only [real_inner_smul_right]
  have hc : (∑ j : Fin 3, ∑ l : Fin 3, G j l * ⟪w j q, w l q⟫_ℝ) = 0 :=
    actual_frame_connection_term_cancels s.x.representative (s.degree : ℝ)
      s.degree_ne_zero q i (fun j => w j q)
  simp_rw [hr]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, hc, add_zero]

#print axioms zeroComponent_is_original_form
#print axioms actual_squared_norm_has_its_first_jet_derivative

example : ∀ (s : TargetSetup) (a : TargetCore s) (j : Fin 3) (p : Complement s.x.representative),
  zeroComponent s a j p = a.val p (targetConeFrame s p j) :=
  zeroComponent_is_original_form

example : ∀ (s : TargetSetup) (a : TargetCore s) (q : Complement s.x.representative) (i : Fin 3),
  mvfderiv (𝓡 3) (squaredPhysicalValue s a) q (targetConeFrame s q i) =
    2 * ∑ j : Fin 3, ⟪zeroComponent s a j q, oneComponent s a i j q⟫_ℝ :=
  actual_squared_norm_has_its_first_jet_derivative

end KnotHolonomy.ProofExecution20261113.OriginalTargetCoreHasItsActualPhysicalL4

open MeasureTheory
open scoped ENNReal NNReal
open KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
open KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.Family.KnotTubularNeighborhood

namespace KnotHolonomy.ProofExecution20261113.OriginalTargetCoreHasItsActualPhysicalL4

def physicalValueRead (s : TargetSetup) (a : TargetCore s) :=
  fieldCoordinates s.x.representative (s.degree : ℝ) (1 : Circle)
    (smoothNativeField s.x.representative
      (BoundaryOrbifoldSobolev.oneAsExtended s.x.representative a.val))

def firstJetRead (s : TargetSetup) (a : TargetCore s) :=
  BoundaryOrbifoldSobolev.oneJet s.x.representative s.degree s.degree_ne_zero
    (targetReference s.x).val (targetReference s.x).property.1 a.val 1

theorem actual_value_norm_sq (s : TargetSetup) (a : TargetCore s)
    (q : Complement s.x.representative) :
    ‖physicalValueRead s a q‖ ^ 2 = squaredPhysicalValue s a q := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_succ]
  have hz : physicalValueRead s a q 0 = 0 := rfl
  simp only [hz, norm_zero, zero_pow (by decide : 2 ≠ 0), zero_add]
  unfold squaredPhysicalValue
  apply Finset.sum_congr rfl
  intro j _
  have hj : physicalValueRead s a q j.succ = a.val q (targetConeFrame s q j) := by
    fin_cases j <;> rfl
  rw [hj, zeroComponent_is_original_form]

theorem actual_squaredPhysicalValue_smooth (s : TargetSetup) (a : TargetCore s) :
    ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (squaredPhysicalValue s a) := by
  have hz (j : Fin 3) :
      ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (fun q => ‖zeroComponent s a j q‖ ^ 2) :=
    (contDiff_id.norm_sq ℝ).comp_contMDiff (smooth_zeroComponent s a j)
  have hsum : squaredPhysicalValue s a =
      (((fun q : Complement s.x.representative => ‖zeroComponent s a (0 : Fin 3) q‖ ^ 2) +
        (fun q : Complement s.x.representative => ‖zeroComponent s a (1 : Fin 3) q‖ ^ 2)) +
        (fun q : Complement s.x.representative => ‖zeroComponent s a (2 : Fin 3) q‖ ^ 2)) := by
    funext q
    simp only [squaredPhysicalValue, Fin.sum_univ_three, Pi.add_apply]
  rw [hsum]
  exact ((hz 0).add (hz 1)).add (hz 2)

private theorem squaredPhysicalValue_nonneg (s : TargetSetup) (a : TargetCore s)
    (q : Complement s.x.representative) : 0 ≤ squaredPhysicalValue s a q := by
  rw [← actual_value_norm_sq]; positivity

private theorem zero_component_sq_le (s : TargetSetup) (a : TargetCore s)
    (q : Complement s.x.representative) (j : Fin 3) :
    ‖zeroComponent s a j q‖ ^ 2 ≤ squaredPhysicalValue s a q := by
  unfold squaredPhysicalValue
  exact Finset.single_le_sum (fun k _ => sq_nonneg ‖zeroComponent s a k q‖)
    (Finset.mem_univ j)

def regularizedNorm (s : TargetSetup) (a : TargetCore s) (ε : ℝ)
    (q : Complement s.x.representative) : ℝ :=
  Real.sqrt (ε ^ 2 + squaredPhysicalValue s a q) - ε

theorem regularizedNorm_smooth (s : TargetSetup) (a : TargetCore s)
    {ε : ℝ} (hε : 0 < ε) :
    ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (regularizedNorm s a ε) := by
  have hQ : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (fun q => ε ^ 2 + squaredPhysicalValue s a q) :=
    contMDiff_const.add (actual_squaredPhysicalValue_smooth s a)
  have hsqrt : ContMDiff (𝓡 3) 𝓘(ℝ) ∞
      (fun q => Real.sqrt (ε ^ 2 + squaredPhysicalValue s a q)) := by
    intro q
    have hp : ε ^ 2 + squaredPhysicalValue s a q ≠ 0 :=
      (add_pos_of_pos_of_nonneg (pow_pos hε _) (squaredPhysicalValue_nonneg s a q)).ne'
    have hq : ContMDiffAt (𝓡 3) 𝓘(ℝ) ∞
        (fun p : Complement s.x.representative => ε ^ 2 + squaredPhysicalValue s a p) q :=
      hQ.contMDiffAt
    have hr : ContDiffAt ℝ ∞ Real.sqrt (ε ^ 2 + squaredPhysicalValue s a q) :=
      Real.contDiffAt_sqrt hp
    exact hr.comp_contMDiffAt (f := fun p : Complement s.x.representative =>
      ε ^ 2 + squaredPhysicalValue s a p) (g := Real.sqrt) (x := q) hq
  exact hsqrt.sub contMDiff_const

private theorem real_ramp_sqrt_hasDerivAt {ε x : ℝ} (hx : 0 < ε ^ 2 + x) :
    HasDerivAt (fun y => Real.sqrt (ε ^ 2 + y) - ε)
      (1 / (2 * Real.sqrt (ε ^ 2 + x))) x := by
  have ha : HasDerivAt (fun y : ℝ => ε ^ 2 + y) 1 x := (hasDerivAt_id x).const_add _
  simpa only [Function.comp_def, mul_one] using
    ((Real.hasDerivAt_sqrt hx.ne').comp x ha).sub_const ε

/-- Scalar Kato in the exact positive native cone frame of the original target. -/
theorem actual_regularized_norm_first_jet_bound (s : TargetSetup) (a : TargetCore s)
    {ε : ℝ} (hε : 0 < ε) (q : Complement s.x.representative) (i : Fin 3) :
    |mvfderiv (𝓡 3) (regularizedNorm s a ε) q (targetConeFrame s q i)| ≤
      3 * ‖firstJetRead s a q‖ := by
  let D := Real.sqrt (ε ^ 2 + squaredPhysicalValue s a q)
  have hp : 0 < ε ^ 2 + squaredPhysicalValue s a q :=
    add_pos_of_pos_of_nonneg (pow_pos hε _) (squaredPhysicalValue_nonneg s a q)
  have hD : 0 < D := Real.sqrt_pos.2 hp
  let φ := fun x => Real.sqrt (ε ^ 2 + x) - ε
  have hφ : HasDerivAt φ (1 / (2*D)) (squaredPhysicalValue s a q) :=
    real_ramp_sqrt_hasDerivAt hp
  have hm : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ) φ (squaredPhysicalValue s a q) :=
    hφ.differentiableAt.mdifferentiableAt
  have hs : MDifferentiableAt (𝓡 3) 𝓘(ℝ) (squaredPhysicalValue s a) q :=
    (actual_squaredPhysicalValue_smooth s a).contMDiffAt.mdifferentiableAt (by simp)
  have hc := mvfderiv_comp_apply q hm hs (targetConeFrame s q i)
  change mvfderiv (𝓡 3) (regularizedNorm s a ε) q (targetConeFrame s q i) = _ at hc
  rw [mvfderiv_eq_fderiv, hφ.hasFDerivAt.fderiv] at hc
  change _ = ContinuousLinearMap.toSpanSingleton ℝ (1 / (2 * D))
    (mvfderiv (𝓡 3) (squaredPhysicalValue s a) q (targetConeFrame s q i)) at hc
  rw [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul,
    mul_comm (mvfderiv (𝓡 3) (squaredPhysicalValue s a) q (targetConeFrame s q i)),
    actual_squared_norm_has_its_first_jet_derivative] at hc
  have hd j : ‖zeroComponent s a j q‖ ≤ D := by
    apply (sq_le_sq₀ (norm_nonneg _) hD.le).mp
    change ‖zeroComponent s a j q‖ ^ 2 ≤ (Real.sqrt _) ^ 2
    rw [Real.sq_sqrt hp.le]
    linarith [zero_component_sq_le s a q j, sq_nonneg ε]
  have hJ (j : Fin 3) : ‖oneComponent s a i j q‖ ≤ ‖firstJetRead s a q‖ :=
    actual_component_le_full_jet s.x.representative s.degree s.degree_ne_zero
      (targetReference s.x) a.val 1 (Fin.cons i (fun _ : Fin (tensorRank 1 0) => j)) q
  have hi : |∑ j : Fin 3, ⟪zeroComponent s a j q, oneComponent s a i j q⟫_ℝ| ≤
      3 * (D * ‖firstJetRead s a q‖) := by
    calc
      _ ≤ ∑ j : Fin 3, |⟪zeroComponent s a j q, oneComponent s a i j q⟫_ℝ| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin 3, D * ‖firstJetRead s a q‖ := by
        apply Finset.sum_le_sum
        intro j _
        exact (abs_real_inner_le_norm _ _).trans
          (mul_le_mul (hd j) (hJ j) (norm_nonneg _) hD.le)
      _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]
  rw [hc, abs_mul, abs_of_pos (by positivity : 0 < 1 / (2 * D)),
    abs_mul, abs_of_pos (by norm_num : 0 < (2 : ℝ))]
  calc
    _ ≤ (1 / (2 * D)) * (2 * (3 * (D * ‖firstJetRead s a q‖))) := by gcongr
    _ = _ := by field_simp [hD.ne']

/-- Pointwise approximation with a uniform error: no weak convergence inference. -/
theorem actual_regularized_norm_approximation (s : TargetSetup) (a : TargetCore s)
    {ε : ℝ} (hε : 0 < ε) (q : Complement s.x.representative) :
    0 ≤ regularizedNorm s a ε q ∧
      0 ≤ ‖physicalValueRead s a q‖ - regularizedNorm s a ε q ∧
      ‖physicalValueRead s a q‖ - regularizedNorm s a ε q ≤ ε := by
  let r := ‖physicalValueRead s a q‖
  have hr : 0 ≤ r := norm_nonneg (physicalValueRead s a q)
  have he : ε ≤ Real.sqrt (ε^2+r^2) := by
    have h := Real.sqrt_le_sqrt (show ε^2 ≤ ε^2+r^2 by linarith [sq_nonneg r])
    simpa [Real.sqrt_sq hε.le] using h
  have hL : r ≤ Real.sqrt (ε^2+r^2) := by
    have h := Real.sqrt_le_sqrt (show r^2 ≤ ε^2+r^2 by linarith [sq_nonneg ε])
    simpa [Real.sqrt_sq hr] using h
  have hU : Real.sqrt (ε^2+r^2) ≤ ε+r := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [Real.sq_sqrt (by positivity)]
    nlinarith [mul_nonneg hε.le hr]
  unfold regularizedNorm
  rw [← actual_value_norm_sq]
  change 0 ≤ Real.sqrt (ε^2+r^2)-ε ∧ 0 ≤ r-(Real.sqrt (ε^2+r^2)-ε) ∧
    r-(Real.sqrt (ε^2+r^2)-ε) ≤ ε
  exact ⟨by linarith,by linarith,by linarith⟩

#print axioms actual_value_norm_sq

example : ∀ (s : TargetSetup) (a : TargetCore s) (p : Complement s.x.representative),
  ‖physicalValueRead s a p‖ ^ 2 = squaredPhysicalValue s a p := actual_value_norm_sq

#print axioms actual_regularized_norm_first_jet_bound

example : ∀ (s : TargetSetup) (a : TargetCore s) {ε : ℝ}, 0 < ε →
  ∀ (p : Complement s.x.representative) (i : Fin 3),
    |mvfderiv (𝓡 3) (regularizedNorm s a ε) p (targetConeFrame s p i)| ≤
      3 * ‖BoundaryOrbifoldSobolev.oneJet s.x.representative s.degree s.degree_ne_zero
        (targetReference s.x).val (targetReference s.x).property.1 a.val 1 p‖ := actual_regularized_norm_first_jet_bound

#print axioms actual_regularized_norm_approximation

example : ∀ (s : TargetSetup) (a : TargetCore s) {ε : ℝ}, 0 < ε →
  ∀ (p : Complement s.x.representative),
    let r := ‖physicalValueRead s a p‖
    0 ≤ regularizedNorm s a ε p ∧ 0 ≤ r - regularizedNorm s a ε p ∧
      r - regularizedNorm s a ε p ≤ ε := actual_regularized_norm_approximation

end KnotHolonomy.ProofExecution20261113.OriginalTargetCoreHasItsActualPhysicalL4

open KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
open KnotHolonomy.Dots.Development.SingularAnalysis.SU2OneForm
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open Filter MeasureTheory

namespace KnotHolonomy.ProofExecution20261113.OriginalTargetCoreHasItsActualPhysicalL4

attribute [local instance] tubeLongitudeBorel tubeLongitudeBorelSpace
attribute [local instance] nativeTubeSourceBorel nativeTubeSourceBorelSpace

/-- Actual scalar gauge-invariant squared norm through the filled normal axis.
The per-input regular-cover radius is never used as a uniform chart radius. -/
theorem actual_value_norm_sq_has_filled_cover_read (s : TargetSetup)
    (a : TargetCore s) :
    ∃ F : Source → ℝ, Measurable F ∧
      ContMDiffOn sourceModel 𝓘(ℝ) ∞ F
        {x : Source | ‖x.2‖ < innerRadius s.x.representative} ∧
      (∀ x : Source, 0 ≤ F x) ∧
      ∀ x : nativeTubeSourceOpen s.x.representative,
        ‖x.1.2‖ < innerRadius s.x.representative →
        F x = squaredPhysicalValue s a (nativeTubeCoveredParam s.x.representative s.degree x) := by
  classical
  let K := s.x.representative
  let W := BoundaryOrbifoldSobolev.oneAsExtended K a.val
  obtain ⟨R,hR,hRi,U,hU,hmatch⟩ := a.property.1
  let f : Source → ℝ := fun x =>
    if hx : x ∈ nativeTubeSourceOpen K then
      squaredPhysicalValue s a (nativeTubeCoveredParam K s.degree ⟨x,hx⟩)
    else ‖U x‖ ^ 2
  let Z : Set Source := {x : Source | ‖x.2‖ < innerRadius K}
  have hZ : IsOpen Z := isOpen_lt (continuous_norm.comp continuous_snd) continuous_const
  have hSmooth : ContMDiffOn sourceModel 𝓘(ℝ) ∞ f Z := by
    intro x hx
    have hx' : ‖x.2‖ < innerRadius K := hx
    by_cases hsrc : x ∈ nativeTubeSourceOpen K
    · let g : nativeTubeSourceOpen K → ℝ :=
        squaredPhysicalValue s a ∘ nativeTubeCoveredParam K s.degree
      have hg : ContMDiff sourceModel 𝓘(ℝ) ∞ g :=
        (actual_squaredPhysicalValue_smooth s a).comp
          (nativeTubeCoveredParam_contMDiff K s.degree)
      have hf : (fun y : nativeTubeSourceOpen K => f y.1) = g := by
        funext y
        simp only [f, g, Function.comp_apply, dif_pos y.property]
      have hlocal : ContMDiffAt sourceModel 𝓘(ℝ) ∞ f x :=
        ((contMDiffAt_subtype_iff (U := nativeTubeSourceOpen K)).mp
          (show ContMDiffAt sourceModel 𝓘(ℝ) ∞ (fun y : nativeTubeSourceOpen K => f y.1)
            ⟨x,hsrc⟩ from by rw [hf]; exact hg.contMDiffAt))
      exact hlocal.contMDiffWithinAt
    · have hz : x.2 = 0 := by
        by_contra hne
        apply hsrc
        exact ⟨hx'.trans ((innerRadius_lt_outerRadius K).trans (outerRadius_lt_tubeRadius K)),hne⟩
      have hxR : x ∈ {y : Source | ‖y.2‖ < R} := by
        simp only [Set.mem_setOf_eq, hz, norm_zero, hR]
      have hN : {y : Source | ‖y.2‖ < R} ∈ 𝓝 x :=
        (isOpen_lt (continuous_norm.comp continuous_snd) continuous_const).mem_nhds hxR
      have he : f =ᶠ[𝓝 x] fun z => ‖U z‖ ^ 2 := by
        filter_upwards [hN] with y hy
        by_cases hy' : y ∈ nativeTubeSourceOpen K
        · have hg := hmatch ⟨y,hy'⟩ hy
          have hn := regularCoverCoefficients_norm K (Nat.ne_of_gt s.degree_pos)
            s.exponent (1 : Circle) (smoothNativeField K W) ⟨y,hy'⟩ (hy.le.trans hRi)
          rw [show f y = _ from dif_pos hy', ← actual_value_norm_sq,
            hg, hn] <;> rfl
        · exact dif_neg hy'
      have hUx : ContMDiffAt sourceModel 𝓘(ℝ, RealForm) ∞ U x :=
        hU.contMDiffAt hN
      have h_sq : ContDiffAt ℝ ∞ (fun u : RealForm => ‖u‖ ^ 2) (U x) :=
        (contDiff_id.norm_sq ℝ).contDiffAt
      have hsq : ContMDiffAt sourceModel 𝓘(ℝ) ∞ (fun y => ‖U y‖ ^ 2) x :=
        h_sq.comp_contMDiffAt (f := U) (x := x) hUx
      exact (hsq.congr_of_eventuallyEq he).contMDiffWithinAt
  have hpos : ∀ x : Source, 0 ≤ f x := by
    intro x
    by_cases hx : x ∈ nativeTubeSourceOpen K
    · rw [show f x = _ from dif_pos hx, ← actual_value_norm_sq]
      positivity
    · rw [show f x = _ from dif_neg hx]
      positivity
  let F : Source → ℝ := Z.piecewise f (fun _ => 0)
  have hEq : Set.EqOn F f Z := fun x hx => Set.piecewise_eq_of_mem _ _ _ hx
  refine ⟨F,hSmooth.continuousOn.measurable_piecewise continuousOn_const hZ.measurableSet,
    hSmooth.congr hEq,?_,?_⟩
  · intro x
    by_cases hx : x ∈ Z
    · rw [hEq hx]; exact hpos x
    · exact (show F x = 0 from Set.piecewise_eq_of_notMem _ _ _ hx).ge
  · intro x hx
    rw [hEq hx]
    exact dif_pos x.property

#print axioms actual_value_norm_sq_has_filled_cover_read

example : ∀ (s : TargetSetup) (a : TargetCore s),
  ∃ F : Source → ℝ, Measurable F ∧
    ContMDiffOn sourceModel 𝓘(ℝ) ∞ F
      {x : Source | ‖x.2‖ < innerRadius s.x.representative} ∧
    (∀ x : Source, 0 ≤ F x) ∧
    ∀ x : nativeTubeSourceOpen s.x.representative,
      ‖x.1.2‖ < innerRadius s.x.representative →
      F x = squaredPhysicalValue s a (nativeTubeCoveredParam s.x.representative s.degree x) :=
  actual_value_norm_sq_has_filled_cover_read

end KnotHolonomy.ProofExecution20261113.OriginalTargetCoreHasItsActualPhysicalL4

namespace KnotHolonomy.ProofExecution20261113.OriginalTargetCoreHasItsActualPhysicalL4

/-- The chart derivative of the literal pasted norm is the actual pullback
read on the punctured sheet, not a derivative of the gauge. -/
theorem arclength_fderiv_regularized_original_norm
    (s : TargetSetup) (a : TargetCore s) (c : Circle) (ε : ℝ) (hε : 0 < ε)
    (F : Source → ℝ)
    (hF : ContMDiffOn sourceModel 𝓘(ℝ) ∞ F
      {x : Source | ‖x.2‖ < innerRadius s.x.representative})
    (hFpos : ∀ x, 0 ≤ F x)
    (hEq : ∀ x : nativeTubeSourceOpen s.x.representative,
      ‖x.1.2‖ < innerRadius s.x.representative →
        F x = squaredPhysicalValue s a (nativeTubeCoveredParam s.x.representative s.degree x))
    (y : EuclideanSpace ℝ (Fin 3))
    (x : nativeTubeSourceOpen s.x.representative)
    (hy : (tubeArclengthSpatialChart s.x.representative c).symm y = (x : Source))
    (hx : ‖x.1.2‖ < innerRadius s.x.representative) (i : Fin 3) :
    fderiv ℝ ((fun w : Source => Real.sqrt (ε ^ 2 + F w) - ε) ∘
      (tubeArclengthSpatialChart s.x.representative c).symm) y (EuclideanSpace.single i 1) =
      mvfderiv (𝓡 3) (regularizedNorm s a ε)
        (nativeTubeCoveredParam s.x.representative s.degree x)
        (nativeTubeCoveredCartesianFrame s.x.representative s.degree x i) := by
  let K := s.x.representative
  let Φ := nativeTubeCoveredParam K s.degree
  let e := tubeArclengthSpatialChart K c
  let g := fun w : Source => Real.sqrt (ε ^ 2 + F w) - ε
  let inc : nativeTubeSourceOpen K → Source := fun z => z.1
  let t := nativeTubeCartesianFrame K x i
  let ψ := regularizedNorm s a ε
  have hop : IsOpen {w : Source | ‖w.2‖ < innerRadius K} :=
    isOpen_lt (continuous_norm.comp continuous_snd) continuous_const
  have hN : {w : Source | ‖w.2‖ < innerRadius K} ∈ 𝓝 (x : Source) := hop.mem_nhds hx
  have hg : MDifferentiableAt sourceModel 𝓘(ℝ) g (x : Source) := by
    have hR : ContMDiffAt sourceModel 𝓘(ℝ) ∞ (fun w => ε ^ 2 + F w) (x : Source) :=
      contMDiffAt_const.add (hF.contMDiffAt hN)
    have hp : ε^2 + F (x : Source) ≠ 0 :=
      (add_pos_of_pos_of_nonneg (pow_pos hε _) (hFpos _)).ne'
    have hC := (Real.contDiffAt_sqrt hp).comp_contMDiffAt
      (f := fun w : Source => ε ^ 2 + F w) (g := Real.sqrt) (x := (x : Source)) hR
    exact (hC.sub (contMDiffAt_const (c := ε))).mdifferentiableAt (by simp)
  have hevg : MDifferentiableAt sourceModel 𝓘(ℝ) g (e.symm y) := by rw [hy]; exact hg
  have h_chart := tubeArclengthSpatialChart_fderiv K c g y hevg i
  rw [hy] at h_chart
  have hinc : MDifferentiableAt sourceModel sourceModel inc x :=
    (show ContMDiff sourceModel sourceModel ∞ inc from contMDiff_subtype_val).contMDiffAt.mdifferentiableAt (by simp)
  have hΦ : MDifferentiableAt sourceModel (𝓡 3) Φ x :=
    (nativeTubeCoveredParam_contMDiff K s.degree).contMDiffAt.mdifferentiableAt (by simp)
  have hψ : MDifferentiableAt (𝓡 3) 𝓘(ℝ) ψ (Φ x) :=
    (regularizedNorm_smooth s a hε).contMDiffAt.mdifferentiableAt (by simp)
  have hEq' : g ∘ inc =ᶠ[𝓝 x] ψ ∘ Φ := by
    filter_upwards [(hop.preimage continuous_subtype_val).mem_nhds hx] with z hz
    exact congrArg (fun ξ : ℝ => Real.sqrt (ε ^ 2+ξ)-ε) (hEq z hz)
  have hDiff : mvfderiv sourceModel (g ∘ inc) x t = mvfderiv sourceModel (ψ ∘ Φ) x t := by
    have hv : (g ∘ inc) x = (ψ ∘ Φ) x :=
      congrArg (fun u : ℝ => Real.sqrt (ε ^ 2 + u) - ε) (hEq x hx)
    unfold mvfderiv
    rw [hEq'.mfderiv_eq (I := sourceModel) (I' := 𝓘(ℝ)), hv] <;> rfl
  have hgAt : MDifferentiableAt sourceModel 𝓘(ℝ) g (inc x) := hg
  rw [mvfderiv_comp_apply x hgAt hinc, mvfderiv_comp_apply x hψ hΦ] at hDiff
  change mvfderiv sourceModel g (x : Source)
    (nativeTubeSourceDerivativeEquiv K x t) =
      mvfderiv (𝓡 3) ψ (Φ x) (nativeTubeCoveredCartesianFrame K s.degree x i) at hDiff
  rw [nativeTubeCartesianFrame_inclusion K x i] at hDiff
  exact h_chart.trans hDiff

#print axioms arclength_fderiv_regularized_original_norm

example : ∀ (s : TargetSetup) (a : TargetCore s) (c : Circle) (ε : ℝ), 0 < ε →
  ∀ F : Source → ℝ,
    ContMDiffOn sourceModel 𝓘(ℝ) ∞ F
      {x : Source | ‖x.2‖ < innerRadius s.x.representative} →
    (∀ x, 0 ≤ F x) →
    (∀ x : nativeTubeSourceOpen s.x.representative,
      ‖x.1.2‖ < innerRadius s.x.representative →
        F x = squaredPhysicalValue s a (nativeTubeCoveredParam s.x.representative s.degree x)) →
    ∀ (y : EuclideanSpace ℝ (Fin 3)) (x : nativeTubeSourceOpen s.x.representative),
      (tubeArclengthSpatialChart s.x.representative c).symm y = (x : Source) →
      ‖x.1.2‖ < innerRadius s.x.representative → ∀ i : Fin 3,
      fderiv ℝ ((fun w : Source => Real.sqrt (ε ^ 2 + F w) - ε) ∘
        (tubeArclengthSpatialChart s.x.representative c).symm) y (EuclideanSpace.single i 1) =
        mvfderiv (𝓡 3) (regularizedNorm s a ε)
          (nativeTubeCoveredParam s.x.representative s.degree x)
          (nativeTubeCoveredCartesianFrame s.x.representative s.degree x i) := arclength_fderiv_regularized_original_norm

/-- Norm of the tested lift direction in the real patched round/cone
coframe is exactly one; the factors are native to the original cover. -/
theorem bounded_physical_differential_on_actual_cartesian_cover
    (s : TargetSetup) (a : TargetCore s) {ε : ℝ} (hε : 0 < ε)
    (x : nativeTubeSourceOpen s.x.representative)
    (hx : ‖x.1.2‖ ≤ innerRadius s.x.representative) (j : Fin 3) :
    |mvfderiv (𝓡 3) (regularizedNorm s a ε)
      (nativeTubeCoveredParam s.x.representative s.degree x)
      (nativeTubeCoveredCartesianFrame s.x.representative s.degree x j)| ≤
        9 * ‖firstJetRead s a
          (nativeTubeCoveredParam s.x.representative s.degree x)‖ := by
  let K := s.x.representative
  let z : Circle := 1
  let q := nativeTubeCoveredParam K s.degree x
  let v := nativeTubeCoveredCartesianFrame K s.degree x j
  let L := mvfderiv (𝓡 3) (regularizedNorm s a ε) q
  let J := ‖firstJetRead s a q‖
  let c (i : Fin 3) := patchedConeCoframe K (s.degree : ℝ) z q i v
  have hk := Nat.ne_of_gt s.degree_pos
  have hn : (s.degree : ℝ) ≠ 0 := by exact_mod_cast hk
  have hv : ∑ i : Fin 3, c i ^ 2 = 1 := by
    have h := patchedConeInner_coveredCartesian K hk x hx j j
    rw [patchedConeInner_eq_coframe_sum K hn z] at h
    simpa [pow_two, c, v, q] using h
  have hc (i : Fin 3) : |c i| ≤ 1 := by
    apply (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mp
    rw [sq_abs]
    exact (Finset.single_le_sum (fun k _ => sq_nonneg (c k)) (Finset.mem_univ i)).trans_eq
      (by rw [hv]; norm_num)
  change |L v| ≤ 9 * J
  have he := congrArg (fun v => L v) (patchedConeFrame_expansion K hn z q v).symm
  rw [he, map_sum]
  calc
    _ ≤ ∑ i : Fin 3, |L (c i • targetConeFrame s q i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin 3, 3 * J := by
      apply Finset.sum_le_sum
      intro i _
      rw [map_smul, smul_eq_mul, abs_mul]
      simpa only [one_mul] using
        mul_le_mul (hc i) (actual_regularized_norm_first_jet_bound s a hε q i)
          (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1)
    _ = _ := by simp [Finset.sum_const, nsmul_eq_mul] <;> ring

attribute [local instance] tubeLongitudeBorel tubeLongitudeBorelSpace
attribute [local instance] nativeTubeSourceBorel nativeTubeSourceBorelSpace

/-- One genuine original core witness provides the measurable filled
regularization and actual coordinate bound on every original arclength window. -/
theorem actual_filled_native_norm_has_its_arclength_derivative_bound (s : TargetSetup) (a : TargetCore s) :
  ∃ F : Source → ℝ, Measurable F ∧
    ContMDiffOn sourceModel 𝓘(ℝ) ∞ F
      {x : Source | ‖x.2‖ < innerRadius s.x.representative} ∧
    (∀ x : Source, 0 ≤ F x) ∧
    (∀ x : nativeTubeSourceOpen s.x.representative,
      ‖x.1.2‖ < innerRadius s.x.representative →
        F x = squaredPhysicalValue s a (nativeTubeCoveredParam s.x.representative s.degree x)) ∧
    ∀ (c : Circle) (ε : ℝ), 0 < ε →
      ∀ (y : EuclideanSpace ℝ (Fin 3)) (x : nativeTubeSourceOpen s.x.representative),
        (tubeArclengthSpatialChart s.x.representative c).symm y = (x : Source) →
        ‖x.1.2‖ < innerRadius s.x.representative → ∀ i : Fin 3,
          |fderiv ℝ ((fun w : Source => Real.sqrt (ε ^ 2 + F w) - ε) ∘
            (tubeArclengthSpatialChart s.x.representative c).symm) y (EuclideanSpace.single i 1)| ≤
            9 * ‖firstJetRead s a (nativeTubeCoveredParam s.x.representative s.degree x)‖ := by
  obtain ⟨F,hmeas,hF,hpos,hEq⟩ := actual_value_norm_sq_has_filled_cover_read s a
  refine ⟨F,hmeas,hF,hpos,hEq,?_⟩
  intro c ε hε y x hy hx i
  rw [arclength_fderiv_regularized_original_norm s a c ε hε F hF hpos hEq y x hy hx i]
  exact bounded_physical_differential_on_actual_cartesian_cover s a hε x hx.le i

#print axioms bounded_physical_differential_on_actual_cartesian_cover
#print axioms actual_filled_native_norm_has_its_arclength_derivative_bound

example : ∀ (s : TargetSetup) (a : TargetCore s),
  ∃ F : Source → ℝ, Measurable F ∧
    ContMDiffOn sourceModel 𝓘(ℝ) ∞ F
      {x : Source | ‖x.2‖ < innerRadius s.x.representative} ∧
    (∀ x : Source, 0 ≤ F x) ∧
    (∀ x : nativeTubeSourceOpen s.x.representative,
      ‖x.1.2‖ < innerRadius s.x.representative →
        F x = squaredPhysicalValue s a (nativeTubeCoveredParam s.x.representative s.degree x)) ∧
    ∀ (c : Circle) (ε : ℝ), 0 < ε →
      ∀ (y : EuclideanSpace ℝ (Fin 3)) (x : nativeTubeSourceOpen s.x.representative),
        (tubeArclengthSpatialChart s.x.representative c).symm y = (x : Source) →
        ‖x.1.2‖ < innerRadius s.x.representative → ∀ i : Fin 3,
          |fderiv ℝ ((fun w : Source => Real.sqrt (ε ^ 2 + F w) - ε) ∘
            (tubeArclengthSpatialChart s.x.representative c).symm) y (EuclideanSpace.single i 1)| ≤
            9 * ‖firstJetRead s a (nativeTubeCoveredParam s.x.representative s.degree x)‖ := actual_filled_native_norm_has_its_arclength_derivative_bound

end KnotHolonomy.ProofExecution20261113.OriginalTargetCoreHasItsActualPhysicalL4

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
open Set Filter Function MeasureTheory MeasureTheory.Measure Manifold
open scoped Topology ENNReal NNReal ContDiff Manifold BigOperators
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.FullContracts20261013.FloerGeometricContracts
open KnotHolonomy.Dots.Development
open KnotHolonomy.Geometry KnotHolonomy.Family.KnotNormalTwoFrame
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.ProofExecution20261113.OriginalBoundaryNativeCompactJetCoordinates
open KnotHolonomy.ProofExecution20261113.OriginalBoundaryFixedObserverCutoff

namespace KnotHolonomy.ProofExecution20261113.OriginalTargetCoreHasItsActualPhysicalL4

abbrev Euclidean3 := EuclideanSpace ℝ (Fin 3)

/-- The proof in the native R³ observer also works in the actual finite
Hilbert arclength domain, without identifying these two different norms. -/
theorem actual_fixed_finiteD_chart_cutoff
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    (U : TopologicalSpace.Opens X) (Q : Set X) (hQ : IsCompact Q) (hQU : Q ⊆ U) :
    ∃ (S : Set X) (χ : X → ℝ), IsCompact S ∧ S ⊆ U ∧
      ContDiff ℝ ∞ χ ∧ (∀ x ∈ Q, χ x = 1) ∧
      (∀ x ∉ S, χ x = 0) ∧ ∀ x, χ x ∈ Icc 0 1 := by
  obtain ⟨δ,hδ,hS⟩ := hQ.exists_cthickening_subset_open U.isOpen hQU
  let S := Metric.cthickening δ Q
  have hSQ : Q ⊆ interior S :=
    (Metric.self_subset_thickening hδ Q).trans (Metric.thickening_subset_interior_cthickening δ Q)
  obtain ⟨χ,h1,h0,h01⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    (𝓘(ℝ,X)) (n := (⊤ : ℕ∞)) hQ.isClosed hSQ
  exact ⟨S,χ,hQ.cthickening,hS,χ.contMDiff.contDiff,fun x hx => h1.self_of_nhdsSet _ hx,h0,h01⟩

section ScalarCharts
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X]
  (μX : Measure X) [IsAddHaarMeasure μX]

theorem euclidean_fixed_support_L4 (hdim : Module.finrank ℝ X = 3) (S : Set X) (hS : IsCompact S) :
    ∃ C : ℝ≥0, ∀ u : X → ℝ, ContDiff ℝ 1 u → support u ⊆ S →
      eLpNorm u (4 : ℝ≥0∞) μX ≤ (C : ℝ≥0∞) *
        eLpNorm (fderiv ℝ u) (2 : ℝ≥0∞) μX := by
  let C := eLpNormLESNormFDerivOfLeConst ℝ μX S (2 : ℝ≥0) (4 : ℝ≥0)
  refine ⟨C, ?_⟩
  intro u hu hs
  have hp : (1 : ℝ≥0) ≤ 2 := by norm_num
  have hnp : (2 : ℝ≥0) < Module.finrank ℝ X := by rw [hdim]; norm_num
  have hq : (((2 : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) - (Module.finrank ℝ X : ℝ)⁻¹ ≤ (4 : ℝ)⁻¹ := by
    rw [hdim]; norm_num
  exact eLpNorm_le_eLpNorm_fderiv_of_le μX hu hs (p := (2 : ℝ≥0)) (q := (4 : ℝ≥0))
    hp hnp hq hS.isBounded

/-- The cutoff and its derivative are fixed before the tested scalar. -/
theorem euclidean_localized_L4 (hdim : Module.finrank ℝ X = 3) (U : Set X) (hU : IsOpen U)
    (S : Set X) (hS : IsCompact S) (hSU : S ⊆ U) (χ : X → ℝ) (hχ : ContDiff ℝ 1 χ)
    (hχzero : ∀ x ∉ S, χ x = 0) (hχone : ∀ x, |χ x| ≤ 1) (D : ℝ) (hD : 0 ≤ D) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      ∀ (u L : X → ℝ), ContDiffOn ℝ 1 u U →
        (∀ᵐ x ∂μX.restrict S, |u x| ≤ |L x| ∧ ‖fderiv ℝ u x‖ ≤ D * |L x|) →
        eLpNorm (fun x => χ x * u x) 4 μX ≤ C * eLpNorm L 2 (μX.restrict S) := by
  obtain ⟨T,hT⟩ := hS.exists_bound_of_continuousOn
    (hχ.continuous_fderiv (by decide)).continuousOn
  let M := max 0 T
  have hM : 0 ≤ M := le_max_left _ _
  obtain ⟨C,hC⟩ := euclidean_fixed_support_L4 μX hdim S hS
  refine ⟨(C : ℝ≥0∞) * ENNReal.ofReal (D+M), by simp [ENNReal.mul_ne_top], ?_⟩
  intro u L hu hL
  let v := fun x => χ x * u x
  have hv : ContDiff ℝ 1 v := by
    apply contDiff_iff_contDiffAt.2
    intro x
    by_cases hx : x ∈ U
    · exact hχ.contDiffAt.mul (hu.contDiffAt (hU.mem_nhds hx))
    · have hN := hS.isClosed.isOpen_compl.mem_nhds (fun hs => hx (hSU hs))
      apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [hN] with y hy
      simp [v, hχzero y hy]
  have hvS : support v ⊆ S := by
    intro x hx
    by_contra hn
    exact hx (by simp [v,hχzero x hn])
  have hd : ∀ᵐ x ∂μX.restrict S, ‖fderiv ℝ v x‖ ≤ (D + M) * |L x| := by
    filter_upwards [ae_restrict_mem hS.measurableSet,hL] with x hx hrow
    have hdx := (hu.contDiffAt (hU.mem_nhds (hSU hx))).differentiableAt (by decide)
    rw [show fderiv ℝ v x = χ x • fderiv ℝ u x + u x • fderiv ℝ χ x from
      fderiv_fun_mul (hχ.differentiable (by decide) x) hdx]
    refine (norm_add_le _ _).trans ?_
    simp only [norm_smul, Real.norm_eq_abs]
    have h1 : |χ x| * ‖fderiv ℝ u x‖ ≤ D * |L x| := by
      simpa only [one_mul] using mul_le_mul (hχone x) hrow.2 (norm_nonneg _) zero_le_one
    have h2 : |u x| * ‖fderiv ℝ χ x‖ ≤ |L x| * M :=
      mul_le_mul hrow.1 ((hT x hx).trans (le_max_right _ _)) (norm_nonneg _) (abs_nonneg _)
    calc
      _ ≤ D * |L x| + |L x| * M := add_le_add h1 h2
      _ = (D+M) * |L x| := by ring
  have hd0 (x : X) (hx : x ∉ S) : fderiv ℝ v x = 0 := by
    have hN := hS.isClosed.isOpen_compl.mem_nhds hx
    have he : v =ᶠ[𝓝 x] fun _ : X => (0 : ℝ) := by
      filter_upwards [hN] with y hy
      simp [v,hχzero y hy]
    rw [he.fderiv_eq]
    simp
  have hd' : ∀ᵐ x ∂μX, ‖fderiv ℝ v x‖ ≤ (D+M) * ‖S.indicator L x‖ := by
    rw [ae_restrict_iff' hS.measurableSet] at hd
    filter_upwards [hd] with x hx
    by_cases h : x ∈ S
    · rw [Set.indicator_of_mem h, Real.norm_eq_abs]
      exact hx h
    · simp [Set.indicator_of_notMem h, hd0 x h]
  have hb := eLpNorm_le_mul_eLpNorm_of_ae_le_mul
    (hv.continuous_fderiv (by decide)).aestronglyMeasurable hd'
    (2 : ℝ≥0∞)
  rw [eLpNorm_indicator_eq_eLpNorm_restrict hS.measurableSet] at hb
  calc
    _ ≤ (C : ℝ≥0∞) * eLpNorm (fderiv ℝ v) 2 μX := hC v hv hvS
    _ ≤ (C : ℝ≥0∞) * (ENNReal.ofReal (D+M) * eLpNorm L 2 (μX.restrict S)) :=
      mul_le_mul_right hb _
    _ = _ := (mul_assoc _ _ _).symm
end ScalarCharts

theorem euclidean_arclength_is_three : Module.finrank ℝ Euclidean3 = 3 := by
  simp [Euclidean3]

theorem original_observer_is_three : Module.finrank ℝ (Fin 3 → ℝ) = 3 := by
  simp

theorem actual_compact_longitude_windows :
    ∃ (T : Finset Circle) (C : Circle → Set Circle),
      (∀ c, IsCompact (C c) ∧ C c ⊆ tubeLongitudeArc c) ∧
      ∀ p : Circle, ∃ c ∈ T, p ∈ C c := by
  classical
  have H (c : Circle) : ∃ r : ℝ, 0 < r ∧ Metric.ball c r ⊆ tubeLongitudeArc c :=
    Metric.isOpen_iff.mp (tubeLongitudeArc_isOpen c) c (tubeLongitudeArc_self c)
  choose r hr hsub using H
  let U (c : Circle) := Metric.ball c (r c/2)
  have hU (c : Circle) : IsOpen (U c) := Metric.isOpen_ball
  have hall : (Set.univ : Set Circle) ⊆ ⋃ c, U c := by
    intro p _
    exact Set.mem_iUnion.mpr ⟨p,Metric.mem_ball_self (by linarith [hr p])⟩
  obtain ⟨T,hT⟩ := isCompact_univ.elim_finite_subcover U hU hall
  let C (c : Circle) := Metric.closedBall c (r c/2)
  refine ⟨T,C,?_,?_⟩
  · intro c
    refine ⟨isCompact_closedBall _ _,?_⟩
    intro p hp
    apply hsub c
    exact Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hp).trans_lt (by linarith [hr c]))
  · intro p
    obtain ⟨c,hc⟩ := Set.mem_iUnion.mp (hT (Set.mem_univ p))
    obtain ⟨hct,hp⟩ := Set.mem_iUnion.mp hc
    exact ⟨c,hct,Metric.ball_subset_closedBall hp⟩

theorem actual_arclength_window_compact_image
    (K : Representative) (c : Circle) (C : Set Circle) (hC : IsCompact C)
    (hCs : C ⊆ tubeLongitudeArc c) (r R : ℝ) (hrR : r < R) :
    let Q := tubeArclengthSpatialChart K c '' (C ×ˢ Metric.closedBall (0 : E2) r)
    IsCompact Q ∧ Q ⊆ tubeArclengthSpatialRegion K c R := by
  let Y := C ×ˢ Metric.closedBall (0 : E2) r
  let z := tubeArclengthSpatialChart K c
  have hy : Y ⊆ z.source := by
    intro x hx
    rw [tubeArclengthSpatialChart_source]
    exact hCs hx.1
  refine ⟨(hC.prod (isCompact_closedBall _ _)).image_of_continuousOn (z.continuousOn.mono hy),?_⟩
  rintro _ ⟨x,hx,rfl⟩
  change arclengthSpatialCoordinates.symm (z x) ∈
    (tubeArclengthChart K c).target ×ˢ Metric.ball (0 : E2) R
  change arclengthSpatialCoordinates.symm
    (arclengthSpatialCoordinates ((tubeArclengthSourceChart K c) x)) ∈ _
  rw [ContinuousLinearEquiv.symm_apply_apply, tubeArclengthSourceChart_apply]
  exact ⟨(tubeArclengthChart K c).map_source
    (by rw [tubeArclengthChart_source]; exact hCs hx.1),
    Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hx.2).trans_lt hrR)⟩

#print axioms euclidean_fixed_support_L4
#print axioms euclidean_localized_L4
#print axioms actual_compact_longitude_windows
#print axioms actual_arclength_window_compact_image

example : ∃ (T : Finset Circle) (C : Circle → Set Circle),
  (∀ c, IsCompact (C c) ∧ C c ⊆ tubeLongitudeArc c) ∧
  ∀ p : Circle, ∃ c ∈ T, p ∈ C c := actual_compact_longitude_windows
example : ∀ (K : Representative) (c : Circle) (C : Set Circle),
  IsCompact C → C ⊆ tubeLongitudeArc c →
  ∀ r R : ℝ, r < R →
    let Q := tubeArclengthSpatialChart K c '' (C ×ˢ Metric.closedBall (0 : E2) r)
    IsCompact Q ∧ Q ⊆ tubeArclengthSpatialRegion K c R := actual_arclength_window_compact_image
example : ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X]
  [BorelSpace X] [FiniteDimensional ℝ X] (μX : Measure X) [IsAddHaarMeasure μX],
  Module.finrank ℝ X = 3 → ∀ (S : Set X), IsCompact S →
    ∃ C : ℝ≥0, ∀ u : X → ℝ, ContDiff ℝ 1 u → support u ⊆ S →
      eLpNorm u (4 : ℝ≥0∞) μX ≤ (C : ℝ≥0∞) * eLpNorm (fderiv ℝ u) (2 : ℝ≥0∞) μX := fun _ _ _ _ _ _ μ _ => euclidean_fixed_support_L4 μ

#print axioms actual_fixed_finiteD_chart_cutoff
example : ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    (U : TopologicalSpace.Opens X) (Q : Set X), IsCompact Q → Q ⊆ U →
    ∃ (S : Set X) (χ : X → ℝ), IsCompact S ∧ S ⊆ U ∧ ContDiff ℝ ∞ χ ∧
      (∀ x ∈ Q, χ x = 1) ∧ (∀ x ∉ S, χ x = 0) ∧ ∀ x, χ x ∈ Icc 0 1 :=
  fun _ _ _ _ => actual_fixed_finiteD_chart_cutoff

example : ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X]
    (μX : Measure X) [IsAddHaarMeasure μX], Module.finrank ℝ X = 3 →
    ∀ (U : Set X), IsOpen U → ∀ (S : Set X), IsCompact S → S ⊆ U →
    ∀ χ : X → ℝ, ContDiff ℝ 1 χ → (∀ x ∉ S, χ x = 0) →
    (∀ x, |χ x| ≤ 1) → ∀ D : ℝ, 0 ≤ D →
      ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
        ∀ (u L : X → ℝ), ContDiffOn ℝ 1 u U →
          (∀ᵐ x ∂μX.restrict S, |u x| ≤ |L x| ∧ ‖fderiv ℝ u x‖ ≤ D * |L x|) →
          eLpNorm (fun x => χ x * u x) 4 μX ≤ C * eLpNorm L 2 (μX.restrict S) :=
  fun _ _ _ _ _ _ μ _ => euclidean_localized_L4 μ

end KnotHolonomy.ProofExecution20261113.OriginalTargetCoreHasItsActualPhysicalL4

open KnotHolonomy.ProofExecution20261113.SourceHigherJetReadout
open KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
open KnotHolonomy.Dots.Development.ReferenceConnection
attribute [local instance] tubeLongitudeBorel tubeLongitudeBorelSpace
attribute [local instance] nativeTubeSourceBorel nativeTubeSourceBorelSpace

namespace KnotHolonomy.ProofExecution20261113.OriginalTargetCoreHasItsActualPhysicalL4

def physicalFirstControl (s : TargetSetup) (a : TargetCore s)
    (q : Complement s.x.representative) : ℝ :=
  actualJetControl s.x.representative s.degree s.exponent s.degree_ne_zero
    (targetReference s.x) s.order a q

theorem actual_physical_first_control_L2
    (s : TargetSetup) (a : TargetCore s) :
    MemLp (physicalFirstControl s a) 2
      (patchedConeMeasure s.x.representative (s.degree : ℝ)) ∧
    (eLpNorm (physicalFirstControl s a) 2
      (patchedConeMeasure s.x.representative (s.degree : ℝ))).toReal ≤
      4 * ‖coreToBanach s.x.representative s.degree s.exponent s.degree_ne_zero
        (targetReference s.x) s.order a‖ :=
  actualJetControl_physical_L2_bound s.x.representative s.degree s.exponent
    s.degree_ne_zero (targetReference s.x) s.order s.order_large a

theorem physicalFirstControl_rows (s : TargetSetup) (a : TargetCore s)
    (p : Complement s.x.representative) :
    ‖physicalValueRead s a p‖ ≤ physicalFirstControl s a p ∧
      ‖firstJetRead s a p‖ ≤ physicalFirstControl s a p := by
  let j : Fin 3 := 0
  let J (i : Fin 3) :=
    ‖BoundaryOrbifoldSobolev.oneJet s.x.representative s.degree s.degree_ne_zero
      (targetReference s.x).val (targetReference s.x).property.1 a.val (i.val+1) p‖
  change ‖physicalValueRead s a p‖ ≤ ‖physicalValueRead s a p‖ + ∑ i, J i ∧
    J j ≤ ‖physicalValueRead s a p‖ + ∑ i, J i
  exact ⟨le_add_of_nonneg_right (Finset.sum_nonneg (fun _ _ => norm_nonneg _)),
    (Finset.single_le_sum (f := J) (fun _ _ => norm_nonneg _) (Finset.mem_univ j)).trans
      (le_add_of_nonneg_left (norm_nonneg _))⟩

theorem regularized_original_scalar_dominated
    (s : TargetSetup) (a : TargetCore s) {ε : ℝ} (hε : 0 < ε)
    (p : Complement s.x.representative) (i : Fin 3) :
    |regularizedNorm s a ε p| ≤ physicalFirstControl s a p ∧
      |mvfderiv (𝓡 3) (regularizedNorm s a ε) p (targetConeFrame s p i)| ≤
        3 * physicalFirstControl s a p := by
  have hα := actual_regularized_norm_approximation s a hε p
  have hJ := physicalFirstControl_rows s a p
  refine ⟨?_, (actual_regularized_norm_first_jet_bound s a hε p i).trans
    (mul_le_mul_of_nonneg_left hJ.2 (by norm_num))⟩
  rw [abs_of_nonneg hα.1]
  exact (sub_nonneg.mp hα.2.1).trans hJ.1

end KnotHolonomy.ProofExecution20261113.OriginalTargetCoreHasItsActualPhysicalL4

namespace KnotHolonomy.ProofExecution20261113.OriginalTargetCoreHasItsActualPhysicalL4

/-- The actual raw jet norm is measurable everywhere: use the strongly
measurable chart read whose physical norm agrees pointwise, not an arbitrary
replacement at the axis. -/
theorem physicalFirstControl_measurable (s : TargetSetup) (a : TargetCore s) :
    Measurable (physicalFirstControl s a) := by
  let K := s.x.representative
  let A := targetReference s.x
  let W := BoundaryOrbifoldSobolev.oneAsExtended K a.val
  have h₀ : Measurable (fun p => ‖physicalValueRead s a p‖) :=
    (smoothNativeField_coordinates_continuous K s.degree_ne_zero (1 : Circle) W).measurable.norm
  let j (i : Fin 3) (p : Complement K) := ‖BoundaryOrbifoldSobolev.oneJet K
    s.degree s.degree_ne_zero A.val A.property.1 a.val (i.val+1) p‖
  have hj (i : Fin 3) : Measurable (j i) := by
    let g := oneJetReadout K s.degree s.degree_ne_zero A.val A.property.1 A.property.2 W (i.val+1)
    have he : (fun p => ‖g p‖) = j i := funext
      (oneJetReadout_norm K s.degree s.degree_ne_zero A.val A.property.1 A.property.2 W (i.val+1))
    rw [← he]
    have hg : @Measurable (Complement K) ℝ (borel (Complement K)) inferInstance
        (fun p => ‖g p‖) := by
      letI : MeasurableSpace (Complement K) := borel (Complement K)
      exact (oneJetReadout_stronglyMeasurable K s.degree s.degree_ne_zero
        A.val A.property.1 A.property.2 W (i.val+1)).measurable.norm
    have heq : (inferInstance : MeasurableSpace (Complement K)) = borel (Complement K) :=
      BorelSpace.measurable_eq
    rw [← heq] at hg
    exact hg
  change Measurable (fun p => ‖physicalValueRead s a p‖ + ∑ i : Fin 3, j i p)
  simp_rw [Fin.sum_univ_three]
  exact h₀.add (((hj 0).add (hj 1)).add (hj 2))

#print axioms physicalFirstControl_measurable

end KnotHolonomy.ProofExecution20261113.OriginalTargetCoreHasItsActualPhysicalL4

namespace KnotHolonomy.ProofExecution20261113.OriginalTargetCoreHasItsActualPhysicalL4

section QuantitativeAtlas
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X]
  (μE : Measure X) [IsAddHaarMeasure μE]

/-- One normal estimate transported in both directions through the actual
measure sandwich. The near-axis input uses clamped coordinate windows and
exact arclength; the exterior uses the strictly positive native density. -/
theorem scalar_L4_in_local_window (hdim : Module.finrank ℝ X = 3)
    (U S Q : Set X) (hU : IsOpen U) (hS : IsCompact S) (hSU : S ⊆ U)
    (hQ : MeasurableSet Q) (hQS : Q ⊆ S)
    (χ : X → ℝ) (hχ : ContDiff ℝ 1 χ)
    (hχzero : ∀ x ∉ S, χ x = 0) (hχone : ∀ x ∈ Q, χ x = 1)
    (hχbound : ∀ x, |χ x| ≤ 1)
    (D c M : ℝ) (hD : 0 ≤ D) (hc : 0 < c) (hM : 0 ≤ M)
    (ν : Measure X)
    (hLow : ENNReal.ofReal c • μE.restrict S ≤ ν)
    (hHigh : ν.restrict Q ≤ ENNReal.ofReal M • μE.restrict Q) :
    ∃ A : ℝ≥0∞, A ≠ ⊤ ∧
      ∀ u L : X → ℝ, Measurable u → Measurable L →
        ContDiffOn ℝ 1 u U →
        (∀ᵐ x ∂μE.restrict S, |u x| ≤ |L x| ∧ ‖fderiv ℝ u x‖ ≤ D * |L x|) →
        eLpNorm u 4 (ν.restrict Q) ≤ A * eLpNorm L 2 ν := by
  obtain ⟨C,hC,hcut⟩ := euclidean_localized_L4 μE hdim U hU S hS hSU
    χ hχ hχzero hχbound D hD
  let c₂ : ℝ≥0∞ := (ENNReal.ofReal c) ^ (1/(2 : ℝ≥0∞)).toReal
  let M₄ : ℝ≥0∞ := (ENNReal.ofReal M) ^ (1/(4 : ℝ≥0∞)).toReal
  have hn : c₂ ≠ 0 :=
    (ENNReal.rpow_pos_of_nonneg (ENNReal.ofReal_pos.mpr hc) (by positivity)).ne'
  have hf : c₂ ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top
  have hm : M₄ ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top
  refine ⟨M₄ * C * c₂⁻¹, ENNReal.mul_ne_top (ENNReal.mul_ne_top hm hC)
    (ENNReal.inv_ne_top.mpr hn), ?_⟩
  intro u L hum hLm hu hpoint
  have h2 := eLpNorm_mono_measure (p := (2 : ℝ≥0∞)) L hLow
  rw [eLpNorm_smul_measure_of_ne_top (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) L _
    hLm.aestronglyMeasurable] at h2
  change c₂ * eLpNorm L 2 (μE.restrict S) ≤ eLpNorm L 2 ν at h2
  have hbound2 : eLpNorm L 2 (μE.restrict S) ≤ c₂⁻¹ * eLpNorm L 2 ν := by
    calc
      _ = c₂⁻¹ * (c₂ * eLpNorm L 2 (μE.restrict S)) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hn hf,one_mul]
      _ ≤ _ := mul_le_mul_right h2 _
  let v := fun x => χ x * u x
  have he : u =ᵐ[μE.restrict Q] v := by
    filter_upwards [ae_restrict_mem hQ] with x hx
    simp [v,hχone x hx]
  have h4 := eLpNorm_mono_measure (p := (4 : ℝ≥0∞)) u hHigh
  rw [eLpNorm_smul_measure_of_ne_top (by norm_num : (4 : ℝ≥0∞) ≠ ⊤) u _
    hum.aestronglyMeasurable,eLpNorm_congr_ae he] at h4
  change eLpNorm u 4 (ν.restrict Q) ≤ M₄ * eLpNorm v 4 (μE.restrict Q) at h4
  calc
    _ ≤ M₄ * eLpNorm v 4 (μE.restrict Q) := h4
    _ ≤ M₄ * eLpNorm v 4 μE :=
      mul_le_mul_right (eLpNorm_mono_measure v Measure.restrict_le_self) M₄
    _ ≤ M₄ * (C * eLpNorm L 2 (μE.restrict S)) :=
      mul_le_mul_right (hcut u L hu hpoint) M₄
    _ ≤ M₄ * (C * (c₂⁻¹ * eLpNorm L 2 ν)) :=
      mul_le_mul_right (mul_le_mul_right hbound2 C) M₄
    _ = _ := by simp only [mul_assoc]
end QuantitativeAtlas

end KnotHolonomy.ProofExecution20261113.OriginalTargetCoreHasItsActualPhysicalL4

namespace KnotHolonomy.ProofExecution20261113.OriginalTargetCoreHasItsActualPhysicalL4

/-- Three literal Euclidean coordinate columns control the operator norm. -/
theorem norm_chart_derivative_from_three_rows (L : Euclidean3 →L[ℝ] ℝ)
    {B : ℝ} (hB : 0 ≤ B) (h : ∀ j : Fin 3, ‖L (EuclideanSpace.single j 1)‖ ≤ B) :
    ‖L‖ ≤ 3 * B := by
  apply L.opNorm_le_bound (by positivity)
  intro w
  have hw : ∑ j : Fin 3, w j • EuclideanSpace.single j (1 : ℝ) = w := by
    simpa only [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr] using
      (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr w
  have hcoord (j : Fin 3) : |w j| ≤ ‖w‖ := by
    rw [← Real.norm_eq_abs]
    exact PiLp.norm_apply_le w j
  conv_lhs => rw [← hw, _root_.map_sum]
  calc
    _ ≤ ∑ j : Fin 3, ‖L (w j • EuclideanSpace.single j 1)‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin 3, ‖w‖ * B := by
      apply Finset.sum_le_sum
      intro j _
      rw [map_smul, norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (hcoord j) (h j) (norm_nonneg _) (norm_nonneg _)
    _ = (3 * B) * ‖w‖ := by simp [Finset.sum_const, nsmul_eq_mul] <;> ring

private theorem norm_actual_observer_derivative_from_three_rows
    (L : SphereIntegration.R3 →L[ℝ] ℝ) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ j : Fin 3, ‖L (Pi.single j 1)‖ ≤ B) :
    ‖L‖ ≤ 3 * B := by
  apply L.opNorm_le_bound (by positivity)
  intro w
  have hw : ∑ j : Fin 3, w j • Pi.single j (1 : ℝ) = w := by
    ext j
    simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
  have hcoord (j : Fin 3) : |w j| ≤ ‖w‖ := by
    rw [← Real.norm_eq_abs]
    exact norm_le_pi_norm w j
  conv_lhs => rw [← hw, _root_.map_sum]
  calc
    _ ≤ ∑ j : Fin 3, ‖L (w j • Pi.single j 1)‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin 3, ‖w‖ * B := by
      apply Finset.sum_le_sum
      intro j _
      rw [map_smul, norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (hcoord j) (h j) (norm_nonneg _) (norm_nonneg _)
    _ = (3 * B) * ‖w‖ := by simp [Finset.sum_const, nsmul_eq_mul] <;> ring

/-- Quantitative derivative of the actual scalar in bounded original
coordinate windows, measured with the native B2838 value/first-jet bank. -/
theorem actual_observer_jet_direction_bounds
    (s : TargetSetup) (S : Set SphereIntegration.R3) (hS : IsCompact S)
    (hSub : S ⊆ complementCoordinateOpen s.x.representative (1 : Circle)) :
    ∃ D : ℝ, 0 ≤ D ∧
      ∀ (a : TargetCore s) (ε : ℝ), 0 < ε →
        ∀ q : Complement s.x.representative,
          complementCoordinates s.x.representative (1 : Circle) q ∈ S →
          ‖fderiv ℝ (readInObserver s.x.representative (1 : Circle) (regularizedNorm s a ε))
            (complementCoordinates s.x.representative (1 : Circle) q)‖ ≤ D * physicalFirstControl s a q := by
  classical
  let K := s.x.representative
  let z : Circle := 1
  let O := complementCoordinateOpen K z
  let C := (Subtype.val : O → SphereIntegration.R3) ⁻¹' S
  have hImage : (Subtype.val : O → SphereIntegration.R3) '' C = S := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact hx
    · intro hy
      exact ⟨⟨y,hSub hy⟩,hy,rfl⟩
  have hC : IsCompact C := Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr
    (by rw [hImage]; exact hS)
  let E := complementCoordinateDiffeomorph K z
  let Z := E.symm '' C
  have hZ : IsCompact Z := hC.image E.symm.continuous
  have hK : (s.degree : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt s.degree_pos
  have hf (j i : Fin 3) : ∃ B : ℝ, ∀ q ∈ Z,
      ‖coordinateFrameRead K s.degree z q (Pi.single j 1) i‖ ≤ B :=
    hZ.exists_bound_of_continuousOn
      ((coordinateFrameRead_smooth K s.degree hK z (Pi.single j 1) i).continuous.continuousOn)
  choose B hB using hf
  let M := ∑ j : Fin 3, ∑ i : Fin 3, max 0 (B j i)
  have hM : 0 ≤ M := by positivity
  have hCoef (j i : Fin 3) (q : Complement K) (hq : q ∈ Z) :
      |coordinateFrameRead K s.degree z q (Pi.single j 1) i| ≤ M := by
    rw [← Real.norm_eq_abs]
    apply (hB j i q hq).trans
    have h1 : max 0 (B j i) ≤ ∑ k : Fin 3, max 0 (B j k) :=
      Finset.single_le_sum (fun k _ => le_max_left _ _) (Finset.mem_univ i)
    have h2 : (∑ k : Fin 3, max 0 (B j k)) ≤ M :=
      Finset.single_le_sum (fun k _ => Finset.sum_nonneg (fun l _ => le_max_left _ _))
        (Finset.mem_univ j)
    exact (le_max_right _ _).trans (h1.trans h2)
  refine ⟨27*M,by positivity,?_⟩
  intro a ε hε q hq
  have hqZ : q ∈ Z := by
    refine ⟨E q,?_ ,E.symm_apply_apply q⟩
    change complementCoordinates K z q ∈ S
    exact hq
  let L := mvfderiv (𝓡 3) (regularizedNorm s a ε) q
  let P := physicalFirstControl s a q
  have hPJ : ‖firstJetRead s a q‖ ≤ P := (physicalFirstControl_rows s a q).2
  have hP : 0 ≤ P := (norm_nonneg _).trans hPJ
  have hr (i : Fin 3) : ‖L (targetConeFrame s q i)‖ ≤ 3*P := by
    rw [Real.norm_eq_abs]
    exact (actual_regularized_norm_first_jet_bound s a hε q i).trans
      (mul_le_mul_of_nonneg_left hPJ (by norm_num))
  have hOp := norm_actual_observer_derivative_from_three_rows
    (fderiv ℝ (readInObserver K z (regularizedNorm s a ε)) (complementCoordinates K z q))
    (B := 9*M*P) (by positivity) (fun j => by
      rw [fderiv_readInObserver_actual K z _ (regularizedNorm_smooth s a hε)]
      have he := congrArg (fun v => L v)
        (patchedConeFrame_expansion K hK z q (complementCoordinateFrame K z q (Pi.single j 1))).symm
      rw [he, _root_.map_sum]
      calc
        _ ≤ ∑ i : Fin 3, ‖L (coordinateFrameRead K s.degree z q
            (Pi.single j 1) i • targetConeFrame s q i)‖ := norm_sum_le _ _
        _ ≤ ∑ _i : Fin 3, M * (3 * P) := by
          apply Finset.sum_le_sum
          intro i _
          rw [map_smul, norm_smul, Real.norm_eq_abs]
          exact mul_le_mul (hCoef j i q hqZ) (hr i) (norm_nonneg _) hM
        _ = 9*M*P := by simp [Finset.sum_const, nsmul_eq_mul] <;> ring)
  exact hOp.trans_eq (by ring)


end KnotHolonomy.ProofExecution20261113.OriginalTargetCoreHasItsActualPhysicalL4

namespace KnotHolonomy.ProofExecution20261113.OriginalTargetCoreHasItsActualPhysicalL4

/-- The original chart transports its exact native volume; both comparison
constants are for the same fixed compact set in its true open image. -/
theorem actual_compact_observer_volume_sandwich
    (s : TargetSetup) (S : Set SphereIntegration.R3) (hS : IsCompact S)
    (hSub : S ⊆ complementCoordinateOpen s.x.representative (1 : Circle)) :
    let μ := patchedConeMeasure s.x.representative (s.degree : ℝ)
    let obs := complementCoordinates s.x.representative (1 : Circle)
    let ν := Measure.map obs μ
    let μE : Measure SphereIntegration.R3 := volume
    ∃ (c M : ℝ), 0 < c ∧ c ≤ M ∧
      ENNReal.ofReal c • μE.restrict S ≤ ν.restrict S ∧
      ν.restrict S ≤ ENNReal.ofReal M • μE.restrict S := by
  let K := s.x.representative
  let z : Circle := 1
  let O := complementCoordinateOpen K z
  let C := (Subtype.val : O → SphereIntegration.R3) ⁻¹' S
  let ρ := patchedConeCoordinateVolumeDensity K (s.degree : ℝ) z
  let μE : Measure SphereIntegration.R3 := volume
  have hn : (s.degree : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt s.degree_pos
  have hImage : (Subtype.val : O → SphereIntegration.R3) '' C = S := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact hx
    · intro hy
      exact ⟨⟨y,hSub hy⟩,hy,rfl⟩
  have hC : IsCompact C := Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr
    (by rw [hImage]; exact hS)
  obtain ⟨c,M,hc,hM,hρ⟩ := actual_coordinate_density_compact_bounds K s.degree hn z C hC
  have hOn (x : SphereIntegration.R3) (hx : x ∈ S) :
      ENNReal.ofReal c ≤ ρ x ∧ ρ x ≤ ENNReal.ofReal M :=
    hρ ⟨x,hSub hx⟩ hx
  have hlo : (fun _ : SphereIntegration.R3 => ENNReal.ofReal c) ≤ᵐ[μE.restrict S] ρ := by
    filter_upwards [ae_restrict_mem hS.measurableSet] with x hx
    exact (hOn x hx).1
  have hhi : ρ ≤ᵐ[μE.restrict S] (fun _ : SphereIntegration.R3 => ENNReal.ofReal M) := by
    filter_upwards [ae_restrict_mem hS.measurableSet] with x hx
    exact (hOn x hx).2
  dsimp only
  refine ⟨c,M,hc,hM,?_⟩
  rw [patchedConeMeasure_map_coordinates, MeasureTheory.restrict_withDensity hS.measurableSet]
  constructor
  · simpa only [MeasureTheory.withDensity_const] using MeasureTheory.withDensity_mono hlo
  · simpa only [MeasureTheory.withDensity_const] using MeasureTheory.withDensity_mono hhi

#print axioms actual_compact_observer_volume_sandwich

end KnotHolonomy.ProofExecution20261113.OriginalTargetCoreHasItsActualPhysicalL4

namespace KnotHolonomy.ProofExecution20261113.OriginalTargetCoreHasItsActualPhysicalL4

/-- The per-form bound is used solely for membership in L4. The quantitative
constant comes only from the common majorant and the fixed chart estimate. -/
theorem pass_regularized_L4_to_actual_read
    (s : TargetSetup) (C : ℝ≥0∞) (hC : C ≠ ⊤)
    (hreg : ∀ (a : TargetCore s) (ε : ℝ), 0 < ε →
      eLpNorm (regularizedNorm s a ε) 4
        (patchedConeMeasure s.x.representative (s.degree : ℝ)) ≤
        C * eLpNorm (physicalFirstControl s a) 2
          (patchedConeMeasure s.x.representative (s.degree : ℝ))) :
    ∀ a : TargetCore s,
      MemLp (physicalValueRead s a) 4
        (patchedConeMeasure s.x.representative (s.degree : ℝ)) ∧
      (eLpNorm (physicalValueRead s a) 4
        (patchedConeMeasure s.x.representative (s.degree : ℝ))).toReal ≤
        (4 * C.toReal) * ‖coreToBanach s.x.representative s.degree s.exponent
          s.degree_ne_zero (targetReference s.x) s.order a‖ := by
  intro a
  let K := s.x.representative
  let μ := patchedConeMeasure K (s.degree : ℝ)
  have hν : 0 < (s.degree : ℝ) := by exact_mod_cast s.degree_pos
  letI : IsFiniteMeasure μ := patchedConeMeasure_isFinite K hν
  let W := BoundaryOrbifoldSobolev.oneAsExtended K a.val
  have hcont : Continuous (physicalValueRead s a) :=
    smoothNativeField_coordinates_continuous K s.degree_ne_zero (1 : Circle) W
  obtain ⟨B,_,hB⟩ := regularCoverSmooth_global_bound K (Nat.ne_of_gt s.degree_pos)
    s.exponent (1 : Circle) W a.property.1
  have h4 : MemLp (physicalValueRead s a) 4 μ := MemLp.of_bound hcont.aestronglyMeasurable B
    (Filter.Eventually.of_forall hB)
  let r := fun p => ‖physicalValueRead s a p‖
  have hn : eLpNorm r 4 μ = eLpNorm (physicalValueRead s a) 4 μ :=
    eLpNorm_norm _ h4.aestronglyMeasurable
  have hcontrol := actual_physical_first_control_L2 s a
  let M := eLpNorm (physicalFirstControl s a) 2 μ
  have hMfin : M ≠ ⊤ := hcontrol.1.eLpNorm_ne_top
  let u : Complement K → ℝ := fun _ => 1
  have hu : MemLp u 4 μ := memLp_const 1
  let U := eLpNorm u 4 μ
  have hUfin : U ≠ ⊤ := hu.eLpNorm_ne_top
  have hReal (ε : ℝ) (hε : 0 < ε) : (eLpNorm r 4 μ).toReal ≤ C.toReal * M.toReal + ε * U.toReal := by
    let g := regularizedNorm s a ε
    have hgm : AEStronglyMeasurable g μ :=
      (regularizedNorm_smooth s a hε).continuous.aestronglyMeasurable
    have hd : ∀ᵐ p ∂μ, ‖r p - g p‖ ≤ ε * ‖u p‖ := Filter.Eventually.of_forall fun p => by
      have h := actual_regularized_norm_approximation s a hε p
      change ‖‖physicalValueRead s a p‖ - regularizedNorm s a ε p‖ ≤ ε * ‖(1 : ℝ)‖
      simpa only [Real.norm_eq_abs,abs_of_nonneg h.2.1,abs_one,mul_one] using h.2.2
    have hδ := eLpNorm_le_mul_eLpNorm_of_ae_le_mul (h4.norm.aestronglyMeasurable.sub hgm) hd
      (4 : ℝ≥0∞)
    have hadd := eLpNorm_add_le (f := g) (g := r-g) (μ := μ)
      (by norm_num : (1 : ℝ≥0∞) ≤ 4)
    have hEq : g + (r-g) = r := by ext p; simp [Pi.add_apply,Pi.sub_apply]
    rw [hEq] at hadd
    have H : eLpNorm r 4 μ ≤ C*M + ENNReal.ofReal ε * U :=
      hadd.trans (add_le_add (hreg a ε hε) hδ)
    have hl : C*M ≠ ⊤ := ENNReal.mul_ne_top hC hMfin
    have hr : ENNReal.ofReal ε * U ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hUfin
    have hr' := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hl,hr⟩) H
    simpa only [ENNReal.toReal_add hl hr, ENNReal.toReal_mul, ENNReal.toReal_ofReal hε.le] using hr'
  have hlimit : (eLpNorm r 4 μ).toReal ≤ C.toReal * M.toReal := by
    by_contra! hf
    let ε := ((eLpNorm r 4 μ).toReal - C.toReal * M.toReal) / (2 * (1 + U.toReal))
    have hε : 0 < ε := div_pos (sub_pos.mpr hf) (by positivity)
    have hU0 : 0 ≤ U.toReal := ENNReal.toReal_nonneg
    have hsmall : ε * U.toReal < (eLpNorm r 4 μ).toReal - C.toReal * M.toReal := by
      unfold ε
      rw [div_mul_eq_mul_div]
      apply (div_lt_iff₀ (by positivity : 0 < 2*(1+U.toReal))).mpr
      exact mul_lt_mul_of_pos_left (by linarith only [hU0]) (sub_pos.mpr hf)
    linarith [hReal ε hε]
  refine ⟨h4,?_⟩
  rw [← hn]
  exact hlimit.trans (by
    have hc := mul_le_mul_of_nonneg_left hcontrol.2 (show 0 ≤ C.toReal from ENNReal.toReal_nonneg)
    change C.toReal * M.toReal ≤ _ at hc
    convert hc using 1 <;> ring)

#print axioms pass_regularized_L4_to_actual_read

end KnotHolonomy.ProofExecution20261113.OriginalTargetCoreHasItsActualPhysicalL4

namespace KnotHolonomy.ProofExecution20261113.OriginalTargetCoreHasItsActualPhysicalL4

private theorem actual_observer_read_measurable
    (K : Representative) (c : Circle) (u : Complement K → ℝ) (hu : Measurable u) :
    Measurable (readInObserver K c u) := by
  classical
  let O := complementCoordinateOpen K c
  let inc : O → SphereIntegration.R3 := Subtype.val
  let v : O → ℝ := u ∘ (complementCoordinateDiffeomorph K c).symm
  have hv : Measurable v :=
    hu.comp (complementCoordinateDiffeomorph K c).symm.continuous.measurable
  have hm := (MeasurableEmbedding.subtype_coe O.isOpen.measurableSet).measurable_extend
    hv (measurable_const (a := (0 : ℝ)))
  have hEq : Function.extend inc v (fun _ => 0) = readInObserver K c u := by
    funext x
    by_cases hx : x ∈ O
    · let y : O := ⟨x,hx⟩
      exact (Subtype.val_injective.extend_apply v (fun _ => 0) y).trans
        (readInObserver_onSubtype K c u y).symm
    · rw [show readInObserver K c u x = 0 from dif_neg hx]
      apply Function.extend_apply'
      rintro ⟨y,hy⟩
      exact hx (hy ▸ y.property)
  rw [← hEq]
  change Measurable (Function.extend Subtype.val v (fun _ => 0))
  exact hm

/-- Exterior L4 on one actual fixed compact observer. The lower density is
used on the support, not on the whole unbounded coordinate image. -/
theorem actual_outer_physical_L4_regularized
    (s : TargetSetup) (r : ℝ) (hr : 0 < r) (hrt : r ≤ tubeRadius s.x.representative) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (a : TargetCore s) (ε : ℝ), 0 < ε →
      eLpNorm (regularizedNorm s a ε) 4
        ((patchedConeMeasure s.x.representative (s.degree : ℝ)).restrict
          (complementTubeBall s.x.representative r)ᶜ) ≤
        C * eLpNorm (physicalFirstControl s a) 2
          (patchedConeMeasure s.x.representative (s.degree : ℝ)) := by
  classical
  let K := s.x.representative
  let z : Circle := 1
  let μ := patchedConeMeasure K (s.degree : ℝ)
  let μE : Measure SphereIntegration.R3 := volume
  let E := complementCoordinateOpen K z
  let obs := complementCoordinates K z
  let ν := Measure.map obs μ
  let Y : Set (Complement K) := (complementTubeBall K r)ᶜ
  let Q := obs '' Y
  have hObs : Measurable obs := (complementCoordinates_contMDiff K z).continuous.measurable
  have hI : Function.Injective obs := fun p q hpq =>
    (complementCoordinateDiffeomorph K z).injective (Subtype.ext hpq)
  have hQ : IsCompact Q := (complementTubeBall_compl_isCompact K hr hrt).image
    (complementCoordinates_contMDiff K z).continuous
  have hSub : Q ⊆ E := by
    rintro x ⟨p,_,rfl⟩
    exact complementCoordinates_mem K z p
  obtain ⟨S,χ,hS,hSU,hχ,h1,h0,hb⟩ := actual_compact_chart_cutoff E Q hQ hSub
  have hQS : Q ⊆ S := by
    intro x hx
    by_contra hn
    exact zero_ne_one ((h0 x hn).symm.trans (h1 x hx))
  obtain ⟨D,hD,hDeriv⟩ := actual_observer_jet_direction_bounds s S hS hSU
  obtain ⟨c,M,hc,hcM,hl,hu⟩ := actual_compact_observer_volume_sandwich s S hS hSU
  have hLow : ENNReal.ofReal c • μE.restrict S ≤ ν :=
    hl.trans Measure.restrict_le_self
  have hHigh : ν.restrict Q ≤ ENNReal.ofReal M • μE.restrict Q := by
    have H := Measure.restrict_mono_measure hu Q
    simpa only [Measure.restrict_restrict hQ.measurableSet, Measure.restrict_smul,
      inter_eq_left.mpr hQS] using H
  obtain ⟨C,hC,hCapply⟩ := scalar_L4_in_local_window μE original_observer_is_three
    E S Q E.isOpen hS hSU hQ.measurableSet hQS χ
    (hχ.of_le (by simp)) h0 h1 (fun x => by
      have h := hb x
      exact abs_le.mpr ⟨by linarith [h.1],h.2⟩) D c M hD hc (hc.le.trans hcM) ν hLow hHigh
  refine ⟨C,hC,?_⟩
  intro a ε hε
  let f := regularizedNorm s a ε
  let M₀ := physicalFirstControl s a
  let u := readInObserver K z f
  let L := readInObserver K z M₀
  have hf : Measurable f := (regularizedNorm_smooth s a hε).continuous.measurable
  have hm : Measurable M₀ := physicalFirstControl_measurable s a
  have hu : Measurable u := actual_observer_read_measurable K z f hf
  have hL : Measurable L := actual_observer_read_measurable K z M₀ hm
  have hcont : ContDiffOn ℝ 1 u E :=
    (readInObserver_smoothOn K z f (regularizedNorm_smooth s a hε)).of_le (by simp)
  have hrow : ∀ᵐ x ∂μE.restrict S, |u x| ≤ |L x| ∧ ‖fderiv ℝ u x‖ ≤ D * |L x| := by
    filter_upwards [ae_restrict_mem hS.measurableSet] with x hx
    let y : E := ⟨x,hSU hx⟩
    let p := (complementCoordinateDiffeomorph K z).symm y
    have hp : obs p = x := by
      change ((complementCoordinateDiffeomorph K z) p).1 = _
      rw [Diffeomorph.apply_symm_apply]
    have h1' : u x = f p := readInObserver_onSubtype K z f y
    have h2' : L x = M₀ p := readInObserver_onSubtype K z M₀ y
    have hpos : 0 ≤ M₀ p := (norm_nonneg _).trans (physicalFirstControl_rows s a p).1
    rw [h1',h2',abs_of_nonneg hpos]
    have hobsS : obs p ∈ S := by rw [hp]; exact hx
    have hd := hDeriv a ε hε p hobsS
    change ‖fderiv ℝ u (obs p)‖ ≤ D * M₀ p at hd
    rw [hp] at hd
    exact ⟨(regularized_original_scalar_dominated s a hε p 0).1, hd⟩
  have hL4 := hCapply u L hu hL hcont hrow
  have hΩ : obs ⁻¹' Q = Y := by ext p; simp [Q,hI.mem_set_image]
  have hUeq : u ∘ obs = f := funext (readInObserver_chart K z f)
  have hMeq : L ∘ obs = M₀ := funext (readInObserver_chart K z M₀)
  rw [Measure.restrict_map hObs hQ.measurableSet,hΩ,
    eLpNorm_map_measure hu.aestronglyMeasurable hObs.aemeasurable,hUeq,
    eLpNorm_map_measure hL.aestronglyMeasurable hObs.aemeasurable,hMeq] at hL4
  exact hL4

#print axioms actual_outer_physical_L4_regularized

end KnotHolonomy.ProofExecution20261113.OriginalTargetCoreHasItsActualPhysicalL4

namespace KnotHolonomy.ProofExecution20261113.OriginalTargetCoreHasItsActualPhysicalL4

/-- The two localized estimates are combined on the same literal physical
measure. The open tube and its measurable complement partition the original
native carrier; there is no double counting of an axis or boundary chart. -/
private theorem actual_target_two_window_L4
    (s : TargetSetup) (r : ℝ) (hrt : r ≤ tubeRadius s.x.representative)
    (C₁ C₂ : ℝ≥0∞) (hC₁ : C₁ ≠ ⊤) (hC₂ : C₂ ≠ ⊤)
    (hInner : ∀ (a : TargetCore s) (ε : ℝ), 0 < ε →
      eLpNorm (regularizedNorm s a ε) 4
        ((patchedConeMeasure s.x.representative (s.degree : ℝ)).restrict
          (complementTubeBall s.x.representative r)) ≤
        C₁ * eLpNorm (physicalFirstControl s a) 2
          (patchedConeMeasure s.x.representative (s.degree : ℝ)))
    (hExterior : ∀ (a : TargetCore s) (ε : ℝ), 0 < ε →
      eLpNorm (regularizedNorm s a ε) 4
        ((patchedConeMeasure s.x.representative (s.degree : ℝ)).restrict
          (complementTubeBall s.x.representative r)ᶜ) ≤
        C₂ * eLpNorm (physicalFirstControl s a) 2
          (patchedConeMeasure s.x.representative (s.degree : ℝ))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a : TargetCore s,
      MemLp (physicalValueRead s a) 4
        (patchedConeMeasure s.x.representative (s.degree : ℝ)) ∧
      (eLpNorm (physicalValueRead s a) 4
        (patchedConeMeasure s.x.representative (s.degree : ℝ))).toReal ≤
        C * ‖coreToBanach s.x.representative s.degree s.exponent
          s.degree_ne_zero (targetReference s.x) s.order a‖ := by
  let K := s.x.representative
  let μ := patchedConeMeasure K (s.degree : ℝ)
  let Y := complementTubeBall K r
  have hY : MeasurableSet Y := (complementTubeBall_isOpen K hrt).measurableSet
  have hfin : C₁+C₂ ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hC₁,hC₂⟩
  refine ⟨4*(C₁+C₂).toReal, by positivity, ?_⟩
  apply pass_regularized_L4_to_actual_read s (C₁+C₂) hfin
  intro a ε hε
  let u := regularizedNorm s a ε
  let f := Y.indicator u
  let g := Yᶜ.indicator u
  have he : f+g = u := by
    classical
    funext q
    by_cases h : q ∈ Y <;> simp [f,g,Set.indicator_of_mem,Set.indicator_of_notMem,h]
  have hl := eLpNorm_add_le (f := f) (g := g) (μ := μ) (p := (4 : ℝ≥0∞)) (by norm_num)
  rw [he] at hl
  change eLpNorm u 4 μ ≤ eLpNorm (Y.indicator u) 4 μ + eLpNorm (Yᶜ.indicator u) 4 μ at hl
  rw [eLpNorm_indicator_eq_eLpNorm_restrict hY,eLpNorm_indicator_eq_eLpNorm_restrict hY.compl] at hl
  exact (hl.trans (add_le_add (hInner a ε hε) (hExterior a ε hε))).trans_eq (add_mul _ _ _).symm

end KnotHolonomy.ProofExecution20261113.OriginalTargetCoreHasItsActualPhysicalL4

namespace KnotHolonomy.ProofExecution20261113.OriginalTargetCoreHasItsActualPhysicalL4

/-- Exact p=2 and p=4 degree transport on the same original covered
connection; the two factors do not cancel because the exponents differ. -/
theorem actual_scalar_Lp_cover_degree
    (s : TargetSetup) (R : ℝ) (hR : R ≤ innerRadius s.x.representative)
    (u : Complement s.x.representative → ℝ) (hu : Measurable u)
    (p : ℝ≥0∞) (hp : p ≠ ⊤) :
    eLpNorm (u ∘ regularCoveredParam s.x.representative s.degree (chosenPoint s.x.representative))
      p (regularTubeSourceMeasure s.x.representative R) =
      (s.degree : ℝ≥0∞) ^ (1 / p).toReal *
        eLpNorm u p ((patchedConeMeasure s.x.representative (s.degree : ℝ)).restrict
          (complementTubeBall s.x.representative R)) := by
  let K := s.x.representative
  have h := regularCoveredParam_map K (Nat.ne_of_gt s.degree_pos) (chosenPoint K) hR
  rw [← eLpNorm_map_measure hu.aestronglyMeasurable
      (regularCoveredParam_measurable K s.degree (chosenPoint K)).aemeasurable,
    h, eLpNorm_smul_measure_of_ne_top hp u _ hu.aestronglyMeasurable]
  rfl

#print axioms actual_scalar_Lp_cover_degree

private theorem actual_arclength_region_inverse_reads_radius
    (K : Representative) (c : Circle) (R : ℝ) (y : Euclidean3)
    (hy : y ∈ tubeArclengthSpatialRegion K c R) :
    ‖((tubeArclengthSpatialChart K c).symm y).2‖ < R := by
  have hy' : arclengthSpatialCoordinates.symm y ∈
      (tubeArclengthChart K c).target ×ˢ Metric.ball (0 : E2) R := hy
  have hn := hy'.2
  simpa only [tubeArclengthSpatialChart_symm_apply, arclengthSpatialCoordinates_symm_apply,
    Metric.mem_ball, dist_zero_right] using hn

private theorem regularized_cover_scalar_smoothOn
    (K : Representative) (F : Source → ℝ)
    (hF : ContMDiffOn sourceModel 𝓘(ℝ) ∞ F {p : Source | ‖p.2‖ < innerRadius K})
    (hFpos : ∀ x, 0 ≤ F x) {ε : ℝ} (hε : 0 < ε) (c : Circle) :
    ContDiffOn ℝ 1
      ((fun x : Source => Real.sqrt (ε^2 + F x)-ε) ∘ (tubeArclengthSpatialChart K c).symm)
      (tubeArclengthSpatialRegion K c (innerRadius K)) := by
  let e := tubeArclengthSpatialChart K c
  let Y := {x : Source | ‖x.2‖ < innerRadius K}
  let U := tubeArclengthSpatialRegion K c (innerRadius K)
  have hY : IsOpen Y := isOpen_lt (continuous_norm.comp continuous_snd) continuous_const
  intro y hy
  have hyx : e.symm y ∈ Y :=
    actual_arclength_region_inverse_reads_radius K c (innerRadius K) y hy
  have hq : ContMDiffAt sourceModel 𝓘(ℝ) ∞ (fun x => ε^2 + F x) (e.symm y) :=
    contMDiffAt_const.add (hF.contMDiffAt (hY.mem_nhds hyx))
  have hpos : ε^2 + F (e.symm y) ≠ 0 :=
    (add_pos_of_pos_of_nonneg (pow_pos hε _) (hFpos _)).ne'
  have houter : ContDiffAt ℝ ∞ Real.sqrt (ε^2 + F (e.symm y)) := Real.contDiffAt_sqrt hpos
  have hsqrt := houter.comp_contMDiffAt (f := fun x : Source => ε^2 + F x)
    (g := Real.sqrt) (x := e.symm y) hq
  have hloc := hsqrt.sub (contMDiffAt_const (c := ε))
  have hC := hloc.comp y (tubeArclengthSpatialChart_symm_contMDiff K c).contMDiffAt
  exact (hC.contDiffAt.of_le (by simp)).contDiffWithinAt

theorem actual_arclength_L4_local_window_bound
    (s : TargetSetup) (r : ℝ) (hrR : r < innerRadius s.x.representative)
    (c : Circle) (C : Set Circle) (hC : IsCompact C) (hCs : C ⊆ tubeLongitudeArc c) :
    ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∀ (a : TargetCore s) (ε : ℝ), 0 < ε →
      eLpNorm ((regularizedNorm s a ε) ∘ regularCoveredParam s.x.representative s.degree
        (chosenPoint s.x.representative)) 4
        ((regularTubeSourceMeasure s.x.representative r).restrict {x : Source | x.1 ∈ C}) ≤
        A * eLpNorm (physicalFirstControl s a) 2 (patchedConeMeasure s.x.representative (s.degree : ℝ)) := by
  classical
  let K := s.x.representative
  let R := innerRadius K
  let μ := patchedConeMeasure K (s.degree : ℝ)
  let e := tubeArclengthSpatialChart K c
  let U := tubeArclengthSpatialRegion K c R
  let U₀ := tubeArclengthSpatialRegion K c r
  let ν : Measure Euclidean3 := volume.restrict U
  let ν₀ : Measure Euclidean3 := volume.restrict U₀
  let Ω : Set Source := {x : Source | x.1 ∈ C}
  let Arc : Set Source := {x : Source | x.1 ∈ tubeLongitudeArc c}
  let Q := e '' (C ×ˢ Metric.closedBall (0 : E2) r)
  let Φ := regularCoveredParam K s.degree (chosenPoint K)
  have hR : R ≤ innerRadius K := le_rfl
  have hArc : Ω ⊆ Arc := fun x hx => hCs hx
  have hΩ : MeasurableSet Ω := (continuous_fst.measurable) hC.measurableSet
  have hQ := actual_arclength_window_compact_image K c C hC hCs r R hrR
  obtain ⟨S,χ,hS,hSU,hχ,h1,h0,h01⟩ := actual_fixed_finiteD_chart_cutoff
    ⟨U,tubeArclengthSpatialRegion_isOpen K c R⟩ Q hQ.1 hQ.2
  have hQS : Q ⊆ S := by
    intro x hx
    by_contra h
    exact zero_ne_one ((h0 x h).symm.trans (h1 x hx))
  have hLo : ENNReal.ofReal (1 : ℝ) • (volume : Measure Euclidean3).restrict S ≤ ν := by
    simp only [ENNReal.ofReal_one,one_smul]
    exact Measure.restrict_mono hSU le_rfl
  have hHi : ν.restrict Q ≤ ENNReal.ofReal (1 : ℝ) • (volume : Measure Euclidean3).restrict Q := by
    simp only [ENNReal.ofReal_one,one_smul]
    exact Measure.restrict_mono_measure Measure.restrict_le_self _
  obtain ⟨A,hA,hApp⟩ := scalar_L4_in_local_window (volume : Measure Euclidean3)
    euclidean_arclength_is_three U S Q (tubeArclengthSpatialRegion_isOpen K c R)
    hS hSU hQ.1.measurableSet hQS χ (hχ.of_le (by simp)) h0 h1
    (fun x => abs_le.mpr ⟨by linarith [(h01 x).1],(h01 x).2⟩)
    27 1 1 (by norm_num) zero_lt_one zero_le_one ν hLo hHi
  let n₂ := (s.degree : ℝ≥0∞) ^ (1/(2 : ℝ≥0∞)).toReal
  have hfin : n₂ ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) (by simp [n₂])
  refine ⟨A*n₂,ENNReal.mul_ne_top hA hfin,?_⟩
  intro a ε hε
  obtain ⟨F,hFm,hF,hFpos,hEq,hActualDeriv⟩ := actual_filled_native_norm_has_its_arclength_derivative_bound s a
  let f := regularizedNorm s a ε
  let g := fun x : Source => Real.sqrt (ε^2+F x)-ε
  let m := physicalFirstControl s a
  let u := g ∘ e.symm
  let L := m ∘ Φ ∘ e.symm
  have hu : Measurable u := ((measurable_const.add hFm).sqrt.sub measurable_const).comp
    (tubeArclengthSpatialChart_symm_contMDiff K c).continuous.measurable
  have hm : Measurable m := physicalFirstControl_measurable s a
  have hL : Measurable L := (hm.comp (regularCoveredParam_measurable K s.degree _)).comp
    (tubeArclengthSpatialChart_symm_contMDiff K c).continuous.measurable
  have hder := regularized_cover_scalar_smoothOn K F hF hFpos hε c
  have hMP := tubeArclengthSpatialChart_measurePreserving K c R
  have hMP₀ := tubeArclengthSpatialChart_measurePreserving K c r
  have hsrc : ∀ᵐ y ∂ν, e.symm y ∈ (nativeTubeSourceOpen K : Set Source) := by
    apply ae_of_ae_map hMP.aemeasurable
    rw [hMP.map_eq]
    exact (regularSourceMeasure_ae_mem K hR).filter_mono (ae_mono Measure.restrict_le_self)
  have hSsrc : ∀ᵐ y ∂(volume : Measure Euclidean3).restrict S,
      e.symm y ∈ (nativeTubeSourceOpen K : Set Source) :=
    hsrc.filter_mono (ae_mono (Measure.restrict_mono hSU le_rfl))
  have hrows : ∀ᵐ y ∂(volume : Measure Euclidean3).restrict S, |u y| ≤ |L y| ∧
      ‖fderiv ℝ u y‖ ≤ 27 * |L y| := by
    filter_upwards [hSsrc,ae_restrict_mem hS.measurableSet] with y hyS hy
    let x : nativeTubeSourceOpen K := ⟨e.symm y,hyS⟩
    have hx : ‖x.1.2‖ < R :=
      actual_arclength_region_inverse_reads_radius K c R y (hSU hy)
    let p := nativeTubeCoveredParam K s.degree x
    have huf : u y = f p := congrArg (fun t : ℝ => Real.sqrt (ε^2+t)-ε) (hEq x hx)
    have hLm : L y = m p := congrArg m (regularCoveredParam_apply K s.degree (chosenPoint K) x)
    have hp : 0 ≤ m p := (norm_nonneg _).trans (physicalFirstControl_rows s a p).1
    rw [huf,hLm,abs_of_nonneg hp]
    refine ⟨(regularized_original_scalar_dominated s a hε p 0).1,?_⟩
    have hD := norm_chart_derivative_from_three_rows (fderiv ℝ u y) (B := 9 * m p)
      (by positivity) (fun j => by
        rw [Real.norm_eq_abs]
        exact (hActualDeriv c ε hε y x rfl hx j).trans
          (mul_le_mul_of_nonneg_left (physicalFirstControl_rows s a p).2 (by norm_num)))
    convert hD using 1 <;> ring
  have hbound := hApp u L hu hL hder hrows
  have hLpull : eLpNorm L 2 ν ≤ n₂ * eLpNorm m 2 μ := by
    calc
      _ = eLpNorm (m ∘ Φ) 2 ((regularTubeSourceMeasure K R).restrict Arc) :=
        eLpNorm_comp_measurePreserving (hm.comp (regularCoveredParam_measurable K s.degree _)).aestronglyMeasurable hMP
      _ ≤ eLpNorm (m ∘ Φ) 2 (regularTubeSourceMeasure K R) :=
        eLpNorm_mono_measure _ Measure.restrict_le_self
      _ = n₂ * eLpNorm m 2 (μ.restrict (complementTubeBall K R)) :=
        actual_scalar_Lp_cover_degree s R hR m hm 2 (by norm_num)
      _ ≤ _ := mul_le_mul_right (eLpNorm_mono_measure _ Measure.restrict_le_self) _
  let Z := e.symm ⁻¹' Ω
  have hres := hMP₀.restrict_preimage hΩ
  have heq : ((regularTubeSourceMeasure K r).restrict Arc).restrict Ω =
      (regularTubeSourceMeasure K r).restrict Ω := by
    rw [Measure.restrict_restrict hΩ, inter_eq_left.mpr hArc]
  rw [heq] at hres
  have hMmap : Measurable (f ∘ Φ) :=
    (regularizedNorm_smooth s a hε).continuous.measurable.comp (regularCoveredParam_measurable K s.degree _)
  have hRead : eLpNorm (f ∘ Φ) 4 ((regularTubeSourceMeasure K r).restrict Ω) =
      eLpNorm ((f ∘ Φ) ∘ e.symm) 4 (ν₀.restrict Z) :=
    (eLpNorm_comp_measurePreserving hMmap.aestronglyMeasurable hres).symm
  have hNu : ν₀ ≤ ν := Measure.restrict_mono_set _ (fun y hy =>
    ⟨hy.1, Metric.ball_subset_ball hrR.le hy.2⟩)
  have hzq : U₀ ∩ Z ⊆ Q := by
    rintro y ⟨hy,hyC⟩
    let x := e.symm y
    have ht : y ∈ e.target := by
      rw [tubeArclengthSpatialChart_target]
      exact hy.1
    have hx : ‖x.2‖ < r := actual_arclength_region_inverse_reads_radius K c r y hy
    have hb : x.2 ∈ Metric.closedBall (0 : E2) r := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hx.le
    exact ⟨x,⟨hyC,hb⟩,e.right_inv ht⟩
  have hNZ : ν₀.restrict Z ≤ ν.restrict Q := by
    have hZ : MeasurableSet Z := hΩ.preimage
      (tubeArclengthSpatialChart_symm_contMDiff K c).continuous.measurable
    rw [Measure.restrict_restrict hZ, Measure.restrict_restrict hQ.1.measurableSet]
    change (volume : Measure Euclidean3).restrict (Z ∩ U₀) ≤ volume.restrict (Q ∩ U)
    refine Measure.restrict_mono_set _ ?_
    intro y hy
    have hz : y ∈ Z := hy.1
    have hR0 : y ∈ U₀ := hy.2
    exact ⟨hzq ⟨hR0,hz⟩, ⟨hR0.1,Metric.ball_subset_ball hrR.le hR0.2⟩⟩
  have hEqAe : (f ∘ Φ) ∘ e.symm =ᵐ[ν₀.restrict Z] u := by
    have ha : ∀ᵐ y ∂ν₀.restrict Z, e.symm y ∈ (nativeTubeSourceOpen K : Set Source) :=
      hsrc.filter_mono (ae_mono (Measure.restrict_le_self.trans hNu))
    have hb : ∀ᵐ y ∂ν₀.restrict Z, y ∈ U₀ :=
      (ae_restrict_mem (tubeArclengthSpatialRegion_isOpen K c r).measurableSet).filter_mono
        (ae_mono Measure.restrict_le_self)
    filter_upwards [ha,hb] with y hy hyR
    let x : nativeTubeSourceOpen K := ⟨e.symm y,hy⟩
    have hx : ‖x.1.2‖ < R :=
      (actual_arclength_region_inverse_reads_radius K c r y hyR).trans hrR
    change f (regularCoveredParam K s.degree (chosenPoint K) (x : Source)) = g (x : Source)
    rw [regularCoveredParam_apply K s.degree (chosenPoint K) x]
    exact (congrArg (fun t : ℝ => Real.sqrt (ε^2+t)-ε) (hEq x hx)).symm
  rw [hRead,eLpNorm_congr_ae hEqAe]
  exact (eLpNorm_mono_measure u hNZ).trans (hbound.trans
    ((mul_le_mul_right hLpull _).trans_eq (mul_assoc _ _ _).symm))

#print axioms actual_arclength_L4_local_window_bound

end KnotHolonomy.ProofExecution20261113.OriginalTargetCoreHasItsActualPhysicalL4

namespace KnotHolonomy.ProofExecution20261113.OriginalTargetCoreHasItsActualPhysicalL4

private theorem eLpNorm_on_finite_cover
    {Y ι : Type} [MeasurableSpace Y] [Fintype ι] {μ : Measure Y}
    (C : ι → Set Y) (hM : ∀ i, MeasurableSet (C i))
    (hCover : ∀ x, ∃ i, x ∈ C i)
    (u : Y → ℝ) (hu : AEStronglyMeasurable u μ) (p : ℝ≥0∞) (hp : 1 ≤ p) :
    eLpNorm u p μ ≤ ∑ i, eLpNorm u p (μ.restrict (C i)) := by
  classical
  let z (i : ι) : Y → ℝ := (C i).indicator (fun x => |u x|)
  have h0 (i : ι) (x : Y) : 0 ≤ z i x := by
    by_cases h : x ∈ C i <;> simp [z,h,abs_nonneg]
  have hZ : ∀ x, ‖u x‖ ≤ (1 : ℝ) * ‖(∑ i, z i) x‖ := by
    intro x
    obtain ⟨i,hi⟩ := hCover x
    rw [one_mul,Finset.sum_apply,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg (Finset.sum_nonneg (fun j _ => h0 j x))]
    have hs := Finset.single_le_sum (f := fun i => z i x)
      (fun j _ => h0 j x) (Finset.mem_univ i)
    simpa only [z,Set.indicator_of_mem hi] using hs
  have hb := eLpNorm_le_mul_eLpNorm_of_ae_le_mul hu (Filter.Eventually.of_forall hZ) p
  rw [ENNReal.ofReal_one,one_mul] at hb
  refine hb.trans ((eLpNorm_sum_le (s := Finset.univ) (f := z) hp).trans_eq ?_)
  apply Finset.sum_congr rfl
  intro i _
  change eLpNorm ((C i).indicator (fun x => |u x|)) p μ =
    eLpNorm u p (μ.restrict (C i))
  rw [eLpNorm_indicator_eq_eLpNorm_restrict (hM i)]
  have hr : AEStronglyMeasurable u (μ.restrict (C i)) := hu.restrict
  simpa only [Real.norm_eq_abs] using eLpNorm_norm u hr

theorem actual_inner_physical_L4_regularized
    (s : TargetSetup) (r : ℝ) (hrR : r < innerRadius s.x.representative) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (a : TargetCore s) (ε : ℝ), 0 < ε →
      eLpNorm (regularizedNorm s a ε) 4
        ((patchedConeMeasure s.x.representative (s.degree : ℝ)).restrict
          (complementTubeBall s.x.representative r)) ≤
        C * eLpNorm (physicalFirstControl s a) 2
          (patchedConeMeasure s.x.representative (s.degree : ℝ)) := by
  classical
  let K := s.x.representative
  let μ := patchedConeMeasure K (s.degree : ℝ)
  let ν := regularTubeSourceMeasure K r
  let Φ := regularCoveredParam K s.degree (chosenPoint K)
  obtain ⟨T,C,hC,hTC⟩ := actual_compact_longitude_windows
  have H (i : {c // c ∈ T}) := actual_arclength_L4_local_window_bound s r hrR i.val (C i.val)
    (hC i.val).1 (hC i.val).2
  choose A hA hBound using H
  let B := ∑ i : {c // c ∈ T}, A i
  have hB : B ≠ ⊤ := ENNReal.sum_ne_top.mpr (fun i _ => hA i)
  let n₄ := (s.degree : ℝ≥0∞) ^ (1/(4 : ℝ≥0∞)).toReal
  have hd : (0 : ℝ≥0∞) < s.degree := by exact_mod_cast s.degree_pos
  have hNo : n₄ ≠ 0 := (ENNReal.rpow_pos_of_nonneg hd (by positivity)).ne'
  have hNf : n₄ ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) (by simp)
  refine ⟨n₄⁻¹*B, ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hNo) hB,?_⟩
  intro a ε hε
  let ψ := regularizedNorm s a ε
  let u := ψ ∘ Φ
  have hψ : Measurable ψ := (regularizedNorm_smooth s a hε).continuous.measurable
  let W (i : {c // c ∈ T}) : Set Source := {x | x.1 ∈ C i.val}
  have hW (i : {c // c ∈ T}) : MeasurableSet (W i) :=
    continuous_fst.measurable (hC i.val).1.measurableSet
  have hAll : ∀ x, ∃ i, x ∈ W i := by
    intro x
    obtain ⟨c,hc,hx⟩ := hTC x.1
    exact ⟨⟨c,hc⟩,hx⟩
  have hU : Measurable u := hψ.comp (regularCoveredParam_measurable K s.degree _)
  have hh := eLpNorm_on_finite_cover (μ := ν) W hW hAll u hU.aestronglyMeasurable (4 : ℝ≥0∞) (by norm_num)
  let M := eLpNorm (physicalFirstControl s a) 2 μ
  have hh' : eLpNorm u 4 ν ≤ B * M := by
    refine hh.trans ?_
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum (fun i _ => hBound i a ε hε)
  let L := eLpNorm ψ 4 (μ.restrict (complementTubeBall K r))
  have hDegree : eLpNorm u 4 ν = n₄*L :=
    actual_scalar_Lp_cover_degree s r hrR.le ψ hψ 4 (by norm_num)
  rw [hDegree] at hh'
  change L ≤ (n₄⁻¹*B)*M
  calc
    L = n₄⁻¹ * (n₄*L) := by rw [← mul_assoc,ENNReal.inv_mul_cancel hNo hNf,one_mul]
    _ ≤ n₄⁻¹ * (B*M) := mul_le_mul_right hh' _
    _ = _ := (mul_assoc _ _ _).symm

#print axioms actual_inner_physical_L4_regularized

/-- Original target physical Sobolev inequality. The constant is chosen at
the level of the original target setup, before every regular-cover core. -/
theorem the_original_target_core_has_its_actual_physical_L4 (s : TargetSetup) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a : TargetCore s,
      MemLp (physicalValueRead s a) 4
        (patchedConeMeasure s.x.representative (s.degree : ℝ)) ∧
      (eLpNorm (physicalValueRead s a) 4
        (patchedConeMeasure s.x.representative (s.degree : ℝ))).toReal ≤
        C * ‖coreToBanach s.x.representative s.degree s.exponent s.degree_ne_zero
          (targetReference s.x) s.order a‖ := by
  let K := s.x.representative
  let r := innerRadius K / 2
  have hInner : 0 < innerRadius K := innerRadius_pos K
  have hr : 0 < r := by positivity
  have hrR : r < innerRadius K := by dsimp [r]; linarith
  have hrt : r ≤ tubeRadius K := hrR.le.trans
    ((innerRadius_lt_outerRadius K).trans (outerRadius_lt_tubeRadius K)).le
  obtain ⟨C₁,hC₁,hf⟩ := actual_inner_physical_L4_regularized s r hrR
  obtain ⟨C₂,hC₂,hg⟩ := actual_outer_physical_L4_regularized s r hr hrt
  exact actual_target_two_window_L4 s r hrt C₁ C₂ hC₁ hC₂ hf hg

end KnotHolonomy.ProofExecution20261113.OriginalTargetCoreHasItsActualPhysicalL4

namespace KnotHolonomy.ProofExecution20261113.OriginalTargetCoreHasItsActualPhysicalL4

-- The existing source-independent B2861 original geometric literal.
open KnotHolonomy.Dots.Development.SingularAnalysis in
example : ∀ (s : TargetSetup), ∃ C : ℝ, 0 ≤ C ∧
  ∀ (a : Core s.x.representative s.degree s.exponent s.degree_ne_zero (targetReference s.x) s.order),
    let v := FixedCone.fieldCoordinates s.x.representative (s.degree : ℝ) (1 : Circle)
      (FixedCone.smoothNativeField s.x.representative (BoundaryOrbifoldSobolev.oneAsExtended s.x.representative a.val))
    let μ := patchedConeMeasure s.x.representative (s.degree : ℝ)
    MemLp v 4 μ ∧ (eLpNorm v 4 μ).toReal ≤ C *
      ‖coreToBanach s.x.representative s.degree s.exponent s.degree_ne_zero (targetReference s.x) s.order a‖ :=
  the_original_target_core_has_its_actual_physical_L4

#print axioms the_original_target_core_has_its_actual_physical_L4

end KnotHolonomy.ProofExecution20261113.OriginalTargetCoreHasItsActualPhysicalL4
