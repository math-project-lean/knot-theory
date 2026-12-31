import KnotHolonomy.ProofExecution20261113.OriginalBoundaryDenseCatalogueHasItsActualDominatingWeightedSeries
import KnotHolonomy.ProofExecution20261113.OriginalTargetPerturbedFunctionalHasItsActualBanachSmoothness
import KnotHolonomy.ProofExecution20261113.OriginalBoundaryCompactAtomsHaveTheirNativeSobolevCoefficientTrace
import KnotHolonomy.ProofExecution20261113.OriginalBoundarySobolevHasItsActualBanachModel

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 550000

open Set Function
open scoped Topology ContDiff BigOperators
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.FullContracts20261013
open FloerPerturbations FloerGeometricContracts
open KnotHolonomy.ProofExecution20261113.OriginalBoundaryDenseCatalogueHasItsActualDominatingWeightedSeries
open KnotHolonomy.ProofExecution20261113.OriginalBoundaryCompactTestsHaveTheirActualFirstPhysicalVariation
open KnotHolonomy.ProofExecution20261113.OriginalBoundaryCompactAtomsHaveTheirNativeSobolevCoefficientTrace (nativeLinearVariation)
open KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyAtomHasItsActualPhysicalMixedL2Hessian (actualPhysicalTestL2)
open KnotHolonomy.FullContracts20261013.CobordismPerturbations (testNormSquare)

namespace KnotHolonomy.ProofExecution20261113.OriginalDenseBoundaryCatalogueRealizesItsNativeAffinePerturbedFunctional

abbrev NativeCore (s : TargetSetup) :=
  Core s.x.representative s.degree s.exponent s.degree_ne_zero (targetReference s.x) s.order

abbrev NativeCoreCompletion (s : TargetSetup) :=
  Configuration s.x.representative s.degree s.exponent s.degree_ne_zero (targetReference s.x) s.order

abbrev nativeJ (s : TargetSetup) :=
  coreToBanach s.x.representative s.degree s.exponent s.degree_ne_zero (targetReference s.x) s.order

abbrev nativeJB (s : TargetSetup) :=
  completionToBanach s.x.representative s.degree s.exponent s.degree_ne_zero (targetReference s.x) s.order

abbrev NativeCS (s : TargetSetup) :=
  ChernSimonsRealizationGoal s.x.representative s.degree s.exponent s.degree_ne_zero (targetReference s.x) s.order

abbrev NativeExtension (s : TargetSetup) (Q : WeightedFamily s.x.representative) :=
  BanachPerturbationExtensionGoal s.x.representative s.degree s.exponent s.degree_ne_zero
    (targetReference s.x) s.order Q

abbrev NativeCompletionExtension (s : TargetSetup) (Q : WeightedFamily s.x.representative) :=
  SobolevExtensionGoal s.x.representative s.degree s.exponent s.degree_ne_zero (targetReference s.x) s.order Q

abbrev nativeCSValue (s : TargetSetup) (hc : NativeCS s) : s.BanachSpace → ℝ :=
  chernSimonsValue s.x.representative s.degree s.exponent s.degree_ne_zero (targetReference s.x) s.order hc

abbrev nativeU (s : TargetSetup) (Q : WeightedFamily s.x.representative)
    (hB : NativeExtension s Q) (q : Perturbation) : s.BanachSpace → ℝ :=
  banachPerturbationValue s.x.representative s.degree s.exponent s.degree_ne_zero
    (targetReference s.x) s.order Q hB q

abbrev nativeF (s : TargetSetup) (Q : WeightedFamily s.x.representative)
    (hB : NativeExtension s Q) (hc : NativeCS s) (q : Perturbation) : s.BanachSpace → ℝ :=
  perturbedFunctional s.x.representative s.degree s.exponent s.degree_ne_zero
    (targetReference s.x) s.order Q hB hc q

/-- The four exact original series clauses and the actual compact-support physical
first derivative and finite secant of the same weighted family. -/
def OriginalCompactSeriesAt {K : Representative} (ν : ℕ) (Q : WeightedFamily K) : Prop :=
  CylinderDensityGoal Q ∧ ActualOriginalCompactFirstBudget ν Q ∧
  ActualOriginalWeightedSeriesFirstFour Q ∧
  (∀ (p : Perturbation) (A : SmoothConnection K), Summable (fun i => |seriesTerm Q p A i|)) ∧
  (∀ (p : Perturbation) (A H : SmoothConnection K), HasCompactSupport (testNormSquare ν H) →
    ∀ t : ℝ, HasDerivAt (fun u : ℝ => seriesValue Q p (affineLine A H u))
       (originalSignedCompactFirstRate Q p A H t) t ∧
      Summable (fun i : ℕ => |coefficient Q p i *
        deriv (fun u : ℝ => intrinsicValue (Q.generator i) (affineLine A H u)) t|) ∧
      (∑' i : ℕ, |coefficient Q p i *
        deriv (fun u : ℝ => intrinsicValue (Q.generator i) (affineLine A H u)) t|) ≤
        actualPhysicalTestL2 ν H * ‖p‖) ∧
  ∀ (p : Perturbation) (A H : SmoothConnection K), HasCompactSupport (testNormSquare ν H) →
    ∀ u v : ℝ, |seriesValue Q p (affineLine A H v) - seriesValue Q p (affineLine A H u)| ≤
      ‖p‖ * actualPhysicalTestL2 ν H * |v-u|

/-- The actual finite-dimensional jet-coordinate affine direction, not a projection
of arbitrary smooth directions onto the Sobolev carrier. -/
def nativeAffineLinear (s : TargetSetup) (m : ℕ) (V : Fin m → NativeCore s) :
    (Fin m → ℝ) →L[ℝ] s.BanachSpace :=
  ∑ i : Fin m, (ContinuousLinearMap.proj i : (Fin m → ℝ) →L[ℝ] ℝ).smulRight (nativeJ s (V i))

theorem nativeAffineLinear_apply (s : TargetSetup) (m : ℕ) (V : Fin m → NativeCore s)
    (c : Fin m → ℝ) :
    nativeAffineLinear s m V c = ∑ i : Fin m, c i • nativeJ s (V i) := by
  simp only [nativeAffineLinear, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply]

def nativeAffineJet (s : TargetSetup) (a : NativeCore s) (m : ℕ)
    (V : Fin m → NativeCore s) (c : Fin m → ℝ) : s.BanachSpace :=
  nativeJ s a + nativeAffineLinear s m V c

def nativeAffineOriginalConnection (s : TargetSetup) (a : NativeCore s) (m : ℕ)
    (V : Fin m → NativeCore s) (c : Fin m → ℝ) : SmoothConnection s.x.representative :=
  affineConnection (coreConnection (targetReference s.x) a.val)
    (fun i => nativeLinearVariation (V i).val) c

def nativeOriginalLine (s : TargetSetup) (a b : NativeCore s) (t : ℝ) :
    SmoothConnection s.x.representative :=
  affineLine (coreConnection (targetReference s.x) a.val) (nativeLinearVariation b.val) t

def nativeOriginalCompactRate (s : TargetSetup) (Q : WeightedFamily s.x.representative)
    (q : Perturbation) (a b : NativeCore s) (t : ℝ) : ℝ :=
  originalSignedCompactFirstRate Q q (coreConnection (targetReference s.x) a.val)
    (nativeLinearVariation b.val) t

def NativeAffineSeriesRead (s : TargetSetup) (Q : WeightedFamily s.x.representative)
    (hB : NativeExtension s Q) (hc : NativeCS s) (q : Perturbation) : Prop :=
  ∀ (a : NativeCore s) (m : ℕ) (V : Fin m → NativeCore s),
    let J := nativeAffineJet s a m V
    let L := nativeAffineLinear s m V
    let A := nativeAffineOriginalConnection s a m V
    let U := nativeU s Q hB q
    let F := nativeF s Q hB hc q
    let cs := nativeCSValue s hc
    ContDiff ℝ ∞ (fun c => seriesValue Q q (A c)) ∧
    (∀ c, HasFDerivAt (fun d => seriesValue Q q (A d)) ((fderiv ℝ U (J c)).comp L) c) ∧
    (∀ c, HasFDerivAt (F ∘ J)
      ((fderiv ℝ cs (J c) + (2 : ℝ) • fderiv ℝ U (J c)).comp L) c) ∧
    ∀ c, ∃ w : NativeCore s,
      w.val = a.val + ∑ i, c i • (V i).val ∧
      nativeJ s w = J c ∧
      coreConnection (targetReference s.x) w.val = A c ∧
      U (J c) = seriesValue Q q (A c) ∧
      F (J c) = coreChernSimons s.x.representative s.degree s.exponent s.degree_ne_zero
          (targetReference s.x) s.order w + 2 * seriesValue Q q (A c)

def NativeCompactLineRead (s : TargetSetup) (Q : WeightedFamily s.x.representative)
    (hB : NativeExtension s Q) (hc : NativeCS s) (q : Perturbation) : Prop :=
  ∀ (a b : NativeCore s), HasCompactSupport (testNormSquare s.degree (nativeLinearVariation b.val)) →
    ∀ t : ℝ,
      let x := nativeJ s a + t • nativeJ s b
      let U := nativeU s Q hB q
      let F := nativeF s Q hB hc q
      let cs := nativeCSValue s hc
      fderiv ℝ U x (nativeJ s b) = nativeOriginalCompactRate s Q q a b t ∧
      HasDerivAt (fun u : ℝ => seriesValue Q q (nativeOriginalLine s a b u))
        (fderiv ℝ U x (nativeJ s b)) t ∧
      HasDerivAt (fun u : ℝ => F (nativeJ s a + u • nativeJ s b))
        (fderiv ℝ cs x (nativeJ s b) + 2 * nativeOriginalCompactRate s Q q a b t) t

def NativeSameFamilyClaims (s : TargetSetup) (P Q : WeightedFamily s.x.representative)
    (T : Perturbation →L[ℝ] Perturbation) (hS : NativeCompletionExtension s Q)
    (hB : NativeExtension s Q) (hc : NativeCS s) : Prop :=
  Q.generator = P.generator ∧ (∀ i : ℕ, P.weight i ≤ Q.weight i) ∧
  (∀ q : Perturbation, ‖T q‖ ≤ ‖q‖ ∧ ∀ i : ℕ, coefficient P (T q) i = coefficient Q q i) ∧
  OriginalCompactSeriesAt s.degree Q ∧
  FunctionalSmoothnessGoal s.x.representative s.degree s.exponent s.degree_ne_zero
    (targetReference s.x) s.order Q hB hc ∧
  ∀ q : Perturbation,
    let U := nativeU s Q hB q
    let F := nativeF s Q hB hc q
    let cs := nativeCSValue s hc
    (∀ x : s.BanachSpace, HasFDerivAt F (fderiv ℝ cs x + (2 : ℝ) • fderiv ℝ U x) x) ∧
    (∀ a : NativeCore s, F (nativeJ s a) =
      coreChernSimons s.x.representative s.degree s.exponent s.degree_ne_zero
        (targetReference s.x) s.order a +
        2 * seriesValue P (T q) (coreConnection (targetReference s.x) a.val)) ∧
    (∀ y : NativeCoreCompletion s, F (nativeJB s y) =
      cs (nativeJB s y) + 2 * realizedValue s.x.representative s.degree s.exponent
        s.degree_ne_zero (targetReference s.x) s.order Q hS q y) ∧
    NativeAffineSeriesRead s Q hB hc q ∧ NativeCompactLineRead s Q hB hc q

theorem OriginalTargetPositiveDegree (s : TargetSetup) : 0 < (s.degree : ℝ) := by
  exact_mod_cast s.degree_pos

private theorem nativeAffineJet_hasFDerivAt (s : TargetSetup) (a : NativeCore s) (m : ℕ)
    (V : Fin m → NativeCore s) (c : Fin m → ℝ) :
    HasFDerivAt (nativeAffineJet s a m V) (nativeAffineLinear s m V) c :=
  (nativeAffineLinear s m V).hasFDerivAt.const_add (nativeJ s a)

private theorem nativeLineJet_hasDerivAt (s : TargetSetup) (a b : NativeCore s) (t : ℝ) :
    HasDerivAt (fun u : ℝ => nativeJ s a + u • nativeJ s b) (nativeJ s b) t := by
  let L : ℝ →L[ℝ] s.BanachSpace := (ContinuousLinearMap.id ℝ ℝ).smulRight (nativeJ s b)
  have h : HasDerivAt (fun u => L u) (L 1) t := L.hasFDerivAt.hasDerivAt
  simpa only [L, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, one_smul]
    using h.const_add (nativeJ s a)

private theorem nativeLineJet_eq (s : TargetSetup) (a b : NativeCore s) (t : ℝ) :
    nativeAffineJet s a 1 (fun _ => b) (fun _ => t) = nativeJ s a + t • nativeJ s b := by
  rw [nativeAffineJet, nativeAffineLinear_apply, Fin.sum_univ_one]

private theorem nativeU_smooth_from_actualCS_and_joint (s : TargetSetup)
    (Q : WeightedFamily s.x.representative) (hB : NativeExtension s Q)
    (hc : NativeCS s) (q : Perturbation) (hF : ContDiff ℝ ∞ (nativeF s Q hB hc q)) :
    ContDiff ℝ ∞ (nativeU s Q hB q) := by
  have hRead :=
    @KnotHolonomy.ProofExecution20261113.OriginalNativeChernSimonsHasItsActualBanachCubic.the_original_realized_chern_simons_is_its_smooth_banach_cubic
      s.x.representative s.degree s.exponent s.degree_ne_zero (targetReference s.x) s.order hc
  have hCS : ContDiff ℝ ∞ (nativeCSValue s hc) := hRead.2.2.1
  have hh : ContDiff ℝ ∞ (fun u : s.BanachSpace =>
      (nativeF s Q hB hc q u - nativeCSValue s hc u) * (1 / 2 : ℝ)) :=
    (hF.sub hCS).mul contDiff_const
  have he : (fun u : s.BanachSpace =>
      (nativeF s Q hB hc q u - nativeCSValue s hc u) * (1 / 2 : ℝ)) = nativeU s Q hB q := by
    funext u
    change ((nativeCSValue s hc u + 2 * nativeU s Q hB q u) - nativeCSValue s hc u) * (1 / 2 : ℝ) =
      nativeU s Q hB q u
    ring
  exact he ▸ hh

private theorem same_native_lift_from_completed_core (s : TargetSetup)
    (Q : WeightedFamily s.x.representative) (hB : NativeExtension s Q)
    (hc : NativeCS s) (q : Perturbation)
    (hU : ContDiff ℝ ∞ (nativeU s Q hB q))
    (hF : ∀ x : s.BanachSpace, HasFDerivAt (nativeF s Q hB hc q)
      (fderiv ℝ (nativeCSValue s hc) x + (2 : ℝ) • fderiv ℝ (nativeU s Q hB q) x) x) :
    NativeAffineSeriesRead s Q hB hc q := by
  intro a m V J L A U F cs
  have hm : BanachModelComparisonGoal s.x.representative s.degree s.exponent s.degree_ne_zero
      (targetReference s.x) s.order :=
    @KnotHolonomy.ProofExecution20261113.OriginalBoundarySobolevHasItsActualBanachModel.the_original_boundary_sobolev_completion_is_its_actual_banach_model
      s.x.representative s.degree s.exponent s.degree_ne_zero (targetReference s.x) s.order
  have hl (c : Fin m → ℝ) :
      ∃ w : NativeCore s, w.val = a.val + ∑ i, c i • (V i).val ∧
        nativeJ s w = J c ∧ coreConnection (targetReference s.x) w.val = A c ∧
        U (J c) = seriesValue Q q (A c) ∧
        F (J c) = coreChernSimons s.x.representative s.degree s.exponent s.degree_ne_zero
          (targetReference s.x) s.order w + 2 * seriesValue Q q (A c) := by
    obtain ⟨w, hv, hj, ha⟩ :=
      @KnotHolonomy.ProofExecution20261113.OriginalBoundaryCompactAtomsHaveTheirNativeSobolevCoefficientTrace.its_original_high_core_realizes_the_same_affine_holonomy_input
        s.x.representative s.degree s.exponent s.degree_ne_zero (targetReference s.x) s.order hm a m V c
    have hj' : nativeJ s w = J c := by
      change nativeJ s w = nativeJ s a + nativeAffineLinear s m V c
      rw [nativeAffineLinear_apply]
      exact hj
    have ha' : coreConnection (targetReference s.x) w.val = A c := ha
    have hu : U (nativeJ s w) = seriesValue Q q (coreConnection (targetReference s.x) w.val) :=
      @banachPerturbationValue_core s.x.representative s.degree s.exponent s.degree_ne_zero
        (targetReference s.x) s.order Q hB q w
    rw [hj',ha'] at hu
    have hcore : cs (nativeJ s w) = coreChernSimons s.x.representative s.degree
        s.exponent s.degree_ne_zero (targetReference s.x) s.order w :=
      (Classical.choose_spec hc.2.exists).2 w
    rw [hj'] at hcore
    refine ⟨w, hv, hj', ha', hu, ?_⟩
    change cs (J c) + 2 * U (J c) = _
    rw [hcore,hu]
  have he : (fun c => seriesValue Q q (A c)) = U ∘ J :=
    funext (fun c => by obtain ⟨_, _, _, _, h, _⟩ := hl c; exact h.symm)
  have hjd (c : Fin m → ℝ) : HasFDerivAt J L c := nativeAffineJet_hasFDerivAt s a m V c
  have hJs0 : ContDiff ℝ ∞ (fun c : Fin m → ℝ => nativeJ s a + nativeAffineLinear s m V c) :=
    (contDiff_const : ContDiff ℝ ∞ (fun _ : Fin m → ℝ => nativeJ s a)).add
      (nativeAffineLinear s m V).contDiff
  have hJs : ContDiff ℝ ∞ J := hJs0
  refine ⟨?_, ?_, ?_, hl⟩
  · rw [he]
    exact hU.comp hJs
  · intro c
    rw [he]
    exact (((hU.differentiable (by simp)) (J c)).hasFDerivAt).comp c (hjd c)
  · intro c
    exact (hF (J c)).comp c (hjd c)

private theorem same_native_compact_rate_from_both_actual_derivatives
    (s : TargetSetup) (Q : WeightedFamily s.x.representative)
    (hB : NativeExtension s Q) (hc : NativeCS s) (q : Perturbation)
    (hCompact : OriginalCompactSeriesAt s.degree Q)
    (hU : ContDiff ℝ ∞ (nativeU s Q hB q))
    (hF : ∀ x : s.BanachSpace, HasFDerivAt (nativeF s Q hB hc q)
      (fderiv ℝ (nativeCSValue s hc) x + (2 : ℝ) • fderiv ℝ (nativeU s Q hB q) x) x)
    (hA : NativeAffineSeriesRead s Q hB hc q) :
    NativeCompactLineRead s Q hB hc q := by
  intro a b hb t x U F cs
  let A₀ := coreConnection (targetReference s.x) a.val
  let B₀ := nativeLinearVariation b.val
  have ec : (fun u : ℝ => seriesValue Q q (nativeOriginalLine s a b u)) =
      fun u : ℝ => U (nativeJ s a + u • nativeJ s b) := by
    funext u
    obtain ⟨_, _, _, _, hh, _⟩ := (hA a 1 (fun _ => b)).2.2.2 (fun _ => u)
    have hh' : U (nativeAffineJet s a 1 (fun _ => b) (fun _ => u)) =
        seriesValue Q q (nativeOriginalLine s a b u) := hh
    rw [nativeLineJet_eq] at hh'
    exact hh'.symm
  have hcompact : HasDerivAt (fun u : ℝ => seriesValue Q q (nativeOriginalLine s a b u))
      (nativeOriginalCompactRate s Q q a b t) t :=
    (hCompact.2.2.2.2.1 q A₀ B₀ hb t).1
  have hX := nativeLineJet_hasDerivAt s a b t
  have hU' : HasFDerivAt U (fderiv ℝ U x) x := ((hU.differentiable (by simp)) x).hasFDerivAt
  have hline : HasDerivAt (fun u : ℝ => U (nativeJ s a + u • nativeJ s b))
      (fderiv ℝ U x (nativeJ s b)) t := hU'.comp_hasDerivAt t hX
  have hraw : HasDerivAt (fun u : ℝ => seriesValue Q q (nativeOriginalLine s a b u))
      (fderiv ℝ U x (nativeJ s b)) t := ec.symm ▸ hline
  have hSame : fderiv ℝ U x (nativeJ s b) = nativeOriginalCompactRate s Q q a b t :=
    hraw.unique hcompact
  refine ⟨hSame, hraw, ?_⟩
  have hlineF := (hF x).comp_hasDerivAt t hX
  change HasDerivAt (fun u : ℝ => F (nativeJ s a + u • nativeJ s b))
    ((fderiv ℝ cs x + (2 : ℝ) • fderiv ℝ U x) (nativeJ s b)) t at hlineF
  simpa only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, hSame]
    using hlineF

private def originalBaselinesEverywhere : Prop :=
  ∀ K : Representative, ∃ G : ℕ → IntrinsicGenerator K,
    ∀ (ν : ℕ) (hν : 0 < (ν : ℝ)), ∃ P : WeightedFamily K,
      P.generator = G ∧ (∀ i : ℕ, (1 : ℝ) ≤ P.weight i) ∧
      ∀ Q : WeightedFamily K, Q.generator = G → (∀ i : ℕ, P.weight i ≤ Q.weight i) →
        OriginalCompactSeriesAt ν Q

private theorem actualOriginalBaselinesEverywhere : originalBaselinesEverywhere := by
  intro K
  exact @KnotHolonomy.ProofExecution20261113.OriginalBoundaryDenseCatalogueHasItsActualDominatingWeightedSeries.the_original_dense_catalogue_has_its_actual_dominating_weighted_series_and_compact_variation K

theorem the_dense_original_catalogue_realizes_its_same_native_affine_perturbed_functional :
  ∃ (G : (K : Representative) → ℕ → IntrinsicGenerator K)
    (baseline : (K : Representative) → (ν : ℕ) → (0 < (ν : ℝ)) → WeightedFamily K),
    (∀ (K : Representative) (ν : ℕ) (hν : 0 < (ν : ℝ)),
      (baseline K ν hν).generator = G K ∧ (∀ i : ℕ, (1 : ℝ) ≤ (baseline K ν hν).weight i) ∧
      ∀ Q : WeightedFamily K, Q.generator = G K → (∀ i : ℕ, (baseline K ν hν).weight i ≤ Q.weight i) →
        OriginalCompactSeriesAt ν Q) ∧
    ∀ s : TargetSetup,
      let P := baseline s.x.representative s.degree (OriginalTargetPositiveDegree s)
      ∃ (Q : WeightedFamily s.x.representative) (T : Perturbation →L[ℝ] Perturbation)
        (hS : NativeCompletionExtension s Q) (hB : NativeExtension s Q) (hc : NativeCS s),
          NativeSameFamilyClaims s P Q T hS hB hc := by
  classical
  let G (K : Representative) := Classical.choose (actualOriginalBaselinesEverywhere K)
  have hG (K : Representative) := Classical.choose_spec (actualOriginalBaselinesEverywhere K)
  let P (K : Representative) (ν : ℕ) (hν : 0 < (ν : ℝ)) := Classical.choose (hG K ν hν)
  have hP (K : Representative) (ν : ℕ) (hν : 0 < (ν : ℝ)) :
      (P K ν hν).generator = G K ∧ (∀ i : ℕ, (1 : ℝ) ≤ (P K ν hν).weight i) ∧
      ∀ Q : WeightedFamily K, Q.generator = G K → (∀ i : ℕ, (P K ν hν).weight i ≤ Q.weight i) →
        OriginalCompactSeriesAt ν Q := Classical.choose_spec (hG K ν hν)
  refine ⟨G, P, hP, ?_⟩
  intro s P₁
  have hBase := hP s.x.representative s.degree (OriginalTargetPositiveDegree s)
  obtain ⟨Q,H,T,hS,hB,M,C,hc,hQ,hW,hT,_,hF,hFull⟩ :=
    @KnotHolonomy.ProofExecution20261113.OriginalTargetPerturbedFunctionalHasItsActualBanachSmoothness.the_same_original_target_perturbed_functional_has_its_actual_banach_smoothness s P₁
  have hPhysical : OriginalCompactSeriesAt s.degree Q := hBase.2.2 Q (hQ.trans hBase.1) hW
  refine ⟨Q,T,hS,hB,hc,hQ,hW,hT,hPhysical,hF,?_⟩
  intro q U F cs
  have hJoint : ∀ x : s.BanachSpace,
      HasFDerivAt F (fderiv ℝ cs x + (2 : ℝ) • fderiv ℝ U x) x := (hFull q).2.2.1
  have hUSmooth : ContDiff ℝ ∞ U := nativeU_smooth_from_actualCS_and_joint s Q hB hc q (hF q)
  have hAff := same_native_lift_from_completed_core s Q hB hc q hUSmooth hJoint
  exact ⟨hJoint,(hFull q).1,(hFull q).2.1,hAff,
    same_native_compact_rate_from_both_actual_derivatives s Q hB hc q hPhysical hUSmooth hJoint hAff⟩

#print axioms the_dense_original_catalogue_realizes_its_same_native_affine_perturbed_functional

end KnotHolonomy.ProofExecution20261113.OriginalDenseBoundaryCatalogueRealizesItsNativeAffinePerturbedFunctional
