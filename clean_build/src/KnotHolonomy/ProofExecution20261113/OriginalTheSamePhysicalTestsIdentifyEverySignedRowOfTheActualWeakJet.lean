import KnotHolonomy.ProofExecution20261113.OriginalTheActualRightGaugeFeedsTheSameFourSignedWeakRows
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFixedReadWeakJets
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 10000000

open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.FullContracts20261013.ASDGeometry (pairFirst pairSecond)
open FourCoordinatePhysicalHodgeCoefficients (physicalHodgeCoefficient)
open OriginalCoulombGaugeHasItsActualFourCoordinateRows (firstPairs)
open OriginalASDRegularSourcePRO002HigherFullAxisSignedPrincipal
  (G4 I signedPrincipal)
open scoped BigOperators Matrix Matrix.Norms.Elementwise Classical

open MeasureTheory
open scoped ContDiff InnerProductSpace
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4)
open OriginalASDRegularSourcePRO002HigherFixedReadWeakJets (OrderedWeakJets)
open Set Function Filter
open scoped Topology
local notation "C₀" => EuclideanSpace ℝ (Fin 3 × Fin 4)
open OriginalTheActualRightGaugeFeedsTheSameFourSignedWeakRows
  (the_actual_right_gauge_feeds_the_same_four_signed_weak_rows)

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSamePhysicalTestsIdentifyEverySignedRowOfTheActualWeakJet

private def ray (j : Fin 4) : E4 := EuclideanSpace.single j (1 : ℝ)

private def dir (j : Fin 4) (ψ : E4 → ℝ) (x : E4) : ℝ :=
  fderiv ℝ ψ x (ray j)

private def unitColor (p : Fin 3 × Fin 4) : C₀ :=
  EuclideanSpace.single p (1 : ℝ)

private theorem read_color (p : Fin 3 × Fin 4) (z : C₀) :
    ⟪z, unitColor p⟫_ℝ = z.ofLp p := by
  simp [unitColor, EuclideanSpace.inner_single_right]

private theorem read_scaled_color (p : Fin 3 × Fin 4) (z : C₀) (r : ℝ) :
    ⟪z, r • unitColor p⟫_ℝ = r * z.ofLp p := by
  rw [real_inner_smul_right, read_color]

private theorem color_test_derivative {ψ : E4 → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (p : Fin 3 × Fin 4) (j : Fin 4) (x : E4) :
    fderiv ℝ (fun y => ψ y • unitColor p) x (ray j) =
      dir j ψ x • unitColor p := by
  have hd := ((hψ.differentiable (by simp) x).hasFDerivAt.smul_const (unitColor p)).fderiv
  exact congrArg (fun A : E4 →L[ℝ] C₀ => A (ray j)) hd

variable {U O : Set E4} {ψ t : E4 → ℝ}

-- The zeroth and first reads use the same single color, with the actual
-- ordered word [j]. Nothing about higher slots is needed for this test.
private theorem test_one_color
    (jets : List (Fin 4) → Lp C₀ 2 (volume.restrict O))
    (hj : OrderedWeakJets O 3 jets)
    (p : Fin 3 × Fin 4) (j : Fin 4)
    (hψ : ContDiff ℝ ∞ ψ) (hK : HasCompactSupport ψ) (hs : tsupport ψ ⊆ O) :
    (∫ x in O, ψ x * (jets [j] x).ofLp p) =
      -(∫ x in O, dir j ψ x * (jets [] x).ofLp p) := by
  let v := fun x => ψ x • unitColor p
  have hv : ContDiff ℝ ∞ v := hψ.smul_const (unitColor p)
  have hvK : HasCompactSupport v := hK.smul_right (f' := fun _ => unitColor p)
  have hvs : tsupport v ⊆ O :=
    (tsupport_smul_subset_left ψ (fun _ => unitColor p)).trans hs
  calc
    _ = ∫ x in O, ⟪jets [j] x, v x⟫_ℝ := by
      exact integral_congr_ae (Eventually.of_forall fun x =>
        (read_scaled_color p (jets [j] x) (ψ x)).symm)
    _ = -(∫ x in O, ⟪jets [] x, fderiv ℝ v x (ray j)⟫_ℝ) :=
      hj [] j (by decide) v hv hvK hvs
    _ = _ := by
      apply congrArg Neg.neg
      apply integral_congr_ae
      refine Eventually.of_forall fun x => ?_
      dsimp only [v]
      rw [color_test_derivative hψ, read_scaled_color]

-- The first slot is an L² class for the restricted measure. Its representative
-- only occurs multiplied by a test vanishing off O.
private theorem color_integrable (z : Lp C₀ 2 (volume.restrict O))
    (p : Fin 3 × Fin 4)
    (hψ : ContDiff ℝ ∞ ψ) (hK : HasCompactSupport ψ) (hs : tsupport ψ ⊆ O) :
    Integrable (fun x => ψ x * (z x).ofLp p) volume := by
  have hz : MemLp (fun x => (z x).ofLp p) 2 (volume.restrict O) := by
    simpa only [read_color] using (Lp.memLp z).inner_const (𝕜 := ℝ) (unitColor p)
  have ht : MemLp ψ 2 (volume.restrict O) :=
    hψ.continuous.memLp_of_hasCompactSupport hK
  have hsub : support (fun x => ψ x * (z x).ofLp p) ⊆ O := by
    intro x hx
    apply hs
    apply subset_tsupport ψ
    change ψ x ≠ 0
    intro h
    apply hx
    change ψ x * (z x).ofLp p = 0
    rw [h, zero_mul]
  have hi : IntegrableOn (fun x => ψ x * (z x).ofLp p) O volume :=
    ht.integrable_mul hz
  exact (integrableOn_iff_integrable_of_support_subset hsub).mp hi

-- The derivative still has support in U, allowing the zero word to be
-- identified only there, even when O contains an additional singular set.
private theorem replace_zero_word (hU : IsOpen U) (hUO : U ⊆ O)
    (z X : E4 → ℝ) (hx : z =ᵐ[volume.restrict U] X)
    (j : Fin 4) (hs : tsupport ψ ⊆ U) :
    (∫ x in O, dir j ψ x * z x) = ∫ x, dir j ψ x * X x := by
  have hd (x : E4) (hn : x ∉ U) : dir j ψ x = 0 := by
    have h : x ∉ tsupport ψ := fun he => hn (hs he)
    simp [dir, fderiv_of_notMem_tsupport ℝ h]
  have hzero : ∀ᵐ x ∂volume, x ∈ U → z x = X x :=
    (ae_restrict_iff' hU.measurableSet).mp hx
  calc
    _ = ∫ x, dir j ψ x * z x := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hn
      rw [hd x (fun hu => hn (hUO hu)), zero_mul]
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [hzero] with x he
      by_cases hu : x ∈ U
      · exact congrArg (dir j ψ x * ·) (he hu)
      · simp [hd x hu]

private theorem ambient_color_test (hU : IsOpen U) (hUO : U ⊆ O)
    (jets : List (Fin 4) → Lp C₀ 2 (volume.restrict O))
    (hj : OrderedWeakJets O 3 jets)
    (p : Fin 3 × Fin 4) (j : Fin 4) (X : E4 → ℝ)
    (hx : (fun x => (jets [] x).ofLp p) =ᵐ[volume.restrict U] X)
    (hψ : ContDiff ℝ ∞ ψ) (hK : HasCompactSupport ψ) (hs : tsupport ψ ⊆ U) :
    Integrable (fun x => ψ x * (jets [j] x).ofLp p) volume ∧
    (∫ x, ψ x * (jets [j] x).ofLp p) = -(∫ x, dir j ψ x * X x) := by
  have hsO := hs.trans hUO
  refine ⟨color_integrable (jets [j]) p hψ hK hsO, ?_⟩
  calc
    _ = ∫ x in O, ψ x * (jets [j] x).ofLp p := by
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hn
      have hz : x ∉ tsupport ψ := fun he => hn (hsO he)
      rw [image_eq_zero_of_notMem_tsupport hz, zero_mul]
    _ = -(∫ x in O, dir j ψ x * (jets [] x).ofLp p) :=
      test_one_color jets hj p j hψ hK hsO
    _ = _ := congrArg Neg.neg (replace_zero_word hU hUO _ X hx j hs)

-- The scalar equation gives integrability after multiplication by any
-- compact test. A plateau around each point gives local integrability.
private theorem local_of_tests (hU : IsOpen U) (F : E4 → ℝ)
    (h : ∀ t : E4 → ℝ, ContDiff ℝ ∞ t → HasCompactSupport t → tsupport t ⊆ U →
      Integrable (fun x => t x * F x) volume) :
    LocallyIntegrableOn F U volume := by
  intro x hx
  obtain ⟨r, hr, hs⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hx)
  let χ : ContDiffBump x := ⟨r / 2 / 2, r / 2, half_pos (half_pos hr), half_lt_self (half_pos hr)⟩
  have hχ : tsupport χ ⊆ U := by
    rw [χ.tsupport_eq]
    exact (Metric.closedBall_subset_ball (half_lt_self hr)).trans hs
  have hi := h χ χ.contDiff χ.hasCompactSupport hχ
  refine ⟨Metric.closedBall x χ.rIn,
    nhdsWithin_le_nhds (Metric.closedBall_mem_nhds x χ.rIn_pos), ?_⟩
  have he : EqOn (fun y => χ y * F y) F (Metric.closedBall x χ.rIn) := by
    intro y hy
    change χ y * F y = F y
    rw [χ.one_of_mem_closedBall hy, one_mul]
  exact hi.integrableOn.congr_fun he Metric.isClosed_closedBall.measurableSet

private theorem separate_tests (hU : IsOpen U) (F H : E4 → ℝ)
    (h : ∀ t : E4 → ℝ, ContDiff ℝ ∞ t → HasCompactSupport t → tsupport t ⊆ U →
      Integrable (fun x => t x * F x) volume ∧
      Integrable (fun x => t x * H x) volume ∧
      (∫ x, t x * F x) = ∫ x, t x * H x) :
    F =ᵐ[volume.restrict U] H := by
  have hf := local_of_tests hU F (fun t ht hk hs => (h t ht hk hs).1)
  have hh := local_of_tests hU H (fun t ht hk hs => (h t ht hk hs).2.1)
  have hzero : ∀ᵐ x ∂volume, x ∈ U → F x - H x = 0 := by
    apply hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (f := fun x => F x - H x) (hf.sub hh)
    intro φ hφ hk hs
    obtain ⟨hi, hi', he⟩ := h φ hφ hk hs
    simp only [smul_eq_mul, mul_sub]
    rw [integral_sub hi hi', he, sub_self]
  change ∀ᵐ x ∂volume.restrict U, F x = H x
  exact (ae_restrict_iff' hU.measurableSet).mpr
    (hzero.mono fun _ hx hu => sub_eq_zero.mp (hx hu))

-- Summation under a common scalar test preserves the order j,i. The
-- derivative remains on the product P*t, including the trace coefficient.
private theorem sum_color_tests
    (A D : Fin 4 → Fin 4 → E4 → ℝ)
    (h : ∀ j i, Integrable (A j i) volume ∧
      (∫ x, A j i x) = -(∫ x, D j i x)) :
    Integrable (fun x => ∑ j, ∑ i, A j i x) volume ∧
    (∫ x, ∑ j, ∑ i, A j i x) = -(∑ j, ∑ i, ∫ x, D j i x) := by
  have hrow (j : Fin 4) : Integrable (fun x => ∑ i, A j i x) volume :=
    integrable_finsetSum _ (fun i _ => (h j i).1)
  refine ⟨integrable_finsetSum _ (fun j _ => hrow j), ?_⟩
  rw [integral_finsetSum _ (fun j _ => hrow j), ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_finsetSum _ (fun i _ => (h j i).1), ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => (h j i).2

private theorem test_weighted_row (hU : IsOpen U) (hUO : U ⊆ O)
    (jets : List (Fin 4) → Lp C₀ 2 (volume.restrict O))
    (hj : OrderedWeakJets O 3 jets) (X : Fin 4 → E4 → ℝ)
    (hx : ∀ᵐ x ∂volume.restrict U, ∀ (b : Fin 3) (i : Fin 4),
      (jets [] x).ofLp (b,i) = X i x)
    (q : Fin 3) (P : Fin 4 → Fin 4 → E4 → ℝ) (hp : ∀ j i, ContDiff ℝ ∞ (P j i))
    (ht : ContDiff ℝ ∞ t) (hK : HasCompactSupport t) (hs : tsupport t ⊆ U) :
    Integrable (fun x => t x * (∑ j, ∑ i, P j i x * (jets [j] x).ofLp (q,i))) volume ∧
    (∫ x, t x * (∑ j, ∑ i, P j i x * (jets [j] x).ofLp (q,i))) =
      -(∑ j, ∑ i, ∫ x, dir j (fun z => P j i z * t z) x * X i x) := by
  let A := fun (j i : Fin 4) (x : E4) => P j i x * t x * (jets [j] x).ofLp (q,i)
  let D := fun (j i : Fin 4) (x : E4) => dir j (fun z => P j i z * t z) x * X i x
  have he (j i : Fin 4) : Integrable (A j i) volume ∧
      (∫ x, A j i x) = -(∫ x, D j i x) := by
    have hz : (fun x => (jets [] x).ofLp (q,i)) =ᵐ[volume.restrict U] X i :=
      hx.mono (fun _ h => h q i)
    have hk' : HasCompactSupport (fun z => P j i z * t z) := hK.mul_left (f := P j i)
    have hs' : tsupport (fun z => P j i z * t z) ⊆ U :=
      tsupport_mul_subset_right.trans hs
    exact ambient_color_test hU hUO jets hj (q,i) j (X i) hz
      ((hp j i).mul ht) hk' hs'
  have hsum :
      (fun x => t x * (∑ j, ∑ i, P j i x * (jets [j] x).ofLp (q,i))) =
      (fun x => ∑ j, ∑ i, A j i x) := by
    funext x
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    change t x * (P j i x * (jets [j] x).ofLp (q,i)) =
      P j i x * t x * (jets [j] x).ofLp (q,i)
    rw [← mul_assoc, mul_comm (t x)]
  rw [hsum]
  exact sum_color_tests A D he

private theorem identify_row (hU : IsOpen U) (hUO : U ⊆ O)
    (jets : List (Fin 4) → Lp C₀ 2 (volume.restrict O))
    (hj : OrderedWeakJets O 3 jets) (X : Fin 4 → E4 → ℝ)
    (hx : ∀ᵐ x ∂volume.restrict U, ∀ (b : Fin 3) (i : Fin 4),
      (jets [] x).ofLp (b,i) = X i x)
    (q : Fin 3) (P : Fin 4 → Fin 4 → E4 → ℝ) (hp : ∀ j i, ContDiff ℝ ∞ (P j i))
    (F : E4 → ℝ)
    (hF : ∀ t : E4 → ℝ, ContDiff ℝ ∞ t → HasCompactSupport t → tsupport t ⊆ U →
      Integrable (fun x => t x * F x) volume ∧
      (∀ j i, Integrable (fun x => dir j (fun z => P j i z * t z) x * X i x) volume) ∧
      (∫ x, t x * F x) = -(∑ j, ∑ i, ∫ x, dir j (fun z => P j i z * t z) x * X i x)) :
    ∀ᵐ x ∂volume.restrict U, (∑ j, ∑ i, P j i x * (jets [j] x).ofLp (q,i)) = F x := by
  apply separate_tests hU (fun x => ∑ j, ∑ i, P j i x * (jets [j] x).ofLp (q,i)) F
  intro φ hφ hk hs
  obtain ⟨ha, he⟩ := test_weighted_row hU hUO jets hj X hx q P hp hφ hk hs
  obtain ⟨hf, _, he'⟩ := hF φ hφ hk hs
  exact ⟨ha, hf, he.trans he'.symm⟩

/-- Both physical tests determine the signed first slots of the given ordered jet
on U, simultaneously in all three colors and all four output coordinates. -/
theorem the_same_physical_tests_identify_every_signed_row_of_the_actual_weak_jet :
    ∀ (U : Set E4), IsOpen U → ∀ (R B C : Fin 4 → E4 → (Quaternion ℝ)),
    let ν := volume.restrict U
    (∀ i, MemLp (R i) 2 ν) → (∀ i, ContinuousOn (B i) U) → (∀ i, ContinuousOn (C i) U) →
    ∀ (G : E4 → G4) (ρ : E4 → ℝ) (ε : ℝ), |ε| = 1 → (∀ x ∈ U, 0 < ρ x) →
    let e := fun (p : Fin 6) (i j : Fin 4) =>
      if i = pairFirst p ∧ j = pairSecond p then (1 : ℝ) else 0
    let c := fun (k : Fin 3) (i j : Fin 4) (x : E4) =>
      -(ε * e (firstPairs k) i j +
        ∑ q : Fin 6, physicalHodgeCoefficient (G x) (firstPairs k) q * e q i j)
    let g := fun (i j : Fin 4) (x : E4) => ρ x * (G x)⁻¹ j i
    (∀ i j, ContDiff ℝ ∞ (g i j)) → (∀ k i j, ContDiff ℝ ∞ (c k i j)) →
    let d := fun (j : Fin 4) (v : E4 → ℝ) (x : E4) =>
      fderiv ℝ v x (EuclideanSpace.single j (1 : ℝ))
    let L := fun (j : Fin 4) (x : E4) (q : (Quaternion ℝ)) => B j x * q - q * C j x
    let D := fun (j : Fin 4) (v : E4 → (Quaternion ℝ)) (x : E4) =>
      fderiv ℝ v x (EuclideanSpace.single j (1 : ℝ)) + B j x * v x - v x * C j x
    (∀ φ : E4 → (Quaternion ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      ((∫ x, ∑ i, ∑ j, g i j x * ⟪R i x, D j φ x⟫_ℝ ∂ν) = 0) ∧
      ∀ k : Fin 3, (∑ i, ∑ j, ((∫ x, ⟪R i x, D j (fun z => c k i j z • φ z) x⟫_ℝ ∂ν) -
        ∫ x, ⟪R j x, D i (fun z => c k i j z • φ z) x⟫_ℝ ∂ν) = 0)) →
    let P := fun (a j i : Fin 4) (x : E4) =>
      Fin.cases (-g i j x) (fun k => c k i j x - c k j i x) a
    ∀ b : OrthonormalBasis (Fin 4) ℝ (Quaternion ℝ),
    let h := fun (l s a i : Fin 4) (x : E4) =>
      (∑ j, P a j i x * ⟪b s, L j x (b l)⟫_ℝ) -
      (if a = 0 ∧ s = l then ∑ j, d j (P a j i) x else 0)
    let X := fun (l i : Fin 4) (x : E4) => ⟪b l, R i x⟫_ℝ
    let f := fun (l a : Fin 4) (x : E4) => ∑ s, ∑ i, h l s a i x * X s i x
    let rate := fun (a : Fin 4) (x : E4) => if a = 0 then -ρ x else ε
    ∀ (O : Set E4), IsOpen O → U ⊆ O →
    ∀ (l : Fin 4) (jets : List (Fin 4) → Lp C₀ 2 (volume.restrict O)),
    OrderedWeakJets O 3 jets →
    (∀ᵐ x ∂volume.restrict U, ∀ (b : Fin 3) (i : Fin 4), (jets [] x).ofLp (b,i) = X l i x) →
    ∀ᵐ x ∂volume.restrict U, (∑ j : Fin 4, signedPrincipal (G x) ε j (jets [j] x)) =
      (WithLp.toLp 2 (fun p : I => (rate p.2 x)⁻¹ * f l p.2 x) : C₀) := by
  intro U hU R B C ν hR hB hC G ρ ε hε hρ e c g hg hc d L D heq P b h X f rate O _hO hUO l jets hj hx
  have rows := the_actual_right_gauge_feeds_the_same_four_signed_weak_rows
    U hU R B C hR hB hC G ρ ε hε hρ hg hc heq b
  -- Extract both outputs with the same P, X, f. In particular the
  -- pointwise conversion uses precisely the rate from the physical tests.
  have hsmooth : ∀ a j i, ContDiff ℝ ∞ (P a j i) := rows.2.1
  have hconvert : ∀ x ∈ U, ∀ z : Fin 4 → C₀,
      (∀ (q : Fin 3) (a : Fin 4),
        (∑ j, ∑ i, P a j i x * (z j).ofLp (q,i)) = f l a x) →
      (∑ j, signedPrincipal (G x) ε j (z j)) =
        (WithLp.toLp 2 (fun p : I => (rate p.2 x)⁻¹ * f l p.2 x) : C₀) := by
    intro x hxu z
    exact (rows.2.2 x hxu l z).mp
  have hall : ∀ᵐ x ∂volume.restrict U, ∀ (q : Fin 3) (a : Fin 4),
      (∑ j : Fin 4, ∑ i : Fin 4, P a j i x * (jets [j] x).ofLp (q,i)) = f l a x := by
    refine ae_all_iff.mpr fun q => ae_all_iff.mpr fun a => ?_
    exact identify_row hU hUO jets hj (X l) hx q (P a) (hsmooth a) (f l a) (rows.1 l a)
  filter_upwards [ae_restrict_mem hU.measurableSet, hall] with x hxu he
  exact hconvert x hxu (fun j => jets [j] x) he

private theorem checkedExpected :
  ∀ (U : Set E4), IsOpen U → ∀ (R B C : Fin 4 → E4 → (Quaternion ℝ)),
    let ν := volume.restrict U
    (∀ i, MemLp (R i) 2 ν) → (∀ i, ContinuousOn (B i) U) → (∀ i, ContinuousOn (C i) U) →
    ∀ (G : E4 → G4) (ρ : E4 → ℝ) (ε : ℝ), |ε| = 1 → (∀ x ∈ U, 0 < ρ x) →
    let e := fun (p : Fin 6) (i j : Fin 4) =>
      if i = pairFirst p ∧ j = pairSecond p then (1 : ℝ) else 0
    let c := fun (k : Fin 3) (i j : Fin 4) (x : E4) =>
      -(ε * e (firstPairs k) i j +
        ∑ q : Fin 6, physicalHodgeCoefficient (G x) (firstPairs k) q * e q i j)
    let g := fun (i j : Fin 4) (x : E4) => ρ x * (G x)⁻¹ j i
    (∀ i j, ContDiff ℝ ∞ (g i j)) → (∀ k i j, ContDiff ℝ ∞ (c k i j)) →
    let d := fun (j : Fin 4) (v : E4 → ℝ) (x : E4) =>
      fderiv ℝ v x (EuclideanSpace.single j (1 : ℝ))
    let L := fun (j : Fin 4) (x : E4) (q : (Quaternion ℝ)) => B j x * q - q * C j x
    let D := fun (j : Fin 4) (v : E4 → (Quaternion ℝ)) (x : E4) =>
      fderiv ℝ v x (EuclideanSpace.single j (1 : ℝ)) + B j x * v x - v x * C j x
    (∀ φ : E4 → (Quaternion ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      ((∫ x, ∑ i, ∑ j, g i j x * ⟪R i x, D j φ x⟫_ℝ ∂ν) = 0) ∧
      ∀ k : Fin 3, (∑ i, ∑ j, ((∫ x, ⟪R i x, D j (fun z => c k i j z • φ z) x⟫_ℝ ∂ν) -
        ∫ x, ⟪R j x, D i (fun z => c k i j z • φ z) x⟫_ℝ ∂ν) = 0)) →
    let P := fun (a j i : Fin 4) (x : E4) =>
      Fin.cases (-g i j x) (fun k => c k i j x - c k j i x) a
    ∀ b : OrthonormalBasis (Fin 4) ℝ (Quaternion ℝ),
    let h := fun (l s a i : Fin 4) (x : E4) =>
      (∑ j, P a j i x * ⟪b s, L j x (b l)⟫_ℝ) -
      (if a = 0 ∧ s = l then ∑ j, d j (P a j i) x else 0)
    let X := fun (l i : Fin 4) (x : E4) => ⟪b l, R i x⟫_ℝ
    let f := fun (l a : Fin 4) (x : E4) => ∑ s, ∑ i, h l s a i x * X s i x
    let rate := fun (a : Fin 4) (x : E4) => if a = 0 then -ρ x else ε
    ∀ (O : Set E4), IsOpen O → U ⊆ O →
    ∀ (l : Fin 4) (jets : List (Fin 4) → Lp C₀ 2 (volume.restrict O)),
    OrderedWeakJets O 3 jets →
    (∀ᵐ x ∂volume.restrict U, ∀ (b : Fin 3) (i : Fin 4), (jets [] x).ofLp (b,i) = X l i x) →
    ∀ᵐ x ∂volume.restrict U, (∑ j : Fin 4, signedPrincipal (G x) ε j (jets [j] x)) =
      (WithLp.toLp 2 (fun p : I => (rate p.2 x)⁻¹ * f l p.2 x) : C₀) := the_same_physical_tests_identify_every_signed_row_of_the_actual_weak_jet

end KnotHolonomy.ProofExecution20261113.OriginalTheSamePhysicalTestsIdentifyEverySignedRowOfTheActualWeakJet
