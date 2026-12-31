import KnotHolonomy.ProofExecution20261113.OriginalEveryPairOfPhysicalConnectionRowsUsesTheSameQuaternionGauge
import KnotHolonomy.ProofExecution20261113.OriginalLocalWeakSixJetsHaveTheirActualSupportedApproximation
import KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace
import KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 180000000

open Set Filter MeasureTheory
open scoped _root_.Topology ContDiff ENNReal BigOperators Classical Matrix Matrix.Norms.Elementwise
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V Ball μ)
open OriginalLocalWeakSixJetsHaveTheirActualSupportedApproximation (weakSixLocalDirection)
open OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace (Jet weakJet)
open OriginalUnitBallSecondWeakJetsHaveTheirActualSmoothCriticalCore (D)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature
  (matrixRead bracket the_original_adjoint_rows_read_the_same_unitary_matrix)
open TheOrderedQuaternionEntriesRecoverTheOriginalSpecialUnitaryGroupAndItsLieAlgebra
open private model_reading from
  KnotHolonomy.ProofExecution20261113.OriginalEveryPairOfPhysicalConnectionRowsUsesTheSameQuaternionGauge

namespace KnotHolonomy.ProofExecution20261113.OriginalTheActualQuaternionReadTakesTheSameWeakJetAndItsBracketToEveryInnerOpenSet

-- The carrier already has its real vector space structure.  Use the actual
-- matrix entries so that applying this map introduces no change of basis.
private def matrixLinear : V →ₗ[ℝ] Matrix2 where
  toFun := matrixRead
  map_add' := the_original_adjoint_rows_read_the_same_unitary_matrix.2.2.1
  map_smul' := by
    intro r v
    ext i j
    rfl

private def readLinear (ψ : Matrix2 →L[ℝ] Quaternion ℝ) : V →L[ℝ] Quaternion ℝ :=
  ψ.comp matrixLinear.toContinuousLinearMap

private theorem read_apply (ψ : Matrix2 →L[ℝ] Quaternion ℝ) (v : V) :
    readLinear ψ v = ψ (matrixRead v) := rfl

-- Matrix multiplication is only transported after both inputs have been
-- recovered.  No inverse law for arbitrary complex matrices is required.
private theorem read_bracket
    (ρ : Quaternion ℝ →L[ℝ] Matrix2)
    (ψ : Matrix2 →L[ℝ] Quaternion ℝ)
    (hleft : ∀ q, ψ (ρ q) = q)
    (hmul : ∀ q r, ρ (q * r) = ρ q * ρ r)
    (hrecover : ∀ x : V, ρ (readLinear ψ x) = matrixRead x)
    (x y : V) :
    readLinear ψ (bracket x y) =
      readLinear ψ x * readLinear ψ y - readLinear ψ y * readLinear ψ x := by
  have hInv : Function.LeftInverse ψ ρ := hleft
  have hinj : Function.Injective ρ := hInv.injective
  have hbr := the_original_adjoint_rows_read_the_same_unitary_matrix.2.2.2.1 x y
  apply hinj
  calc
    ρ (readLinear ψ (bracket x y)) = matrixRead (bracket x y) :=
      hrecover _
    _ = matrixRead x * matrixRead y - matrixRead y * matrixRead x := hbr
    _ = ρ (readLinear ψ x) * ρ (readLinear ψ y) -
        ρ (readLinear ψ y) * ρ (readLinear ψ x) := by
      rw [hrecover x, hrecover y]
    _ = ρ (readLinear ψ x * readLinear ψ y - readLinear ψ y * readLinear ψ x) := by
      rw [map_sub, hmul, hmul]

-- Restriction is performed on the original Lp representatives.  In
-- particular no new choice of representative enters the derivative slot.
private theorem local_slot
    (O : Set E4) (hOB : O ⊆ Ball) (f : Lp V 2 μ) :
    MemLp (fun z => f z) 2 (volume.restrict O) := by
  have hle : (volume : Measure E4).restrict O ≤ μ :=
    Measure.restrict_mono hOB le_rfl
  exact (Lp.memLp f).mono_measure hle

private theorem local_read_slot
    (L : V →L[ℝ] Quaternion ℝ)
    (O : Set E4) (hOB : O ⊆ Ball) (f : Lp V 2 μ) :
    MemLp (fun z => L (f z)) 2 (volume.restrict O) :=
  L.comp_memLp' (local_slot O hOB f)

private theorem direction_test
    (φ : E4 → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (O : Set E4) (hs : tsupport φ ⊆ O) (i : Fin 4) :
    Continuous (D φ i) ∧ HasCompactSupport (D φ i) ∧ tsupport (D φ i) ⊆ O := by
  have hd : ContDiff ℝ ∞ (D φ i) :=
    (hφ.contDiff_fderiv_apply (by simp)).comp (contDiff_id.prodMk contDiff_const)
  have hsub : tsupport (D φ i) ⊆ tsupport φ :=
    tsupport_fderiv_apply_subset ℝ (S4StereographicMetric.basis i)
  exact ⟨hd.continuous, hc.fderiv_apply ℝ (S4StereographicMetric.basis i), hsub.trans hs⟩

private theorem restrict_test
    (O : Set E4) (hOB : O ⊆ Ball)
    (χ : E4 → ℝ) (hs : tsupport χ ⊆ O) (f : E4 → V) :
    (∫ z, χ z • f z ∂μ) = ∫ z, χ z • f z ∂(volume.restrict O) := by
  change (∫ z in Ball, χ z • f z) = ∫ z in O, χ z • f z
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
    Metric.isOpen_ball.measurableSet hOB
  intro z hz
  have hzero : χ z = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hz.2 (hs h))
  rw [hzero, zero_smul]

-- First restrict both sides in V.  The right hand side still uses the
-- original zeroth slot, which is only identified with F on O.
private theorem local_native_test
    (J : Jet 2) (hJ : weakJet J)
    (O : Set E4) (hOB : O ⊆ Ball)
    (φ : E4 → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ O) (i : Fin 4) (hd : tsupport (D φ i) ⊆ O) :
    (∫ z, φ z • J.2 i z ∂(volume.restrict O)) =
      -(∫ z, D φ i z • J.1 z ∂(volume.restrict O)) := by
  calc
    (∫ z, φ z • J.2 i z ∂(volume.restrict O)) =
        ∫ z, φ z • J.2 i z ∂μ :=
      (restrict_test O hOB φ hs (J.2 i)).symm
    _ = -(∫ z, D φ i z • J.1 z ∂μ) :=
      hJ φ hφ hc (hs.trans hOB) i
    _ = -(∫ z, D φ i z • J.1 z ∂(volume.restrict O)) :=
      congrArg Neg.neg (restrict_test O hOB (D φ i) hd J.1)

private theorem local_finite
    (O : Set E4) (hOB : O ⊆ Ball) :
    IsFiniteMeasure ((volume : Measure E4).restrict O) := by
  constructor
  rw [Measure.restrict_apply_univ]
  exact lt_of_le_of_lt (measure_mono hOB) measure_ball_lt_top

private theorem test_integrable
    (O : Set E4) (hOB : O ⊆ Ball)
    (χ : E4 → ℝ) (hχ : Continuous χ) (hc : HasCompactSupport χ)
    (f : Lp V 2 μ) :
    Integrable (fun z => χ z • f z) (volume.restrict O) := by
  let _ : IsFiniteMeasure ((volume : Measure E4).restrict O) := local_finite O hOB
  have hh := hχ.memLp_top_of_hasCompactSupport hc (volume.restrict O)
  have hprod : MemLp (fun z => χ z • f z) 2 (volume.restrict O) :=
    hh.smul (local_slot O hOB f)
  exact hprod.integrable (by norm_num)

-- The Bochner interchange uses integrability of the V-valued product
-- before applying L.  The same argument works for φ and for D φ i.
private theorem read_integral
    (L : V →L[ℝ] Quaternion ℝ)
    (O : Set E4) (hOB : O ⊆ Ball)
    (χ : E4 → ℝ) (hχ : Continuous χ) (hc : HasCompactSupport χ)
    (f : Lp V 2 μ) :
    (∫ z, χ z • L (f z) ∂(volume.restrict O)) =
      L (∫ z, χ z • f z ∂(volume.restrict O)) := by
  have hint := test_integrable O hOB χ hχ hc f
  simpa only [Function.comp_apply, map_smul] using L.integral_comp_comm hint

private theorem read_native_test
    (L : V →L[ℝ] Quaternion ℝ)
    (J : Jet 2) (hJ : weakJet J)
    (O : Set E4) (hOB : O ⊆ Ball)
    (φ : E4 → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ O) (i : Fin 4) :
    (∫ z, φ z • L (J.2 i z) ∂(volume.restrict O)) =
      -(∫ z, D φ i z • L (J.1 z) ∂(volume.restrict O)) := by
  obtain ⟨hd, hdc, hds⟩ := direction_test φ hφ hc O hs i
  have he := local_native_test J hJ O hOB φ hφ hc hs i hds
  calc
    (∫ z, φ z • L (J.2 i z) ∂(volume.restrict O)) =
        L (∫ z, φ z • J.2 i z ∂(volume.restrict O)) :=
      read_integral L O hOB φ hφ.continuous hc (J.2 i)
    _ = L (-(∫ z, D φ i z • J.1 z ∂(volume.restrict O))) :=
      congrArg L he
    _ = -L (∫ z, D φ i z • J.1 z ∂(volume.restrict O)) :=
      map_neg L _
    _ = -(∫ z, D φ i z • L (J.1 z) ∂(volume.restrict O)) :=
      congrArg Neg.neg (read_integral L O hOB (D φ i) hd hdc J.1).symm

-- Representatives on O are compared after the integral identity has
-- been established. No pointwise information is used outside O.
private theorem replace_value
    (L : V →L[ℝ] Quaternion ℝ)
    (O : Set E4) (F G : E4 → V)
    (hFG : ∀ᵐ z ∂(volume.restrict O), F z = G z)
    (χ : E4 → ℝ) :
    (∫ z, χ z • L (G z) ∂(volume.restrict O)) =
      ∫ z, χ z • L (F z) ∂(volume.restrict O) := by
  apply integral_congr_ae
  filter_upwards [hFG] with z hz
  exact congrArg (fun x : V => χ z • L x) hz.symm

private theorem local_read_weak
    (L : V →L[ℝ] Quaternion ℝ)
    (J : Jet 2) (hJ : weakJet J)
    (O : Set E4) (hOB : O ⊆ Ball)
    (F : E4 → V) (hF : ∀ᵐ z ∂(volume.restrict O), F z = J.1 z)
    (i : Fin 4) :
    weakSixLocalDirection O (fun z => L (F z)) (fun z => L (J.2 i z)) i := by
  dsimp only [weakSixLocalDirection]
  intro φ hφ hc hs
  calc
    (∫ z, φ z • L (J.2 i z) ∂(volume.restrict O)) =
        -(∫ z, D φ i z • L (J.1 z) ∂(volume.restrict O)) :=
      read_native_test L J hJ O hOB φ hφ hc hs i
    _ = -(∫ z, D φ i z • L (F z) ∂(volume.restrict O)) :=
      congrArg Neg.neg (replace_value L O F J.1 hF (D φ i))

-- State the local result in the literal matrix coordinates used by the
-- connection rows, retaining the given derivative representative.
private theorem local_matrix_jet
    (ψ : Matrix2 →L[ℝ] Quaternion ℝ)
    (J : Jet 2) (hJ : weakJet J)
    (O : Set E4) (hOB : O ⊆ Ball)
    (F : E4 → V) (hF : ∀ᵐ z ∂(volume.restrict O), F z = J.1 z)
    (i : Fin 4) :
    MemLp (fun z => ψ (matrixRead (J.2 i z))) 2 (volume.restrict O) ∧
      weakSixLocalDirection O
        (fun z => ψ (matrixRead (F z)))
        (fun z => ψ (matrixRead (J.2 i z))) i := by
  have hm := local_read_slot (readLinear ψ) O hOB (J.2 i)
  have hw := local_read_weak (readLinear ψ) J hJ O hOB F hF i
  simpa only [read_apply] using And.intro hm hw

theorem the_actual_quaternion_read_takes_the_same_weak_jet_and_its_bracket_to_every_inner_open_set :
  ∀ (ρ : Quaternion ℝ →L[ℝ] Matrix2) (ψ : Matrix2 →L[ℝ] Quaternion ℝ),
    (∀ q : Quaternion ℝ,
      ρ q 0 0 = (q.re : ℂ) + (q.imI : ℂ) * Complex.I ∧
      ρ q 0 1 = (q.imJ : ℂ) + (q.imK : ℂ) * Complex.I ∧
      ρ q 1 0 = -star (ρ q 0 1) ∧ ρ q 1 1 = star (ρ q 0 0)) →
    (∀ A : Matrix2, ψ A =
      (⟨(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im⟩ : Quaternion ℝ)) →
  let T := fun x : V => ψ (matrixRead x)
  (∀ x, ρ (T x) = matrixRead x ∧ (T x).re = 0) ∧
  (∀ x y, T (x - y) = T x - T y ∧ T (x + y) = T x + T y ∧
    T (bracket x y) = T x * T y - T y * T x ∧
    ∀ c : ℝ, T (c • x) = c • T x) ∧
  ∀ J : Jet 2, weakJet J →
    ∀ O : Set E4, IsOpen O → O ⊆ Ball →
    ∀ F : E4 → V, (∀ᵐ z ∂(volume.restrict O), F z = J.1 z) →
    ∀ i : Fin 4, MemLp (fun z => T (J.2 i z)) 2 (volume.restrict O) ∧
      weakSixLocalDirection O (fun z => T (F z)) (fun z => T (J.2 i z)) i := by
  intro ρ ψ hρ hψ T
  obtain ⟨_, hleft, hmul, _, _, _, _, hLie, _⟩ :=
    the_ordered_quaternion_entries_are_faithful_multiplicative_and_recover_both_original_matrix_carriers
      ρ ψ hρ hψ
  have hread (x : V) : ρ (T x) = matrixRead x ∧ (T x).re = 0 :=
    model_reading ρ ψ hLie x
  have hrecover (x : V) : ρ (readLinear ψ x) = matrixRead x := by
    rw [read_apply]
    exact (hread x).1
  refine ⟨hread, ?_, ?_⟩
  · intro x y
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact map_sub (readLinear ψ) x y
    · exact map_add (readLinear ψ) x y
    · exact read_bracket ρ ψ hleft hmul hrecover x y
    · intro c
      exact map_smul (readLinear ψ) c x
  · intro J hJ O _hO hOB F hF i
    exact local_matrix_jet ψ J hJ O hOB F hF i

private theorem checkedExpected :
  ∀ (ρ : Quaternion ℝ →L[ℝ] Matrix2) (ψ : Matrix2 →L[ℝ] Quaternion ℝ),
    (∀ q : Quaternion ℝ,
      ρ q 0 0 = (q.re : ℂ) + (q.imI : ℂ) * Complex.I ∧
      ρ q 0 1 = (q.imJ : ℂ) + (q.imK : ℂ) * Complex.I ∧
      ρ q 1 0 = -star (ρ q 0 1) ∧ ρ q 1 1 = star (ρ q 0 0)) →
    (∀ A : Matrix2, ψ A =
      (⟨(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im⟩ : Quaternion ℝ)) →
  let T := fun x : V => ψ (matrixRead x)
  (∀ x, ρ (T x) = matrixRead x ∧ (T x).re = 0) ∧
  (∀ x y, T (x - y) = T x - T y ∧ T (x + y) = T x + T y ∧
    T (bracket x y) = T x * T y - T y * T x ∧
    ∀ c : ℝ, T (c • x) = c • T x) ∧
  ∀ J : Jet 2, weakJet J →
    ∀ O : Set E4, IsOpen O → O ⊆ Ball →
    ∀ F : E4 → V, (∀ᵐ z ∂(volume.restrict O), F z = J.1 z) →
    ∀ i : Fin 4, MemLp (fun z => T (J.2 i z)) 2 (volume.restrict O) ∧
      weakSixLocalDirection O (fun z => T (F z)) (fun z => T (J.2 i z)) i := the_actual_quaternion_read_takes_the_same_weak_jet_and_its_bracket_to_every_inner_open_set

end KnotHolonomy.ProofExecution20261113.OriginalTheActualQuaternionReadTakesTheSameWeakJetAndItsBracketToEveryInnerOpenSet
