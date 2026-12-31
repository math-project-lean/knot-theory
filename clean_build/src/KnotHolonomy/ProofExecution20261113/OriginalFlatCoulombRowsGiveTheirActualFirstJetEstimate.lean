import KnotHolonomy.ProofExecution20261113.OriginalCoulombGaugeHasItsActualFourCoordinateRows
import KnotHolonomy.ProofExecution20261113.OriginalUnitBallSecondWeakJetsHaveTheirActualSmoothCriticalCore
import KnotHolonomy.ProofExecution20261113.OriginalCoulombSameFieldHasItsActualHigherWeakJets

noncomputable section
open Set MeasureTheory
open scoped _root_.Topology ContDiff BigOperators
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false

namespace KnotHolonomy.ProofExecution20261113.OriginalFlatCoulombRowsGiveTheirActualFirstJetEstimate

open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4)
open OriginalCoulombGaugeHasItsActualFourCoordinateRows (flatPrincipal)
open OriginalUnitBallSecondWeakJetsHaveTheirActualSmoothCriticalCore (D)

def ExpectedActualFlatCoulombHasItsSymmetricNormalCoefficients : Prop :=
  ∀ i j k l : Fin 4,
    (∑ s : Fin 4, (flatPrincipal s j i * flatPrincipal s l k +
      flatPrincipal s l i * flatPrincipal s j k)) =
      if i = k ∧ j = l then (2 : ℝ) else 0

def ExpectedActualFlatCoulombNormalTestIsItsCoordinateLaplacian : Prop :=
  ∀ (f : Fin 4 → E4 → ℝ), (∀ i, ContDiff ℝ ∞ (f i)) → ∀ (i : Fin 4) (x : E4),
    (∑ s : Fin 4, ∑ j : Fin 4, flatPrincipal s j i *
      D (fun y => ∑ l : Fin 4, ∑ k : Fin 4, flatPrincipal s l k * D (f k) l y) j x) =
      ∑ j : Fin 4, D (D (f i) j) j x

def ExpectedActualComplexFlatCoulombRowsGiveEveryFirstJetEnergy : Prop :=
  ∀ (f : Fin 4 → E4 → ℂ),
    let L := fun (s : Fin 4) x =>
      ∑ j : Fin 4, ∑ i : Fin 4, (flatPrincipal s j i : ℂ) * D (f i) j x
    (∀ i, ContDiff ℝ ∞ (f i) ∧ HasCompactSupport (f i)) →
    (∀ s, Integrable (fun x => ‖L s x‖ ^ 2) volume) ∧
    (∀ i j, Integrable (fun x => ‖D (f i) j x‖ ^ 2) volume) ∧
    (∑ s : Fin 4, ∫ x : E4, ‖L s x‖ ^ 2) =
      ∑ i : Fin 4, ∑ j : Fin 4, ∫ x : E4, ‖D (f i) j x‖ ^ 2


open OriginalCoulombGaugeHasItsActualFourCoordinateRows (flatSymbol)
open private dx_smooth compact_of_support_subset from
  KnotHolonomy.ProofExecution20261113.OriginalCoulombSameFieldHasItsActualHigherWeakJets
open scoped InnerProductSpace

set_option maxHeartbeats 18000000

theorem the_actual_flat_coulomb_has_its_symmetric_normal_coefficients :
    ExpectedActualFlatCoulombHasItsSymmetricNormalCoefficients := by
  intro i j k l
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [flatPrincipal, flatSymbol, Fin.sum_univ_four, Pi.single, Function.update_apply, Fin.mk.injEq]

private theorem directional_smooth {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : E4 → W} (hf : ContDiff ℝ ∞ f) (j : Fin 4) : ContDiff ℝ ∞ (D f j) :=
  dx_smooth hf j

private theorem directional_commute {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : E4 → W} (hf : ContDiff ℝ ∞ f) (j l : Fin 4) (x : E4) :
    D (D f l) j x = D (D f j) l x := by
  let e := S4StereographicMetric.basis
  have hdf : DifferentiableAt ℝ (fderiv ℝ f) x :=
    ((hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp)) x
  have hD (a b : Fin 4) :
      D (D f b) a x = fderiv ℝ (fderiv ℝ f) x (e a) (e b) := by
    let ev : (E4 →L[ℝ] W) →L[ℝ] W := ContinuousLinearMap.apply ℝ W (e b)
    have hd := (ev.hasFDerivAt.comp x hdf.hasFDerivAt).fderiv
    change (fderiv ℝ (ev ∘ fderiv ℝ f) x) (e a) = _
    rw [hd]
    rfl
  rw [hD, hD]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by simp)).eq (e j) (e l)

private theorem flat_normal_laplacian {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (f : Fin 4 → E4 → W) (hf : ∀ i, ContDiff ℝ ∞ (f i)) (i : Fin 4) (x : E4) :
    (∑ s : Fin 4, ∑ j : Fin 4, flatPrincipal s j i •
      D (fun y => ∑ l : Fin 4, ∑ k : Fin 4, flatPrincipal s l k • D (f k) l y) j x) =
        ∑ j : Fin 4, D (D (f i) j) j x := by
  let a := fun j l k : Fin 4 => ∑ s : Fin 4, flatPrincipal s j i * flatPrincipal s l k
  let v := fun j l k : Fin 4 => D (D (f k) l) j x
  have hTerm (s l k : Fin 4) : ContDiff ℝ ∞ (fun y => flatPrincipal s l k • D (f k) l y) :=
    (directional_smooth (hf k) l).const_smul (flatPrincipal s l k)
  have hD (s j : Fin 4) :
      D (fun y => ∑ l : Fin 4, ∑ k : Fin 4, flatPrincipal s l k • D (f k) l y) j x =
        ∑ l : Fin 4, ∑ k : Fin 4, flatPrincipal s l k • v j l k := by
    have hPart (l : Fin 4) :
        ContDiff ℝ ∞ (fun y => ∑ k : Fin 4, flatPrincipal s l k • D (f k) l y) :=
      ContDiff.sum fun k _ => hTerm s l k
    unfold D
    rw [fderiv_fun_sum (fun l _ => (hPart l).differentiable (by simp) x),
      _root_.sum_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [fderiv_fun_sum (fun k _ => (hTerm s l k).differentiable (by simp) x),
      _root_.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [fderiv_fun_const_smul ((directional_smooth (hf k) l).differentiable (by simp) x)]
    rfl
  have hNormal :
      (∑ s : Fin 4, ∑ j : Fin 4, flatPrincipal s j i •
        D (fun y => ∑ l : Fin 4, ∑ k : Fin 4, flatPrincipal s l k • D (f k) l y) j x) =
          ∑ j : Fin 4, ∑ l : Fin 4, ∑ k : Fin 4, a j l k • v j l k := by
    simp_rw [hD, Finset.smul_sum, smul_smul, a, Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_comm
  have hReverse :
      (∑ j : Fin 4, ∑ l : Fin 4, ∑ k : Fin 4, a l j k • v j l k) =
        ∑ j : Fin 4, ∑ l : Fin 4, ∑ k : Fin 4, a j l k • v j l k := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ =>
      Finset.sum_congr rfl fun k _ => ?_
    exact congrArg (a j l k • ·) (directional_commute (hf k) l j x)
  have hCoeff (j l k : Fin 4) : a j l k + a l j k = if i = k ∧ j = l then 2 else 0 := by
    simpa only [a, Finset.sum_add_distrib] using
      the_actual_flat_coulomb_has_its_symmetric_normal_coefficients i j k l
  have hCollapse (j l : Fin 4) :
      (∑ k : Fin 4, (a j l k + a l j k) • v j l k) =
        if j = l then (2 : ℝ) • v j j i else 0 := by
    by_cases hjl : j = l
    · subst l
      simp [hCoeff, ite_smul]
    · simp [hCoeff, hjl]
  rw [hNormal]
  apply smul_right_injective W (two_ne_zero : (2 : ℝ) ≠ 0)
  have hAdd :
      (2 : ℝ) • (∑ j : Fin 4, ∑ l : Fin 4, ∑ k : Fin 4, a j l k • v j l k) =
        ∑ j : Fin 4, ∑ l : Fin 4, ∑ k : Fin 4, (a j l k + a l j k) • v j l k := by
    simp only [two_smul, add_smul, Finset.sum_add_distrib, hReverse]
  change (2 : ℝ) • (∑ j : Fin 4, ∑ l : Fin 4, ∑ k : Fin 4, a j l k • v j l k) =
    (2 : ℝ) • (∑ j : Fin 4, v j j i)
  rw [hAdd, Finset.smul_sum]
  simp [hCollapse]

theorem the_actual_flat_coulomb_normal_test_is_its_coordinate_laplacian :
    ExpectedActualFlatCoulombNormalTestIsItsCoordinateLaplacian := by
  intro f hf i x
  simpa only [smul_eq_mul] using flat_normal_laplacian f hf i x


private theorem directional_clm {W Z : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (C : W →L[ℝ] Z)
    {f : E4 → W} (hf : ContDiff ℝ ∞ f) (j : Fin 4) (x : E4) :
    D (fun y => C (f y)) j x = C (D f j x) := by
  have hd := (C.hasFDerivAt.comp x (hf.differentiable (by simp) x).hasFDerivAt).fderiv
  change (fderiv ℝ (C ∘ f) x) (S4StereographicMetric.basis j) = _
  rw [hd]
  rfl

private def flatRows (f : Fin 4 → E4 → ℂ) (s : Fin 4) (x : E4) : ℂ :=
  ∑ j : Fin 4, ∑ i : Fin 4, flatPrincipal s j i • D (f i) j x

private theorem flat_rows_smooth {f : Fin 4 → E4 → ℂ}
    (hf : ∀ i, ContDiff ℝ ∞ (f i)) (s : Fin 4) : ContDiff ℝ ∞ (flatRows f s) :=
  ContDiff.sum fun j _ => ContDiff.sum fun i _ =>
    (directional_smooth (hf i) j).const_smul (flatPrincipal s j i)

private theorem complex_flat_normal (f : Fin 4 → E4 → ℂ)
    (hf : ∀ i, ContDiff ℝ ∞ (f i)) (i : Fin 4) (x : E4) :
    (∑ s : Fin 4, ∑ j : Fin 4, flatPrincipal s j i • D (flatRows f s) j x) =
      ∑ j : Fin 4, D (D (f i) j) j x := by
  have project (C : ℂ →L[ℝ] ℝ) :
      C (∑ s : Fin 4, ∑ j : Fin 4, flatPrincipal s j i • D (flatRows f s) j x) =
        C (∑ j : Fin 4, D (D (f i) j) j x) := by
    let fc := fun k y => C (f k y)
    have hRow (s : Fin 4) : (fun y => C (flatRows f s y)) =
        (fun y => ∑ l : Fin 4, ∑ k : Fin 4, flatPrincipal s l k * D (fc k) l y) := by
      funext y
      simp only [flatRows, map_sum, map_smul]
      refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
      rw [← directional_clm C (hf k) l y]
      rfl
    have hRowDerivative (s j : Fin 4) :
        C (D (flatRows f s) j x) =
          D (fun y => ∑ l : Fin 4, ∑ k : Fin 4, flatPrincipal s l k * D (fc k) l y) j x := by
      rw [← directional_clm C (flat_rows_smooth hf s) j x, hRow s]
    have hJet (j : Fin 4) : C (D (D (f i) j) j x) = D (D (fc i) j) j x := by
      rw [← directional_clm C (directional_smooth (hf i) j) j x]
      have hPointwise : (fun y => C (D (f i) j y)) = D (fc i) j :=
        funext fun y => (directional_clm C (hf i) j y).symm
      rw [hPointwise]
    simp_rw [map_sum, map_smul, smul_eq_mul, hRowDerivative, hJet]
    exact the_actual_flat_coulomb_normal_test_is_its_coordinate_laplacian
      fc (fun k => C.contDiff.comp (hf k)) i x
  exact Complex.ext (project Complex.reCLM) (project Complex.imCLM)

private theorem compact_inner_integrable {f g : E4 → ℂ} (hf : Continuous f) (hg : Continuous g)
    (hfc : HasCompactSupport f) :
    Integrable (fun x => inner ℝ (f x) (g x)) volume := by
  refine (hf.inner hg).integrable_of_hasCompactSupport (compact_of_support_subset hfc ?_)
  intro x hx hZero
  exact hx (by
    change inner ℝ (f x) (g x) = 0
    rw [hZero, inner_zero_left])

private theorem directional_ibp {f g : E4 → ℂ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hfc : HasCompactSupport f) (j : Fin 4) :
    (∫ x, inner ℝ (D f j x) (g x)) = -(∫ x, inner ℝ (f x) (D g j x)) := by
  have hDf := directional_smooth hf j
  have hDg := directional_smooth hg j
  have hDfC : HasCompactSupport (D f j) := hfc.fderiv_apply ℝ (S4StereographicMetric.basis j)
  have hParts := integral_bilinear_fderiv_right_eq_neg_left_of_integrable
    (B := innerSL ℝ) (μ := (volume : Measure E4)) (v := S4StereographicMetric.basis j)
    (compact_inner_integrable hDf.continuous hg.continuous hDfC)
    (compact_inner_integrable hf.continuous hDg.continuous hfc)
    (compact_inner_integrable hf.continuous hg.continuous hfc)
    (fun x _ => hf.differentiable (by simp) x)
    (fun x _ => hg.differentiable (by simp) x)
  exact neg_eq_iff_eq_neg.mp hParts.symm

private theorem compact_support_sum {ι : Type} [Fintype ι] (f : ι → E4 → ℂ)
    (hf : ∀ i, HasCompactSupport (f i)) : HasCompactSupport (fun x => ∑ i, f i x) := by
  have hSum : (∑ i, f i) = fun x => ∑ i, f i x :=
    funext fun x => Finset.sum_apply x Finset.univ f
  rw [← hSum]
  exact HasCompactSupport.finset_sum fun i _ => hf i

private theorem compact_square_integrable {g : E4 → ℂ} (hg : Continuous g) (hgc : HasCompactSupport g) :
    Integrable (fun x => ‖g x‖ ^ 2) volume := by
  simpa only [real_inner_self_eq_norm_sq] using compact_inner_integrable hg hg hgc

theorem the_actual_complex_flat_coulomb_rows_give_every_first_jet_energy :
    ExpectedActualComplexFlatCoulombRowsGiveEveryFirstJetEnergy := by
  intro f L hf
  have hL : L = flatRows f := by
    funext s x
    simp only [L, flatRows, Complex.real_smul]
  rw [hL]
  let G := flatRows f
  have hGs : ∀ s, ContDiff ℝ ∞ (G s) := flat_rows_smooth (fun i => (hf i).1)
  have hDs (i j : Fin 4) := directional_smooth (hf i).1 j
  have hDc (i j : Fin 4) : HasCompactSupport (D (f i) j) :=
    (hf i).2.fderiv_apply ℝ (S4StereographicMetric.basis j)
  have hTermC (s j i : Fin 4) :
      HasCompactSupport (fun x => flatPrincipal s j i • D (f i) j x) :=
    (hDc i j).smul_left (f := fun _ : E4 => flatPrincipal s j i)
  have hGc (s : Fin 4) : HasCompactSupport (G s) := by
    change HasCompactSupport (fun x => ∑ j : Fin 4, ∑ i : Fin 4, flatPrincipal s j i • D (f i) j x)
    exact compact_support_sum _ fun j => compact_support_sum _ fun i => hTermC s j i
  refine ⟨fun s => compact_square_integrable (hGs s).continuous (hGc s),
    fun i j => compact_square_integrable (hDs i j).continuous (hDc i j), ?_⟩
  let T := fun (s j i : Fin 4) (x : E4) =>
    inner ℝ (f i x) (flatPrincipal s j i • D (G s) j x)
  have hT (s j i : Fin 4) : Integrable (T s j i) volume :=
    compact_inner_integrable (hf i).1.continuous
      ((directional_smooth (hGs s) j).const_smul (flatPrincipal s j i)).continuous (hf i).2
  have hTerm (s j i : Fin 4) :
      (∫ x, inner ℝ (flatPrincipal s j i • D (f i) j x) (G s x)) =
        -(∫ x, T s j i x) := by
    let a := flatPrincipal s j i
    calc
      _ = a * ∫ x, inner ℝ (D (f i) j x) (G s x) := by
        simp only [a, real_inner_smul_left, integral_const_mul]
      _ = a * -(∫ x, inner ℝ (f i x) (D (G s) j x)) := by
        rw [directional_ibp (hf i).1 (hGs s) (hf i).2 j]
      _ = _ := by simp only [T, real_inner_smul_right, integral_const_mul, a, mul_neg]
  have hRow (s : Fin 4) :
      (∫ x, ‖G s x‖ ^ 2) = -(∑ j : Fin 4, ∑ i : Fin 4, ∫ x, T s j i x) := by
    have hInt (j i : Fin 4) :
        Integrable (fun x => inner ℝ (flatPrincipal s j i • D (f i) j x) (G s x)) volume :=
      compact_inner_integrable ((hDs i j).const_smul (flatPrincipal s j i)).continuous
        (hGs s).continuous (hTermC s j i)
    have hRead (x : E4) :
        ‖G s x‖ ^ 2 =
          ∑ j : Fin 4, ∑ i : Fin 4, inner ℝ (flatPrincipal s j i • D (f i) j x) (G s x) := by
      rw [← real_inner_self_eq_norm_sq]
      change inner ℝ (∑ j : Fin 4, ∑ i : Fin 4, flatPrincipal s j i • D (f i) j x) (G s x) = _
      simp_rw [sum_inner]
    simp_rw [hRead]
    rw [integral_finsetSum _ (fun j _ => integrable_finsetSum _ (fun i _ => hInt j i))]
    simp_rw [integral_finsetSum _ (fun i _ => hInt _ i), hTerm s, Finset.sum_neg_distrib]
  have hJoin (i : Fin 4) :
      (∑ s : Fin 4, ∑ j : Fin 4, ∫ x, T s j i x) =
        ∫ x, inner ℝ (f i x) (∑ s : Fin 4, ∑ j : Fin 4, flatPrincipal s j i • D (G s) j x) := by
    simp_rw [inner_sum]
    change _ = ∫ x, ∑ s : Fin 4, ∑ j : Fin 4, T s j i x
    rw [integral_finsetSum _ (fun s _ => integrable_finsetSum _ (fun j _ => hT s j i))]
    exact Finset.sum_congr rfl fun s _ => (integral_finsetSum _ (fun j _ => hT s j i)).symm
  have hJetEnergy (i : Fin 4) :
      -(∫ x, inner ℝ (f i x) (∑ j : Fin 4, D (D (f i) j) j x)) =
        ∑ j : Fin 4, ∫ x, ‖D (f i) j x‖ ^ 2 := by
    have hInt (j : Fin 4) : Integrable (fun x => inner ℝ (f i x) (D (D (f i) j) j x)) volume :=
      compact_inner_integrable (hf i).1.continuous (directional_smooth (hDs i j) j).continuous (hf i).2
    simp_rw [inner_sum]
    rw [integral_finsetSum _ (fun j _ => hInt j), ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simpa only [real_inner_self_eq_norm_sq] using
      (directional_ibp (hf i).1 (hDs i j) (hf i).2 j).symm
  change (∑ s : Fin 4, ∫ x, ‖G s x‖ ^ 2) = _
  calc
    _ = -(∑ s : Fin 4, ∑ j : Fin 4, ∑ i : Fin 4, ∫ x, T s j i x) := by
      simp only [hRow, Finset.sum_neg_distrib]
    _ = -(∑ i : Fin 4, ∑ s : Fin 4, ∑ j : Fin 4, ∫ x, T s j i x) := by
      congr 1
      calc
        _ = ∑ s : Fin 4, ∑ i : Fin 4, ∑ j : Fin 4, ∫ x, T s j i x :=
          Finset.sum_congr rfl fun s _ => Finset.sum_comm
        _ = _ := Finset.sum_comm
    _ = -(∑ i : Fin 4, ∫ x, inner ℝ (f i x) (∑ j : Fin 4, D (D (f i) j) j x)) := by
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hJoin]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x =>
        congrArg (inner ℝ (f i x)) (complex_flat_normal f (fun k => (hf k).1) i x)
    _ = _ := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => hJetEnergy i


end KnotHolonomy.ProofExecution20261113.OriginalFlatCoulombRowsGiveTheirActualFirstJetEstimate

