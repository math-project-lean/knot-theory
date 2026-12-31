import KnotHolonomy.ProofExecution20261113.OriginalFlatBesovDataHasItsActualMollifiedNeumannLift

noncomputable section
open Filter Set MeasureTheory
open scoped _root_.Topology MeasureTheory ContDiff BigOperators ENNReal NNReal InnerProductSpace Matrix
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

namespace KnotHolonomy.ProofExecution20261113.OriginalFlatNormalLiftStaysInsideTheSamePhysicalCollar

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1054:{stage}:NOT_PASS {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_a5828b72ce62_B1054_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B1054" then
    IO.FS.withFile "B1054_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else
    pure ()

run_cmd recordBoundary "IMPORTS_READY"


open Metric Function

set_option backward.isDefEq.respectTransparency false

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev X := E3 × ℝ
private abbrev b3 := EuclideanSpace.basisFun (Fin 3) ℝ
private abbrev m : Measure E3 := volume
private abbrev slabMeasure : Measure X := m.prod ((volume : Measure ℝ).restrict (Ioo 0 1))
private abbrev dir : Fin 4 → X := Fin.cases (0,1) (fun i : Fin 3 => (b3 i,0))
private abbrev δ (i : Fin 4) : ℝ := (dir i).2
private abbrev D (f : X → ℝ) (i : Fin 4) (a : X) := fderiv ℝ f a (dir i)
private abbrev powAbs (p a : ℝ) : ℝ≥0∞ := ENNReal.ofReal (|a| ^ p)
private abbrev pen (a b : ℝ) : ℝ≥0∞ := ENNReal.ofReal (a ^ b)
private abbrev m0 (p : ℝ) (u : X → ℝ) :=
  ∫⁻ x : X, powAbs p (u x) ∂slabMeasure
private abbrev slab2 (p : ℝ) (u : X → ℝ) :=
  m0 p u + (∑ i : Fin 4, m0 p (D u i)) + ∑ i : Fin 4, ∑ j : Fin 4, m0 p (D (D u i) j)
private abbrev timeMul (ψ : ℝ → ℝ) : X → ℝ := fun x => ψ x.2

private theorem δ_bound (i : Fin 4) : |δ i| ≤ 1 := by
  refine Fin.cases ?_ (fun j => ?_) i
  · change |(1 : ℝ)| ≤ 1
    norm_num
  · change |(0 : ℝ)| ≤ 1
    norm_num

private theorem D_smooth {f : X → ℝ} (hf : ContDiff ℝ ∞ f) (i : Fin 4) :
    ContDiff ℝ ∞ (D f i) :=
  (contDiff_infty_iff_fderiv.mp hf).2.clm_apply contDiff_const

private theorem D_add {f g : X → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (i : Fin 4) (a : X) : D (fun x => f x + g x) i a = D f i a + D g i a :=
  congrArg (fun L : X →L[ℝ] ℝ => L (dir i)) ((hf a).hasFDerivAt.add (hg a).hasFDerivAt).fderiv

private theorem D_mul {f g : X → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (i : Fin 4) (a : X) : D (fun x => f x*g x) i a = D f i a*g a + f a*D g i a := by
  have h := congrArg (fun L : X →L[ℝ] ℝ => L (dir i))
    ((hf a).hasFDerivAt.mul (hg a).hasFDerivAt).fderiv
  change fderiv ℝ (f*g) a (dir i) = (fderiv ℝ f a (dir i))*g a + f a*(fderiv ℝ g a (dir i))
  simpa only [Pi.mul_apply,add_apply,smul_apply,smul_eq_mul,add_comm,mul_comm] using h

private theorem D_time {c : ℝ → ℝ} (hc : Differentiable ℝ c) (i : Fin 4) (a : X) :
    D (timeMul c) i a = deriv c a.2 * δ i := by
  have hs : HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ E3 ℝ) a :=
    (ContinuousLinearMap.snd ℝ E3 ℝ).hasFDerivAt
  have he : fderiv ℝ (fun x : X => c x.2) a = _ :=
    ((hc a.2).hasDerivAt.comp_hasFDerivAt a hs).fderiv
  change fderiv ℝ (fun x : X => c x.2) a (dir i) = _
  rw [he]
  simp [smul_eq_mul,δ]

private theorem D_time_twice {c : ℝ → ℝ} (hc : ContDiff ℝ ∞ c) (i j : Fin 4) (a : X) :
    D (D (timeMul c) i) j a = deriv (deriv c) a.2 * δ i * δ j := by
  have hδ : Differentiable ℝ (deriv c) :=
    (contDiff_infty_iff_deriv.mp hc).2.differentiable (by simp)
  have he : D (timeMul c) i = timeMul (fun t => deriv c t * δ i) :=
    funext (D_time (hc.differentiable (by simp)) i)
  have hd : Differentiable ℝ (fun t => deriv c t * δ i) := hδ.mul_const _
  have hDer : deriv (fun t => deriv c t * δ i) a.2 = deriv (deriv c) a.2 * δ i :=
    ((hδ a.2).hasDerivAt.mul_const _).deriv
  rw [he,D_time hd,hDer]

private theorem D_product_twice {f g : X → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (i j : Fin 4) (a : X) :
    D (D (fun x => f x*g x) i) j a =
      D (D f i) j a*g a + D f i a*D g j a + D f j a*D g i a + f a*D (D g i) j a := by
  have hf0 := hf.differentiable (by simp)
  have hg0 := hg.differentiable (by simp)
  have hf1 := (D_smooth hf i).differentiable (by simp)
  have hg1 := (D_smooth hg i).differentiable (by simp)
  have he : D (fun x => f x*g x) i = fun x => D f i x*g x + f x*D g i x :=
    funext (D_mul hf0 hg0 i)
  have hleft : Differentiable ℝ (fun x => D f i x*g x) := hf1.mul hg0
  have hright : Differentiable ℝ (fun x => f x*D g i x) := hf0.mul hg1
  rw [he,D_add hleft hright j a,D_mul hf1 hg0 j a,D_mul hf0 hg1 j a]
  ring

private theorem compact_absolute_bound {f : ℝ → ℝ}
    (hf : Continuous f) (hc : HasCompactSupport f) :
    ∃ B ≥ (1:ℝ), ∀ x, |f x| ≤ B := by
  obtain ⟨M,hM⟩ := hc.bddAbove_image hf.abs.continuousOn
  refine ⟨max M 1, le_max_right _ _, fun x => ?_⟩
  by_cases hx : x ∈ tsupport f
  · exact (hM ⟨x,hx,rfl⟩).trans (le_max_left _ _)
  · have hz : f x = 0 := notMem_support.mp fun h => hx (subset_tsupport _ h)
    rw [hz,abs_zero]
    exact zero_le_one.trans (le_max_right _ _)

private theorem time_multiplier_bounds (ψ : ContDiffBump (0 : ℝ)) :
    ∃ B ≥ (1:ℝ),
      (∀ x, |timeMul ψ x| ≤ B) ∧
      (∀ i x, |D (timeMul ψ) i x| ≤ B) ∧
      ∀ i j x, |D (D (timeMul ψ) i) j x| ≤ B := by
  have hψ : ContDiff ℝ ∞ (ψ : ℝ → ℝ) := ψ.contDiff
  have hψ' := (contDiff_infty_iff_deriv.mp hψ).2
  have hψ'' := (contDiff_infty_iff_deriv.mp hψ').2
  obtain ⟨B0,hB0,h0⟩ := compact_absolute_bound hψ.continuous ψ.hasCompactSupport
  obtain ⟨B1,_,h1⟩ := compact_absolute_bound hψ'.continuous ψ.hasCompactSupport.deriv
  obtain ⟨B2,_,h2⟩ := compact_absolute_bound hψ''.continuous ψ.hasCompactSupport.deriv.deriv
  let B := max B0 (max B1 B2)
  have hB0' : B0 ≤ B := le_max_left _ _
  have hB1' : B1 ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hB2' : B2 ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨B,hB0.trans hB0',fun x => (h0 x.2).trans hB0',?_,?_⟩
  · intro i x
    rw [D_time (hψ.differentiable (by simp)),abs_mul]
    exact ((mul_le_mul_of_nonneg_left (δ_bound i) (abs_nonneg _)).trans_eq (mul_one _)).trans
      ((h1 x.2).trans hB1')
  · intro i j x
    rw [D_time_twice hψ,abs_mul,abs_mul]
    have h₁ : |deriv (deriv (ψ : ℝ → ℝ)) x.2| * |δ i| ≤ |deriv (deriv (ψ : ℝ → ℝ)) x.2| :=
      (mul_le_mul_of_nonneg_left (δ_bound i) (abs_nonneg _)).trans_eq (mul_one _)
    have h₂ : |deriv (deriv (ψ : ℝ → ℝ)) x.2| * |δ i| * |δ j| ≤
        |deriv (deriv (ψ : ℝ → ℝ)) x.2| * |δ i| :=
      (mul_le_mul_of_nonneg_left (δ_bound j) (mul_nonneg (abs_nonneg _) (abs_nonneg _))).trans_eq (mul_one _)
    exact h₂.trans (h₁.trans ((h2 x.2).trans hB2'))

run_cmd recordBoundary "EXACT_TIME_PRODUCT_RULE_AND_COMPACT_MULTIPLIER_DERIVATIVE_BOUNDS"



private theorem mpow_meas (p : ℝ) : Measurable (powAbs p) := by fun_prop
private theorem pen_meas (p : ℝ) : Measurable (fun z : ℝ => pen z p) := by fun_prop

private theorem power_mul_arg (p : ℝ) (a b : ℝ) :
    powAbs p (a*b) = powAbs p a * powAbs p b := by
  unfold powAbs
  rw [abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _),
    ENNReal.ofReal_mul (Real.rpow_nonneg (abs_nonneg _) _)]

private theorem power_bound {p a M : ℝ} (hp : 0 ≤ p) (ha : |a| ≤ M) :
    powAbs p a ≤ pen M p :=
  ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (abs_nonneg _) ha hp)

private theorem powAbs_sum_bound {ι : Type*} [Fintype ι] [Nonempty ι]
    (p : ℝ) (hp : 0 ≤ p) (a : ι → ℝ) :
    powAbs p (∑ i, a i) ≤ pen (Fintype.card ι : ℝ) p * ∑ i, powAbs p (a i) := by
  classical
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ (fun i => |a i|) Finset.univ_nonempty
  have h : |∑ i, a i| ≤ (Fintype.card ι : ℝ) * |a j| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      (∑ i, |a i|) ≤ ∑ _ : ι, |a j| := Finset.sum_le_sum hj
      _ = _ := by simp
  refine (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (abs_nonneg _) h hp)).trans ?_
  change pen ((Fintype.card ι : ℝ) * |a j|) p ≤ _
  unfold pen
  rw [Real.mul_rpow (Nat.cast_nonneg _) (abs_nonneg _),
    ENNReal.ofReal_mul (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
  gcongr
  exact Finset.single_le_sum (f := fun i => powAbs p (a i))
    (fun _ _ => zero_le) (Finset.mem_univ j)

private theorem m0_sum_bound {ι : Type*} [Fintype ι] [Nonempty ι]
    (p : ℝ) (hp : 0 ≤ p) (u : ι → X → ℝ) (hu : ∀ i, Measurable (u i)) :
    m0 p (fun a => ∑ i, u i a) ≤ pen (Fintype.card ι : ℝ) p * ∑ i, m0 p (u i) := by
  refine (lintegral_mono fun a => powAbs_sum_bound p hp (fun i => u i a)).trans_eq ?_
  have h (i : ι) : Measurable (fun a : X => powAbs p (u i a)) := (mpow_meas p).comp (hu i)
  rw [lintegral_const_mul (f := fun a : X => ∑ i, powAbs p (u i a)) _
    (Finset.measurable_sum _ (fun i _ => h i)),lintegral_finsetSum Finset.univ (fun i _ => h i)]

private theorem m0_sum_const {ι : Type*} [Fintype ι] [Nonempty ι]
    (p : ℝ) (hp : 0 ≤ p) (u : ι → X → ℝ) (hu : ∀ i, Measurable (u i))
    (C : ℝ≥0∞) (hC : ∀ i, m0 p (u i) ≤ C) :
    m0 p (fun a => ∑ i, u i a) ≤ pen (Fintype.card ι : ℝ) p * ((Fintype.card ι : ℝ≥0∞) * C) := by
  refine (m0_sum_bound p hp u hu).trans ?_
  have h : (∑ i, m0 p (u i)) ≤ ∑ _ : ι, C := Finset.sum_le_sum fun i _ => hC i
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at h
  exact mul_le_mul' le_rfl h

private theorem product_moment_bound (p : ℝ) (hp : 0 ≤ p) {B : ℝ} {w f : X → ℝ}
    (hw : ∀ x, |w x| ≤ B) (hf : Measurable f) :
    m0 p (fun x => w x*f x) ≤ pen B p * m0 p f := by
  calc
    _ ≤ ∫⁻ x : X, pen B p * powAbs p (f x) ∂slabMeasure := by
      apply lintegral_mono
      intro x
      change powAbs p (w x*f x) ≤ _
      rw [power_mul_arg]
      exact mul_le_mul' (power_bound hp (hw x)) le_rfl
    _ = _ := lintegral_const_mul _ ((mpow_meas p).comp hf)

private theorem multiplier_slab_bound (p : ℝ) (hp : 0 ≤ p) {w : X → ℝ}
    (hw : ContDiff ℝ ∞ w) (B : ℝ)
    (h0 : ∀ x, |w x| ≤ B) (h1 : ∀ i x, |D w i x| ≤ B)
    (h2 : ∀ i j x, |D (D w i) j x| ≤ B) :
    ∃ C : ℝ≥0∞, 0 < C ∧ C ≠ ⊤ ∧
      ∀ f : X → ℝ, ContDiff ℝ ∞ f → slab2 p (fun x => w x*f x) ≤ C * slab2 p f := by
  let K0 := pen B p
  let K1 := pen 2 p * (2*K0)
  let K2 := pen 4 p * (4*K0)
  let C := 1 + K0 + 4*K1 + 4*(4*K2)
  have hK0 : K0 ≠ ⊤ := ENNReal.ofReal_ne_top
  have hK1 : K1 ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top (by simp) hK0)
  have hK2 : K2 ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top (by simp) hK0)
  have hC : C ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr
      ⟨ENNReal.add_ne_top.mpr ⟨by simp,hK0⟩,ENNReal.mul_ne_top (by simp) hK1⟩,
      ENNReal.mul_ne_top (by simp) (ENNReal.mul_ne_top (by simp) hK2)⟩
  refine ⟨C,by dsimp only [C]; positivity,hC,?_⟩
  intro f hf
  let S := slab2 p f
  let v := fun x => w x * f x
  have hF0 : m0 p f ≤ S := by
    dsimp only [S,slab2]
    exact (le_add_of_nonneg_right zero_le).trans (le_add_of_nonneg_right zero_le)
  have hF1 (i : Fin 4) : m0 p (D f i) ≤ S := by
    have h : m0 p (D f i) ≤ ∑ j : Fin 4, m0 p (D f j) :=
      Finset.single_le_sum (f := fun j : Fin 4 => m0 p (D f j)) (fun j _ => zero_le) (Finset.mem_univ i)
    exact h.trans ((le_add_of_nonneg_left zero_le).trans (le_add_of_nonneg_right zero_le))
  have hF2 (i j : Fin 4) : m0 p (D (D f i) j) ≤ S := by
    have h : m0 p (D (D f i) j) ≤ ∑ k : Fin 4, m0 p (D (D f i) k) :=
      Finset.single_le_sum (f := fun k : Fin 4 => m0 p (D (D f i) k)) (fun k _ => zero_le) (Finset.mem_univ j)
    have h' : (∑ k : Fin 4, m0 p (D (D f i) k)) ≤
        ∑ l : Fin 4, ∑ k : Fin 4, m0 p (D (D f l) k) :=
      Finset.single_le_sum (f := fun l : Fin 4 => ∑ k : Fin 4, m0 p (D (D f l) k)) (fun l _ => zero_le) (Finset.mem_univ i)
    exact h.trans (h'.trans (le_add_of_nonneg_left zero_le))
  have hTerm (c g : X → ℝ) (hc : ∀ x, |c x| ≤ B) (hg : ContDiff ℝ ∞ g)
      (hG : m0 p g ≤ S) : m0 p (fun x => c x*g x) ≤ K0*S :=
    (product_moment_bound p hp hc hg.continuous.measurable).trans (mul_le_mul' le_rfl hG)
  have hValue : m0 p v ≤ K0*S := hTerm w f h0 hf hF0
  have hFirst (i : Fin 4) : m0 p (D v i) ≤ K1*S := by
    let a : Fin 2 → X → ℝ := ![fun x => D w i x*f x,fun x => w x*D f i x]
    have hM0 : Measurable (a 0) := ((D_smooth hw i).mul hf).continuous.measurable
    have hM1 : Measurable (a 1) := (hw.mul (D_smooth hf i)).continuous.measurable
    have hA0 : m0 p (a 0) ≤ K0*S := hTerm _ _ (h1 i) hf hF0
    have hA1 : m0 p (a 1) ≤ K0*S := hTerm _ _ h0 (D_smooth hf i) (hF1 i)
    have he : D v i = fun x => ∑ j, a j x := by
      funext x
      rw [Fin.sum_univ_two]
      exact D_mul (hw.differentiable (by simp)) (hf.differentiable (by simp)) i x
    rw [he]
    refine (m0_sum_const p hp a (fun j => by fin_cases j; exact hM0; exact hM1)
      (K0*S) (fun j => by fin_cases j; exact hA0; exact hA1)).trans_eq ?_
    simp [K1,mul_assoc]
  have hSecond (i j : Fin 4) : m0 p (D (D v i) j) ≤ K2*S := by
    let a : Fin 4 → X → ℝ := ![fun x => D (D w i) j x*f x,fun x => D w i x*D f j x,
      fun x => D w j x*D f i x,fun x => w x*D (D f i) j x]
    have hM0 : Measurable (a 0) := ((D_smooth (D_smooth hw i) j).mul hf).continuous.measurable
    have hM1 : Measurable (a 1) := ((D_smooth hw i).mul (D_smooth hf j)).continuous.measurable
    have hM2 : Measurable (a 2) := ((D_smooth hw j).mul (D_smooth hf i)).continuous.measurable
    have hM3 : Measurable (a 3) := (hw.mul (D_smooth (D_smooth hf i) j)).continuous.measurable
    have hA0 : m0 p (a 0) ≤ K0*S := hTerm _ _ (h2 i j) hf hF0
    have hA1 : m0 p (a 1) ≤ K0*S := hTerm _ _ (h1 i) (D_smooth hf j) (hF1 j)
    have hA2 : m0 p (a 2) ≤ K0*S := hTerm _ _ (h1 j) (D_smooth hf i) (hF1 i)
    have hA3 : m0 p (a 3) ≤ K0*S := hTerm _ _ h0 (D_smooth (D_smooth hf i) j) (hF2 i j)
    have he : D (D v i) j = fun x => ∑ k, a k x := by
      funext x
      rw [Fin.sum_univ_four]
      exact D_product_twice hw hf i j x
    rw [he]
    refine (m0_sum_const p hp a (fun k => by fin_cases k; exact hM0; exact hM1; exact hM2; exact hM3)
      (K0*S) (fun k => by fin_cases k; exact hA0; exact hA1; exact hA2; exact hA3)).trans_eq ?_
    simp [K2,mul_assoc]
  have hFirstSum : (∑ i : Fin 4, m0 p (D v i)) ≤ 4*(K1*S) := by
    calc
      _ ≤ ∑ _ : Fin 4, K1*S := Finset.sum_le_sum fun i _ => hFirst i
      _ = _ := by simp [nsmul_eq_mul]
  have hSecondSum : (∑ i : Fin 4, ∑ j : Fin 4, m0 p (D (D v i) j)) ≤ 4*(4*(K2*S)) := by
    calc
      _ ≤ ∑ _ : Fin 4, ∑ _ : Fin 4, K2*S :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hSecond i j
      _ = _ := by simp [nsmul_eq_mul]
  change slab2 p v ≤ C*S
  calc
    _ ≤ K0*S + 4*(K1*S) + 4*(4*(K2*S)) := add_le_add (add_le_add hValue hFirstSum) hSecondSum
    _ ≤ _ := by
      have h : K0*S + 4*(K1*S) + 4*(4*(K2*S)) + S = C*S := by
        dsimp only [C]
        ring
      exact (le_add_of_nonneg_right zero_le).trans_eq h

run_cmd recordBoundary "ALL_ORIGINAL_SLAB_MOMENTS_HAVE_ONE_FINITE_POSITIVE_MULTIPLIER_BOUND"




private abbrev atom (η h : E3 → ℝ) (x : X) :=
  ∫ z, η z * h (x.1-x.2•z) ∂m
private abbrev lift (ψ : ℝ → ℝ) (η h : E3 → ℝ) : X → ℝ :=
  fun x => -(ψ x.2*x.2)*atom η h x

private theorem lift_eq_product (ψ χ : ContDiffBump (0 : ℝ))
    (hRad : ψ.rOut ≤ χ.rIn) (η h : E3 → ℝ) :
    lift ψ η h = fun x => timeMul ψ x * lift χ η h x := by
  funext x
  by_cases hz : ψ x.2 = 0
  · simp only [lift,timeMul,hz,zero_mul,neg_zero]
  · have hBall : x.2 ∈ closedBall (0:ℝ) ψ.rOut := by
      rw [← ψ.tsupport_eq]
      exact subset_tsupport _ hz
    have ho : χ x.2 = 1 := χ.one_of_mem_closedBall
      (mem_closedBall_zero_iff.mpr ((mem_closedBall_zero_iff.mp hBall).trans hRad))
    simp only [lift,timeMul,ho,one_mul]
    ring

private theorem lift_support (ψ : ContDiffBump (0 : ℝ)) {r : ℝ} {η h : E3 → ℝ}
    (hη : tsupport η ⊆ closedBall 0 1) (hh : tsupport h ⊆ closedBall 0 r) :
    tsupport (lift ψ η h) ⊆ closedBall (0:E3) (r+ψ.rOut) ×ˢ Icc (-ψ.rOut) ψ.rOut := by
  apply closure_minimal _ (isClosed_closedBall.prod isClosed_Icc)
  intro x hx
  have hψ : ψ x.2 ≠ 0 := by
    intro hz
    exact hx (by simp [lift,hz])
  have ht : |x.2| ≤ ψ.rOut := by
    have hB : x.2 ∈ closedBall (0:ℝ) ψ.rOut := by
      rw [← ψ.tsupport_eq]
      exact subset_tsupport _ hψ
    exact (Real.norm_eq_abs x.2) ▸ (mem_closedBall_zero_iff.mp hB)
  refine ⟨?_,abs_le.mp ht⟩
  by_contra hy
  have hy' : r+ψ.rOut < ‖x.1‖ := lt_of_not_ge
    (fun hR => hy (mem_closedBall_zero_iff.mpr hR))
  have hInt : atom η h x = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards with z
    change η z * h (x.1-x.2•z) = 0
    by_cases hz : η z = 0
    · rw [hz,zero_mul]
    · have hz' : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp (hη (subset_tsupport _ hz))
      have hs : ‖x.2•z‖ ≤ ψ.rOut := by
        rw [norm_smul,Real.norm_eq_abs]
        exact ((mul_le_mul_of_nonneg_left hz' (abs_nonneg x.2)).trans_eq (mul_one _)).trans ht
      have hk := (le_abs_self (‖x.1‖-‖x.2•z‖)).trans (abs_norm_sub_norm_le x.1 (x.2•z))
      have hd : r < ‖x.1-x.2•z‖ := by linarith
      have hzero : h (x.1-x.2•z) = 0 := notMem_support.mp fun hh' =>
        (not_le_of_gt hd) (mem_closedBall_zero_iff.mp (hh (subset_tsupport _ hh')))
      rw [hzero,mul_zero]
  exact hx (by simp only [lift,hInt,mul_zero])

private theorem lift_trace_preserved (ψ χ : ContDiffBump (0 : ℝ))
    (hRad : ψ.rOut ≤ χ.rIn) (η h : E3 → ℝ) (y : E3) :
    lift ψ η h (y,0) = lift χ η h (y,0) ∧
      fderiv ℝ (lift ψ η h) (y,0) (0,1) = fderiv ℝ (lift χ η h) (y,0) (0,1) := by
  have hNear : Prod.snd ⁻¹' ball (0 : ℝ) ψ.rIn ∈ 𝓝 ((y,0):X) :=
    (isOpen_ball.preimage continuous_snd).mem_nhds (by simpa using ψ.rIn_pos)
  have he : lift ψ η h =ᶠ[𝓝 ((y,0):X)] lift χ η h := by
    filter_upwards [hNear] with x hx
    have hn : x.2 ∈ ball (0:ℝ) ψ.rIn := hx
    have hψ : ψ x.2 = 1 := ψ.one_of_mem_closedBall (ball_subset_closedBall hn)
    rw [congrFun (lift_eq_product ψ χ hRad η h) x]
    simp only [timeMul,hψ,one_mul]
  exact ⟨he.self_of_nhds,congrArg (fun L : X →L[ℝ] ℝ => L (0,1)) he.fderiv_eq⟩

run_cmd recordBoundary "SAME_MOLLIFIER_EXACT_SUPPORT_PRODUCT_AND_NORMAL_TRACE"


set_option linter.unusedTactic false in
theorem the_original_mollified_lift_has_small_collar_support_and_its_same_boundary_and_normal_trace :
let E3 := EuclideanSpace ℝ (Fin 3);
  let X := E3 × ℝ;
  let b := EuclideanSpace.basisFun (Fin 3) ℝ;
  let vol3 := (volume : Measure E3);
  let dvol := vol3.prod ((volume : Measure ℝ).restrict (Set.Ioo 0 1));
  let bvol := vol3.prod vol3;
  let time := fun (v : X → ℝ) (x : X) => fderiv ℝ v x (0,1);
  let space := fun (v : X → ℝ) (i : Fin 3) (x : X) => fderiv ℝ v x (b i,0);
  ∀ p : ℝ, 2 < p →
    let qpow := fun (r : ℝ) => ENNReal.ofReal (|r| ^ p);
    let boundary := fun (h : E3 → ℝ) =>
      (∫⁻ x : E3, qpow (h x) ∂vol3) +
        ∫⁻ a : E3 × E3, ENNReal.ofReal
          (|h (a.1+a.2) - h a.1| ^ p / ‖a.2‖ ^ (p+2)) ∂bvol;
    let dir : Fin 4 → X := Fin.cases (0,1) (fun i : Fin 3 => (b i,0));
    let D := fun (v : X → ℝ) (i : Fin 4) (x : X) => fderiv ℝ v x (dir i);
    let moment := fun (v : X → ℝ) => ∫⁻ x : X, qpow (v x) ∂dvol;
    let slab2 := fun v : X → ℝ => moment v + (∑ i : Fin 4, moment (D v i)) +
      ∑ i : Fin 4, ∑ j : Fin 4, moment (D (D v i) j);
    ∀ (r₀ r₁ : ℝ), 0 < r₀ → r₀ < r₁ → r₁ < 1 →
      ∃ (ε : ℝ) (ψ : ContDiffBump (0 : ℝ)) (η : E3 → ℝ) (A : ℝ),
        0 < ε ∧ 2 * ε ≤ 1/4 ∧ r₀ + 2 * ε < r₁ ∧
        ψ.rIn = ε ∧ ψ.rOut = 2 * ε ∧
        ContDiff ℝ ∞ η ∧ (∀ z, 0 ≤ η z) ∧ tsupport η ⊆ Metric.closedBall 0 1 ∧
        (∫ z, η z ∂vol3) = 1 ∧ 0 < A ∧
        ∀ h : E3 → ℝ, ContDiff ℝ ∞ h → tsupport h ⊆ Metric.closedBall 0 r₀ →
          let L : X → ℝ := fun x => -(ψ x.2 * x.2) *
            (∫ z : E3, η z * h (x.1 - x.2 • z) ∂vol3);
          ContDiff ℝ ∞ L ∧ HasCompactSupport L ∧
          tsupport L ⊆ Metric.closedBall (0 : E3) (r₀ + 2 * ε) ×ˢ
            Icc (-(2 * ε)) (2 * ε) ∧
          (∀ y : E3, L (y,0) = 0 ∧ -(time L (y,0)) = h y) ∧
          boundary h < ⊤ ∧ slab2 L ≤ ENNReal.ofReal A * boundary h := by
  classical
  intro e3 domain basis vol3 dvol bvol time space p hp qpow boundary direction derivF moment whole
    r₀ r₁ hr₀ hr hr'
  obtain ⟨η, χ, _, A₀, hηs, hηpos, hηS, hηInt, hχin, _, hA₀, _, hBase⟩ :=
    OriginalFlatBesovDataHasItsActualMollifiedNeumannLift.same_original_flat_Besov_data_has_its_mollified_bounded_normal_lift p hp
  let ε := min ((r₁-r₀)/4) (1/8)
  have hε : 0 < ε := lt_min (by linarith) (by norm_num)
  have hε₀ : 2*ε ≤ 1/4 := by
    have hh : ε ≤ 1/8 := min_le_right _ _
    linarith
  have hε₁ : r₀+2*ε < r₁ := by
    have hh : ε ≤ (r₁-r₀)/4 := min_le_left _ _
    linarith
  let ψ : ContDiffBump (0:ℝ) :=
    {rIn := ε, rOut := 2*ε, rIn_pos := hε, rIn_lt_rOut := by linarith}
  have hRad : ψ.rOut ≤ χ.rIn := by rw [hχin]; exact hε₀
  have hSmooth : ContDiff ℝ ∞ (timeMul ψ) := ψ.contDiff.comp contDiff_snd
  obtain ⟨B, _, h0, h1, h2⟩ := time_multiplier_bounds ψ
  obtain ⟨C, hCpos, hC, hCbound⟩ :=
    multiplier_slab_bound p (by linarith) hSmooth B h0 h1 h2
  let A := C.toReal*A₀
  have hC₀ : 0 < C.toReal := ENNReal.toReal_pos hCpos.ne' hC
  refine ⟨ε,ψ,η,A,hε,hε₀,hε₁,rfl,rfl,hηs,hηpos,hηS,hηInt,mul_pos hC₀ hA₀,?_⟩
  intro h hs hSupp L
  have hCp : HasCompactSupport h :=
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) hSupp
  obtain ⟨hL₀, _, hTrace, _, hBfin, hL₀bound⟩ := hBase h hs hCp
  have hOld : ContDiff ℝ ∞ (lift χ η h) := hL₀
  have hL : L = fun x => timeMul ψ x * lift χ η h x := lift_eq_product ψ χ hRad η h
  have hS : tsupport L ⊆ closedBall (0:E3) (r₀+2*ε) ×ˢ Icc (-(2*ε)) (2*ε) :=
    lift_support ψ hηS hSupp
  have hCompact : HasCompactSupport L :=
    ((isCompact_closedBall _ _).prod isCompact_Icc).of_isClosed_subset (isClosed_tsupport _) hS
  have hLs : ContDiff ℝ ∞ L := by
    rw [hL]
    exact hSmooth.mul hOld
  refine ⟨hLs,hCompact,hS,?_,hBfin,?_⟩
  · intro y
    obtain ⟨hv,hd⟩ := lift_trace_preserved ψ χ hRad η h y
    change L (y,0) = 0 ∧ -fderiv ℝ L (y,0) (0,1) = h y
    have hOldTrace : lift χ η h (y,0) = 0 ∧ -fderiv ℝ (lift χ η h) (y,0) (0,1) = h y := hTrace y
    exact ⟨hv.trans hOldTrace.1, (congrArg Neg.neg hd).trans hOldTrace.2⟩
  · have hOldBound : slab2 p (lift χ η h) ≤ ENNReal.ofReal A₀ * boundary h := hL₀bound
    change slab2 p L ≤ ENNReal.ofReal A * boundary h
    rw [hL]
    calc
      _ ≤ C * slab2 p (lift χ η h) := hCbound _ hOld
      _ ≤ C * (ENNReal.ofReal A₀ * boundary h) := mul_le_mul' le_rfl hOldBound
      _ = _ := by
        dsimp only [A]
        rw [ENNReal.ofReal_mul hC₀.le,ENNReal.ofReal_toReal hC,mul_assoc]


run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalFlatNormalLiftStaysInsideTheSamePhysicalCollar
