import KnotHolonomy.ContractRevision20261125.P003.P033OriginalRealCoordinateFourierForward
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.MeasureTheory.Function.L2Space

noncomputable section
set_option autoImplicit false
set_option Elab.async false
open scoped Topology ENNReal BigOperators ContDiff InnerProductSpace SchwartzMap LineDeriv
open MeasureTheory Filter FourierTransform
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeEuclideanL2
open KnotHolonomy.ContractRevision20261125.P003

namespace KnotHolonomy.ContractRevision20261125.P003.P033OriginalRealCoordinateFourierReverse

private abbrev E (d : ℕ) := NativeE d
private abbrev C (d : ℕ) := Lp ℂ 2 (volume : Measure (E d))
private abbrev eb {d : ℕ} (j : Fin d) : E d := EuclideanSpace.basisFun (Fin d) ℝ j
private abbrev tf (d : ℕ) := Lp.fourierTransformₗᵢ (E d) ℂ

private def coord {r : ℕ} (j : Fin r) : E r →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp ((EuclideanSpace.basisFun (Fin r) ℝ).toBasis.coord j).toContinuousLinearMap

private def clp {d r : ℕ} (j : Fin r) : ChartL2 d r →L[ℝ] C d :=
  (coord j).compLpL 2 (volume : Measure (E d))

private theorem coord_apply {r : ℕ} (j : Fin r) (x : E r) :
    coord j x = (x j : ℂ) := by
  have hi : inner ℝ x (eb j) = x j := by
    classical
    simp [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.basisFun_apply, dotProduct]
  change (((EuclideanSpace.basisFun (Fin r) ℝ).toBasis.repr x j : ℝ) : ℂ) = _
  rw [OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply, real_inner_comm, hi]

private def ang {d : ℕ} (v x : E d) : ℂ :=
  (2 * (Real.pi : ℂ) * Complex.I) * (inner ℝ x v : ℂ)

private def symbol {d n : ℕ} (a : Fin n → Fin d) (x : E d) : ℂ :=
  ∏ k : Fin n, ang (eb (a k)) x

private theorem symbol_append {d n : ℕ} (a : Fin n → Fin d) (j : Fin d) (x : E d) :
    symbol (Fin.snoc a j) x = symbol a x * ang (eb j) x := by
  simp [symbol, Fin.prod_univ_castSucc]

private theorem symbol_continuous {d n : ℕ} (a : Fin n → Fin d) : Continuous (symbol a) := by
  unfold symbol ang
  fun_prop

private theorem symbol_zero (d m : ℕ) (x : E d) : symbol (zeroJetIndex d m).2 x = 1 := by
  change (∏ k : Fin 0, ang (eb (Fin.elim0 k : Fin d)) x) = 1
  apply Finset.prod_eq_one
  intro k hk
  exact Fin.elim0 k

private def topWeight (d m : ℕ) (x : E d) : ℝ := (1 + ‖x‖^2)^m

private def wmul {d : ℕ} (m : ℕ) (z : C d) (x : E d) : ℂ :=
  (Real.sqrt (topWeight d m x) : ℂ) * z x

private def upper (m : ℕ) : ℝ := ((m+1 : ℕ) : ℝ) * (1+4*Real.pi^2)^m

private theorem wmul_normSq {d : ℕ} (m : ℕ) (z : C d) (x : E d) :
    ‖wmul m z x‖^2 = topWeight d m x * ‖z x‖^2 := by
  unfold wmul
  rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt]
  unfold topWeight
  positivity

private theorem symbol_sq_le {d m : ℕ} (a : JetIndex d m) (x : E d) :
    ‖symbol a.2 x‖^2 ≤ upper m * topWeight d m x := by
  classical
  have h := P033OriginalOrderedFourierRadialWeight.originalOrderedFourier_radialWeight d m x
  have hA : (∑ b : JetIndex d m, ‖symbol b.2 x‖^2) ≤ upper m * topWeight d m x := h.2.2.2.2
  exact (Finset.single_le_sum (fun b _ => sq_nonneg ‖symbol b.2 x‖) (Finset.mem_univ a)).trans hA

private theorem symbol_memLp {d m : ℕ} (z : C d)
    (hW : MemLp (wmul m z) 2 (volume : Measure (E d))) (a : JetIndex d m) :
    MemLp (fun x => symbol a.2 x * z x) 2 (volume : Measure (E d)) := by
  have hA : AEStronglyMeasurable (fun x => symbol a.2 x * z x) (volume : Measure (E d)) :=
    (symbol_continuous a.2).aestronglyMeasurable.mul (Lp.aestronglyMeasurable z)
  have hI : Integrable (fun x => ‖wmul m z x‖^2) (volume : Measure (E d)) :=
    (memLp_two_iff_integrable_sq_norm hW.aestronglyMeasurable).mp hW
  apply (memLp_two_iff_integrable_sq_norm hA).2
  apply (hI.const_mul (upper m)).mono' (hA.norm.pow 2)
  filter_upwards [] with x
  change ‖‖symbol a.2 x * z x‖^2‖ ≤ upper m * ‖wmul m z x‖^2
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),norm_mul,mul_pow,wmul_normSq, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (symbol_sq_le a x) (sq_nonneg _)

private theorem spectral_next {d m : ℕ} (z : C d)
    (hP : ∀ a : JetIndex d m, MemLp (fun x => symbol a.2 x * z x) 2 (volume : Measure (E d)))
    (n : Fin m) (a : Fin n.val → Fin d) (k : Fin d) :
    let b : JetIndex d m := ⟨⟨n.val,n.isLt.trans (Nat.lt_succ_self m)⟩,a⟩
    let c : JetIndex d m := ⟨⟨n.val+1,Nat.succ_lt_succ n.isLt⟩,Fin.snoc a k⟩
    let Z (a : JetIndex d m) : C d := (hP a).toLp _
    (Z c : E d → ℂ) =ᵐ[volume] fun x => ang (eb k) x * Z b x := by
  intro b c Z
  filter_upwards [(hP b).coeFn_toLp,(hP c).coeFn_toLp] with x hb hc
  change Z b x = symbol a x * z x at hb
  change Z c x = symbol (Fin.snoc a k) x * z x at hc
  change Z c x = ang (eb k) x * Z b x
  rw [hb,hc,symbol_append]
  ring

private theorem fft_schwartz_ae {d : ℕ} (φ : SchwartzMap (E d) ℂ) :
    ((tf d) (φ.toLp 2 volume) : E d → ℂ) =ᵐ[volume]
      (𝓕 φ : SchwartzMap (E d) ℂ) := by
  have hh : (tf d) (φ.toLp 2 volume) = (𝓕 φ : SchwartzMap (E d) ℂ).toLp 2 volume :=
    SchwartzMap.toLp_fourier_eq φ
  rw [hh]
  exact ((𝓕 φ : SchwartzMap (E d) ℂ).memLp 2 volume).coeFn_toLp

private theorem fft_direction {d : ℕ} (φ : SchwartzMap (E d) ℂ) (v x : E d) :
    (𝓕 (∂_{v} φ) : SchwartzMap (E d) ℂ) x = ang v x * (𝓕 φ) x := by
  have ht : (fun x : E d => inner ℝ v x).HasTemperateGrowth := by fun_prop
  rw [SchwartzMap.fourier_lineDerivOp_eq]
  simp [SchwartzMap.smulLeftCLM_apply_apply, ht, ang, smul_eq_mul, real_inner_comm] <;> ring

private theorem star_ang {d : ℕ} (v x : E d) : star (ang v x) = -ang v x := by
  simp [ang, mul_comm, mul_left_comm, mul_assoc]

private theorem pointwise_complex_skew {d : ℕ} (v x : E d) (a b : ℂ) :
    inner ℂ (ang v x * a) b = -inner ℂ a (ang v x * b) := by
  change inner ℂ (ang v x • a) b = -inner ℂ a (ang v x • b)
  rw [inner_smul_left, inner_smul_right]
  change star (ang v x) * inner ℂ a b = -(ang v x * inner ℂ a b)
  rw [star_ang,neg_mul]

private theorem fft_weak_pair {d : ℕ} (u v : C d) (e : E d) (φ : SchwartzMap (E d) ℂ)
    (h : ((tf d) v : E d → ℂ) =ᵐ[volume] fun x => ang e x * (tf d) u x) :
    inner ℂ v (φ.toLp 2 volume) = -inner ℂ u ((∂_{e} φ).toLp 2 volume) := by
  let ψ : SchwartzMap (E d) ℂ := ∂_{e} φ
  have hs : inner ℂ ((tf d) v) ((tf d) (φ.toLp 2 volume)) =
      -inner ℂ ((tf d) u) ((tf d) (ψ.toLp 2 volume)) := by
    rw [L2.inner_def, L2.inner_def, ← integral_neg]
    apply integral_congr_ae
    filter_upwards [h,fft_schwartz_ae φ,fft_schwartz_ae ψ] with x hx hφ hd
    rw [hx,hφ,hd]
    change inner ℂ (ang e x * (tf d) u x) ((𝓕 φ) x) =
      -inner ℂ ((tf d) u x) ((𝓕 (∂_{e} φ) : SchwartzMap (E d) ℂ) x)
    rw [fft_direction]
    exact pointwise_complex_skew e x _ _
  exact (((tf d).inner_map_map v (φ.toLp 2 volume)).symm.trans hs).trans
    (congrArg (fun z : ℂ => -z) ((tf d).inner_map_map u (ψ.toLp 2 volume)))

private def insertReal {r : ℕ} (j : Fin r) : ℂ →L[ℝ] E r :=
  ((ContinuousLinearMap.id ℝ ℝ).smulRight (eb j)).comp Complex.reCLM

private def assemble {d r : ℕ} (z : Fin r → C d) : ChartL2 d r :=
  ∑ j : Fin r, (insertReal j).compLpL 2 (volume : Measure (E d)) (z j)

private theorem assemble_ae {d r : ℕ} (z : Fin r → C d) :
    (assemble z : E d → E r) =ᵐ[volume] fun x =>
      ∑ j : Fin r, (z j x).re • eb j := by
  classical
  let g (j : Fin r) : ChartL2 d r := (insertReal j).compLpL 2 volume (z j)
  have hj (j : Fin r) : (g j : E d → E r) =ᵐ[volume] fun x => (z j x).re • eb j :=
    (insertReal j).coeFn_compLpL (z j)
  have hs := Lp.coeFn_finsetSum Finset.univ g
  filter_upwards [hs,ae_all_iff.2 hj] with x hx hg
  change (∑ j : Fin r,g j : ChartL2 d r) x = _
  rw [hx,Finset.sum_apply]
  exact Finset.sum_congr rfl (fun j _ => hg j)

private theorem basis_expand {r : ℕ} (x : E r) :
    (∑ j : Fin r, (x j) • eb j) = x := by
  classical
  have h (j : Fin r) : (EuclideanSpace.basisFun (Fin r) ℝ).repr x j = x j := by
    have hj := coord_apply j x
    change (((EuclideanSpace.basisFun (Fin r) ℝ).toBasis.repr x j : ℝ) : ℂ) =
        (x j : ℂ) at hj
    rw [OrthonormalBasis.coe_toBasis_repr_apply] at hj
    exact_mod_cast hj
  have he := (EuclideanSpace.basisFun (Fin r) ℝ).sum_repr x
  simpa only [h] using he

private theorem assemble_recover {d r : ℕ} (u : ChartL2 d r) :
    assemble (fun j => clp j u) = u := by
  apply Lp.ext
  have hj (j : Fin r) : (clp j u : E d → ℂ) =ᵐ[volume] fun x => coord j (u x) :=
    (coord j).coeFn_compLpL u
  filter_upwards [assemble_ae (fun j => clp j u),ae_all_iff.2 hj] with x hx hu
  rw [hx]
  simp_rw [hu,coord_apply,Complex.ofReal_re]
  exact basis_expand (u x)

private theorem coordinate_injective {d r : ℕ} (u v : ChartL2 d r)
    (h : ∀ j : Fin r, clp j u = clp j v) : u = v := by
  rw [← assemble_recover u, ← assemble_recover v]
  exact congrArg assemble (funext h)

private theorem test_compact {d r : ℕ} (φ : NativeCompactTestStages.compactTests d r) :
    HasCompactSupport φ.val := by
  obtain ⟨K,hK,hz⟩ := φ.property.2
  apply hK.of_isClosed_subset isClosed_closure
  apply closure_minimal _ hK.isClosed
  intro x hx
  by_contra h
  exact hx (hz x h)

private def testSchwartz {d r : ℕ} (j : Fin r)
    (φ : NativeCompactTestStages.compactTests d r) : SchwartzMap (E d) ℂ :=
  ((test_compact φ).toSchwartzMap φ.property.1).postcompCLM (coord j)

private theorem testSchwartz_eval {d r : ℕ} (j : Fin r)
    (φ : NativeCompactTestStages.compactTests d r) (x : E d) :
    testSchwartz j φ x = (φ.val x j : ℂ) :=
  coord_apply j (φ.val x)

private theorem testSchwartz_derivative {d r : ℕ} (j : Fin r) (v : E d)
    (φ : NativeCompactTestStages.compactTests d r) :
    ∂_{v} (testSchwartz j φ) =
      testSchwartz j (NativeMollifiers.directionalCompactTest d r v φ) := by
  ext x
  change fderiv ℝ (fun y : E d => coord j (φ.val y)) x v =
    coord j (fderiv ℝ φ.val x v)
  have h : DifferentiableAt ℝ φ.val x := (φ.property.1.differentiable (by simp)) x
  exact congrArg (fun Z : E d →L[ℝ] ℂ => Z v) ((coord j).hasFDerivAt.comp x h.hasFDerivAt).fderiv

private theorem integral_sum_real {d : ℕ} {I : Type*} [Fintype I] (p : I → E d → ℝ)
    (hp : ∀ j, Integrable (p j) (volume : Measure (E d))) :
    (∫ x, ∑ j : I, p j x) = ∑ j : I, ∫ x, p j x := by
  classical
  have h (s : Finset I) : Integrable (fun x => ∑ j ∈ s, p j x) (volume : Measure (E d)) ∧
      (∫ x, ∑ j ∈ s, p j x) = ∑ j ∈ s, ∫ x, p j x := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact ⟨(hp a).add ih.1, (integral_add (hp a) ih.1).trans (congrArg (_ + ·) ih.2)⟩
  exact (h Finset.univ).2

private theorem inner_assemble_point {r : ℕ} (z : Fin r → ℂ) (v : E r) :
    inner ℝ (∑ j : Fin r, (z j).re • eb j) v = ∑ j : Fin r, (z j).re * v j := by
  rw [sum_inner]
  apply Finset.sum_congr rfl
  intro j _
  have hj : inner ℝ (eb j) v = v j := by
    rw [real_inner_comm]
    classical
    simp [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.basisFun_apply, dotProduct]
  rw [inner_smul_left, hj]
  rfl

private theorem re_inner_real (z : ℂ) (s : ℝ) :
    (inner ℂ z (s : ℂ)).re = z.re * s := by
  simp [RCLike.inner_apply, Complex.mul_re, mul_comm]

private theorem physical_pair {d r : ℕ} (z : Fin r → C d)
    (φ : NativeCompactTestStages.compactTests d r) :
    weakTestPair d r (assemble z) φ =
      ∑ j : Fin r, (inner ℂ (z j) ((testSchwartz j φ).toLp 2 volume)).re := by
  let S (j : Fin r) : C d := (testSchwartz j φ).toLp 2 volume
  let f (j : Fin r) (x : E d) : ℂ := inner ℂ (z j x) (S j x)
  let g (j : Fin r) (x : E d) : ℝ := (z j x).re * φ.val x j
  have hfi (j : Fin r) : Integrable (f j) (volume : Measure (E d)) :=
    L2.integrable_inner (z j) (S j)
  have hfg (j : Fin r) : (fun x => (f j x).re) =ᵐ[volume] g j := by
    filter_upwards [((testSchwartz j φ).memLp 2 volume).coeFn_toLp] with x hx
    change S j x = testSchwartz j φ x at hx
    change (inner ℂ (z j x) (S j x)).re = _
    rw [hx,testSchwartz_eval,re_inner_real]
  have hgi (j : Fin r) : Integrable (g j) (volume : Measure (E d)) :=
    (Complex.reCLM.integrable_comp (hfi j)).congr (hfg j)
  have hInt (j : Fin r) : (∫ x, g j x) = (inner ℂ (z j) (S j)).re := by
    rw [L2.inner_def]
    change (∫ x, g j x) = Complex.reCLM (∫ x, f j x)
    rw [← Complex.reCLM.integral_comp_comm (hfi j)]
    exact integral_congr_ae (hfg j).symm
  calc
    weakTestPair d r (assemble z) φ = ∫ x, ∑ j : Fin r, g j x := by
      unfold weakTestPair
      apply integral_congr_ae
      filter_upwards [assemble_ae z] with x hx
      rw [hx]
      exact inner_assemble_point (fun j => z j x) (φ.val x)
    _ = ∑ j : Fin r, ∫ x, g j x := integral_sum_real g hgi
    _ = _ := Finset.sum_congr rfl (fun j _ => hInt j)

private theorem original_step_of_spectral {d r m : ℕ}
    (V : Fin r → JetIndex d m → C d) (n : Fin m) (a : Fin n.val → Fin d) (k : Fin d)
    (φ : NativeCompactTestStages.compactTests d r) :
    let b : JetIndex d m := ⟨⟨n.val,n.isLt.trans (Nat.lt_succ_self m)⟩,a⟩
    let c : JetIndex d m := ⟨⟨n.val+1,Nat.succ_lt_succ n.isLt⟩,Fin.snoc a k⟩
    (∀ j, ((tf d) (V j c) : E d → ℂ) =ᵐ[volume]
        fun x => ang (eb k) x * (tf d) (V j b) x) →
    weakTestPair d r (assemble (fun j => V j c)) φ =
      -weakTestPair d r (assemble (fun j => V j b))
        (NativeMollifiers.directionalCompactTest d r (eb k) φ) := by
  intro b c hV
  rw [physical_pair, physical_pair, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  have h := fft_weak_pair (V j b) (V j c) (eb k) (testSchwartz j φ) (hV j)
  rw [testSchwartz_derivative] at h
  simpa only [Complex.neg_re] using congrArg Complex.re h

private theorem jets_eq {d r m : ℕ} (J K : WeakJetData d r m)
    (h : ∀ a, J.slot a = K.slot a) : J = K := by
  cases J
  cases K
  cases funext h
  rfl

private theorem inverse_identification {d r m : ℕ} (u : ChartL2 d r)
    (hP : ∀ (j : Fin r) (a : JetIndex d m),
      MemLp (fun x => symbol a.2 x * (tf d) (clp j u) x) 2 (volume : Measure (E d)))
    (J : WeakJetData d r m) (h0 : J.slot (zeroJetIndex d m) = u)
    (j : Fin r) (a : JetIndex d m) :
    clp j (J.slot a) = (tf d).symm ((hP j a).toLp _) := by
  obtain ⟨hw,hAE,_,_,_⟩ :=
    P033OriginalRealCoordinateFourierForward.originalWeakJetData_realCoordinateFourier_forward d r m J
  apply (tf d).injective
  rw [(tf d).apply_symm_apply]
  apply Lp.ext
  filter_upwards [hAE,(hP j a).coeFn_toLp] with x hx hp
  have hh := hx j a
  change (tf d) (clp j (J.slot a)) x =
      symbol a.2 x * (tf d) (clp j (J.slot (zeroJetIndex d m))) x at hh
  rw [h0] at hh
  exact hh.trans hp.symm

theorem originalWeakJetData_realCoordinateFourier_reverse
    (d r m : ℕ) (u : ChartL2 d r) :
    let ι (j : Fin r) : NativeE r →L[ℝ] ℂ :=
      Complex.ofRealCLM.comp ((EuclideanSpace.basisFun (Fin r) ℝ).toBasis.coord j).toContinuousLinearMap
    let T := Lp.fourierTransformₗᵢ (NativeE d) ℂ
    let F (j : Fin r) : Lp ℂ 2 (volume : Measure (NativeE d)) :=
      T ((ι j).compLpL 2 (volume : Measure (NativeE d)) u)
    let p (a : JetIndex d m) (ξ : NativeE d) : ℂ :=
      ∏ j : Fin a.1.val, ((2 * (Real.pi : ℂ) * Complex.I) *
        ((inner ℝ ξ (EuclideanSpace.basisFun (Fin d) ℝ (a.2 j))) : ℂ))
    let w (ξ : NativeE d) : ℝ := Real.sqrt ((1 + ‖ξ‖^2)^m)
    let W (j : Fin r) (ξ : NativeE d) : ℂ := (w ξ : ℂ) * F j ξ
    let B (ξ : NativeE d) : ℝ := ∑ k ∈ Finset.range (m+1), (4 * Real.pi^2 * ‖ξ‖^2)^k
    let L : ℝ := (1/2 : ℝ)^m
    let U : ℝ := ((m+1 : ℕ) : ℝ) * (1 + 4*Real.pi^2)^m
    ∀ (hW : ∀ j : Fin r, MemLp (W j) 2 (volume : Measure (NativeE d))),
      ∃ (hP : ∀ (j : Fin r) (a : JetIndex d m),
          MemLp (fun ξ => p a ξ * F j ξ) 2 (volume : Measure (NativeE d)))
        (J : WeakJetData d r m),
        J.slot (zeroJetIndex d m) = u ∧
        (∀ (j : Fin r) (a : JetIndex d m),
          (ι j).compLpL 2 (volume : Measure (NativeE d)) (J.slot a) =
            T.symm ((hP j a).toLp (fun ξ => p a ξ * F j ξ))) ∧
        (∀ K : WeakJetData d r m, K.slot (zeroJetIndex d m) = u → K = J) ∧
        (∑ a : JetIndex d m, ‖J.slot a‖^2) =
          (∫ ξ : NativeE d, B ξ * ∑ j : Fin r, ‖F j ξ‖^2) ∧
        L * (∑ j : Fin r, ‖(hW j).toLp (W j)‖^2) ≤ (∑ a : JetIndex d m, ‖J.slot a‖^2) ∧
        (∑ a : JetIndex d m, ‖J.slot a‖^2) ≤ U * (∑ j : Fin r, ‖(hW j).toLp (W j)‖^2) := by
  intro ι T F p w W B L U hW
  let hP (j : Fin r) (a : JetIndex d m) : MemLp (fun x => p a x * F j x) 2
      (volume : Measure (E d)) :=
    symbol_memLp (m := m) ((tf d) (clp j u)) (hW j) a
  let Z (j : Fin r) (a : JetIndex d m) : C d := (hP j a).toLp _
  let V (j : Fin r) (a : JetIndex d m) : C d := (tf d).symm (Z j a)
  have hV0 (j : Fin r) : V j (zeroJetIndex d m) = clp j u := by
    have hZ : Z j (zeroJetIndex d m) = (tf d) (clp j u) := by
      apply Lp.ext
      filter_upwards [(hP j (zeroJetIndex d m)).coeFn_toLp] with x hx
      change Z j (zeroJetIndex d m) x = symbol (zeroJetIndex d m).2 x * (tf d) (clp j u) x at hx
      rw [hx,symbol_zero,one_mul]
    change (tf d).symm (Z j (zeroJetIndex d m)) = _
    rw [hZ,(tf d).symm_apply_apply]
  let J : WeakJetData d r m :=
    { slot := fun a => assemble (fun j => V j a)
      weak_step := by
        intro n a k φ
        apply original_step_of_spectral V n a k φ
        intro j
        let b : JetIndex d m := ⟨⟨n.val,n.isLt.trans (Nat.lt_succ_self m)⟩,a⟩
        let c : JetIndex d m := ⟨⟨n.val+1,Nat.succ_lt_succ n.isLt⟩,Fin.snoc a k⟩
        change (tf d) ((tf d).symm (Z j c)) =ᵐ[volume]
          fun x => ang (eb k) x * (tf d) ((tf d).symm (Z j b)) x
        simp only [LinearIsometryEquiv.apply_symm_apply]
        exact spectral_next ((tf d) (clp j u)) (hP j) n a k }
  have h0 : J.slot (zeroJetIndex d m) = u := by
    change assemble (fun j => V j (zeroJetIndex d m)) = u
    simp_rw [hV0]
    exact assemble_recover u
  have hr (j : Fin r) (a : JetIndex d m) : clp j (J.slot a) = V j a :=
    inverse_identification u hP J h0 j a
  have hu (K : WeakJetData d r m) (hK : K.slot (zeroJetIndex d m) = u) : K = J := by
    apply jets_eq K J
    intro a
    apply coordinate_injective
    intro j
    exact (inverse_identification u hP K hK j a).trans (hr j a).symm
  obtain ⟨hw,hAE,hEnergy,hLower,hUpper⟩ :=
    P033OriginalRealCoordinateFourierForward.originalWeakJetData_realCoordinateFourier_forward d r m J
  let Q (u₀ : ChartL2 d r) : Prop :=
    let F₀ (j : Fin r) : C d := (tf d) (clp j u₀)
    let W₀ (j : Fin r) : E d → ℂ := wmul m (F₀ j)
    ∃ (h₀ : ∀ j, MemLp (W₀ j) 2 (volume : Measure (E d))),
      (∑ a : JetIndex d m, ‖J.slot a‖^2) =
          (∫ ξ : E d, B ξ * ∑ j : Fin r, ‖F₀ j ξ‖^2) ∧
      L * (∑ j : Fin r, ‖(h₀ j).toLp (W₀ j)‖^2) ≤ (∑ a : JetIndex d m, ‖J.slot a‖^2) ∧
      (∑ a : JetIndex d m, ‖J.slot a‖^2) ≤ U * (∑ j : Fin r, ‖(h₀ j).toLp (W₀ j)‖^2)
  have hQ0 : Q (J.slot (zeroJetIndex d m)) := ⟨hw,hEnergy,hLower,hUpper⟩
  have hQu : Q u := h0 ▸ hQ0
  obtain ⟨_, hE,hL,hU⟩ := hQu
  exact ⟨hP,J,h0,hr,hu,hE,hL,hU⟩

set_option pp.universes true
set_option pp.fullNames true
#check originalWeakJetData_realCoordinateFourier_reverse
#print axioms originalWeakJetData_realCoordinateFourier_reverse
end KnotHolonomy.ContractRevision20261125.P003.P033OriginalRealCoordinateFourierReverse
