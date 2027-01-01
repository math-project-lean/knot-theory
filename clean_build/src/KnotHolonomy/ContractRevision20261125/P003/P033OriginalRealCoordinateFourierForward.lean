import KnotHolonomy.ContractRevision20261125.P003.P033OriginalWeakJetCompactSchwartz
import KnotHolonomy.ContractRevision20261125.P003.P033OriginalOrderedFourierRadialWeight
import KnotHolonomy.Dots.Development.SingularAnalysis.FourierCoefficientMap
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.LpSpace

noncomputable section
set_option autoImplicit false
set_option Elab.async false
open scoped Topology ENNReal BigOperators ContDiff InnerProductSpace SchwartzMap LineDeriv BoundedContinuousFunction
open MeasureTheory Filter FourierTransform
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeEuclideanL2
open KnotHolonomy.ContractRevision20261125.P003
open KnotHolonomy.Dots.Development.SingularAnalysis

namespace KnotHolonomy.ContractRevision20261125.P003.P033OriginalRealCoordinateFourierForward

private abbrev E (d : ℕ) := NativeE d
private abbrev C (d : ℕ) := Lp ℂ 2 (volume : Measure (E d))
private abbrev basisVec {d : ℕ} (j : Fin d) : E d :=
  EuclideanSpace.basisFun (Fin d) ℝ j

private def coordinate {r : ℕ} (j : Fin r) : E r →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp ((EuclideanSpace.basisFun (Fin r) ℝ).toBasis.coord j).toContinuousLinearMap

private def coordLp {d r : ℕ} (j : Fin r) : ChartL2 d r →L[ℝ] C d :=
  (coordinate j).compLpL 2 (volume : Measure (E d))

private def fcoord {d r : ℕ} (j : Fin r) (u : ChartL2 d r) : C d :=
  (Lp.fourierTransformₗᵢ (E d) ℂ) (coordLp j u)

private theorem fcoord_cont {d r : ℕ} (j : Fin r) : Continuous (fcoord (d := d) j) :=
  (Lp.fourierTransformₗᵢ (E d) ℂ).continuous.comp (coordLp j).continuous

private theorem inner_basis_coord {r : ℕ} (x : E r) (j : Fin r) :
    inner ℝ x (basisVec j) = x j := by
  classical
  simp [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.basisFun_apply, dotProduct]

private theorem coordinate_value {r : ℕ} (j : Fin r) (x : E r) :
    coordinate j x = (x j : ℂ) := by
  change (((EuclideanSpace.basisFun (Fin r) ℝ).toBasis.repr x j : ℝ) : ℂ) = _
  rw [OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply,
    real_inner_comm, inner_basis_coord]

private theorem coordinate_normSum {r : ℕ} (x : E r) :
    ∑ j : Fin r, ‖coordinate j x‖^2 = ‖x‖^2 := by
  simp_rw [coordinate_value, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  exact (EuclideanSpace.real_norm_sq_eq x).symm

private theorem integrate_normSq {d : ℕ} {Y : Type*} [NormedAddCommGroup Y]
    (u : Lp Y 2 (volume : Measure (E d))) :
    Integrable (fun x => ‖u x‖^2) (volume : Measure (E d)) :=
  (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).mp (Lp.memLp u)

private theorem integral_normSq_congr {d : ℕ} {Y : Type*} [NormedAddCommGroup Y]
    (u : Lp Y 2 (volume : Measure (E d))) {f : E d → Y}
    (hu : (u : E d → Y) =ᵐ[volume] f) :
    ‖u‖^2 = ∫ x, ‖f x‖^2 := by
  rw [FourierCoefficientMap.lp_norm_sq_eq_integral volume u]
  apply integral_congr_ae
  filter_upwards [hu] with x hx
  rw [hx]

private theorem sum_int {d : ℕ} {I : Type*} [Fintype I] (f : I → E d → ℝ)
    (hf : ∀ a, Integrable (f a) (volume : Measure (E d))) :
    Integrable (fun x => ∑ a : I, f a x) (volume : Measure (E d)) ∧
      (∫ x, ∑ a : I, f a x) = ∑ a : I, ∫ x, f a x := by
  classical
  have h (s : Finset I) : Integrable (fun x => ∑ a ∈ s, f a x) (volume : Measure (E d)) ∧
      (∫ x, ∑ a ∈ s, f a x) = ∑ a ∈ s, ∫ x, f a x := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact ⟨(hf a).add ih.1, (integral_add (hf a) ih.1).trans (congrArg (_ + ·) ih.2)⟩
  exact h Finset.univ

private theorem fcoord_normSum {d r : ℕ} (u : ChartL2 d r) :
    ∑ j : Fin r, ‖fcoord j u‖^2 = ‖u‖^2 := by
  have hAE (j : Fin r) : (coordLp j u : E d → ℂ) =ᵐ[volume] fun x => coordinate j (u x) :=
    (coordinate j).coeFn_compLpL u
  have hnorm (j : Fin r) : ‖fcoord j u‖ = ‖coordLp j u‖ :=
    (Lp.fourierTransformₗᵢ (E d) ℂ).norm_map _
  have hint (j : Fin r) : Integrable (fun x => ‖coordinate j (u x)‖^2) (volume : Measure (E d)) := by
    apply (integrate_normSq (coordLp j u)).congr
    filter_upwards [hAE j] with x hx
    rw [hx]
  simp_rw [hnorm, fun j => integral_normSq_congr (coordLp j u) (hAE j)]
  rw [← (sum_int (fun j x => ‖coordinate j (u x)‖^2) hint).2]
  simp_rw [coordinate_normSum]
  exact (FourierCoefficientMap.lp_norm_sq_eq_integral volume u).symm

private def angular {d : ℕ} (v ξ : E d) : ℂ :=
  (2 * (Real.pi : ℂ) * Complex.I) * (inner ℝ ξ v : ℂ)

private def orderedSymbol {d : ℕ} {n : ℕ} (a : Fin n → Fin d) (ξ : E d) : ℂ :=
  ∏ j : Fin n, angular (basisVec (a j)) ξ

private theorem symbol_snoc {d n : ℕ} (a : Fin n → Fin d) (j : Fin d) (ξ : E d) :
    orderedSymbol (Fin.snoc a j) ξ = orderedSymbol a ξ * angular (basisVec j) ξ := by
  simp [orderedSymbol, Fin.prod_univ_castSucc]

private theorem symbol_cont {d n : ℕ} (a : Fin n → Fin d) : Continuous (orderedSymbol a) := by
  unfold orderedSymbol angular
  fun_prop

private def orderedSchwartz {d : ℕ} (φ : SchwartzMap (E d) ℂ) :
    (n : ℕ) → (Fin n → Fin d) → SchwartzMap (E d) ℂ
  | 0, _ => φ
  | n+1, a => ∂_{basisVec (a (Fin.last n))} (orderedSchwartz φ n (Fin.init a))

private theorem orderedSchwartz_eval {d r : ℕ} (j : Fin r) (g : SchwartzMap (E d) (E r))
    (n : ℕ) (a : Fin n → Fin d) (x : E d) :
    orderedSchwartz (g.postcompCLM (coordinate j)) n a x =
      coordinate j (iteratedFDeriv ℝ n (fun y : E d => g y) x (reverseBasisTuple d n a)) := by
  induction n generalizing x with
  | zero =>
    rw [iteratedFDeriv_zero_apply]
    rfl
  | succ n ih =>
    let b : Fin n → Fin d := Fin.init a
    let k : Fin d := a (Fin.last n)
    let Q (y : E d) := iteratedFDeriv ℝ n (fun z : E d => g z) y (reverseBasisTuple d n b)
    let φ := orderedSchwartz (g.postcompCLM (coordinate j)) n b
    have hφ : (fun y : E d => φ y) = fun y => coordinate j (Q y) := funext (ih b)
    have hQ : DifferentiableAt ℝ Q x := by
      have hc : DifferentiableAt ℝ (iteratedFDeriv ℝ n (fun y : E d => g y)) x :=
        (ContDiff.differentiable_iteratedFDeriv (n := ∞) (m := n)
          (by exact_mod_cast ENat.natCast_lt_top n) (g.smooth ⊤)) x
      exact (NativeFiniteJets.orderedEvaluation (V := E r) (reverseBasisTuple d n b)).differentiableAt.comp x hc
    have hder := (coordinate j).hasFDerivAt.comp x hQ.hasFDerivAt
    have hder' : fderiv ℝ (fun y : E d => coordinate j (Q y)) x (basisVec k) =
        coordinate j (fderiv ℝ Q x (basisVec k)) :=
      congrArg (fun A : E d →L[ℝ] ℂ => A (basisVec k)) hder.fderiv
    change fderiv ℝ (fun y : E d => φ y) x (basisVec k) = _
    rw [hφ, hder']
    have hstep := fderiv_reverseJetCoefficient d r n (fun y : E d => g y)
      (g.smooth ⊤) b k x
    have hb : Fin.snoc b k = a := Fin.snoc_init_self a
    rw [hb] at hstep
    exact congrArg (coordinate j) hstep

private theorem stock_fourier_schwartz_step {d : ℕ} (φ : SchwartzMap (E d) ℂ)
    (v ξ : E d) :
    (𝓕 (∂_{v} φ) : SchwartzMap (E d) ℂ) ξ = angular v ξ * (𝓕 φ) ξ := by
  have ht : (fun x : E d => inner ℝ v x).HasTemperateGrowth := by fun_prop
  rw [SchwartzMap.fourier_lineDerivOp_eq]
  simp [SchwartzMap.smulLeftCLM_apply_apply, SchwartzMap.smulLeftCLM_apply,
    ht, angular, smul_eq_mul, real_inner_comm] <;> push_cast <;> ring

private theorem orderedSchwartz_fourier {d : ℕ} (φ : SchwartzMap (E d) ℂ)
    (n : ℕ) (a : Fin n → Fin d) (ξ : E d) :
    (𝓕 (orderedSchwartz φ n a) : SchwartzMap (E d) ℂ) ξ =
      orderedSymbol a ξ * (𝓕 φ) ξ := by
  induction n with
  | zero => simp [orderedSchwartz, orderedSymbol]
  | succ n ih =>
    let b : Fin n → Fin d := Fin.init a
    let j : Fin d := a (Fin.last n)
    have h : Fin.snoc b j = a := Fin.snoc_init_self a
    have hs : orderedSymbol a ξ = orderedSymbol b ξ * angular (basisVec j) ξ := by
      rw [← h, symbol_snoc]
    change (𝓕 (∂_{basisVec j} (orderedSchwartz φ n b)) : SchwartzMap (E d) ℂ) ξ = _
    rw [stock_fourier_schwartz_step, ih b, hs]
    ring

private theorem fcoord_schwartz_slot {d r : ℕ} (j : Fin r) (g : SchwartzMap (E d) (E r))
    (n : ℕ) (a : Fin n → Fin d)
    (h : MemLp (fun x => iteratedFDeriv ℝ n (fun y : E d => g y) x (reverseBasisTuple d n a))
      2 (volume : Measure (E d))) :
    fcoord j (h.toLp _) =
      (𝓕 (orderedSchwartz (g.postcompCLM (coordinate j)) n a) : SchwartzMap (E d) ℂ).toLp 2 volume := by
  let φ := orderedSchwartz (g.postcompCLM (coordinate j)) n a
  have he : coordLp j (h.toLp _) = φ.toLp 2 volume := by
    apply Lp.ext
    filter_upwards [(coordinate j).coeFn_compLpL (h.toLp _), h.coeFn_toLp,
      (φ.memLp 2 volume).coeFn_toLp] with x hx hx' hφ
    change coordLp j (h.toLp _) x = coordinate j ((h.toLp _) x) at hx
    change φ.toLp 2 volume x = φ x at hφ
    change coordLp j (h.toLp _) x = φ.toLp 2 volume x
    rw [hx, hx', hφ]
    exact (orderedSchwartz_eval j g n a x).symm
  change (Lp.fourierTransformₗᵢ (E d) ℂ) (coordLp j (h.toLp _)) =
    (𝓕 φ : SchwartzMap (E d) ℂ).toLp 2 volume
  rw [he]
  exact SchwartzMap.toLp_fourier_eq φ

private theorem fcoord_core_mult {d r m : ℕ} (j : Fin r)
    (g : SchwartzMap (E d) (E r))
    (h : ∀ a : JetIndex d m, MemLp (fun x => iteratedFDeriv ℝ a.1.val (fun y : E d => g y) x
      (reverseBasisTuple d a.1.val a.2)) 2 (volume : Measure (E d)))
    (a : JetIndex d m) :
    let G (a : JetIndex d m) : ChartL2 d r := (h a).toLp _
    (fcoord j (G a) : E d → ℂ) =ᵐ[volume] fun x =>
      orderedSymbol a.2 x * fcoord j (G (zeroJetIndex d m)) x := by
  intro G
  rw [show fcoord j (G a) =
      (𝓕 (orderedSchwartz (g.postcompCLM (coordinate j)) a.1.val a.2) : SchwartzMap (E d) ℂ).toLp 2 volume
        from fcoord_schwartz_slot j g a.1.val a.2 (h a)]
  rw [show fcoord j (G (zeroJetIndex d m)) =
      (𝓕 (g.postcompCLM (coordinate j)) : SchwartzMap (E d) ℂ).toLp 2 volume
        from fcoord_schwartz_slot j g 0 Fin.elim0 (h (zeroJetIndex d m))]
  filter_upwards [((𝓕 (orderedSchwartz (g.postcompCLM (coordinate j)) a.1.val a.2) :
      SchwartzMap (E d) ℂ).memLp 2 volume).coeFn_toLp,
    ((𝓕 (g.postcompCLM (coordinate j)) : SchwartzMap (E d) ℂ).memLp 2 volume).coeFn_toLp]
      with x h0 h1
  change (𝓕 (orderedSchwartz (g.postcompCLM (coordinate j)) a.1.val a.2) :
    SchwartzMap (E d) ℂ).toLp 2 volume x =
      (𝓕 (orderedSchwartz (g.postcompCLM (coordinate j)) a.1.val a.2) : SchwartzMap (E d) ℂ) x at h0
  change (𝓕 (g.postcompCLM (coordinate j)) : SchwartzMap (E d) ℂ).toLp 2 volume x =
     (𝓕 (g.postcompCLM (coordinate j)) : SchwartzMap (E d) ℂ) x at h1
  rw [h0,h1]
  exact orderedSchwartz_fourier _ a.1.val a.2 x

private def thetaVal {d : ℕ} (p : E d → ℂ) (x : E d) : ℂ :=
  (((1 + ‖p x‖)⁻¹ : ℝ) : ℂ)

private theorem thetaVal_ne {d : ℕ} (p : E d → ℂ) (x : E d) : thetaVal p x ≠ 0 := by
  unfold thetaVal
  exact_mod_cast (inv_ne_zero (show (1 + ‖p x‖ : ℝ) ≠ 0 by positivity))

private theorem thetaVal_bound {d : ℕ} (p : E d → ℂ) (x : E d) :
    ‖thetaVal p x‖ ≤ 1 := by
  have h₀ : (0 : ℝ) ≤ ‖p x‖ := norm_nonneg _
  have h₁ : (1 : ℝ) ≤ 1 + ‖p x‖ := by linarith
  rw [thetaVal, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact inv_le_one_of_one_le₀ h₁

private theorem etaVal_bound {d : ℕ} (p : E d → ℂ) (x : E d) :
    ‖p x * thetaVal p x‖ ≤ 1 := by
  have h₀ : (0 : ℝ) ≤ ‖p x‖ := norm_nonneg _
  rw [norm_mul, thetaVal, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity), ← div_eq_mul_inv]
  exact (div_le_iff₀ (by positivity : 0 < 1 + ‖p x‖)).2 (by linarith)

private def theta {d : ℕ} (p : E d → ℂ) (hp : Continuous p) : E d →ᵇ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (thetaVal p)
    (Complex.continuous_ofReal.comp ((continuous_const.add hp.norm).inv₀ (fun x => ne_of_gt (show (0 : ℝ) < 1 + ‖p x‖ by positivity))))
    1 (thetaVal_bound p)

private def eta {d : ℕ} (p : E d → ℂ) (hp : Continuous p) : E d →ᵇ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x => p x * thetaVal p x)
    (hp.mul (theta p hp).continuous)
    1 (etaVal_bound p)

private theorem closed_mult {d : ℕ} (p : E d → ℂ) (hp : Continuous p)
    (uN vN : ℕ → C d) (u v : C d)
    (hu : Tendsto uN atTop (𝓝 u)) (hv : Tendsto vN atTop (𝓝 v))
    (hN : ∀ N, (vN N : E d → ℂ) =ᵐ[volume] fun x => p x * uN N x) :
    (v : E d → ℂ) =ᵐ[volume] fun x => p x * u x := by
  let Θ : C d →L[ℂ] C d := BoundedMultiplier.clm volume (theta p hp)
  let H : C d →L[ℂ] C d := BoundedMultiplier.clm volume (eta p hp)
  have hθ (z : C d) : (Θ z : E d → ℂ) =ᵐ[volume] fun x => thetaVal p x * z x :=
    BoundedMultiplier.linearMap_ae volume (theta p hp) z
  have hη (z : C d) : (H z : E d → ℂ) =ᵐ[volume] fun x => (p x * thetaVal p x) * z x :=
    BoundedMultiplier.linearMap_ae volume (eta p hp) z
  have hh (N : ℕ) : Θ (vN N) = H (uN N) := by
    apply Lp.ext
    filter_upwards [hθ (vN N),hη (uN N),hN N] with x hx hy hz
    rw [hx,hy,hz]
    ring
  have hΘ : Tendsto (fun N => Θ (vN N)) atTop (𝓝 (Θ v)) :=
    (Θ.continuous.tendsto v).comp hv
  have hH : Tendsto (fun N => H (uN N)) atTop (𝓝 (H u)) :=
    (H.continuous.tendsto u).comp hu
  have h : Θ v = H u :=
    tendsto_nhds_unique (hΘ.congr' (Eventually.of_forall hh)) hH
  have hAE : (Θ v : E d → ℂ) =ᵐ[volume] H u := by rw [h]
  filter_upwards [hAE,hθ v,hη u] with x hx hy hz
  apply mul_left_cancel₀ (thetaVal_ne p x)
  rw [hy,hz] at hx
  exact hx.trans (by ring)

private theorem forward_slots {d r m : ℕ} (J : WeakJetData d r m) :
    ∀ᵐ ξ ∂(volume : Measure (E d)), ∀ (j : Fin r) (a : JetIndex d m),
      fcoord j (J.slot a) ξ =
        orderedSymbol a.2 ξ * fcoord j (J.slot (zeroJetIndex d m)) ξ := by
  obtain ⟨g,h,_,hG,_⟩ :=
    P033OriginalWeakJetCompactSchwartz.originalWeakJetData_exists_compactSchwartz_approx d r m J
  let G (N : ℕ) (a : JetIndex d m) : ChartL2 d r := (h N a).toLp _
  have hlim (j : Fin r) (a : JetIndex d m) :
      Tendsto (fun N => fcoord j (G N a)) atTop (𝓝 (fcoord j (J.slot a))) :=
    ((fcoord_cont (d := d) j).tendsto (J.slot a)).comp (hG a)
  have hAE (j : Fin r) (a : JetIndex d m) :
      (fcoord j (J.slot a) : E d → ℂ) =ᵐ[volume] fun ξ =>
          orderedSymbol a.2 ξ * fcoord j (J.slot (zeroJetIndex d m)) ξ :=
    closed_mult (orderedSymbol a.2) (symbol_cont a.2)
      (fun N => fcoord j (G N (zeroJetIndex d m))) (fun N => fcoord j (G N a))
      (fcoord j (J.slot (zeroJetIndex d m))) (fcoord j (J.slot a))
      (hlim j (zeroJetIndex d m)) (hlim j a) (fun N => fcoord_core_mult j (g N) (h N) a)
  exact ae_all_iff.2 (fun j => ae_all_iff.2 (hAE j))

private def weightPow (d m : ℕ) (x : E d) : ℝ := (1 + ‖x‖^2)^m
private def polynomial (d m : ℕ) (x : E d) : ℝ :=
  ∑ k ∈ Finset.range (m+1), (4 * Real.pi^2 * ‖x‖^2)^k
private def lower (m : ℕ) : ℝ := (1/2 : ℝ)^m
private def upper (m : ℕ) : ℝ := ((m+1 : ℕ) : ℝ) * (1+4*Real.pi^2)^m

private theorem radial_props (d m : ℕ) (x : E d) :
    (∑ a : JetIndex d m, ‖orderedSymbol a.2 x‖^2) = polynomial d m x ∧
      0 < lower m ∧ 0 < upper m ∧
      lower m * weightPow d m x ≤ polynomial d m x ∧
      polynomial d m x ≤ upper m * weightPow d m x :=
  by
    let A : ℝ := ∑ a : JetIndex d m, ‖orderedSymbol a.2 x‖^2
    have h : A = polynomial d m x ∧ 0 < lower m ∧ 0 < upper m ∧
        lower m * weightPow d m x ≤ A ∧ A ≤ upper m * weightPow d m x :=
      P033OriginalOrderedFourierRadialWeight.originalOrderedFourier_radialWeight d m x
    exact ⟨h.1, h.2.1, h.2.2.1,
      h.2.2.2.1.trans (le_of_eq h.1),
      (le_of_eq h.1.symm).trans h.2.2.2.2⟩

private def weighted {d : ℕ} (m : ℕ) (u : C d) (x : E d) : ℂ :=
  (Real.sqrt (weightPow d m x) : ℂ) * u x

private theorem weighted_sq {d : ℕ} (m : ℕ) (u : C d) (x : E d) :
    ‖weighted m u x‖^2 = weightPow d m x * ‖u x‖^2 := by
  unfold weighted
  rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt]
  unfold weightPow
  positivity

private theorem weighted_aeSM {d : ℕ} (m : ℕ) (u : C d) :
    AEStronglyMeasurable (weighted m u) (volume : Measure (E d)) := by
  have hw : Continuous (fun x : E d => (Real.sqrt (weightPow d m x) : ℂ)) := by
    unfold weightPow
    fun_prop
  exact hw.aestronglyMeasurable.mul (Lp.aestronglyMeasurable u)

private theorem sum_point_sq {d m : ℕ} (z : E d → ℂ)
    (T : JetIndex d m → E d → ℂ) (x : E d)
    (h : ∀ a, T a x = orderedSymbol a.2 x * z x) :
    (∑ a : JetIndex d m, ‖T a x‖^2) = polynomial d m x * ‖z x‖^2 := by
  simp_rw [h, norm_mul, mul_pow]
  rw [← Finset.sum_mul, (radial_props d m x).1]

private theorem weighted_assembly {d r m : ℕ} (A : Fin r → JetIndex d m → C d)
    (hAE : ∀ᵐ x ∂(volume : Measure (E d)), ∀ (j : Fin r) (a : JetIndex d m),
      A j a x = orderedSymbol a.2 x * A j (zeroJetIndex d m) x) :
    let W (j : Fin r) := weighted m (A j (zeroJetIndex d m))
    ∃ (hW : ∀ j, MemLp (W j) 2 (volume : Measure (E d))),
      (∑ a : JetIndex d m, ∑ j : Fin r, ‖A j a‖^2) =
        (∫ x, polynomial d m x * ∑ j : Fin r, ‖A j (zeroJetIndex d m) x‖^2) ∧
      lower m * (∑ j : Fin r, ‖(hW j).toLp (W j)‖^2) ≤
        (∑ a : JetIndex d m, ∑ j : Fin r, ‖A j a‖^2) ∧
      (∑ a : JetIndex d m, ∑ j : Fin r, ‖A j a‖^2) ≤
        upper m * (∑ j : Fin r, ‖(hW j).toLp (W j)‖^2) := by
  intro W
  let z (j : Fin r) : C d := A j (zeroJetIndex d m)
  let H (j : Fin r) (x : E d) : ℝ := ∑ a : JetIndex d m, ‖A j a x‖^2
  have hH (j : Fin r) := sum_int (fun a : JetIndex d m => fun x : E d => ‖A j a x‖^2)
    (fun a => integrate_normSq (A j a))
  have hIdentification (j : Fin r) : H j =ᵐ[volume]
      fun x => polynomial d m x * ‖z j x‖^2 := by
    filter_upwards [hAE] with x hx
    exact sum_point_sq (z j) (fun a => A j a) x (hx j)
  have hBounds (j : Fin r) : ∀ᵐ x ∂(volume : Measure (E d)),
      lower m * ‖W j x‖^2 ≤ H j x ∧ H j x ≤ upper m * ‖W j x‖^2 := by
    filter_upwards [hIdentification j] with x hx
    have hn : 0 ≤ ‖z j x‖^2 := sq_nonneg _
    have h := radial_props d m x
    change lower m * ‖weighted m (z j) x‖^2 ≤ H j x ∧
      H j x ≤ upper m * ‖weighted m (z j) x‖^2
    rw [hx, weighted_sq, ← mul_assoc, ← mul_assoc]
    exact ⟨mul_le_mul_of_nonneg_right h.2.2.2.1 hn, mul_le_mul_of_nonneg_right h.2.2.2.2 hn⟩
  have hL : 0 < lower m := (radial_props d m (0 : E d)).2.1
  have hMem (j : Fin r) : MemLp (W j) 2 (volume : Measure (E d)) := by
    have hm : AEStronglyMeasurable (W j) (volume : Measure (E d)) :=
      weighted_aeSM m (z j)
    apply (memLp_two_iff_integrable_sq_norm hm).2
    apply ((hH j).1.const_mul (lower m)⁻¹).mono' (hm.norm.pow 2)
    filter_upwards [hBounds j] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    change ‖W j x‖^2 ≤ (lower m)⁻¹ * H j x
    have hh : ‖W j x‖^2 * lower m ≤ H j x := by
      rw [mul_comm]; exact hx.1
    have hb := (le_div_iff₀ hL).2 hh
    simpa only [div_eq_mul_inv, mul_comm] using hb
  have hWI (j : Fin r) : Integrable (fun x => ‖W j x‖^2) (volume : Measure (E d)) :=
    (memLp_two_iff_integrable_sq_norm (hMem j).aestronglyMeasurable).1 (hMem j)
  have hNorm (j : Fin r) : ‖(hMem j).toLp (W j)‖^2 = ∫ x, ‖W j x‖^2 :=
    integral_normSq_congr _ (hMem j).coeFn_toLp
  have hCoord (j : Fin r) : (∫ x, H j x) = ∑ a : JetIndex d m, ‖A j a‖^2 := by
    rw [show (∫ x, H j x) = ∑ a : JetIndex d m, ∫ x, ‖A j a x‖^2 from (hH j).2]
    simp_rw [← FourierCoefficientMap.lp_norm_sq_eq_integral (volume : Measure (E d))]
  have hMin (j : Fin r) : lower m * ‖(hMem j).toLp (W j)‖^2 ≤
      ∑ a : JetIndex d m, ‖A j a‖^2 := by
    rw [hNorm j, ← integral_const_mul, ← hCoord j]
    exact integral_mono_ae ((hWI j).const_mul _) (hH j).1 ((hBounds j).mono fun _ hx => hx.1)
  have hMax (j : Fin r) : (∑ a : JetIndex d m, ‖A j a‖^2) ≤
      upper m * ‖(hMem j).toLp (W j)‖^2 := by
    rw [hNorm j, ← integral_const_mul, ← hCoord j]
    exact integral_mono_ae (hH j).1 ((hWI j).const_mul _) ((hBounds j).mono fun _ hx => hx.2)
  have hSwap : (∑ a : JetIndex d m, ∑ j : Fin r, ‖A j a‖^2) =
      ∑ j : Fin r, ∑ a : JetIndex d m, ‖A j a‖^2 := Finset.sum_comm
  refine ⟨hMem, ?_, ?_, ?_⟩
  · rw [hSwap]
    simp_rw [← hCoord]
    rw [← (sum_int H (fun j => (hH j).1)).2]
    apply integral_congr_ae
    filter_upwards [hAE] with x hx
    have h_eq (j : Fin r) : H j x = polynomial d m x * ‖z j x‖^2 :=
      sum_point_sq (z j) (fun a => A j a) x (hx j)
    simp_rw [h_eq]
    rw [Finset.mul_sum]
  · rw [hSwap, Finset.mul_sum]
    exact Finset.sum_le_sum (fun j _ => hMin j)
  · rw [hSwap, Finset.mul_sum]
    exact Finset.sum_le_sum (fun j _ => hMax j)

theorem originalWeakJetData_realCoordinateFourier_forward
    (d r m : ℕ) (J : WeakJetData d r m) :
    let ι (j : Fin r) : NativeE r →L[ℝ] ℂ :=
      Complex.ofRealCLM.comp ((EuclideanSpace.basisFun (Fin r) ℝ).toBasis.coord j).toContinuousLinearMap
    let F (j : Fin r) (a : JetIndex d m) : Lp ℂ 2 (volume : Measure (NativeE d)) :=
      (Lp.fourierTransformₗᵢ (NativeE d) ℂ)
        ((ι j).compLpL 2 (volume : Measure (NativeE d)) (J.slot a))
    let p (a : JetIndex d m) (ξ : NativeE d) : ℂ :=
      ∏ j : Fin a.1.val, ((2 * (Real.pi : ℂ) * Complex.I) *
        ((inner ℝ ξ (EuclideanSpace.basisFun (Fin d) ℝ (a.2 j))) : ℂ))
    let w (ξ : NativeE d) : ℝ := Real.sqrt ((1 + ‖ξ‖^2)^m)
    let W (j : Fin r) (ξ : NativeE d) : ℂ :=
      (w ξ : ℂ) * F j (zeroJetIndex d m) ξ
    let B (ξ : NativeE d) : ℝ := ∑ k ∈ Finset.range (m+1), (4 * Real.pi^2 * ‖ξ‖^2)^k
    let L : ℝ := (1/2 : ℝ)^m
    let U : ℝ := ((m+1 : ℕ) : ℝ) * (1 + 4*Real.pi^2)^m
    ∃ (hW : ∀ j : Fin r, MemLp (W j) 2 (volume : Measure (NativeE d))),
      (∀ᵐ ξ ∂(volume : Measure (NativeE d)), ∀ (j : Fin r) (a : JetIndex d m),
        F j a ξ = p a ξ * F j (zeroJetIndex d m) ξ) ∧
      (∑ a : JetIndex d m, ‖J.slot a‖^2) =
        (∫ ξ : NativeE d, B ξ * ∑ j : Fin r, ‖F j (zeroJetIndex d m) ξ‖^2) ∧
      L * (∑ j : Fin r, ‖(hW j).toLp (W j)‖^2) ≤
        (∑ a : JetIndex d m, ‖J.slot a‖^2) ∧
      (∑ a : JetIndex d m, ‖J.slot a‖^2) ≤
        U * (∑ j : Fin r, ‖(hW j).toLp (W j)‖^2) := by
  intro ι F p w W B L U
  have hAE := forward_slots J
  let A (j : Fin r) (a : JetIndex d m) : C d := fcoord j (J.slot a)
  obtain ⟨hW,hEnergy,hLower,hUpper⟩ := weighted_assembly A hAE
  have hA (a : JetIndex d m) : (∑ j : Fin r, ‖A j a‖^2) = ‖J.slot a‖^2 :=
    fcoord_normSum (J.slot a)
  simp_rw [hA] at hEnergy hLower hUpper
  exact ⟨hW,hAE,hEnergy,hLower,hUpper⟩

set_option pp.universes true
set_option pp.fullNames true
#check originalWeakJetData_realCoordinateFourier_forward
#print axioms originalWeakJetData_realCoordinateFourier_forward
end KnotHolonomy.ContractRevision20261125.P003.P033OriginalRealCoordinateFourierForward
