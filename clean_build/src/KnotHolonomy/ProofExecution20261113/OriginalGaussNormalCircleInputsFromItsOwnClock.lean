import KnotHolonomy.ProofExecution20261113.OriginalGaussNormalCircleFiniteComparison
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import KnotHolonomy.Dots.Development.SphereIntegration.ChartSmoothInverse
import KnotHolonomy.Unknotting.CircleRegularity

noncomputable section
open Set Filter MeasureTheory Function Manifold
open scoped Topology InnerProductSpace Manifold ContDiff
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000

open KnotHolonomy.Unknotting.KnotType (Representative S3)
open KnotHolonomy.Unknotting.SphereChart (R3 euclideanCoordinates)
open KnotHolonomy.Dots.Development.SphereIntegration
  (rotatedChart rotatedChartInverse rotatedChart_ne_pole rotatedChart_contMDiff
   rotatedChart_right_inv rotatedChart_left_inv rotatedChartInverse_contMDiffAt)


local notation "E" => EuclideanSpace ℝ (Fin 3)

namespace KnotHolonomy.ProofExecution20261113.OriginalGaussNormalCircleInputsFromItsOwnClock

open OriginalGaussNormalCircleFiniteComparison


private theorem local_inputs (a : ℝ → E) (T : E) (L : ℝ)
    (hL : 0 < L) (ha0 : a 0 = 0) (hd0 : deriv a 0 = L • T) (ha : ContDiff ℝ 1 a) :
    ∃ δ ∈ Ioo 0 Real.pi,
    (∀ s ∈ Icc (-δ) δ, ‖a s-(L*s) • T‖ ≤ (1/100000)*L*|s|) ∧
    ∀ s ∈ Icc (-δ) δ, ‖deriv a s-L • T‖ ≤ (1/100000)*L := by
  let g : ℝ → E := fun s => a s-(L*s) • T
  let c := (1/100000 : ℝ)*L
  have hc : 0 < c := by dsimp [c]; positivity
  have hd : Continuous (fun s => ‖deriv a s-L • T‖) :=
    (ha.continuous_deriv_one.sub continuous_const).norm
  have hne : ∀ᶠ s : ℝ in 𝓝 0, ‖deriv a s-L • T‖ < c :=
    hd.continuousAt.eventually_lt continuousAt_const (by rwa [hd0,sub_self,norm_zero])
  obtain ⟨ρ,hρ,hball⟩ := Metric.eventually_nhds_iff.mp hne
  let δ := min (ρ/2) (Real.pi/2)
  have hδ : 0 < δ := lt_min (half_pos hρ) (half_pos Real.pi_pos)
  have hδπ : δ < Real.pi := (min_le_right _ _).trans_lt (half_lt_self Real.pi_pos)
  have hδρ : δ < ρ := (min_le_left _ _).trans_lt (half_lt_self hρ)
  have hv (s : ℝ) (hs : s ∈ Icc (-δ) δ) : ‖deriv a s-L • T‖ ≤ c := by
    have hdist : dist s 0 < ρ := by
      rw [Real.dist_eq, sub_zero]
      exact (abs_le.mpr hs).trans_lt hδρ
    exact (hball hdist).le
  have hG (s : ℝ) : HasDerivAt g (deriv a s - L • T) s := by
    have hA : HasDerivAt a (deriv a s) s := (ha.differentiable_one s).hasDerivAt
    have hlin := ((hasDerivAt_id s).const_mul L).smul_const T
    have hlin' : HasDerivAt (fun x : ℝ => (L*x) • T) (L • T) s := by
      simpa only [id_eq,mul_one] using hlin
    exact hA.sub hlin'
  have hG0 : g 0 = 0 := by simp [g,ha0]
  refine ⟨δ,⟨hδ,hδπ⟩,?_,hv⟩
  intro s hs
  have h0 : (0 : ℝ) ∈ Icc (-δ) δ := ⟨by linarith,hδ.le⟩
  have hh := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun x _ => (hG x).differentiableAt)
    (fun x hx => by rw [(hG x).deriv]; exact hv x hx)
    (convex_Icc (-δ) δ) h0 hs
  simpa only [g,hG0,sub_zero,Real.norm_eq_abs,c] using hh

private theorem remote_inputs (a : ℝ → E) (ha : ContDiff ℝ 1 a) (δ : ℝ)
    (hδ : δ ∈ Ioo 0 Real.pi)
    (hzero : ∀ s ∈ Icc (-Real.pi) Real.pi, a s = 0 → s = 0) :
    ∃ d B : ℝ, 0 < d ∧ 0 ≤ B ∧ ∀ s ∈ Icc (-Real.pi) Real.pi, δ ≤ |s| →
      d ≤ ‖a s‖ ∧ ‖a s‖ ≤ B ∧ ‖deriv a s‖ ≤ B := by
  let P : Set ℝ := Icc (-Real.pi) Real.pi
  let R : Set ℝ := P ∩ {s : ℝ | δ ≤ |s|}
  have hφ : Continuous (fun s => ‖a s‖) := ha.continuous.norm
  have hψ : Continuous (fun s => ‖deriv a s‖) := ha.continuous_deriv_one.norm
  have hRc : IsCompact R := isCompact_Icc.inter_right
    (isClosed_le continuous_const continuous_abs)
  have hp : Real.pi ∈ R := ⟨⟨by linarith [Real.pi_pos],le_rfl⟩,
    by
      change δ ≤ |Real.pi|
      simpa only [abs_of_pos Real.pi_pos] using hδ.2.le⟩
  obtain ⟨s,hs,hmin⟩ := hRc.exists_isMinOn ⟨_,hp⟩ hφ.continuousOn
  obtain ⟨B,hBu⟩ := isCompact_Icc.bddAbove_image (hφ.max hψ).continuousOn
  have hBP : ∀ x ∈ P, max ‖a x‖ ‖deriv a x‖ ≤ B :=
    fun x hx => hBu ⟨x,hx,rfl⟩
  have hs0 : a s ≠ 0 := by
    intro h
    have hz := hzero s hs.1 h
    have hn := hs.2
    change δ ≤ |s| at hn
    rw [hz,abs_zero] at hn
    exact hδ.1.not_ge hn
  refine ⟨‖a s‖,B,norm_pos_iff.mpr hs0,
    (norm_nonneg (a Real.pi)).trans ((le_max_left _ _).trans (hBP _ hp.1)),?_⟩
  intro x hx hr
  exact ⟨hmin ⟨hx,hr⟩,(le_max_left _ _).trans (hBP _ hx),(le_max_right _ _).trans (hBP _ hx)⟩

private def normal (u v : E) (t : ℝ) : E := Real.cos t • u + Real.sin t • v
private def velocity (u v : E) (t : ℝ) : E := (-Real.sin t) • u + Real.cos t • v

private theorem normal_data (T u v : E)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hTu : ⟪T,u⟫_ℝ = 0) (hTv : ⟪T,v⟫_ℝ = 0) (huv : ⟪u,v⟫_ℝ = 0)
    (hO : volume3 T u v = 1) (t : ℝ) :
    ‖normal u v t‖ = 1 ∧ ‖velocity u v t‖ = 1 ∧ ⟪T,normal u v t⟫_ℝ = 0 ∧
    volume3 (-normal u v t) T (velocity u v t) = 1 := by
  have hn (c s : ℝ) (h : c^2+s^2=1) : ‖c • u+s • v‖ = 1 := by
    have hs : ‖c • u+s • v‖^2 = 1 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, hu,hv,real_inner_smul_left,
        real_inner_smul_right,huv]
      simpa [Real.norm_eq_abs, sq_abs] using h
    nlinarith [norm_nonneg (c • u+s • v)]
  have htr := Real.sin_sq_add_cos_sq t
  refine ⟨hn _ _ (by nlinarith), hn _ _ (by nlinarith),?_,?_⟩
  · simp [normal,inner_add_right,real_inner_smul_right,hTu,hTv]
  have hdet : volume3 (-normal u v t) T (velocity u v t) =
      (Real.sin t ^ 2 + Real.cos t ^ 2) * volume3 T u v := by
    unfold volume3 normal velocity
    rw [Matrix.det_fin_three,Matrix.det_fin_three]
    simp [-Real.sin_sq_add_cos_sq,-Real.cos_sq_add_sin_sq]
    ring
  rw [hdet,htr,hO,mul_one]

/-- The finite estimates are instantiated on a single original-angle chart
curve and a literal radius-r normal circle, without supplying separation,
a Taylor bound, a remote integral estimate, or nonvanishing as inputs. -/
private theorem normal_circle_from_the_original_euclidean_clock
    (a : ℝ → E) (T u v : E) (L : ℝ)
    (ha : ContDiff ℝ 1 a) (ha0 : a 0 = 0) (hL : 0 < L) (hder : deriv a 0 = L • T)
    (hzero : ∀ s ∈ Icc (-Real.pi) Real.pi, a s = 0 → s = 0)
    (hT : ‖T‖ = 1) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hTu : ⟪T,u⟫_ℝ = 0) (hTv : ⟪T,v⟫_ℝ = 0) (huv : ⟪u,v⟫_ℝ = 0)
    (hO : volume3 T u v = 1) :
    ∃ R : ℝ, 0 < R ∧ ∀ r ∈ Ioo 0 R,
      let b : ℝ → E := fun t => r • (Real.cos t • u + Real.sin t • v)
      (∀ s ∈ Icc (-Real.pi) Real.pi, ∀ t, b t ≠ a s) ∧
      1/54 ≤ (4*Real.pi)⁻¹ *
        ∫ p : ℝ × ℝ in Icc (-Real.pi) Real.pi ×ˢ Icc 0 (2*Real.pi), density a b p.1 p.2 := by
  obtain ⟨δ,hδ,haPos,haVel⟩ := local_inputs a T L hL ha0 hder ha
  obtain ⟨d,B,hd,hB,hremote⟩ := remote_inputs a ha δ hδ hzero
  let C := (2*Real.pi)*((d/2)⁻¹)^3*(B+1)*B
  have hC : 0 ≤ C := by dsimp [C]; positivity
  let R := min (min 1 (L*δ)) (min (d/2) ((1/108)/(C+1)))
  have hdδ : 0 < δ := hδ.1
  have hR : 0 < R := by
    dsimp [R]
    exact lt_min (lt_min zero_lt_one (mul_pos hL hdδ))
      (lt_min (half_pos hd) (div_pos (by norm_num) (by linarith)))
  refine ⟨R,hR,?_⟩
  intro r hr
  have h₁ : r ≤ 1 := (hr.2.le.trans (min_le_left _ _)).trans (min_le_left _ _)
  have h₂ : r/L ≤ δ := (div_le_iff₀ hL).mpr (by
    simpa only [mul_comm δ L] using (hr.2.le.trans (min_le_left _ _)).trans (min_le_right 1 (L*δ)))
  have h₃ : r ≤ d/2 := (hr.2.le.trans (min_le_right _ _)).trans (min_le_left _ _)
  have h₄ : C*r ≤ 1/108 := by
    have hh : r ≤ (1/108)/(C+1) :=
      (hr.2.le.trans (min_le_right _ _)).trans (min_le_right _ _)
    have h := (le_div_iff₀ (by linarith : 0 < C+1)).mp hh
    nlinarith [hr.1]
  let b : ℝ → E := fun t => r • normal u v t
  have hb : ContDiff ℝ 1 b := by unfold b normal; fun_prop
  have hbd (t : ℝ) : deriv b t = r • velocity u v t := by
    have h := (((Real.hasDerivAt_cos t).smul_const u).add
      ((Real.hasDerivAt_sin t).smul_const v)).const_smul r
    exact h.deriv
  exact actual_normal_circle_finite_comparison a b (normal u v) (velocity u v) T L r δ d B
    hL hr.1 h₁ h₂ hδ.2.le hd h₃ hB h₄ hT ha hb (normal_data T u v hu hv hTu hTv huv hO)
    (fun _ => rfl) hbd haPos haVel hremote


private def poleRead (p : S3) (x : S3) : E :=
  euclideanCoordinates (rotatedChartInverse p x)

private def poleWrite (p : S3) (x : E) : S3 :=
  rotatedChart p (euclideanCoordinates.symm x)

private theorem read_write (p : S3) (x : E) : poleRead p (poleWrite p x) = x := by
  simp [poleRead,poleWrite,rotatedChart_left_inv]

private theorem write_read (p x : S3) (hx : x ≠ p) : poleWrite p (poleRead p x) = x := by
  simp [poleRead,poleWrite,rotatedChart_right_inv,hx]

private def chartClock (p : S3) (κ : Circle → S3) (s : ℝ) : E :=
  poleRead p (κ (Circle.exp s))

private theorem chartClock_smooth (p : S3) (K : Representative) (hK : ∀ z, K z ≠ p) :
    ContDiff ℝ ∞ (chartClock p K) := by
  let f : Circle → E := fun z => poleRead p (K z)
  have h : ContMDiff (𝓡 1) 𝓘(ℝ,E) ∞ f := by
    intro z
    exact euclideanCoordinates.contDiff.contMDiff.contMDiffAt.comp z
      ((rotatedChartInverse_contMDiffAt p (K z) (hK z)).comp z (K.contMDiff z))
  exact (h.comp contMDiff_circleExp).contDiff

private theorem angular_mfderiv_nonzero :
    mfderiv 𝓘(ℝ,ℝ) (𝓡 1) Circle.exp 0 ≠ 0 := by
  let _ : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨by simp [Complex.finrank_real_complex]⟩
  let q : Circle → ℝ := fun z => (z : ℂ).im
  have hq : ContMDiff (𝓡 1) 𝓘(ℝ,ℝ) ∞ q :=
    Complex.imCLM.contDiff.contMDiff.comp contMDiff_coe_sphere
  have hexp : MDifferentiableAt 𝓘(ℝ,ℝ) (𝓡 1) Circle.exp 0 :=
    (contMDiff_circleExp (m := ∞)).mdifferentiable (by simp) _
  have hf : q ∘ Circle.exp = Real.sin := by
    funext t
    change ((Circle.exp t : Circle) : ℂ).im = Real.sin t
    rw [Circle.coe_exp,Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin]
    simp only [Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.ofReal_re,
      Complex.I_im,Complex.I_re,mul_one,mul_zero,add_zero,zero_add]
  intro hn
  have hh : HasDerivAt Real.sin 1 (0 : ℝ) := by simpa using Real.hasDerivAt_sin 0
  apply KnotHolonomy.Unknotting.mfderiv_ne_zero_of_hasDerivAt hh one_ne_zero
  rw [← hf,mfderiv_comp 0 (hq.mdifferentiable (by simp) _) hexp,hn]
  simp

private theorem chartClock_velocity (p : S3) (K : Representative) (hK : ∀ z, K z ≠ p) :
    deriv (chartClock p K) 0 ≠ 0 := by
  let c := chartClock p K
  have hc := chartClock_smooth p K hK
  have heq : poleWrite p ∘ c = K ∘ Circle.exp :=
    funext (fun s => write_read p (K (Circle.exp s)) (hK _))
  have hw : ContMDiff 𝓘(ℝ,E) (𝓡 3) ∞ (poleWrite p) :=
    (rotatedChart_contMDiff p).comp euclideanCoordinates.symm.contDiff.contMDiff
  have hk : MDifferentiableAt (𝓡 1) (𝓡 3) K (Circle.exp 0) :=
    K.contMDiff.mdifferentiable (by simp) _
  have hexp : MDifferentiableAt 𝓘(ℝ,ℝ) (𝓡 1) Circle.exp 0 :=
    (contMDiff_circleExp (m := ∞)).mdifferentiable (by simp) _
  have hkinj := K.isImmersion.mfderiv_injective (by simp) (Circle.exp 0)
  intro hn
  have hc0 : mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E) c 0 = 0 := by
    rw [mfderiv_eq_fderiv]
    apply ContinuousLinearMap.ext
    intro v
    simp [ContinuousLinearMap.comp_apply,show deriv c 0 = 0 from hn]
  have hzero : mfderiv 𝓘(ℝ,ℝ) (𝓡 3) (poleWrite p ∘ c) 0 = 0 := by
    rw [mfderiv_comp 0 (hw.mdifferentiable (by simp) _)
      ((hc.differentiable (by simp) _).mdifferentiableAt),hc0]
    simp
  have h := Eq.mp (congrArg (fun f : ℝ → S3 =>
    mfderiv 𝓘(ℝ,ℝ) (𝓡 3) f 0 = 0) heq) hzero
  rw [mfderiv_comp 0 hk hexp] at h
  apply angular_mfderiv_nonzero
  apply ContinuousLinearMap.ext
  intro v
  apply hkinj
  have h' := DFunLike.congr_fun h v
  change mfderiv (𝓡 1) (𝓡 3) K (Circle.exp 0)
    (mfderiv 𝓘(ℝ,ℝ) (𝓡 1) Circle.exp 0 v) = 0 at h'
  simpa only [zero_apply,map_zero] using h'

private theorem same_clock_unique_center (p : S3) (K : Representative) (hK : ∀ z, K z ≠ p) :
    ∀ s ∈ Icc (-Real.pi) Real.pi, chartClock p K s = chartClock p K 0 → s = 0 := by
  intro s hs hc
  have hf := congrArg (poleWrite p) hc
  change poleWrite p (poleRead p (K (Circle.exp s))) =
    poleWrite p (poleRead p (K (Circle.exp 0))) at hf
  rw [write_read p _ (hK _),write_read p _ (hK _)] at hf
  have hh := K.isEmbedding.injective hf
  rw [Circle.exp_zero,Circle.exp_eq_one] at hh
  obtain ⟨n,hn⟩ := hh
  rcases lt_trichotomy n 0 with h | h | h
  · have hn' : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
    nlinarith [hs.1, mul_le_mul_of_nonneg_right hn' Real.two_pi_pos.le,Real.pi_pos]
  · simpa [h] using hn
  · have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    nlinarith [hs.2, mul_le_mul_of_nonneg_right hn' Real.two_pi_pos.le,Real.pi_pos]

private theorem positive_normal_pair (T : E) (hT : ‖T‖ = 1) :
    ∃ u v : E, ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ ⟪T,u⟫_ℝ = 0 ∧ ⟪T,v⟫_ℝ = 0 ∧
      ⟪u,v⟫_ℝ = 0 ∧ volume3 T u v = 1 := by
  let S : Set (Fin 3) := {0}
  let f : Fin 3 → E := fun _ => T
  have hO : Orthonormal ℝ (S.domRestrict f) := by
    rw [orthonormal_iff_ite]
    intro i j
    have hi : i.val = 0 := i.property
    have hj : j.val = 0 := j.property
    have he : i = j := Subtype.ext (hi.trans hj.symm)
    subst j
    simp [Set.domRestrict,f,hT]
  obtain ⟨B,hB⟩ := hO.exists_orthonormalBasis_extension_of_card_eq (by simp)
  have hB0 : B 0 = T := hB 0 (mem_singleton _)
  have hu : ‖B 1‖ = 1 := B.orthonormal.norm_eq_one 1
  have hv : ‖B 2‖ = 1 := B.orthonormal.norm_eq_one 2
  have hi : ⟪T,B 1⟫_ℝ = 0 := hB0 ▸ (B.orthonormal.inner_eq_zero (show (0 : Fin 3) ≠ 1 by decide))
  have hj : ⟪T,B 2⟫_ℝ = 0 := hB0 ▸ (B.orthonormal.inner_eq_zero (show (0 : Fin 3) ≠ 2 by decide))
  have hij : ⟪B 1,B 2⟫_ℝ = 0 := B.orthonormal.inner_eq_zero (show (1 : Fin 3) ≠ 2 by decide)
  let A := EuclideanSpace.basisFun (Fin 3) ℝ
  let _ : Fact (Module.finrank ℝ E = 3) := ⟨by simp⟩
  have hVol := A.toBasis.orientation.abs_volumeForm_apply_of_orthonormal B
  rw [A.toBasis.orientation.volumeForm_robust A rfl, Module.Basis.det_apply] at hVol
  change |Matrix.det (Matrix.transpose (fun i j : Fin 3 => B i j))| = 1 at hVol
  rw [Matrix.det_transpose] at hVol
  have hbe : (fun i j : Fin 3 => B i j) = (fun i j : Fin 3 => ![T j,B 1 j,B 2 j] i) := by
    funext i j
    fin_cases i
    · exact congrFun (congrArg (fun v : E => v.ofLp) hB0) j
    · rfl
    · rfl
  have habs : |volume3 T (B 1) (B 2)| = 1 := by
    unfold volume3
    exact hbe ▸ hVol
  by_cases hh : 0 ≤ volume3 T (B 1) (B 2)
  · exact ⟨B 1,B 2,hu,hv,hi,hj,hij,by rwa [abs_of_nonneg hh] at habs⟩
  · refine ⟨B 1,-B 2,hu,by simp [hv],hi,by simp [hj],by simp [hij],?_⟩
    have he : volume3 T (B 1) (-B 2) = -volume3 T (B 1) (B 2) := by
      unfold volume3
      rw [Matrix.det_fin_three,Matrix.det_fin_three]
      simp
      ring
    rw [he]
    simpa [abs_of_neg (lt_of_not_ge hh)] using habs

private theorem cylinder_translation (a b : ℝ → E) (o : E)
    (ha : ContDiff ℝ 1 a) (hb : ContDiff ℝ 1 b) (s t : ℝ) :
    density (fun x => a x-o) (fun x => b x-o) s t = density a b s t := by
  have hd₁ := ((ha.differentiable_one s).hasDerivAt.sub_const o).deriv
  have hd₂ := ((hb.differentiable_one t).hasDerivAt.sub_const o).deriv
  unfold density
  rw [hd₁,hd₂]
  have e₁ : b t-o-(a s-o) = b t-a s := by abel
  have e₂ : a s-o-(b t-o) = a s-b t := by abel
  rw [e₁,e₂]

private theorem first_period (a b : ℝ → E) (ha : Function.Periodic a (2*Real.pi)) (t : ℝ) :
    Function.Periodic (fun s => density a b s t) (2*Real.pi) := by
  have hd : Periodic (deriv a) (2*Real.pi) := by
    intro t
    have he : (fun s : ℝ => a (s+2*Real.pi)) = a := funext ha
    change fderiv ℝ a (t+2*Real.pi) 1 = fderiv ℝ a t 1
    rw [← fderiv_comp_add_right (f := a) (x := t) (2*Real.pi),he]
  intro s
  simp only [density,ha s,hd s]

private theorem continuous_kernel (a b : ℝ → E) (ha : ContDiff ℝ 1 a)
    (hb : ContDiff ℝ 1 b) (hd : ∀ s t, b t ≠ a s) :
    Continuous (fun z : ℝ × ℝ => density a b z.1 z.2) := by
  have hdiff : Continuous (fun z : ℝ × ℝ => b z.2 - a z.1) :=
    (hb.continuous.comp continuous_snd).sub (ha.continuous.comp continuous_fst)
  have hnorm := (hdiff.norm.inv₀
    (fun z => norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hd z.1 z.2)))).pow 3
  have hvol : Continuous (fun z : ℝ × ℝ =>
      volume3 (a z.1-b z.2) (deriv a z.1) (deriv b z.2)) := by
    let u : ℝ × ℝ → E := fun z => a z.1-b z.2
    let v : ℝ × ℝ → E := fun z => deriv a z.1
    let w : ℝ × ℝ → E := fun z => deriv b z.2
    change Continuous (fun x => volume3 (u x) (v x) (w x))
    have hu : Continuous u := (ha.continuous.comp continuous_fst).sub (hb.continuous.comp continuous_snd)
    have hv : Continuous v := ha.continuous_deriv_one.comp continuous_fst
    have hw : Continuous w := hb.continuous_deriv_one.comp continuous_snd
    have hEq (x : ℝ × ℝ) : volume3 (u x) (v x) (w x) =
        u x 0 * v x 1 * w x 2 - u x 0 * v x 2 * w x 1 -
        u x 1 * v x 0 * w x 2 + u x 1 * v x 2 * w x 0 +
        u x 2 * v x 0 * w x 1 - u x 2 * v x 1 * w x 0 :=
      Matrix.det_fin_three (fun i j : Fin 3 => ![u x j, v x j, w x j] i)
    simp_rw [hEq]
    have hU (i : Fin 3) : Continuous (fun x => u x i) := (EuclideanSpace.proj i).continuous.comp hu
    have hV (i : Fin 3) : Continuous (fun x => v x i) := (EuclideanSpace.proj i).continuous.comp hv
    have hW (i : Fin 3) : Continuous (fun x => w x i) := (EuclideanSpace.proj i).continuous.comp hw
    fun_prop
  exact hnorm.mul hvol

private theorem first_clock_rectangle (a b : ℝ → E)
    (ha : ContDiff ℝ 1 a) (hb : ContDiff ℝ 1 b) (hd : ∀ s t, b t ≠ a s)
    (hp : Periodic a (2*Real.pi)) :
    (∫ z : ℝ × ℝ in Icc (-Real.pi) Real.pi ×ˢ Icc 0 (2*Real.pi),density a b z.1 z.2) =
      ∫ z : ℝ × ℝ in Icc 0 (2*Real.pi) ×ˢ Icc 0 (2*Real.pi),density a b z.1 z.2 := by
  let g : ℝ × ℝ → ℝ := fun z => density a b z.1 z.2
  let P := Icc (-Real.pi) Real.pi
  let Q := Icc 0 (2*Real.pi)
  have hf : Continuous g := continuous_kernel a b ha hb hd
  have hF (A : Set ℝ) (hA : IsCompact A) :
      (∫ z in A ×ˢ Q, g z) = ∫ t in Q, ∫ s in A, g (s,t) := by
    have hgi : IntegrableOn g (A ×ˢ Q) volume :=
      hf.continuousOn.integrableOn_compact (μ := volume) (hA.prod isCompact_Icc)
    have hI : Integrable g ((volume.restrict A).prod (volume.restrict Q)) := by
      simpa only [Measure.prod_restrict, ← Measure.volume_eq_prod,IntegrableOn] using hgi
    simpa only [Measure.prod_restrict, ← Measure.volume_eq_prod] using integral_prod_symm g hI
  change (∫ z in P ×ˢ Q,g z) = ∫ z in Q ×ˢ Q,g z
  rw [hF P isCompact_Icc,hF Q isCompact_Icc]
  apply integral_congr_ae
  filter_upwards [] with t
  have h := (first_period a b hp t).intervalIntegral_add_eq (-Real.pi) 0
  rw [show -Real.pi+2*Real.pi = Real.pi by ring,zero_add] at h
  simpa only [g,P,Q,intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi),
    intervalIntegral.integral_of_le Real.two_pi_pos.le,integral_Icc_eq_integral_Ioc] using h

/-- A physical complement circle at the native pole has positive real
period for the literal original ordered density and original two clocks.
This theorem does not compare to an archived named constant. -/
theorem actual_representative_has_a_small_native_normal_circle_with_positive_period :
  ∀ (K : Representative) (p : S3) (_hK : ∀ z : Circle, K z ≠ p),
    let c : ℝ → E := fun s => euclideanCoordinates (rotatedChartInverse p (K (Circle.exp s)))
    ∃ u v : E, ∃ R : ℝ, 0 < R ∧ ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ ⟪u,v⟫_ℝ = 0 ∧
      ⟪deriv c 0,u⟫_ℝ = 0 ∧ ⟪deriv c 0,v⟫_ℝ = 0 ∧ deriv c 0 ≠ 0 ∧
      ∀ r ∈ Ioo 0 R,
        let J : Circle → S3 := fun z => rotatedChart p (euclideanCoordinates.symm
          (c 0 + r • ((z : ℂ).re • u + (z : ℂ).im • v)))
        let d : ℝ → E := fun t => euclideanCoordinates (rotatedChartInverse p (J (Circle.exp t)))
        ContMDiff (𝓡 1) (𝓡 3) ∞ J ∧ Injective J ∧ (∀ z, J z ≠ p) ∧
        Disjoint (range K) (range J) ∧
          1/54 ≤ (4*Real.pi)⁻¹ *
            ∫ q : ℝ × ℝ in Icc 0 (2*Real.pi) ×ˢ Icc 0 (2*Real.pi),
              (‖d q.2-c q.1‖⁻¹)^3 * Matrix.det (fun i j : Fin 3 =>
                ![(c q.1-d q.2) j,deriv c q.1 j,deriv d q.2 j] i) := by
  intro K p _hK
  let c := chartClock p K
  let a : ℝ → E := fun s => c s-c 0
  let v₀ := deriv c 0
  let L := ‖v₀‖
  let T : E := L⁻¹ • v₀
  have hd0 : v₀ ≠ 0 := chartClock_velocity p K _hK
  have hL : 0 < L := norm_pos_iff.mpr hd0
  have hT : ‖T‖ = 1 := by
    dsimp only [T]
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hL.le)]
    exact inv_mul_cancel₀ hL.ne'
  have hc : ContDiff ℝ 1 c := (chartClock_smooth p K _hK).of_le (by simp)
  have ha : ContDiff ℝ 1 a := hc.sub contDiff_const
  have ha0 : a 0 = 0 := sub_self _
  have had : deriv a 0 = L • T := by
    have h := ((hc.differentiable_one 0).hasDerivAt.sub_const (c 0)).deriv
    change deriv a 0 = v₀ at h
    simpa [T,smul_smul,mul_inv_cancel₀ hL.ne'] using h
  have hlT : L • T = v₀ := by simp [T,smul_smul,mul_inv_cancel₀ hL.ne']
  have hau : ∀ s ∈ Icc (-Real.pi) Real.pi, a s = 0 → s = 0 := fun s hs h =>
    same_clock_unique_center p K _hK s hs (sub_eq_zero.mp h)
  obtain ⟨u,v,hu,hv,hTu,hTv,huv,hO⟩ := positive_normal_pair T hT
  obtain ⟨R,hR,hsmall⟩ := normal_circle_from_the_original_euclidean_clock
    a T u v L ha ha0 hL had hau hT hu hv hTu hTv huv hO
  have h₁ : ⟪v₀,u⟫_ℝ = 0 := by rw [← hlT,real_inner_smul_left,hTu,mul_zero]
  have h₂ : ⟪v₀,v⟫_ℝ = 0 := by rw [← hlT,real_inner_smul_left,hTv,mul_zero]
  refine ⟨u,v,R,hR,hu,hv,huv,h₁,h₂,hd0,?_⟩
  intro r hr
  let B : Circle → E := fun z => c 0 + r • ((z : ℂ).re • u + (z : ℂ).im • v)
  let J : Circle → S3 := poleWrite p ∘ B
  let d := chartClock p J
  let b : ℝ → E := fun t => r • normal u v t
  have ht := hsmall r hr
  have hj (t : ℝ) : d t = c 0 + b t := by
    change poleRead p (poleWrite p (B (Circle.exp t))) = _
    rw [read_write]
    dsimp [B,b,normal]
    rw [Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin]
    simp only [Complex.add_re,Complex.add_im,Complex.ofReal_im,Complex.ofReal_re,
      Complex.mul_re,Complex.mul_im,Complex.I_im,Complex.I_re,mul_one,mul_zero,
      add_zero,zero_add,sub_zero]
  have hsep : ∀ s t, d t ≠ c s := by
    intro s t hh
    let z : Circle := Circle.exp s
    let θ := (z : ℂ).arg
    have hθ : θ ∈ Icc (-Real.pi) Real.pi :=
      ⟨(Complex.neg_pi_lt_arg (z : ℂ)).le,Complex.arg_le_pi _⟩
    have he : Circle.exp θ = Circle.exp s := Circle.exp_arg z
    have hc' : c θ = c s := congrArg (fun z => poleRead p (K z)) he
    have h' : b t = a θ := by
      dsimp only [a]
      rw [hc',← hh,hj]
      abel
    exact ht.1 θ hθ t h'
  let _ : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨by simp [Complex.finrank_real_complex]⟩
  have hbW : ContMDiff 𝓘(ℝ,E) (𝓡 3) ∞ (poleWrite p) :=
    (rotatedChart_contMDiff p).comp euclideanCoordinates.symm.contDiff.contMDiff
  have hcomplex : ContDiff ℝ ∞ (fun z : ℂ => c 0 + r • (z.re • u + z.im • v)) := by
    have hre : ContDiff ℝ ∞ (Complex.re : ℂ → ℝ) := Complex.reCLM.contDiff
    have him : ContDiff ℝ ∞ (Complex.im : ℂ → ℝ) := Complex.imCLM.contDiff
    fun_prop
  have hjSmooth : ContMDiff (𝓡 1) (𝓡 3) ∞ J :=
    hbW.comp (hcomplex.contMDiff.comp contMDiff_coe_sphere)
  have hjInj : Injective J := by
    intro z w he
    have hBB : B z = B w := by
      have h' := congrArg (poleRead p) he
      simpa only [J, Function.comp_apply,read_write] using h'
    have hQ : r • ((z : ℂ).re • u + (z : ℂ).im • v) =
        r • ((w : ℂ).re • u + (w : ℂ).im • v) := add_left_cancel hBB
    have hvu : ⟪v,u⟫_ℝ = 0 := by rw [real_inner_comm,huv]
    have huu : ⟪u,u⟫_ℝ = 1 := by simp [hu]
    have hvv : ⟪v,v⟫_ℝ = 1 := by simp [hv]
    refine Subtype.ext (Complex.ext ?_ ?_)
    · have h := congrArg (fun x : E => ⟪x,u⟫_ℝ) hQ
      simp only [real_inner_smul_left,inner_add_left,huu,hvu,mul_one,mul_zero,add_zero] at h
      exact mul_left_cancel₀ hr.1.ne' h
    · have h := congrArg (fun x : E => ⟪x,v⟫_ℝ) hQ
      simp only [real_inner_smul_left,inner_add_left,hvv,huv,mul_one,mul_zero,zero_add] at h
      exact mul_left_cancel₀ hr.1.ne' h
  have hjpole : ∀ z, J z ≠ p := fun z => rotatedChart_ne_pole p _
  have html : Disjoint (range K) (range J) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨z,rfl⟩ ⟨w,hw⟩
    obtain ⟨s,rfl⟩ := Circle.exp_surjective z
    obtain ⟨t,rfl⟩ := Circle.exp_surjective w
    exact hsep s t (congrArg (poleRead p) hw)
  have hb : ContDiff ℝ 1 b := by unfold b normal; fun_prop
  have hD : ContDiff ℝ 1 d := by
    rw [show d = (fun t => c 0+b t) from funext hj]
    exact contDiff_const.add hb
  have hper : Periodic c (2*Real.pi) := by intro s; simp [c,chartClock]
  have hden (s t : ℝ) : density a b s t = density c d s t := by
    have hEq : b = (fun t => d t-c 0) := funext (fun t => by rw [hj]; abel)
    rw [hEq]
    exact cylinder_translation c d (c 0) hc hD s t
  refine ⟨hjSmooth,hjInj,hjpole,html,?_⟩
  change 1/54 ≤ (4*Real.pi)⁻¹ * ∫ q : ℝ × ℝ in Icc 0 (2*Real.pi) ×ˢ Icc 0 (2*Real.pi),
    density c d q.1 q.2
  rw [← first_clock_rectangle c d hc hD hsep hper]
  have hwhole :
      (∫ q : ℝ × ℝ in Icc (-Real.pi) Real.pi ×ˢ Icc 0 (2*Real.pi), density a b q.1 q.2) =
        ∫ q : ℝ × ℝ in Icc (-Real.pi) Real.pi ×ˢ Icc 0 (2*Real.pi), density c d q.1 q.2 :=
    integral_congr_ae (Filter.Eventually.of_forall (fun q : ℝ × ℝ => hden q.1 q.2))
  rw [← hwhole]
  exact ht.2

end KnotHolonomy.ProofExecution20261113.OriginalGaussNormalCircleInputsFromItsOwnClock








