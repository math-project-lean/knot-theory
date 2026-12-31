import KnotHolonomy.ProofExecution20261113.OriginalFlatSlabTraceHasItsActualFractionalBoundaryNorm
import KnotHolonomy.ProofExecution20261113.OriginalBallLocalWeakJetsHaveExactSmoothConvolutionApproximants

noncomputable section
open Filter Set MeasureTheory
open scoped _root_.Topology MeasureTheory ContDiff BigOperators ENNReal NNReal InnerProductSpace Matrix
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

namespace KnotHolonomy.ProofExecution20261113.OriginalFlatBesovDataHasItsActualMollifiedNeumannLift

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1042:{stage}:NOT_PASS {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_9ea2cd40ef89_B1042_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B1042" then
    IO.FS.withFile "B1042_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else
    pure ()

run_cmd recordBoundary "IMPORTS_READY"


open Function Metric
open scoped Pointwise

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 180000

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev X := E3 × ℝ
private abbrev b3 := EuclideanSpace.basisFun (Fin 3) ℝ
private abbrev m : Measure E3 := volume
private abbrev times : Measure ℝ := volume.restrict (Ioo 0 1)
private abbrev slabMeasure : Measure X := m.prod times
private abbrev ball1 := Metric.closedBall (0 : E3) 1
private abbrev μB : Measure E3 := m.restrict ball1
private abbrev dir : Fin 4 → X := Fin.cases (0,1) (fun i : Fin 3 => (b3 i,0))
private abbrev δ (i : Fin 4) : ℝ := (dir i).2
private abbrev D (f : X → ℝ) (i : Fin 4) (a : X) := fderiv ℝ f a (dir i)
private abbrev spatial (k : E3 → ℝ) (i : Fin 3) (z : E3) := fderiv ℝ k z (b3 i)
private abbrev Θ (k : E3 → ℝ) (i : Fin 4) (z : E3) : ℝ :=
  Fin.cases (-∑ j : Fin 3, spatial (fun w => k w * inner ℝ (b3 j) w) j z)
    (fun j : Fin 3 => spatial k j z) i
private abbrev atom (k h : E3 → ℝ) (a : X) := ∫ z, k z * h (a.1-a.2•z) ∂m
private abbrev Good (k : E3 → ℝ) := ContDiff ℝ ∞ k ∧ tsupport k ⊆ ball1

private theorem of_support_compact {k : E3 → ℝ} (hk : tsupport k ⊆ ball1) : HasCompactSupport k :=
  (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) hk

private theorem source_point_smooth : ContDiff ℝ ∞ (fun a : X × E3 => a.1.1 - a.1.2 • a.2) :=
  (contDiff_fst.comp contDiff_fst).sub ((contDiff_snd.comp contDiff_fst).smul contDiff_snd)

private def inX {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : X × E3 → F)
    (a : X × E3) : X →L[ℝ] F :=
  (fderiv ℝ f a).comp (ContinuousLinearMap.inl ℝ X E3)

private theorem contDiff_inX {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : ℕ∞ω} {f : X × E3 → F} (hf : ContDiff ℝ (n+1) f) : ContDiff ℝ n (inX f) := by
  unfold inX
  exact hf.fderiv_right (by rfl) |>.clm_comp contDiff_const

private theorem integral_hasFDeriv {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {f : X × E3 → F} (hf : ContDiff ℝ 1 f) (a : X) :
    HasFDerivAt (fun x : X => ∫ z : E3, f (x,z) ∂μB)
      (∫ z : E3, inX f (a,z) ∂μB) a := by
  let C := Metric.closedBall a 1 ×ˢ ball1
  let U := Metric.ball a 1
  have hC : IsCompact C := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hDc : Continuous (inX f) := (contDiff_inX (n := 0) (by simpa using hf)).continuous
  obtain ⟨M,hM⟩ := hC.bddAbove_image (f := fun p => ‖inX f p‖) hDc.norm.continuousOn
  have hmeas (x : X) : AEStronglyMeasurable (fun z : E3 => f (x,z)) μB :=
    (hf.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  have hfI : Integrable (fun z : E3 => f (a,z)) μB :=
    (hf.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact
      (isCompact_closedBall _ _)
  have hDm : AEStronglyMeasurable (fun z : E3 => inX f (a,z)) μB :=
    (hDc.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  have hDb : ∀ᵐ z ∂μB, ∀ x ∈ U, ‖inX f (x,z)‖ ≤ M := by
    filter_upwards [ae_restrict_mem measurableSet_closedBall (μ := m)] with z hz
    intro x hx
    exact hM ⟨(x,z),⟨Metric.ball_subset_closedBall hx,hz⟩,rfl⟩
  have hBfin : μB univ < ⊤ := by
    rw [Measure.restrict_apply_univ]
    exact (isCompact_closedBall _ _).measure_lt_top
  let : IsFiniteMeasure μB := ⟨hBfin⟩
  have hD (x : X) (z : E3) : HasFDerivAt (fun x => f (x,z)) (inX f (x,z)) x := by
    have hp : HasFDerivAt (fun y : X => (y,z)) (ContinuousLinearMap.inl ℝ X E3) x :=
      (hasFDerivAt_id x).prodMk (hasFDerivAt_const z x)
    exact (hf.differentiable (by simp) (x,z)).hasFDerivAt.comp x hp
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := μB)
    (Metric.ball_mem_nhds _ zero_lt_one) (Eventually.of_forall hmeas) hfI hDm hDb
    (integrable_const M) (Eventually.of_forall fun z x _ => hD x z)

private theorem integral_smooth_aux (n : ℕ) :
    ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
      {f : X × E3 → F}, ContDiff ℝ ((n : ℕ∞ω)+1) f →
        ContDiff ℝ (n : ℕ∞ω) (fun x : X => ∫ z : E3, f (x,z) ∂μB) := by
  induction n with
  | zero =>
      intro F _ _ _ f hf
      refine contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun a => ?_)
      exact (integral_hasFDeriv (by simpa using hf) a).continuousAt
  | succ n ih =>
      intro F _ _ _ f hf
      have h1 : ContDiff ℝ 1 f := hf.of_le (by exact_mod_cast (Nat.succ_le_succ (Nat.zero_le _)))
      have hdiff (a : X) := integral_hasFDeriv h1 a
      have he : fderiv ℝ (fun x : X => ∫ z : E3, f (x,z) ∂μB) =
          fun a => ∫ z : E3, inX f (a,z) ∂μB := funext fun a => (hdiff a).fderiv
      have hinput : ContDiff ℝ ((n : ℕ∞ω)+1+1) f := by simpa [Nat.cast_succ] using hf
      have hderiv := ih (contDiff_inX (n := (n : ℕ∞ω)+1) hinput)
      change ContDiff ℝ ((n : ℕ∞ω)+1) _
      apply contDiff_succ_iff_fderiv.mpr
      refine ⟨fun a => (hdiff a).differentiableAt, by simp,?_⟩
      rw [he]
      exact hderiv

private theorem integral_mul_restrict {k : E3 → ℝ} (hk : tsupport k ⊆ ball1)
    (g : E3 → ℝ) : (∫ z, k z * g z ∂m) = ∫ z, k z * g z ∂μB := by
  rw [← integral_indicator measurableSet_closedBall]
  apply integral_congr_ae
  filter_upwards with z
  by_cases hz : z ∈ ball1
  · rw [indicator_of_mem hz]
  · have hk0 : k z = 0 := notMem_support.mp fun hz' => hz (hk (subset_tsupport _ hz'))
    rw [indicator_of_notMem hz,hk0,zero_mul]

private theorem atom_restrict {k h : E3 → ℝ} (hk : tsupport k ⊆ ball1) (a : X) :
    atom k h a = ∫ z, k z * h (a.1-a.2•z) ∂μB :=
  integral_mul_restrict hk _

private theorem atom_smooth {k h : E3 → ℝ} (hk : Good k) (hh : ContDiff ℝ ∞ h) :
    ContDiff ℝ ∞ (atom k h) := by
  have hf : ContDiff ℝ ∞ (fun a : X × E3 => k a.2 * h (a.1.1-a.1.2•a.2)) :=
    (hk.1.comp contDiff_snd).mul (hh.comp source_point_smooth)
  have he : atom k h = fun x : X => ∫ z, k z * h (x.1-x.2•z) ∂μB := funext (atom_restrict hk.2)
  rw [he,contDiff_infty]
  intro n
  exact integral_smooth_aux n (hf.of_le (by simp))

private def parameterMap (z : E3) : X →L[ℝ] E3 :=
  ContinuousLinearMap.fst ℝ E3 ℝ - (ContinuousLinearMap.snd ℝ E3 ℝ).smulRight z

private theorem parameterMap_apply (z : E3) (a : X) : parameterMap z a = a.1 - a.2 • z := rfl

private theorem derivative_atom {k h : E3 → ℝ} (hk : Good k) (hh : ContDiff ℝ ∞ h)
    (a : X) (w : X) :
    fderiv ℝ (atom k h) a w =
      ∫ z, k z * fderiv ℝ h (a.1-a.2•z) (w.1-w.2•z) ∂m := by
  let f (z : X × E3) := k z.2 * h (z.1.1-z.1.2•z.2)
  have hf : ContDiff ℝ 1 f :=
    ((hk.1.comp contDiff_snd).mul (hh.comp source_point_smooth)).of_le (by simp)
  have hd := integral_hasFDeriv hf a
  have he : atom k h = fun x : X => ∫ z, f (x,z) ∂μB := funext (atom_restrict hk.2)
  rw [he,hd.fderiv]
  have hi : Integrable (fun z => inX f (a,z)) μB :=
    (((contDiff_inX (n := 0) (by simpa using hf)).continuous).comp
      (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact (isCompact_closedBall _ _)

  have hCalc (z : E3) : inX f (a,z) w =
      k z * fderiv ℝ h (a.1-a.2•z) (w.1-w.2•z) := by
    have hP : HasFDerivAt (fun x : X => f (x,z)) (inX f (a,z)) a := by
      have hp : HasFDerivAt (fun y : X => (y,z)) (ContinuousLinearMap.inl ℝ X E3) a :=
        (hasFDerivAt_id a).prodMk (hasFDerivAt_const z a)
      exact (hf.differentiable (by norm_num) (a,z)).hasFDerivAt.comp a hp
    have h₀ := (hh.differentiable (by simp) (parameterMap z a)).hasFDerivAt
    have hP' : HasFDerivAt (fun x : X => f (x,z))
        (k z • (fderiv ℝ h (parameterMap z a)).comp (parameterMap z)) a :=
      (h₀.comp a (parameterMap z).hasFDerivAt).const_mul (k z)
    exact congrArg (fun L : X →L[ℝ] ℝ => L w) (hP.fderiv.symm.trans hP'.fderiv)
  calc
    _ = ∫ z, inX f (a,z) w ∂μB :=
      ((ContinuousLinearMap.apply ℝ ℝ w).integral_comp_comm hi).symm
    _ = ∫ z, k z * fderiv ℝ h (a.1-a.2•z) (w.1-w.2•z) ∂μB := integral_congr_ae
      (Eventually.of_forall hCalc)
    _ = _ := (integral_mul_restrict hk.2 _).symm

run_cmd recordBoundary "FIXED_COMPACT_KERNEL_SMOOTH_ALL_PARAMETER_ORDERS"



private theorem dir_time (i : Fin 4) : |δ i| ≤ 1 := by
  refine Fin.cases ?_ (fun j => ?_) i
  · change |(1:ℝ)| ≤ 1
    norm_num
  · change |(0:ℝ)| ≤ 1
    norm_num

private theorem good_spatial {k : E3 → ℝ} (hk : Good k) (i : Fin 3) : Good (spatial k i) :=
  ⟨(contDiff_infty_iff_fderiv.mp hk.1).2.clm_apply contDiff_const,
    (tsupport_fderiv_apply_subset ℝ _).trans hk.2⟩

private theorem good_mul_coordinate {k : E3 → ℝ} (hk : Good k) (i : Fin 3) :
    Good (fun z => k z * inner ℝ (b3 i) z) := by
  exact ⟨hk.1.mul (innerSL ℝ (b3 i)).contDiff, tsupport_mul_subset_left.trans hk.2⟩

private theorem good_sum {ι : Type*} [Fintype ι] {k : ι → E3 → ℝ}
    (hk : ∀ i, Good (k i)) : Good (fun z => ∑ i, k i z) := by
  classical
  refine ⟨ContDiff.sum (fun i _ => (hk i).1),?_⟩
  apply closure_minimal _ isClosed_closedBall
  intro z hz
  by_contra h
  apply hz
  apply Finset.sum_eq_zero
  intro i _
  exact notMem_support.mp (fun hz' => h ((hk i).2 (subset_tsupport _ hz')))

private theorem good_Θ {k : E3 → ℝ} (hk : Good k) (i : Fin 4) : Good (Θ k i) := by
  refine Fin.cases ?_ (fun j => ?_) i
  · have hs := good_sum (fun j : Fin 3 => good_spatial (good_mul_coordinate hk j) j)
    exact ⟨hs.1.neg,(tsupport_comp_subset (g := Neg.neg) (neg_zero) _).trans hs.2⟩
  · exact good_spatial hk j

private theorem ibp_fixed_kernel {k h : E3 → ℝ} (hk : Good k)
    (hh : ContDiff ℝ ∞ h) (i : Fin 3) :
    (∫ z, k z * spatial h i z ∂m) = -(∫ z, spatial k i z * h z ∂m) := by
  have hk' := good_spatial hk i
  have hcd : Continuous (spatial h i) :=
    ((contDiff_infty_iff_fderiv.mp hh).2.clm_apply contDiff_const).continuous
  have h1 : Integrable (fun z => spatial k i z * h z) m :=
    (hk'.1.continuous.mul hh.continuous).integrable_of_hasCompactSupport
      (of_support_compact hk'.2).mul_right
  have h2 : Integrable (fun z => k z * spatial h i z) m :=
    (hk.1.continuous.mul hcd).integrable_of_hasCompactSupport (of_support_compact hk.2).mul_right
  have h3 : Integrable (fun z => k z * h z) m :=
    (hk.1.continuous.mul hh.continuous).integrable_of_hasCompactSupport
      (of_support_compact hk.2).mul_right
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable h1 h2 h3
    (fun z _ => hk.1.differentiable (by simp) z) (fun z _ => hh.differentiable (by simp) z)

private theorem mean_zero_spatial {k : E3 → ℝ} (hk : Good k) (j : Fin 3) :
    (∫ z, spatial k j z ∂m) = 0 := by
  have h := ibp_fixed_kernel hk (h := fun _ => 1) contDiff_const j
  have he (z : E3) : spatial (fun _ : E3 => (1 : ℝ)) j z = 0 := by
    change fderiv ℝ (fun _ : E3 => (1 : ℝ)) z (b3 j) = 0
    have hf : fderiv ℝ (fun _ : E3 => (1 : ℝ)) z = 0 :=
      (hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) z).fderiv
    rw [hf]
    rfl
  have hneg : -(∫ z, spatial k j z ∂m) = 0 := by
    simpa only [he,mul_zero,integral_zero,mul_one] using h.symm
  exact neg_eq_zero.mp hneg

private theorem mean_zero_Θ {k : E3 → ℝ} (hk : Good k) (i : Fin 4) :
    (∫ z, Θ k i z ∂m) = 0 := by
  refine Fin.cases ?_ (fun j => ?_) i
  · change (∫ z, -(∑ j : Fin 3, spatial (fun z => k z * inner ℝ (b3 j) z) j z) ∂m) = 0
    rw [integral_neg, integral_finsetSum Finset.univ]
    · simp only [mean_zero_spatial (good_mul_coordinate hk _),Finset.sum_const_zero,neg_zero]
    · intro j _
      have h := good_spatial (good_mul_coordinate hk j) j
      exact h.1.continuous.integrable_of_hasCompactSupport (of_support_compact h.2)
  · exact mean_zero_spatial hk j

private theorem atom_zero_time (k h : E3 → ℝ) (y : E3) :
    atom k h (y,0) = (∫ z, k z ∂m) * h y := by
  change (∫ z, k z * h (y-(0:ℝ)•z) ∂m) = _
  simp only [zero_smul,sub_zero,integral_mul_const]

private theorem atom_cancel_kernel_mean {k h : E3 → ℝ} (hk : Good k)
    (h0 : (∫ z, k z ∂m) = 0) (hh : Continuous h) (a : X) :
    atom k h a = ∫ z, k z * (h (a.1-a.2•z)-h a.1) ∂m := by
  have hkC := of_support_compact hk.2
  have hki := hk.1.continuous.integrable_of_hasCompactSupport (μ := m) hkC
  have hgi : Integrable (fun z : E3 => k z * h (a.1-a.2•z)) m :=
    (hk.1.continuous.mul (hh.comp
    (by fun_prop : Continuous (fun z : E3 => a.1-a.2•z)))).integrable_of_hasCompactSupport
      (μ := m) hkC.mul_right
  have hj : Integrable (fun z : E3 => k z * h a.1) m := hki.mul_const _
  simp_rw [mul_sub]
  rw [integral_sub hgi hj,integral_mul_const,h0,zero_mul,sub_zero]

private theorem derivative_z_direction {h : E3 → ℝ} (hh : ContDiff ℝ ∞ h)
    (a : X) (z w : E3) :
    fderiv ℝ (fun z : E3 => h (a.1-a.2•z)) z w =
      -a.2 * fderiv ℝ h (a.1-a.2•z) w := by
  have hP : HasFDerivAt (fun z : E3 => a.1-a.2•z)
      (-(a.2 • ContinuousLinearMap.id ℝ E3)) z := by
    have hi : HasFDerivAt (fun z : E3 => a.2 • z)
        (a.2 • ContinuousLinearMap.id ℝ E3) z := (hasFDerivAt_id (𝕜 := ℝ) z).const_smul a.2
    exact hi.const_sub a.1
  have hd := ((hh.differentiable (by simp) (a.1-a.2•z)).hasFDerivAt.comp z hP).fderiv
  have hh' : fderiv ℝ (fun z : E3 => h (a.1-a.2•z)) z = _ := hd
  rw [hh']
  simp only [ContinuousLinearMap.comp_apply,neg_apply,smul_apply,
    ContinuousLinearMap.id_apply,map_neg,map_smul,smul_eq_mul,neg_mul]

private theorem scaled_derivative_atom {k h : E3 → ℝ} (hk : Good k) (hh : ContDiff ℝ ∞ h)
    (i : Fin 4) (a : X) : a.2 * D (atom k h) i a = atom (Θ k i) h a := by
  let g : E3 → ℝ := fun z => h (a.1-a.2•z)
  have hg : ContDiff ℝ ∞ g := hh.comp (by fun_prop : ContDiff ℝ ∞ (fun z : E3 => a.1-a.2•z))
  refine Fin.cases ?_ (fun j => ?_) i
  · have hspread (z : E3) : fderiv ℝ g z z = ∑ j : Fin 3, inner ℝ (b3 j) z * spatial g j z := by
      have he := congrArg (fderiv ℝ g z) (b3.sum_repr' z).symm
      simpa only [map_sum,map_smul,smul_eq_mul] using he
    have hA (j : Fin 3) : Integrable (fun z => (k z * inner ℝ (b3 j) z) * spatial g j z) m := by
      have hdj : Continuous (spatial g j) :=
        ((contDiff_infty_iff_fderiv.mp hg).2.clm_apply contDiff_const).continuous
      exact ((good_mul_coordinate hk j).1.continuous.mul hdj).integrable_of_hasCompactSupport
        (of_support_compact (good_mul_coordinate hk j).2).mul_right
    have hB (j : Fin 3) :
        Integrable (fun z => spatial (fun z => k z * inner ℝ (b3 j) z) j z * g z) m := by
      have hj := good_spatial (good_mul_coordinate hk j) j
      exact (hj.1.continuous.mul hg.continuous).integrable_of_hasCompactSupport
        (of_support_compact hj.2).mul_right
    calc
      _ = ∫ z, k z * fderiv ℝ g z z ∂m := by
        change a.2 * fderiv ℝ (atom k h) a (dir 0) = _
        rw [derivative_atom hk hh a (dir 0),← integral_const_mul]
        apply integral_congr_ae
        filter_upwards with z
        change _ = k z * fderiv ℝ (fun z : E3 => h (a.1-a.2•z)) z z
        rw [derivative_z_direction hh]
        simp [dir]
        ring
      _ = ∑ j : Fin 3, ∫ z, (k z * inner ℝ (b3 j) z) * spatial g j z ∂m := by
        rw [← integral_finsetSum Finset.univ (fun j _ => hA j)]
        apply integral_congr_ae
        filter_upwards with z
        rw [hspread,Finset.mul_sum]
        exact Finset.sum_congr rfl (fun _ _ => (mul_assoc _ _ _).symm)
      _ = ∑ j : Fin 3, -(∫ z, spatial (fun z => k z * inner ℝ (b3 j) z) j z * g z ∂m) :=
        Finset.sum_congr rfl (fun j _ => ibp_fixed_kernel (good_mul_coordinate hk j) hg j)
      _ = _ := by
        change _ = ∫ z, (-(∑ j : Fin 3, spatial (fun z => k z * inner ℝ (b3 j) z) j z)) * g z ∂m
        simp_rw [neg_mul,Finset.sum_mul]
        rw [integral_neg,integral_finsetSum Finset.univ (fun j _ => hB j),Finset.sum_neg_distrib]
  · have he : a.2 * D (atom k h) j.succ a = -(∫ z, k z * spatial g j z ∂m) := by
      change a.2 * fderiv ℝ (atom k h) a (dir j.succ) = _
      rw [derivative_atom hk hh a (dir j.succ),← integral_const_mul,← integral_neg]
      apply integral_congr_ae
      filter_upwards with z
      change _ = -(k z * fderiv ℝ (fun z : E3 => h (a.1-a.2•z)) z (b3 j))
      rw [derivative_z_direction hh]
      simp [dir]
      ring
    exact he.trans (by rw [ibp_fixed_kernel hk hg j,neg_neg]; rfl)

run_cmd recordBoundary "EXACT_EUCLIDEAN_SCALED_DERIVATIVES_AND_MEAN_ZERO"



private abbrev powAbs (p a : ℝ) : ℝ≥0∞ := ENNReal.ofReal (|a| ^ p)
private abbrev pen (a b : ℝ) : ℝ≥0∞ := ENNReal.ofReal (a ^ b)
private abbrev HMass : ℝ≥0∞ := μB univ
private abbrev m0 (p : ℝ) (u : X → ℝ) := ∫⁻ a : X, powAbs p (u a) ∂slabMeasure
private abbrev baseMoment (p : ℝ) (h : E3 → ℝ) := ∫⁻ x : E3, powAbs p (h x) ∂m
private abbrev diffMoment (p : ℝ) (h : E3 → ℝ) :=
  ∫⁻ a : E3 × E3, ENNReal.ofReal
    (|h (a.1+a.2)-h a.1| ^ p / ‖a.2‖ ^ (p+2)) ∂m.prod m

private theorem hm_fin : HMass ≠ ⊤ := by
  change μB univ ≠ ⊤
  rw [Measure.restrict_apply_univ]
  exact (isCompact_closedBall _ _).measure_lt_top.ne

private theorem mpow_meas (p : ℝ) : Measurable (powAbs p) := by fun_prop
private theorem pen_meas (p : ℝ) : Measurable (fun z : ℝ => pen z p) := by fun_prop

private theorem power_add_exp {a : ℝ} (ha : 0 < a) (p q : ℝ) :
    pen a p * pen a q = pen a (p+q) := by
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg ha.le _), ← Real.rpow_add ha]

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

private theorem moment_const_bound (p : ℝ) (hp : 1 < p) {g : E3 → ℝ} (hg : Continuous g) :
    (∫⁻ z, ENNReal.ofReal |g z| ∂μB) ^ p ≤ HMass ^ (p-1) * ∫⁻ z, powAbs p (g z) ∂μB := by
  have hp0 : 0 < p := by linarith
  have hq : 0 ≤ (p-1)/p := div_nonneg (by linarith) hp0.le
  have hsum : 1/p + (p-1)/p = 1 := by field_simp; ring
  have he (z : E3) : ENNReal.ofReal |g z| =
      powAbs p (g z) ^ (1/p) * (1 : ℝ≥0∞)^((p-1)/p) := by
    unfold powAbs
    rw [ENNReal.one_rpow,mul_one,← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le,
      ← ENNReal.rpow_mul,show p*(1/p)=1 from by field_simp,ENNReal.rpow_one]
  have h := ENNReal.lintegral_mul_norm_pow_le
    ((mpow_meas p).comp hg.measurable).aemeasurable
    (measurable_const (a := (1:ℝ≥0∞))).aemeasurable
    (one_div_nonneg.mpr hp0.le) hq hsum (μ := μB)
  have h1 : 1/p*p = 1 := by field_simp
  have h2 : (p-1)/p*p = p-1 := by field_simp
  refine ENNReal.rpow_le_rpow (show (∫⁻ z, ENNReal.ofReal |g z| ∂μB) ≤
    (∫⁻ z, powAbs p (g z) ∂μB) ^ (1/p) * (∫⁻ _ : E3, (1:ℝ≥0∞) ∂μB) ^ ((p-1)/p)
      from (lintegral_congr he).le.trans h) hp0.le |>.trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le,← ENNReal.rpow_mul,← ENNReal.rpow_mul,
    h1,h2,ENNReal.rpow_one,lintegral_const,one_mul,mul_comm]

private theorem kernel_point_bound (p : ℝ) (hp : 1 < p)
    {k g : E3 → ℝ} (hk : Good k) (hg : Continuous g)
    {M : ℝ} (hM : ∀ z, |k z| ≤ M) :
    powAbs p (∫ z, k z * g z ∂m) ≤
      (pen M p * HMass ^ (p-1)) * ∫⁻ z, powAbs p (g z) ∂μB := by
  have hp0 : 0 ≤ p := by linarith
  have hM0 : 0 ≤ M := (abs_nonneg (k 0)).trans (hM 0)
  have hi : Integrable (fun z => |g z|) μB :=
    hg.abs.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have hJ : |∫ z, k z * g z ∂m| ≤ M * ∫ z, |g z| ∂μB := by
    rw [integral_mul_restrict hk.2]
    calc
      _ ≤ ∫ z, |k z * g z| ∂μB := by
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
          (μ := μB) (fun z => k z * g z)
      _ ≤ ∫ z, M * |g z| ∂μB := by
        apply integral_mono ((hk.1.continuous.mul hg).abs.continuousOn.integrableOn_compact
          (isCompact_closedBall _ _)) (hi.const_mul _)
        intro z
        change |k z*g z| ≤ M*|g z|
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hM z) (abs_nonneg _)
      _ = _ := integral_const_mul _ _
  calc
    _ ≤ ENNReal.ofReal ((M * (∫ z, |g z| ∂μB)) ^ p) :=
      ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (abs_nonneg _) hJ hp0)
    _ = pen M p * (∫⁻ z, ENNReal.ofReal |g z| ∂μB) ^ p := by
      have hI0 : 0 ≤ ∫ z, |g z| ∂μB := integral_nonneg fun _ => abs_nonneg _
      rw [Real.mul_rpow hM0 hI0,ENNReal.ofReal_mul (Real.rpow_nonneg hM0 _),
        ← ENNReal.ofReal_rpow_of_nonneg hI0 hp0,
        ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => abs_nonneg _)]
    _ ≤ _ := by
      rw [mul_assoc]
      gcongr
      exact moment_const_bound p hp hg

private theorem kernel_bound_exists {k : E3 → ℝ} (hk : Good k) : ∃ M ≥ (1:ℝ), ∀ z, |k z| ≤ M := by
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0:E3) 1).bddAbove_image
    (f := fun z => |k z|) hk.1.continuous.abs.continuousOn
  refine ⟨max C 1,le_max_right _ _,fun z => ?_⟩
  by_cases hz : z ∈ ball1
  · exact (hC ⟨z,hz,rfl⟩).trans (le_max_left _ _)
  · have h0 : k z = 0 := notMem_support.mp fun h => hz (hk.2 (subset_tsupport _ h))
    rw [h0, abs_zero]
    exact zero_le_one.trans (le_max_right _ _)

private theorem horizontal_shift_lintegral (f : E3 → ℝ≥0∞) (hf : Measurable f) (z : E3) :
    (∫⁻ x : E3, f (x+z) ∂m) = ∫⁻ x : E3, f x ∂m :=
  (measurePreserving_add_right m z).lintegral_comp hf

private theorem slice_point_bound (p : ℝ) (hp : 1 < p)
    {k h : E3 → ℝ} (hk : Good k) (hh : Continuous h)
    {M : ℝ} (hM : ∀ z, |k z| ≤ M) (t : ℝ) :
    (∫⁻ x : E3, powAbs p (atom k h (x,t)) ∂m) ≤
      ((pen M p * HMass ^ (p-1)) * HMass) * baseMoment p h := by
  let W (a : E3 × E3) := powAbs p (h (a.1-t•a.2))
  have hW : Measurable W := by
    have harg : Measurable (fun a : E3×E3 => a.1-t•a.2) := by fun_prop
    exact (mpow_meas p).comp (hh.measurable.comp harg)
  let C := pen M p * HMass ^ (p-1)
  calc
    _ ≤ ∫⁻ x : E3, C * (∫⁻ z, W (x,z) ∂μB) ∂m :=
      lintegral_mono fun x => kernel_point_bound p hp hk
        (hh.comp (by fun_prop : Continuous (fun z : E3 => x-t•z))) hM
    _ = C * ∫⁻ z, (∫⁻ x : E3, W (x,z) ∂m) ∂μB := by
      rw [lintegral_const_mul _ hW.lintegral_prod_right',
        ← lintegral_prod _ hW.aemeasurable,lintegral_prod_symm' _ hW]
    _ = _ := by
      have hs (z : E3) : (∫⁻ x : E3, W (x,z) ∂m) = baseMoment p h := by
        change (∫⁻ x : E3, powAbs p (h (x-t•z)) ∂m) = baseMoment p h
        simp_rw [sub_eq_add_neg]
        exact horizontal_shift_lintegral (fun x => powAbs p (h x))
          ((mpow_meas p).comp hh.measurable) (-(t•z))
      simp_rw [hs,lintegral_const]
      dsimp [C,HMass]
      ring

private theorem regular_moment_bound (p : ℝ) (hp : 1 < p)
    {k h : E3 → ℝ} (hk : Good k) (hh : ContDiff ℝ ∞ h)
    {M B : ℝ} (hM : ∀ z, |k z| ≤ M) {c : ℝ → ℝ} (hc : Measurable c)
    (hB : ∀ t ∈ Ioo (0:ℝ) 1, |c t| ≤ B) :
    m0 p (fun a => c a.2 * atom k h a) ≤
      (pen B p * ((pen M p * HMass ^ (p-1)) * HMass)) * baseMoment p h := by
  have hp0 : 0 ≤ p := by linarith
  have hF : Measurable (fun a : X => powAbs p (c a.2 * atom k h a)) :=
    (mpow_meas p).comp ((hc.comp measurable_snd).mul (atom_smooth hk hh).continuous.measurable)
  have ha := (atom_smooth hk hh).continuous
  have hμ : times univ = 1 := by simp [Real.volume_Ioo]
  change (∫⁻ a : X, powAbs p (c a.2 * atom k h a) ∂m.prod times) ≤ _
  rw [lintegral_prod_symm' _ hF]
  calc
    _ ≤ ∫⁻ t, (pen B p * ((pen M p * HMass ^ (p-1)) * HMass)) * baseMoment p h ∂times := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo (μ := (volume : Measure ℝ))
        (s := Ioo (0:ℝ) 1)] with t ht
      simp_rw [power_mul_arg]
      rw [lintegral_const_mul (f := fun x : E3 => powAbs p (atom k h (x,t))) _
        ((mpow_meas p).comp (ha.comp (continuous_id.prodMk continuous_const)).measurable),
        mul_assoc]
      exact mul_le_mul' (power_bound hp0 (hB t ht)) (slice_point_bound p hp hk hh.continuous hM t)
    _ = _ := by rw [lintegral_const,hμ,mul_one]

run_cmd recordBoundary "ACTUAL_COMPACT_KERNEL_MOMENTS_UNIFORMLY_IN_H"



private abbrev deltaSlice (p : ℝ) (h : E3 → ℝ) (w : E3) :=
  ∫⁻ x : E3, powAbs p (h (x+w)-h x) ∂m

private theorem deltaSlice_measurable (p : ℝ) {h : E3 → ℝ} (hh : Continuous h) :
    Measurable (deltaSlice p h) :=
  ((mpow_meas p).comp
    ((hh.measurable.comp (measurable_snd.add measurable_fst)).sub
      (hh.measurable.comp measurable_snd))).lintegral_prod_right'

private theorem difference_moment_eq (p : ℝ) {h : E3 → ℝ} (hh : Continuous h) :
    diffMoment p h = ∫⁻ w : E3, pen ‖w‖ (-(p+2)) * deltaSlice p h w ∂m := by
  have hF : Measurable (fun a : E3 × E3 =>
      pen ‖a.2‖ (-(p+2)) * powAbs p (h (a.1+a.2)-h a.1)) :=
    ((pen_meas _).comp (continuous_norm.measurable.comp measurable_snd)).mul
      ((mpow_meas p).comp
        ((hh.measurable.comp (measurable_fst.add measurable_snd)).sub
          (hh.measurable.comp measurable_fst)))
  calc
    _ = ∫⁻ a : E3 × E3, pen ‖a.2‖ (-(p+2)) * powAbs p (h (a.1+a.2)-h a.1)
          ∂m.prod m := by
      apply lintegral_congr
      intro a
      change ENNReal.ofReal (|h (a.1+a.2)-h a.1| ^ p / ‖a.2‖ ^ (p+2)) = _
      rw [div_eq_inv_mul,← Real.rpow_neg (norm_nonneg a.2),
        ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg _) _)]
    _ = ∫⁻ w : E3, ∫⁻ x : E3, pen ‖w‖ (-(p+2)) * powAbs p (h (x+w)-h x) ∂m ∂m :=
      lintegral_prod_symm' _ hF
    _ = _ := by
      apply lintegral_congr
      intro w
      exact lintegral_const_mul _ ((mpow_meas p).comp
        ((hh.measurable.comp (measurable_id.add measurable_const)).sub hh.measurable))

private theorem scale_ball_lintegral (F : E3 → ℝ≥0∞) (hF : Measurable F)
    (t : ℝ) (ht : 0 < t) :
    (∫⁻ z : E3, F ((-t)•z) ∂μB) =
      pen t (-3) * ∫⁻ w : E3 in Metric.closedBall (0 : E3) t, F w ∂m := by
  let s := Metric.closedBall (0 : E3) t
  let scale : E3 → E3 := fun z => (-t) • z
  have hscale : Measurable scale := by
    dsimp [scale]
    fun_prop
  have hmaps : ∀ z : E3, scale z ∈ s ↔ z ∈ ball1 := by
    intro z
    change dist ((-t)•z) 0 ≤ t ↔ dist z 0 ≤ 1
    rw [dist_zero_right,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_neg,abs_of_pos ht]
    constructor
    · intro h
      exact (mul_le_mul_iff_of_pos_left ht).mp (by simpa only [mul_one] using h)
    · intro h
      exact (mul_le_mul_of_nonneg_left h ht.le).trans_eq (mul_one _)
  have hm : Measure.map scale m = pen t (-3) • m := by
    have hdim : Module.finrank ℝ E3 = 3 := by simp [E3]
    have he := m.map_addHaar_smul (neg_ne_zero.mpr ht.ne')
    rw [hdim,abs_inv,abs_pow,abs_neg,abs_of_pos ht] at he
    change Measure.map scale m = ENNReal.ofReal (t ^ (-3 : ℝ)) • m
    rw [Real.rpow_neg ht.le, Real.rpow_ofNat t 3]
    exact he
  calc
    _ = ∫⁻ z : E3, s.indicator F (scale z) ∂m := by
      rw [← lintegral_indicator measurableSet_closedBall]
      apply lintegral_congr
      intro z
      by_cases hz : z ∈ ball1
      · rw [indicator_of_mem hz,indicator_of_mem ((hmaps z).2 hz)]
      · rw [indicator_of_notMem hz,indicator_of_notMem (fun h => hz ((hmaps z).1 h))]
    _ = ∫⁻ w : E3, s.indicator F w ∂Measure.map scale m :=
      (lintegral_map (hF.indicator measurableSet_closedBall) hscale).symm
    _ = _ := by rw [hm,lintegral_smul_measure,smul_eq_mul,lintegral_indicator measurableSet_closedBall]

private theorem scale_time_integral_bound (p : ℝ) (hp : 1 < p)
    (F : E3 → ℝ≥0∞) (hF : Measurable F) (hF0 : F 0 = 0) :
    (∫⁻ t, pen t (-p) * (∫⁻ z, F ((-t)•z) ∂μB) ∂times) ≤
      ENNReal.ofReal (1/(p+2)) * ∫⁻ w : E3, pen ‖w‖ (-(p+2)) * F w ∂m := by
  let Q (a : ℝ × E3) := if ‖a.2‖ ≤ a.1 then pen a.1 (-p-3) * F a.2 else 0
  have hS : MeasurableSet {a : ℝ × E3 | ‖a.2‖ ≤ a.1} :=
    measurableSet_le (continuous_norm.measurable.comp measurable_snd) measurable_fst
  have hQ : Measurable Q := (((pen_meas _).comp measurable_fst).mul
    (hF.comp measurable_snd)).ite hS measurable_const
  have hRow (t : ℝ) (ht : 0 < t) :
      pen t (-p) * (∫⁻ z, F ((-t)•z) ∂μB) = ∫⁻ w : E3, Q (t,w) ∂m := by
    rw [scale_ball_lintegral F hF t ht,← mul_assoc,power_add_exp ht]
    have he : (fun w : E3 => Q (t,w)) =
        (Metric.closedBall (0:E3) t).indicator (fun w => pen t (-p-3) * F w) := by
      funext w
      simp [Q,indicator,Metric.mem_closedBall,dist_zero_right]
    rw [he,lintegral_indicator measurableSet_closedBall,lintegral_const_mul _ hF]
    rw [sub_eq_add_neg (-p) (3 : ℝ)]
  have hColumn (w : E3) :
      (∫⁻ t, Q (t,w) ∂times) ≤ ENNReal.ofReal (1/(p+2)) * (pen ‖w‖ (-(p+2)) * F w) := by
    by_cases hw : w = 0
    · subst w
      simp [Q,hF0]
    · have hw0 : 0 < ‖w‖ := norm_pos_iff.mpr hw
      have he : (fun t => Q (t,w)) =
          (Ici ‖w‖).indicator (fun t => pen t (-p-3) * F w) := by
        funext t
        simp [Q,indicator,mem_Ici]
      rw [he,lintegral_indicator measurableSet_Ici]
      calc
        _ ≤ ∫⁻ t in Ici ‖w‖, pen t (-p-3) * F w ∂volume :=
          lintegral_mono' (Measure.restrict_mono Subset.rfl Measure.restrict_le_self) le_rfl
        _ = _ := by
          rw [Measure.restrict_congr_set Ioi_ae_eq_Ici.symm,
            lintegral_mul_const _ (pen_meas _)]
          have hi := integrableOn_Ioi_rpow_of_lt (a := -p-3) (by linarith) hw0
          have hn : 0 ≤ᵐ[(volume : Measure ℝ).restrict (Ioi ‖w‖)]
              fun t => t ^ (-p-3) := by
            filter_upwards [ae_restrict_mem measurableSet_Ioi (μ := (volume : Measure ℝ))] with t ht
            exact Real.rpow_nonneg (hw0.trans ht).le _
          rw [← ofReal_integral_eq_lintegral_ofReal hi hn,
            integral_Ioi_rpow_of_lt (a := -p-3) (by linarith) hw0]
          rw [show (-p-3+1:ℝ) = -(p+2) from by ring,div_neg,neg_div,neg_neg,
            div_eq_inv_mul,← one_div (p+2),ENNReal.ofReal_mul (by positivity : 0 ≤ 1/(p+2)),mul_assoc]
  calc
    _ = ∫⁻ t, ∫⁻ w : E3, Q (t,w) ∂m ∂times := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo (μ := (volume : Measure ℝ))
        (s := Ioo (0:ℝ) 1)] with t ht
      exact hRow t ht.1
    _ = ∫⁻ w : E3, ∫⁻ t, Q (t,w) ∂times ∂m :=
      (lintegral_prod Q hQ.aemeasurable).symm.trans (lintegral_prod_symm' Q hQ)
    _ ≤ _ := by
      rw [← lintegral_const_mul (f := fun w : E3 => pen ‖w‖ (-(p+2)) * F w) _
        (((pen_meas _).comp continuous_norm.measurable).mul hF)]
      exact lintegral_mono hColumn

private theorem singular_slice_bound (p : ℝ) (hp : 1 < p)
    {k h : E3 → ℝ} (hk : Good k) (h0 : (∫ z, k z ∂m) = 0) (hh : Continuous h)
    {M : ℝ} (hM : ∀ z, |k z| ≤ M) (t : ℝ) :
    (∫⁻ x : E3, powAbs p (atom k h (x,t)) ∂m) ≤
      (pen M p * HMass ^ (p-1)) * ∫⁻ z, deltaSlice p h ((-t)•z) ∂μB := by
  let W (a : E3 × E3) := powAbs p (h (a.1-t•a.2)-h a.1)
  have hW : Measurable W := by
    have harg : Measurable (fun a : E3×E3 => a.1-t•a.2) := by fun_prop
    exact (mpow_meas p).comp ((hh.measurable.comp harg).sub
      (hh.measurable.comp measurable_fst))
  let C := pen M p * HMass ^ (p-1)
  calc
    _ ≤ ∫⁻ x : E3, C * (∫⁻ z, W (x,z) ∂μB) ∂m := by
      apply lintegral_mono
      intro x
      change powAbs p (atom k h (x,t)) ≤ _
      rw [atom_cancel_kernel_mean hk h0 hh]
      exact kernel_point_bound p hp hk
        ((hh.comp (by fun_prop : Continuous (fun z : E3 => x-t•z))).sub continuous_const) hM
    _ = C * ∫⁻ z, (∫⁻ x : E3, W (x,z) ∂m) ∂μB := by
      rw [lintegral_const_mul _ hW.lintegral_prod_right',
        ← lintegral_prod _ hW.aemeasurable,lintegral_prod_symm' _ hW]
    _ = _ := by simp only [W,C,deltaSlice,sub_eq_add_neg,neg_smul]

private theorem singular_moment_bound (p : ℝ) (hp : 1 < p)
    {k h : E3 → ℝ} (hk : Good k) (h0 : (∫ z, k z ∂m) = 0) (hh : ContDiff ℝ ∞ h)
    {M B : ℝ} (hM : ∀ z, |k z| ≤ M) {c : ℝ → ℝ} (hc : Measurable c)
    (hB : ∀ t ∈ Ioo (0:ℝ) 1, |c t| ≤ B) :
    m0 p (fun a => (c a.2 * a.2⁻¹) * atom k h a) ≤
      (pen B p * (pen M p * HMass ^ (p-1)) * ENNReal.ofReal (1/(p+2))) * diffMoment p h := by
  have hp0 : 0 < p := by linarith
  have hF : Measurable (fun a : X => powAbs p ((c a.2 * a.2⁻¹) * atom k h a)) :=
    (mpow_meas p).comp (((hc.comp measurable_snd).mul measurable_snd.inv).mul
      (atom_smooth hk hh).continuous.measurable)
  let G := deltaSlice p h
  have hG : Measurable G := deltaSlice_measurable p hh.continuous
  have hG0 : G 0 = 0 := by simp [G,deltaSlice,Real.zero_rpow hp0.ne']
  have hZ : Measurable (fun t : ℝ => ∫⁻ z, G ((-t)•z) ∂μB) := by
    have hs : Measurable (fun a : ℝ × E3 => (-a.1) • a.2) := by fun_prop
    exact (hG.comp hs).lintegral_prod_right' (ν := μB)
  let C := pen B p * (pen M p * HMass ^ (p-1))
  change (∫⁻ a : X, powAbs p ((c a.2 * a.2⁻¹) * atom k h a) ∂m.prod times) ≤ _
  rw [lintegral_prod_symm' _ hF]
  calc
    _ ≤ ∫⁻ t, C * (pen t (-p) * ∫⁻ z, G ((-t)•z) ∂μB) ∂times := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo (μ := (volume : Measure ℝ))
        (s := Ioo (0:ℝ) 1)] with t ht
      simp_rw [power_mul_arg]
      rw [lintegral_const_mul (f := fun x : E3 => powAbs p (atom k h (x,t))) _
        ((mpow_meas p).comp ((atom_smooth hk hh).continuous.comp
          (continuous_id.prodMk continuous_const)).measurable)]
      have hinv : powAbs p t⁻¹ = pen t (-p) := by
        unfold powAbs pen
        rw [abs_of_pos (inv_pos.mpr ht.1),Real.rpow_neg_eq_inv_rpow]
      have hm := mul_le_mul' (mul_le_mul' (power_bound hp0.le (hB t ht))
        (le_of_eq hinv)) (singular_slice_bound p hp hk h0 hh.continuous hM t)
      refine hm.trans_eq ?_
      dsimp [C,G]
      ring
    _ = C * ∫⁻ t, pen t (-p) * (∫⁻ z, G ((-t)•z) ∂μB) ∂times :=
      lintegral_const_mul _ ((pen_meas _).mul hZ)
    _ ≤ C * (ENNReal.ofReal (1/(p+2)) * diffMoment p h) := by
      rw [difference_moment_eq p hh.continuous]
      gcongr
      exact scale_time_integral_bound p hp G hG hG0
    _ = _ := by simp only [C,mul_assoc]

run_cmd recordBoundary "SIGNED_HAAR_DILATION_GIVES_THE_LITERAL_P_PLUS_TWO_KERNEL"



private abbrev alpha (η : E3 → ℝ) (i : Fin 4) : E3 → ℝ := fun z => -Θ η i z - δ i * η z
private abbrev lift (χ : ℝ → ℝ) (η h : E3 → ℝ) : X → ℝ :=
  fun a => -(χ a.2 * a.2) * atom η h a
private abbrev lower (χ : ℝ → ℝ) (i : Fin 4) (t : ℝ) := -δ i * t * deriv χ t

private theorem alpha_good {η : E3 → ℝ} (hη : Good η) (i : Fin 4) : Good (alpha η i) := by
  have hΘ := good_Θ hη i
  refine ⟨hΘ.1.neg.sub (contDiff_const.mul hη.1),?_⟩
  apply closure_minimal _ isClosed_closedBall
  intro z hz
  by_contra h
  have ht : Θ η i z = 0 := notMem_support.mp fun ht => h (hΘ.2 (subset_tsupport _ ht))
  have he : η z = 0 := notMem_support.mp fun he => h (hη.2 (subset_tsupport _ he))
  exact hz (by simp [alpha,ht,he])

private theorem alpha_atom {η h : E3 → ℝ} (hη : Good η) (hh : Continuous h)
    (i : Fin 4) (a : X) :
    atom (alpha η i) h a = -atom (Θ η i) h a - δ i * atom η h a := by
  have Hg : Continuous (fun z : E3 => h (a.1-a.2•z)) :=
    hh.comp (by fun_prop : Continuous (fun z : E3 => a.1-a.2•z))
  have H1 := good_Θ hη i
  have Hi : Integrable (fun z => Θ η i z * h (a.1-a.2•z)) m :=
    (H1.1.continuous.mul Hg).integrable_of_hasCompactSupport (of_support_compact H1.2).mul_right
  have Hj : Integrable (fun z => η z * h (a.1-a.2•z)) m :=
    (hη.1.continuous.mul Hg).integrable_of_hasCompactSupport (of_support_compact hη.2).mul_right
  change (∫ z, (-Θ η i z - δ i * η z) * h (a.1-a.2•z) ∂m) = _
  simp_rw [sub_mul,neg_mul,mul_assoc]
  have hni : Integrable (fun z => -(Θ η i z * h (a.1-a.2•z))) m := Hi.neg
  have hmj : Integrable (fun z => δ i * (η z * h (a.1-a.2•z))) m := Hj.const_mul _
  rw [integral_sub hni hmj,integral_neg,integral_const_mul]

private theorem D_add {f g : X → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (i : Fin 4) (a : X) : D (fun x => f x + g x) i a = D f i a + D g i a :=
  congrArg (fun L : X →L[ℝ] ℝ => L (dir i)) ((hf a).hasFDerivAt.add (hg a).hasFDerivAt).fderiv

private theorem D_product {f g : X → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (i : Fin 4) (a : X) : D (fun x => f x * g x) i a = D f i a * g a + f a * D g i a := by
  have h := congrArg (fun L : X →L[ℝ] ℝ => L (dir i))
    ((hf a).hasFDerivAt.mul (hg a).hasFDerivAt).fderiv
  change fderiv ℝ (f * g) a (dir i) = (fderiv ℝ f a (dir i))*g a + f a*(fderiv ℝ g a (dir i))
  simpa only [Pi.mul_apply,add_apply,smul_apply,smul_eq_mul,
    add_comm,mul_comm] using h

private theorem D_negative {f : X → ℝ} (hf : Differentiable ℝ f)
    (i : Fin 4) (a : X) : D (fun x => -f x) i a = -D f i a :=
  congrArg (fun L : X →L[ℝ] ℝ => L (dir i)) ((hf a).hasFDerivAt.neg.fderiv)

private theorem D_time_comp {c : ℝ → ℝ} (hc : Differentiable ℝ c) (i : Fin 4) (a : X) :
    D (fun x : X => c x.2) i a = deriv c a.2 * δ i := by
  have hs : HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ E3 ℝ) a :=
    (ContinuousLinearMap.snd ℝ E3 ℝ).hasFDerivAt
  have hd := ((hc a.2).hasDerivAt.comp_hasFDerivAt a hs).fderiv
  have he : fderiv ℝ (fun x : X => c x.2) a = _ := hd
  change fderiv ℝ (fun x : X => c x.2) a (dir i) = _
  rw [he]
  simp [smul_eq_mul,δ]

private theorem lift_smooth {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) {η h : E3 → ℝ}
    (hη : Good η) (hh : ContDiff ℝ ∞ h) : ContDiff ℝ ∞ (lift χ η h) :=
  ((hχ.comp contDiff_snd).mul contDiff_snd).neg.mul (atom_smooth hη hh)

private theorem lower_smooth {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (i : Fin 4) :
    ContDiff ℝ ∞ (lower χ i) :=
  (contDiff_const.mul contDiff_id).mul (contDiff_infty_iff_deriv.mp hχ).2

private theorem derivative_lift {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) {η h : E3 → ℝ}
    (hη : Good η) (hh : ContDiff ℝ ∞ h) (i : Fin 4) (a : X) :
    D (lift χ η h) i a = χ a.2 * atom (alpha η i) h a + lower χ i a.2 * atom η h a := by
  let χX := fun x : X => χ x.2
  let tX := fun x : X => x.2
  have hχX : Differentiable ℝ χX := (hχ.comp contDiff_snd).differentiable (by simp)
  have htX : Differentiable ℝ tX := differentiable_snd
  have hj := (atom_smooth hη hh).differentiable (by simp)
  have hχD : D χX i a = deriv χ a.2 * δ i := D_time_comp (hχ.differentiable (by simp)) i a
  have htD : D tX i a = δ i := by
    change D (fun x : X => x.2) i a = _
    exact (congrArg (fun L : X →L[ℝ] ℝ => L (dir i))
      ((ContinuousLinearMap.snd ℝ E3 ℝ).hasFDerivAt (x := a)).fderiv)
  have hd : Differentiable ℝ (fun x => χX x * tX x) := hχX.mul htX
  have hdn : Differentiable ℝ (fun x => -(χX x * tX x)) := hd.neg
  change D (fun x => -(χX x * tX x) * atom η h x) i a = _
  rw [D_product hdn hj i a,D_negative hd i a,D_product hχX htX i a,
    hχD,htD,alpha_atom hη hh.continuous]
  calc
    _ = χ a.2 * (-(a.2 * D (atom η h) i a) - δ i * atom η h a) +
        lower χ i a.2 * atom η h a := by dsimp [χX,tX,lower]; ring
    _ = _ := by rw [scaled_derivative_atom hη hh]

private theorem second_derivative_lift {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    {η h : E3 → ℝ} (hη : Good η) (hh : ContDiff ℝ ∞ h) (i j : Fin 4) (a : X)
    (ht : a.2 ≠ 0) :
    D (D (lift χ η h) i) j a =
      (χ a.2 * a.2⁻¹) * atom (Θ (alpha η i) j) h a +
      (δ j * deriv χ a.2) * atom (alpha η i) h a +
      (δ j * deriv (lower χ i) a.2) * atom η h a +
      (-δ i * deriv χ a.2) * atom (Θ η j) h a := by
  let g := lower χ i
  let χX := fun x : X => χ x.2
  let gX := fun x : X => g x.2
  let P := atom (alpha η i) h
  let Q := atom η h
  have hα := alpha_good hη i
  have hχX : Differentiable ℝ χX := (hχ.differentiable (by simp)).comp differentiable_snd
  have hg : Differentiable ℝ g := (lower_smooth hχ i).differentiable (by simp)
  have hgX : Differentiable ℝ gX := hg.comp differentiable_snd
  have hP : Differentiable ℝ P := (atom_smooth hα hh).differentiable (by simp)
  have hQ : Differentiable ℝ Q := (atom_smooth hη hh).differentiable (by simp)
  have he : D (lift χ η h) i = fun x : X => (χX x * P x) + (gX x * Q x) :=
    funext (derivative_lift hχ hη hh i)
  have hhP : Differentiable ℝ (fun x => χX x * P x) := hχX.mul hP
  have hhQ : Differentiable ℝ (fun x => gX x * Q x) := hgX.mul hQ
  rw [he,D_add hhP hhQ j a,D_product hχX hP j a,D_product hgX hQ j a,
    show D χX j a = _ from D_time_comp (hχ.differentiable (by simp)) j a,
    show D gX j a = _ from D_time_comp hg j a]
  have h₁ : D P j a = a.2⁻¹ * atom (Θ (alpha η i) j) h a := by
    rw [← scaled_derivative_atom hα hh j a]
    change D P j a = a.2⁻¹ * (a.2 * D P j a)
    rw [← mul_assoc,inv_mul_cancel₀ ht,one_mul]
  have h₂ : D Q j a = a.2⁻¹ * atom (Θ η j) h a := by
    rw [← scaled_derivative_atom hη hh j a]
    change D Q j a = a.2⁻¹ * (a.2 * D Q j a)
    rw [← mul_assoc,inv_mul_cancel₀ ht,one_mul]
  rw [h₁,h₂]
  dsimp [gX,χX,g,lower,P,Q]
  field_simp
  ring

private theorem plateau_value_and_derivatives (χ : ContDiffBump (0:ℝ))
    (hχ : χ.rIn = 1/4) (t : ℝ) (ht₀ : 0 < t) (ht₁ : t < 1/4) (i : Fin 4) :
    χ t = 1 ∧ deriv (χ : ℝ → ℝ) t = 0 ∧ deriv (lower χ i) t = 0 := by
  have hBall : t ∈ Metric.ball (0:ℝ) χ.rIn := by
    simpa [hχ,Metric.mem_ball,Real.dist_eq,abs_of_pos ht₀] using ht₁
  have he := χ.eventuallyEq_one_of_mem_ball hBall
  have hd (s : ℝ) (hs : s ∈ Metric.ball (0:ℝ) χ.rIn) : deriv (χ : ℝ → ℝ) s = 0 :=
    (χ.eventuallyEq_one_of_mem_ball hs).deriv_eq.trans (deriv_const _ _)
  have hg : lower χ i =ᶠ[𝓝 t] fun _ => 0 := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hBall] with s hs
    change -δ i * s * deriv (χ : ℝ → ℝ) s = 0
    rw [hd s hs,mul_zero]
  exact ⟨he.self_of_nhds,hd t hBall,hg.deriv_eq.trans (deriv_const _ _)⟩

private theorem lift_compact (χ : ContDiffBump (0:ℝ)) (hOut : χ.rOut=1/2)
    {η h : E3 → ℝ} (hη : Good η) (hhC : HasCompactSupport h) :
    HasCompactSupport (lift χ η h) := by
  let C : Set X := (tsupport h + Metric.closedBall (0:E3) (1/2:ℝ)) ×ˢ
    Metric.closedBall (0:ℝ) (1/2:ℝ)
  have hhc : IsCompact (tsupport h) := hhC
  have hC : IsCompact C := (hhc.add (isCompact_closedBall _ _)).prod (isCompact_closedBall _ _)
  apply hC.closure_of_subset
  intro a ha
  have ht : a.2 ∈ Metric.closedBall (0:ℝ) (1/2:ℝ) := by
    by_contra ht
    have hχ0 : χ a.2 = 0 := notMem_support.mp fun hmem => ht
      (by simpa only [χ.tsupport_eq,hOut] using subset_tsupport (χ : ℝ → ℝ) hmem)
    apply ha
    simp [lift,hχ0]
  refine ⟨?_,ht⟩
  by_contra hx
  have he : atom η h a = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards with z
    change η z * h (a.1-a.2•z) = 0
    by_cases hz : z ∈ ball1
    · have hShift : a.2•z ∈ Metric.closedBall (0:E3) (1/2:ℝ) := by
        have h₁ : ‖z‖ ≤ 1 := by simpa [Metric.mem_closedBall] using hz
        have ht' : |a.2| ≤ 1/2 := by simpa [Metric.mem_closedBall,Real.dist_eq] using ht
        rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs]
        exact (mul_le_mul ht' h₁ (norm_nonneg _) (by norm_num)).trans_eq (mul_one _)
      have h0 : h (a.1-a.2•z) = 0 := notMem_support.mp fun hz' =>
        hx ⟨a.1-a.2•z,subset_tsupport _ hz',a.2•z,hShift,sub_add_cancel _ _⟩
      rw [h0,mul_zero]
    · have h0 : η z = 0 := notMem_support.mp fun hz' => hz (hη.2 (subset_tsupport _ hz'))
      rw [h0,zero_mul]
  apply ha
  simp [lift,he]

run_cmd recordBoundary "SAME_SMOOTH_LIFT_WITH_EXACT_SIGNED_HESSIAN_AND_SUPPORT"



private theorem finite_bounds {ι : Type*} [Fintype ι] {A : Type*}
    (k : ι → A → ℝ) (Q : Set A)
    (h : ∀ i, ∃ M ≥ (1:ℝ), ∀ x ∈ Q, |k i x| ≤ M) :
    ∃ M ≥ (1:ℝ), ∀ i, ∀ x ∈ Q, |k i x| ≤ M := by
  classical
  choose M hM hB using h
  let B := 1+∑ i, M i
  have hpos (i : ι) : 0 ≤ M i := zero_le_one.trans (hM i)
  have hsum : 0 ≤ ∑ i, M i := Finset.sum_nonneg fun i _ => hpos i
  refine ⟨B,le_add_of_nonneg_right hsum,fun i x hx => (hB i x hx).trans ?_⟩
  exact (Finset.single_le_sum (f := M) (fun j _ => hpos j) (Finset.mem_univ i)).trans
    (le_add_of_nonneg_left zero_le_one)

private theorem bounded_time_coefs (χ : ContDiffBump (0:ℝ)) :
    ∃ B ≥ (1:ℝ),
      (∀ t ∈ Ioo (0:ℝ) 1, |-(χ t*t)| ≤ B) ∧
      (∀ t ∈ Ioo (0:ℝ) 1, |χ t| ≤ B) ∧
      (∀ i, ∀ t ∈ Ioo (0:ℝ) 1, |lower χ i t| ≤ B) ∧
      (∀ i, ∀ t ∈ Ioo (0:ℝ) 1, |δ i * deriv (χ : ℝ → ℝ) t| ≤ B) ∧
      (∀ i j, ∀ t ∈ Ioo (0:ℝ) 1, |δ j * deriv (lower χ i) t| ≤ B) ∧
      (∀ i, ∀ t ∈ Ioo (0:ℝ) 1, |-δ i * deriv (χ : ℝ → ℝ) t| ≤ B) := by
  have hχ : ContDiff ℝ ∞ (χ : ℝ → ℝ) := χ.contDiff
  have hc (f : ℝ → ℝ) (hf : Continuous f) : ∃ C ≥ (1:ℝ), ∀ t ∈ Icc (0:ℝ) 1, |f t| ≤ C := by
    obtain ⟨C,hC⟩ := isCompact_Icc.bddAbove_image (f := fun t => |f t|) hf.abs.continuousOn
    exact ⟨max C 1,le_max_right _ _,fun t ht => (hC ⟨t,ht,rfl⟩).trans (le_max_left _ _)⟩
  obtain ⟨C,hC,hχ'⟩ := hc _ (contDiff_infty_iff_deriv.mp hχ).2.continuous
  obtain ⟨L,hL,hg⟩ := finite_bounds (fun i => deriv (lower χ i)) (Icc (0:ℝ) 1)
    (fun i => hc _ (contDiff_infty_iff_deriv.mp (lower_smooth hχ i)).2.continuous)
  let B := max C L
  have hB : 1 ≤ B := hC.trans (le_max_left _ _)
  have hBχ (t : ℝ) : |χ t| ≤ 1 := by simpa [abs_of_nonneg (χ.nonneg (x := t))] using χ.le_one (x := t)
  refine ⟨B,hB,?_,fun t _ => (hBχ t).trans hB,?_,?_,?_,?_⟩
  · intro t ht
    rw [abs_neg,abs_mul]
    exact ((mul_le_mul (hBχ t) (by simpa [abs_of_pos ht.1] using ht.2.le)
      (abs_nonneg t) zero_le_one).trans_eq (mul_one _)).trans hB
  · intro i t ht
    rw [lower,abs_mul,abs_mul,abs_neg,abs_of_pos ht.1]
    have hh : |δ i| * t ≤ 1 := (mul_le_mul (dir_time i) ht.2.le ht.1.le zero_le_one).trans_eq (mul_one _)
    exact ((mul_le_mul hh (hχ' t ⟨ht.1.le,ht.2.le⟩) (abs_nonneg _) zero_le_one).trans_eq
      (one_mul _)).trans (le_max_left _ _)
  · intro i t ht
    rw [abs_mul]
    exact ((mul_le_mul (dir_time i) (hχ' t ⟨ht.1.le,ht.2.le⟩) (abs_nonneg _) zero_le_one).trans_eq
      (one_mul _)).trans (le_max_left _ _)
  · intro i j t ht
    rw [abs_mul]
    exact ((mul_le_mul (dir_time j) (hg i t ⟨ht.1.le,ht.2.le⟩) (abs_nonneg _) zero_le_one).trans_eq
      (one_mul _)).trans (le_max_right _ _)
  · intro i t ht
    rw [abs_mul,abs_neg]
    exact ((mul_le_mul (dir_time i) (hχ' t ⟨ht.1.le,ht.2.le⟩) (abs_nonneg _) zero_le_one).trans_eq
      (one_mul _)).trans (le_max_left _ _)

private theorem compact_moment_finite (p : ℝ) (hp : 0 < p) {u : X → ℝ}
    (hu : Continuous u) (hC : HasCompactSupport u) : m0 p u < ⊤ := by
  have hm : Continuous (fun a : X => |u a| ^ p) := hu.abs.rpow_const (fun _ => Or.inr hp.le)
  have hc : HasCompactSupport (fun a : X => |u a| ^ p) :=
    hC.comp_left (g := fun r => |r|^p) (by simp [Real.zero_rpow hp.ne'])
  have hi : Integrable (fun a : X => |u a| ^ p) slabMeasure :=
    hm.integrable_of_hasCompactSupport hc
  change (∫⁻ a : X, ENNReal.ofReal (|u a| ^ p) ∂slabMeasure) < ⊤
  rw [← ofReal_integral_eq_lintegral_ofReal hi]
  · exact ENNReal.ofReal_lt_top
  · exact Eventually.of_forall fun _ => Real.rpow_nonneg (abs_nonneg _) _

private theorem original_boundary_finite (p : ℝ) (hp : 2 < p)
    (χ : ContDiffBump (0:ℝ)) {h : E3 → ℝ} (hh : ContDiff ℝ ∞ h) (hc : HasCompactSupport h) :
    baseMoment p h + diffMoment p h < ⊤ := by
  let v : X → ℝ := fun a => h a.1 * χ a.2
  have hv : ContDiff ℝ ∞ v := (hh.comp contDiff_fst).mul (χ.contDiff.comp contDiff_snd)
  have hvC : HasCompactSupport v := by
    have hi : IsCompact (tsupport h ×ˢ tsupport (χ : ℝ → ℝ)) := hc.prod χ.hasCompactSupport
    apply hi.closure_of_subset
    intro a ha
    constructor
    · apply subset_tsupport
      intro h0
      apply ha
      simp [v,h0]
    · apply subset_tsupport
      intro h0
      apply ha
      simp [v,h0]
  have h0 : (fun x : E3 => v (x,0)) = h := by
    funext x
    change h x * χ (0:ℝ) = h x
    rw [χ.one_of_mem_closedBall (by simp [χ.rIn_pos.le]),mul_one]
  obtain ⟨C,_,hTrace⟩ :=
    OriginalFlatSlabTraceHasItsActualFractionalBoundaryNorm.same_original_flat_trace_has_its_Besov_p_p_difference_bound p hp
  have hb := (hTrace v (hv.of_le (by simp)) hvC).2
  change baseMoment p (fun x => v (x,0)) + diffMoment p (fun x => v (x,0)) ≤ _ at hb
  rw [h0] at hb
  refine hb.trans_lt ?_
  have hp0 : 0 < p := by linarith
  have hfin (w : X) : m0 p (fun a => fderiv ℝ v a w) < ⊤ :=
    compact_moment_finite p hp0 ((hv.continuous_fderiv (by simp)).clm_apply continuous_const)
      (hvC.fderiv_apply ℝ w)
  have hsum : (∑ i : Fin 3, m0 p (fun a => fderiv ℝ v a (b3 i,0))) < ⊤ :=
    ENNReal.sum_lt_top.mpr (fun i _ => hfin (b3 i,0))
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr
      ⟨compact_moment_finite p hp0 hv.continuous hvC,hfin (0,1)⟩,hsum⟩)

private theorem m0_sum_const {ι : Type*} [Fintype ι] [Nonempty ι]
    (p : ℝ) (hp : 0 ≤ p) (u : ι → X → ℝ) (hu : ∀ i, Measurable (u i))
    (C : ℝ≥0∞) (hC : ∀ i, m0 p (u i) ≤ C) :
    m0 p (fun a => ∑ i, u i a) ≤ pen (Fintype.card ι : ℝ) p * ((Fintype.card ι : ℝ≥0∞) * C) := by
  refine (m0_sum_bound p hp u hu).trans ?_
  have h : (∑ i, m0 p (u i)) ≤ ∑ _ : ι, C := Finset.sum_le_sum fun i _ => hC i
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at h
  exact mul_le_mul' le_rfl h

run_cmd recordBoundary "BOUNDARY_FINITE_BY_ACTUAL_B1039_AND_UNIFORM_COEFFICIENT_BOUNDS"


set_option linter.unusedTactic false in
set_option linter.style.haveILetI false in
theorem same_original_flat_Besov_data_has_its_mollified_bounded_normal_lift :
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
    ∃ (η : E3 → ℝ) (χ : ContDiffBump (0 : ℝ)) (K : Fin 4 → Fin 4 → E3 → ℝ) (A : ℝ),
      ContDiff ℝ ∞ η ∧ (∀ z, 0 ≤ η z) ∧ tsupport η ⊆ Metric.closedBall 0 1 ∧
      (∫ z, η z ∂vol3) = 1 ∧ χ.rIn = 1/4 ∧ χ.rOut = 1/2 ∧ 0 < A ∧
      (∀ i j, ContDiff ℝ ∞ (K i j) ∧ tsupport (K i j) ⊆ Metric.closedBall 0 1 ∧
        (∫ z, K i j z ∂vol3) = 0) ∧
      ∀ h : E3 → ℝ, ContDiff ℝ ∞ h → HasCompactSupport h →
        let L : X → ℝ := fun x => -(χ x.2 * x.2) *
          (∫ z : E3, η z * h (x.1 - x.2 • z) ∂vol3);
        ContDiff ℝ ∞ L ∧ HasCompactSupport L ∧
        (∀ y : E3, L (y,0) = 0 ∧ -(time L (y,0)) = h y) ∧
        (∀ x : X, 0 < x.2 → x.2 < 1/4 → ∀ i j : Fin 4,
          D (D L i) j x = x.2⁻¹ *
            (∫ z : E3, K i j z * (h (x.1 - x.2 • z) - h x.1) ∂vol3)) ∧
        boundary h < ⊤ ∧ slab2 L ≤ ENNReal.ofReal A * boundary h := by
  classical
  intro e3 domain basis vol3 dvol bvol time space p hp qpow boundary direction derivF moment slab2
  have hp1 : 1 < p := by linarith
  have hp0 : 0 ≤ p := by linarith
  let β : ContDiffBump (0 : E3) :=
    {rIn := 1/2, rOut := 1, rIn_pos := by norm_num, rIn_lt_rOut := by norm_num}
  let η := β.normed m
  let χ : ContDiffBump (0:ℝ) :=
    {rIn := 1/4, rOut := 1/2, rIn_pos := by norm_num, rIn_lt_rOut := by norm_num}
  let K (i j : Fin 4) := Θ (alpha η i) j
  have hη : Good η := ⟨β.contDiff_normed, by rw [β.tsupport_normed_eq]⟩
  have hηI : (∫ z, η z ∂m) = 1 := β.integral_normed
  have hK (i j : Fin 4) : Good (K i j) := good_Θ (alpha_good hη i) j
  have hK0 (i j : Fin 4) : (∫ z, K i j z ∂m) = 0 := mean_zero_Θ (alpha_good hη i) j
  have hχ : ContDiff ℝ ∞ (χ : ℝ → ℝ) := χ.contDiff
  have hsχ := (contDiff_infty_iff_deriv.mp hχ).2
  obtain ⟨B,_,hBV,hBχ,hBg,hBχ',hBg',hBnχ'⟩ := bounded_time_coefs χ
  obtain ⟨Mη,_,hMη⟩ := kernel_bound_exists hη
  obtain ⟨Mα,_,hMα⟩ := finite_bounds (alpha η) univ (fun i => by
    obtain ⟨C,hC,h⟩ := kernel_bound_exists (alpha_good hη i)
    exact ⟨C,hC,fun z _ => h z⟩)
  obtain ⟨MΘ,_,hMΘ⟩ := finite_bounds (Θ η) univ (fun i => by
    obtain ⟨C,hC,h⟩ := kernel_bound_exists (good_Θ hη i)
    exact ⟨C,hC,fun z _ => h z⟩)
  obtain ⟨MK,_,hMK⟩ := finite_bounds (fun a : Fin 4 × Fin 4 => K a.1 a.2) univ (fun i => by
    obtain ⟨C,hC,h⟩ := kernel_bound_exists (hK i.1 i.2)
    exact ⟨C,hC,fun z _ => h z⟩)
  let M := max Mη (max Mα (max MΘ MK))
  have hMη' (z : E3) : |η z| ≤ M := (hMη z).trans (le_max_left _ _)
  have hMα' (i : Fin 4) (z : E3) : |alpha η i z| ≤ M :=
    (hMα i z (mem_univ _)).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hMΘ' (i : Fin 4) (z : E3) : |Θ η i z| ≤ M :=
    (hMΘ i z (mem_univ _)).trans (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
  have hMK' (i j : Fin 4) (z : E3) : |K i j z| ≤ M :=
    (hMK (i,j) z (mem_univ _)).trans (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
  let N := pen B p * (pen M p * HMass ^ (p-1))
  let CR := N * HMass
  let CS := N * ENNReal.ofReal (1/(p+2))
  let C0 := 1 + CR + CS
  let C := C0 + (4 : ℝ≥0∞) * (pen 2 p * (2*C0)) +
    4 * (4 * (pen 4 p * (4*C0)))
  have hN : N ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by linarith) hm_fin))
  have hCR : CR ≠ ⊤ := ENNReal.mul_ne_top hN hm_fin
  have hCS : CS ≠ ⊤ := ENNReal.mul_ne_top hN ENNReal.ofReal_ne_top
  have hC0 : C0 ≠ ⊤ := ENNReal.add_ne_top.mpr
    ⟨ENNReal.add_ne_top.mpr ⟨by simp,hCR⟩,hCS⟩
  have hC : C ≠ ⊤ := by
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr
      ⟨hC0, ENNReal.mul_ne_top (by simp) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.mul_ne_top (by simp) hC0))⟩,
      ENNReal.mul_ne_top (by simp) (ENNReal.mul_ne_top (by simp)
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top (by simp) hC0)))⟩
  have hCpos : 0 < C := by
    have h0 : (1 : ℝ≥0∞) ≤ C0 := by
      dsimp [C0]
      exact (le_add_of_nonneg_right zero_le).trans (le_add_of_nonneg_right zero_le)
    have h0C : C0 ≤ C := by
      dsimp [C]
      exact (le_add_of_nonneg_right zero_le).trans (le_add_of_nonneg_right zero_le)
    exact zero_lt_one.trans_le (h0.trans h0C)
  refine ⟨η,χ,K,C.toReal,hη.1,β.nonneg_normed,hη.2,hηI,rfl,rfl,
    ENNReal.toReal_pos hCpos.ne' hC,fun i j => ⟨(hK i j).1,(hK i j).2,hK0 i j⟩,?_⟩
  intro h hh hComp L
  have hLs : ContDiff ℝ ∞ L := lift_smooth hχ hη hh
  have hLC : HasCompactSupport L := lift_compact χ rfl hη hComp
  have hBfin : baseMoment p h + diffMoment p h < ⊤ := original_boundary_finite p hp χ hh hComp
  refine ⟨hLs,hLC,?_,?_,hBfin,?_⟩
  · intro y
    refine ⟨by simp [L],?_⟩
    have hD := derivative_lift hχ hη hh (0:Fin 4) (y,0)
    have hχ0 : χ (0:ℝ) = 1 := χ.one_of_mem_closedBall (by simp [χ.rIn_pos.le])
    have hA := alpha_atom hη hh.continuous (0:Fin 4) (y,0)
    change -(D (lift χ η h) 0 (y,0)) = h y
    rw [hD,hA,atom_zero_time (Θ η 0) h y,atom_zero_time η h y,mean_zero_Θ hη (0:Fin 4),hηI]
    change -(χ (0:ℝ) * (-(0*h y) - 1*(1*h y)) + lower χ 0 0 * (1*h y)) = h y
    simp [hχ0,lower]
  · intro a ht hsmall i j
    change D (D (lift χ η h) i) j a = _
    rw [second_derivative_lift hχ hη hh i j a ht.ne']
    obtain ⟨h0,h1,h2⟩ := plateau_value_and_derivatives χ rfl a.2 ht hsmall i
    simp only [h0,h1,h2,one_mul,mul_zero,zero_mul,add_zero]
    rw [atom_cancel_kernel_mean (hK i j) (hK0 i j) hh.continuous]
  run_tac liftM (recordBoundary "EXACT_OUTWARD_TRACE_AND_POSITIVE_TIME_HESSIAN_KERNEL")
  let H := baseMoment p h + diffMoment p h
  let P := C0 * H
  have hreg (k : E3 → ℝ) (hk : Good k) (hM : ∀ z, |k z| ≤ M)
      (c : ℝ → ℝ) (hc : Measurable c) (hB : ∀ t ∈ Ioo (0:ℝ) 1, |c t| ≤ B) :
      m0 p (fun a => c a.2 * atom k h a) ≤ P := by
    have hP : CR * baseMoment p h ≤ P := by
      apply mul_le_mul'
      · exact ((le_add_of_nonneg_left zero_le : CR ≤ 1+CR).trans
          (le_add_of_nonneg_right zero_le))
      · exact le_add_of_nonneg_right zero_le
    refine (regular_moment_bound p hp1 hk hh hM hc hB).trans ?_
    simpa only [CR,N,mul_assoc] using hP
  have hsing (i j : Fin 4) :
      m0 p (fun a => (χ a.2 * a.2⁻¹) * atom (K i j) h a) ≤ P := by
    have hP : CS * diffMoment p h ≤ P :=
      mul_le_mul' (le_add_of_nonneg_left zero_le) (le_add_of_nonneg_left zero_le)
    exact (singular_moment_bound p hp1 (hK i j) (hK0 i j) hh (hMK' i j)
      hχ.continuous.measurable hBχ).trans hP
  have hValue : m0 p L ≤ P :=
    hreg η hη hMη' (fun t => -(χ t*t)) (hχ.continuous.mul continuous_id).neg.measurable hBV
  have hFirst (i : Fin 4) : m0 p (D L i) ≤ pen 2 p * (2*P) := by
    let u : Fin 2 → X → ℝ := ![fun a => χ a.2 * atom (alpha η i) h a,
      fun a => lower χ i a.2 * atom η h a]
    have h0 : Measurable (u 0) := (hχ.continuous.measurable.comp measurable_snd).mul
      (atom_smooth (alpha_good hη i) hh).continuous.measurable
    have h1 : Measurable (u 1) := ((lower_smooth hχ i).continuous.measurable.comp measurable_snd).mul
      (atom_smooth hη hh).continuous.measurable
    have hB0 : m0 p (u 0) ≤ P := hreg (alpha η i) (alpha_good hη i) (hMα' i) χ
      hχ.continuous.measurable hBχ
    have hB1 : m0 p (u 1) ≤ P := hreg η hη hMη' (lower χ i)
      (lower_smooth hχ i).continuous.measurable (hBg i)
    have he : D L i = fun a => ∑ j, u j a := by
      funext a
      rw [Fin.sum_univ_two]
      exact derivative_lift hχ hη hh i a
    rw [he]
    simpa using m0_sum_const p hp0 u (fun j => by fin_cases j; exact h0; exact h1)
      P (fun j => by fin_cases j; exact hB0; exact hB1)
  have hSecond (i j : Fin 4) : m0 p (D (D L i) j) ≤ pen 4 p * (4*P) := by
    let u : Fin 4 → X → ℝ := ![fun a => (χ a.2*a.2⁻¹) * atom (K i j) h a,
      fun a => (δ j*deriv (χ : ℝ → ℝ) a.2) * atom (alpha η i) h a,
      fun a => (δ j*deriv (lower χ i) a.2) * atom η h a,
      fun a => (-δ i*deriv (χ : ℝ → ℝ) a.2) * atom (Θ η j) h a]
    have hmu0 : Measurable (u 0) := ((hχ.continuous.measurable.comp measurable_snd).mul
      measurable_snd.inv).mul (atom_smooth (hK i j) hh).continuous.measurable
    have hmu1 : Measurable (u 1) := (measurable_const.mul
      (hsχ.continuous.measurable.comp measurable_snd)).mul (atom_smooth
        (alpha_good hη i) hh).continuous.measurable
    have hmu2 : Measurable (u 2) := (measurable_const.mul
      (((contDiff_infty_iff_deriv.mp (lower_smooth hχ i)).2.continuous.measurable).comp measurable_snd)).mul
        (atom_smooth hη hh).continuous.measurable
    have hmu3 : Measurable (u 3) := (measurable_const.mul
      (hsχ.continuous.measurable.comp measurable_snd)).mul
        (atom_smooth (good_Θ hη j) hh).continuous.measurable
    have hBu0 : m0 p (u 0) ≤ P := hsing i j
    have hBu1 : m0 p (u 1) ≤ P := hreg (alpha η i) (alpha_good hη i) (hMα' i)
      (fun t => δ j * deriv (χ : ℝ → ℝ) t) (measurable_const.mul hsχ.continuous.measurable) (hBχ' j)
    have hBu2 : m0 p (u 2) ≤ P := hreg η hη hMη'
      (fun t => δ j * deriv (lower χ i) t)
      (measurable_const.mul (contDiff_infty_iff_deriv.mp (lower_smooth hχ i)).2.continuous.measurable)
      (hBg' i j)
    have hBu3 : m0 p (u 3) ≤ P := hreg (Θ η j) (good_Θ hη j) (hMΘ' j)
      (fun t => -δ i * deriv (χ : ℝ → ℝ) t) (measurable_const.mul hsχ.continuous.measurable)
      (hBnχ' i)
    have hAE : ∀ᵐ a ∂slabMeasure, a.2 ∈ Ioo (0:ℝ) 1 :=
      (Measure.quasiMeasurePreserving_snd (μ := m) (ν := times)).ae
        (ae_restrict_mem measurableSet_Ioo)
    have he : D (D L i) j =ᵐ[slabMeasure] fun a => ∑ k, u k a := by
      filter_upwards [hAE] with a ha
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
      have hD := second_derivative_lift hχ hη hh i j a ha.1.ne'
      dsimp [u] at *
      convert hD using 1 <;> abel
    have hm := lintegral_congr_ae (he.fun_comp (powAbs p))
    change m0 p (D (D L i) j) = m0 p (fun a => ∑ k, u k a) at hm
    rw [hm]
    simpa using m0_sum_const p hp0 u (fun k => by fin_cases k; exact hmu0; exact hmu1; exact hmu2; exact hmu3)
      P (fun k => by fin_cases k; exact hBu0; exact hBu1; exact hBu2; exact hBu3)
  have hFirstSum : (∑ i : Fin 4, m0 p (D L i)) ≤ 4 * (pen 2 p * (2*P)) := by
    calc
      _ ≤ ∑ _ : Fin 4, pen 2 p * (2*P) := Finset.sum_le_sum fun i _ => hFirst i
      _ = _ := by simp [nsmul_eq_mul]
  have hSecondSum : (∑ i : Fin 4, ∑ j : Fin 4, m0 p (D (D L i) j)) ≤
      4 * (4 * (pen 4 p * (4*P))) := by
    calc
      _ ≤ ∑ _ : Fin 4, ∑ _ : Fin 4, pen 4 p * (4*P) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hSecond i j
      _ = _ := by simp [nsmul_eq_mul]
  change m0 p L + (∑ i : Fin 4, m0 p (D L i)) +
    (∑ i : Fin 4, ∑ j : Fin 4, m0 p (D (D L i) j)) ≤ ENNReal.ofReal C.toReal * H
  rw [ENNReal.ofReal_toReal hC]
  calc
    _ ≤ P + 4*(pen 2 p*(2*P)) + 4*(4*(pen 4 p*(4*P))) :=
      add_le_add (add_le_add hValue hFirstSum) hSecondSum
    _ = _ := by dsimp [P,C]; ring


run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalFlatBesovDataHasItsActualMollifiedNeumannLift
