import KnotHolonomy.ProofExecution20261113.OriginalUnitSphereBesovDataLocalizesToTheActualFlatLiftInput
import KnotHolonomy.ProofExecution20261113.OriginalUnitSphereHasItsFiniteSmoothPartitionForTheNativeCollars
import KnotHolonomy.ProofExecution20261113.OriginalSphereBesovNormHasItsActualReverseChartBound
import KnotHolonomy.ProofExecution20261113.OriginalFlatBesovDataHasActualStrongSmoothApproximation

noncomputable section
open Filter Set MeasureTheory
open scoped _root_.Topology MeasureTheory ContDiff BigOperators ENNReal NNReal InnerProductSpace Matrix
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

namespace KnotHolonomy.ProofExecution20261113.OriginalSphereBesovDataHasActualSmoothDenseApproximants

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1074:{stage}:NOT_PASS {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_bc1306017ed4_B1074_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B1074" then
    IO.FS.withFile "B1074_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else
    pure ()

run_cmd recordBoundary "IMPORTS_READY"


open Metric Function

private abbrev X := S4StereographicMetric.E4
private abbrev Y := EuclideanSpace ℝ (Fin 3)
private abbrev S := ↥(sphere (0:X) 1)
private abbrev I := Bool × Fin 4
private abbrev W := Y × Y
private abbrev σ : Measure S := (volume : Measure X).toSphere
private abbrev m : Measure Y := volume
private abbrev angle (x y : S) := Real.arccos (inner ℝ (x:X) (y:X))
private abbrev pen (a p : ℝ) := ENNReal.ofReal (a^p)
private abbrev powAbs (p a : ℝ) := pen |a| p
private abbrev surfNorm (p : ℝ) (g : S → ℝ) :=
  (∫⁻ x : S, powAbs p (g x) ∂σ) +
    ∫⁻ q : S × S, ENNReal.ofReal (|g q.2-g q.1|^p / angle q.1 q.2^(p+2)) ∂σ.prod σ
private abbrev flatNorm (p : ℝ) (h : Y → ℝ) :=
  (∫⁻ x : Y, powAbs p (h x) ∂m) +
    ∫⁻ q : W, ENNReal.ofReal (|h (q.1+q.2)-h q.1|^p / ‖q.2‖^(p+2)) ∂m.prod m
private abbrev delta (p : ℝ) (g : S → ℝ) (q : S × S) :=
  (g q.2-g q.1) / (angle q.1 q.2)^((p+2)/p)
private abbrev moment {α : Type*} [MeasurableSpace α] (p : ℝ) (μ : Measure α) (f : α → ℝ) :=
  ∫⁻ x, powAbs p (f x) ∂μ
private abbrev powerFactor (p : ℝ) := pen (Fintype.card I : ℝ) p

private theorem pow_meas (p : ℝ) : Measurable (powAbs p) := by fun_prop

private theorem angle_continuous : Continuous (fun q : S × S => angle q.1 q.2) :=
  Real.continuous_arccos.comp ((continuous_subtype_val.comp continuous_fst).inner
    (continuous_subtype_val.comp continuous_snd))

private theorem delta_meas (p : ℝ) {g : S → ℝ} (hg : Measurable g) : Measurable (delta p g) := by
  apply (hg.comp measurable_snd |>.sub (hg.comp measurable_fst)).div
  have hr : Measurable (fun a : ℝ => a^((p+2)/p)) := by fun_prop
  exact hr.comp angle_continuous.measurable

private theorem delta_pow {p : ℝ} (hp : 0 < p) (g : S → ℝ) (q : S × S) :
    powAbs p (delta p g q) = ENNReal.ofReal (|g q.2-g q.1|^p / angle q.1 q.2^(p+2)) := by
  have hd : 0 ≤ angle q.1 q.2 := Real.arccos_nonneg _
  unfold delta powAbs pen
  rw [abs_div,abs_of_nonneg (Real.rpow_nonneg hd _),Real.div_rpow (abs_nonneg _) (Real.rpow_nonneg hd _),
    ← Real.rpow_mul hd,div_mul_cancel₀ _ hp.ne']

private theorem norm_moments {p : ℝ} (hp : 0 < p) (g : S → ℝ) :
    surfNorm p g = moment p σ g + moment p (σ.prod σ) (delta p g) := by
  simp only [surfNorm,moment,delta_pow hp]

private theorem delta_sum (p : ℝ) (g : I → S → ℝ) (q : S × S) :
    delta p (fun x => ∑ j, g j x) q = ∑ j, delta p (g j) q := by
  unfold delta
  rw [← Finset.sum_sub_distrib,Finset.sum_div]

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

private theorem moment_sum {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {p : ℝ} (hp : 0 ≤ p) (f : I → α → ℝ) (hf : ∀ j, Measurable (f j)) :
    moment p μ (fun x => ∑ j, f j x) ≤ powerFactor p * ∑ j, moment p μ (f j) := by
  have hMeas (j : I) : Measurable (fun x => powAbs p (f j x)) := (pow_meas p).comp (hf j)
  have hSum : Measurable (fun x => ∑ j, powAbs p (f j x)) :=
    Finset.measurable_sum _ (fun j _ => hMeas j)
  calc
    _ ≤ ∫⁻ x, powerFactor p * ∑ j, powAbs p (f j x) ∂μ :=
      lintegral_mono (fun x => powAbs_sum_bound p hp (fun j => f j x))
    _ = _ := by
      unfold moment
      rw [lintegral_const_mul _ hSum,lintegral_finsetSum _ (fun j _ => hMeas j)]

private theorem surfNorm_sum {p : ℝ} (hp : 0 < p) (g : I → S → ℝ) (hg : ∀ j, Measurable (g j)) :
    surfNorm p (fun x => ∑ j, g j x) ≤ powerFactor p * ∑ j, surfNorm p (g j) := by
  have hD : delta p (fun x => ∑ j, g j x) = (fun q => ∑ j, delta p (g j) q) := funext (delta_sum p g)
  rw [norm_moments hp,hD]
  calc
    _ ≤ powerFactor p * (∑ j, moment p σ (g j)) +
        powerFactor p * ∑ j, moment p (σ.prod σ) (delta p (g j)) :=
      add_le_add (moment_sum σ hp.le g hg)
        (moment_sum (σ.prod σ) hp.le (fun j => delta p (g j)) (fun j => delta_meas p (hg j)))
    _ = _ := by
      rw [← mul_add,← Finset.sum_add_distrib]
      simp only [norm_moments hp]

private theorem surfNorm_sum_finite {p : ℝ} (hp : 0 < p) (g : I → S → ℝ)
    (hg : ∀ j, Measurable (g j)) (hFin : ∀ j, surfNorm p (g j) < ⊤) :
    surfNorm p (fun x => ∑ j, g j x) < ⊤ :=
  (surfNorm_sum hp g hg).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.sum_lt_top.mpr (fun j _ => hFin j)))

private theorem finite_mul_zero_limit {f : ℕ → ℝ≥0∞} (hf : Tendsto f atTop (𝓝 0))
    {A : ℝ≥0∞} (hA : A ≠ ⊤) : Tendsto (fun n => A*f n) atTop (𝓝 0) := by
  simpa only [mul_zero] using (ENNReal.Tendsto.const_mul hf (Or.inr hA))

private theorem squeeze_zero {f g : ℕ → ℝ≥0∞} (hg : Tendsto g atTop (𝓝 0))
    (h : ∀ n, f n ≤ g n) : Tendsto f atTop (𝓝 0) := by
  apply ENNReal.tendsto_nhds_zero.2
  intro d hd
  filter_upwards [ENNReal.tendsto_nhds_zero.1 hg d hd] with n hn
  exact (h n).trans hn

private theorem surfNorm_sum_zero_limit {p : ℝ} (hp : 0 < p) (g : I → ℕ → S → ℝ)
    (hg : ∀ j n, Measurable (g j n)) (hT : ∀ j, Tendsto (fun n => surfNorm p (g j n)) atTop (𝓝 0)) :
    Tendsto (fun n => surfNorm p (fun x => ∑ j, g j n x)) atTop (𝓝 0) := by
  have hSum : Tendsto (fun n => ∑ j, surfNorm p (g j n)) atTop (𝓝 0) := by
    have h := tendsto_finsetSum (Finset.univ : Finset I) (fun j _ => hT j)
    simpa only [Finset.sum_const_zero] using h
  exact squeeze_zero (finite_mul_zero_limit hSum ENNReal.ofReal_ne_top)
    (fun n => surfNorm_sum hp _ (fun j => hg j n))

run_cmd recordBoundary "FINITE_SUMS_OF_THE_TWO_EXACT_ANGULAR_MOMENTS"


private abbrev Inc := Y →ₗᵢ[ℝ] X
private abbrev OMap := X ≃ₗᵢ[ℝ] X
private abbrev b := S4StereographicMetric.basis
private abbrev b3 := EuclideanSpace.basisFun (Fin 3) ℝ
private abbrev n : Fin 4 := 3
private abbrev t (z : X) := inner ℝ z (b n)
private abbrev tang (z : X) := z - t z • b n
private abbrev θ (O : OMap) (z : X) := O (tang z + Real.sqrt (1 - ‖tang z‖^2) • b n)
private abbrev H (O : OMap) : Set S := {x | 0 < inner ℝ (x:X) (O (b n))}
private abbrev Disk := ball (0:Y) 1
private abbrev r₀ : ℝ := 31/32
private abbrev r₁ : ℝ := 63/64
private abbrev r₂ : ℝ := 127/128
private abbrev pole (j : I) : X := if j.1 then b j.2 else -(b j.2)
private abbrev bump (j : I) (x : X) := Real.smoothTransition (4 * (inner ℝ x (pole j) - 1/4))
private abbrev total (x : X) : ℝ := ∑ j : I, bump j x
private abbrev partition (j : I) (x : X) := bump j x / (total x + (1 - Real.smoothTransition (total x)))
private abbrev coord (O : OMap) (x : X) : Y :=
  WithLp.toLp 2 (fun i : Fin 3 => inner ℝ (O.symm x) (b i.castSucc))

private def chartValue (s : ↥Disk → S) (g : S → ℝ) : Y → ℝ := by
  classical
  exact fun y => if hy : y ∈ Disk then g (s ⟨y,hy⟩) else 0

private def push (O : OMap) (h : Y → ℝ) : S → ℝ := by
  classical
  exact fun x => if x ∈ H O then h (coord O (x:X)) else 0

private theorem push_sub (O : OMap) (f g : Y → ℝ) (x : S) :
    push O (f-g) x = push O f x - push O g x := by
  classical
  by_cases hx : x ∈ H O
  · simp only [push,ite_eq_left hx,Pi.sub_apply]
  · simp only [push,ite_eq_right hx,sub_self]

private theorem inc_unique {e₁ e₂ : Inc}
    (h₁ : ∀ i : Fin 3, e₁ (b3 i) = b i.castSucc)
    (h₂ : ∀ i : Fin 3, e₂ (b3 i) = b i.castSucc) : e₁ = e₂ := by
  have h : e₁.toLinearMap = e₂.toLinearMap :=
    b3.toBasis.ext (fun i => (h₁ i).trans (h₂ i).symm)
  exact LinearIsometry.ext (fun x => LinearMap.congr_fun h x)

private theorem local_support (s : ↥Disk → S) (g : S → ℝ) {χ : Y → ℝ}
    (hχ : tsupport χ ⊆ closedBall 0 r₀) :
    tsupport (fun y => χ y * chartValue s g y) ⊆ closedBall 0 r₀ := by
  apply closure_minimal _ isClosed_closedBall
  intro y hy
  by_contra hOut
  have h0 : χ y = 0 := image_eq_zero_of_notMem_tsupport (fun hmem => hOut (hχ hmem))
  exact hy (show χ y * chartValue s g y = 0 by rw [h0,zero_mul])

private theorem minus_support {u h : Y → ℝ} {r₁ : ℝ}
    (hu : tsupport u ⊆ closedBall 0 r₁) (hh : tsupport h ⊆ closedBall 0 r₁) :
    tsupport (u-h) ⊆ closedBall 0 r₁ := by
  apply closure_minimal _ isClosed_closedBall
  intro y hy
  by_contra hOut
  have hu0 : u y = 0 := image_eq_zero_of_notMem_tsupport (fun hm => hOut (hu hm))
  have hh0 : h y = 0 := image_eq_zero_of_notMem_tsupport (fun hm => hOut (hh hm))
  exact hy (show u y-h y = 0 by rw [hu0,hh0,sub_self])

private theorem flat_smooth_sequence {p : ℝ} (hp : 2 < p) {h : Y → ℝ} (hh : Measurable h)
    (hs : tsupport h ⊆ closedBall 0 r₀) (hFin : flatNorm p h < ⊤) :
    ∃ u : ℕ → Y → ℝ,
      (∀ n, ContDiff ℝ ∞ (u n) ∧ tsupport (u n) ⊆ closedBall 0 r₁ ∧ flatNorm p (u n) ≤ flatNorm p h) ∧
      Tendsto (fun n => flatNorm p (u n-h)) atTop (𝓝 0) := by
  obtain ⟨η,_,_,_,_,hApprox⟩ :=
    OriginalFlatBesovDataHasActualStrongSmoothApproximation.the_same_flat_Besov_data_has_supported_smooth_convolutions_converging_in_its_difference_norm p hp
  let ε := fun n : ℕ => (r₁-r₀)/((n:ℝ)+2)
  let u := fun n (x : Y) => ∫ z : Y, η z * h (x-ε n • z) ∂m
  exact ⟨u,hApprox r₀ r₁ (by norm_num [r₀]) (by norm_num [r₀,r₁]) h hh hs hFin⟩

private theorem exact_piece {p : ℝ} (hp : 2 < p)
    (inc : Inc) (hi : ∀ i : Fin 3, inc (b3 i) = b i.castSucc)
    (j : I) (O : OMap) (χ : Y → ℝ) (k : NNReal) (hPole : O (b n) = pole j)
    (hPart : tsupport (partition j) ⊆ {x : X | 1/4 ≤ inner ℝ x (pole j)})
    (hCut : ∀ y : ↥Disk, χ y = partition j (θ O (inc (y:Y))))
    (hχ : ContDiff ℝ ∞ χ) (hLip : LipschitzWith k χ) (hRangeχ : ∀ y, χ y ∈ Icc (0:ℝ) 1)
    (hSuppχ : tsupport χ ⊆ closedBall 0 r₀)
    {g : S → ℝ} (hg : Measurable g) (hFin : surfNorm p g < ⊤) :
    ∃ u : ℕ → X → ℝ,
      (∀ n, ContDiff ℝ ∞ (u n) ∧ surfNorm p (fun x : S => u n (x:X)) < ⊤) ∧
      Tendsto (fun n => surfNorm p (fun x : S => u n (x:X) - partition j (x:X)*g x)) atTop (𝓝 0) := by
  classical
  obtain ⟨incLoc,hLocInc,hLocalize⟩ :=
    OriginalUnitSphereBesovDataLocalizesToTheActualFlatLiftInput.the_original_spherical_boundary_data_has_its_same_localized_flat_Besov_norm
  obtain ⟨incRev,hRevInc,hReturn⟩ :=
    OriginalSphereBesovNormHasItsActualReverseChartBound.the_actual_zero_extended_chart_read_pushes_flat_Besov_to_the_same_sphere_norm
  have heLoc : incLoc = inc := inc_unique hLocInc hi
  have heRev : incRev = inc := inc_unique hRevInc hi
  subst incLoc
  subst incRev
  obtain ⟨s,hS,_,_,_,hLocalize⟩ := hLocalize O
  obtain ⟨s',hS',_,hRange,_,hReturn⟩ := hReturn O
  have hEq : s' = s := funext (fun y => Subtype.ext ((hS' y).trans (hS y).symm))
  subst s'
  obtain ⟨A,_,hLocalize⟩ := hLocalize p r₀ r₁ hp (by norm_num [r₀])
    (by norm_num [r₀,r₁]) (by norm_num [r₁]) k
  obtain ⟨C,_,hReturn⟩ := hReturn p r₁ r₂ hp (by norm_num [r₁])
    (by norm_num [r₁,r₂]) (by norm_num [r₂])
  let h : Y → ℝ := fun y => χ y * chartValue s g y
  obtain ⟨hMeas,_,hBound,_⟩ :=
    hLocalize χ hχ hLip (fun y => ⟨(hRangeχ y).1,(hRangeχ y).2⟩) hSuppχ g hg
  have hh : Measurable h := hMeas
  have hFlatFinite : flatNorm p h < ⊤ :=
    hBound.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hFin)
  have hSupp : tsupport h ⊆ closedBall 0 r₀ := local_support s g hSuppχ
  have hLargeSupp : tsupport h ⊆ closedBall 0 r₁ :=
    hSupp.trans (closedBall_subset_closedBall (by norm_num [r₀,r₁]))
  obtain ⟨w,hw,hApprox⟩ := flat_smooth_sequence hp hh hSupp hFlatFinite
  obtain ⟨_,hReadH,_,_,_⟩ := hReturn h hh hLargeSupp
  have hGround (x : S) : push O h x = partition j (x:X) * g x := by
    by_cases hx : x ∈ H O
    · have hx' : x ∈ range s := hRange.symm ▸ hx
      obtain ⟨y,rfl⟩ := hx'
      have he : push O h (s y) = h (y:Y) := hReadH y
      rw [he]
      change χ y * chartValue s g y = partition j (s y : X) * g (s y)
      have hpoint : θ O (inc (y:Y)) = (s y : X) := (hS y).symm
      rw [hCut y,hpoint,chartValue,dite_eq_left y.property]
    · have hχzero : partition j (x:X) = 0 := by
        apply image_eq_zero_of_notMem_tsupport
        intro hm
        have hb := hPart hm
        apply hx
        change 0 < inner ℝ (x:X) (O (b n))
        rw [hPole]
        exact (by norm_num : (0:ℝ) < 1/4).trans_le hb
      simp only [push,ite_eq_right hx,hχzero,zero_mul]
  have hAt (n : ℕ) : ∃ u : X → ℝ, ContDiff ℝ ∞ u ∧
      (∀ x : S, u (x:X) = push O (w n) x) ∧ surfNorm p (fun x : S => u (x:X)) < ⊤ := by
    obtain ⟨_,_,_,hWBound,hSmooth⟩ := hReturn (w n) (hw n).1.continuous.measurable (hw n).2.1
    obtain ⟨u,hu,huRead⟩ := hSmooth (hw n).1
    have he : (fun x : S => u (x:X)) = push O (w n) := funext huRead
    refine ⟨u,hu,huRead,?_⟩
    rw [he]
    exact hWBound.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ((hw n).2.2.trans_lt hFlatFinite))
  choose u hu huRead huFin using hAt
  refine ⟨u,fun n => ⟨hu n,huFin n⟩,?_⟩
  apply squeeze_zero (finite_mul_zero_limit hApprox (A := ENNReal.ofReal C) ENNReal.ofReal_ne_top)
  intro n
  have he : (fun x : S => u n (x:X) - partition j (x:X)*g x) = push O (w n-h) := by
    funext x
    rw [huRead n x,← hGround x,push_sub]
  rw [he]
  obtain ⟨_,_,_,hErr,_⟩ := hReturn (w n-h) ((hw n).1.continuous.measurable.sub hh)
    (minus_support (hw n).2.1 hLargeSupp)
  exact hErr

run_cmd recordBoundary "ACTUAL_LOCALIZED_SMOOTH_SEQUENCES_RETURN_TO_THE_SAME_ORIGINAL_PARTITION_VALUES"


set_option linter.unusedTactic false in
theorem the_same_angular_sphere_Besov_data_is_a_strong_limit_of_ambient_smooth_values :
let E4 := S4StereographicMetric.E4;
  let S := ↥(Metric.sphere (0 : E4) 1);
  let σ : Measure S := (volume : Measure E4).toSphere;
  let dS := fun (x y : S) => Real.arccos (inner ℝ (x : E4) (y : E4));
  ∀ p : ℝ, 2 < p →
    let BN := fun h : S → ℝ =>
      (∫⁻ x : S, ENNReal.ofReal (|h x| ^ p) ∂σ) +
      ∫⁻ q : S × S, ENNReal.ofReal (|h q.2 - h q.1| ^ p /
        (dS q.1 q.2) ^ (p + 2)) ∂(σ.prod σ);
    ∀ h : S → ℝ, Measurable h → BN h < ⊤ →
      ∃ u : ℕ → E4 → ℝ,
        (∀ n, ContDiff ℝ ∞ (u n) ∧ BN (fun x : S => u n (x : E4)) < ⊤) ∧
        Tendsto (fun n => BN (fun x : S => u n (x : E4) - h x)) atTop (𝓝 0) := by
  classical
  intro E4 sphere measure dist p hp BN g hg hFin
  obtain ⟨_,_,_,_,hPart,_,hOne,inc,hi,O,χ,k,hPole,hχ⟩ :=
    OriginalUnitSphereHasItsFiniteSmoothPartitionForTheNativeCollars.the_same_original_sphere_has_eight_actual_smooth_cutoffs_with_the_literal_chart_read
  have hLocal (j : I) : ∃ u : ℕ → X → ℝ,
      (∀ n, ContDiff ℝ ∞ (u n) ∧ surfNorm p (fun x : S => u n (x:X)) < ⊤) ∧
      Tendsto (fun n => surfNorm p (fun x : S => u n (x:X) - partition j (x:X)*g x)) atTop (𝓝 0) := by
    obtain ⟨hCut,_,hχS,hLip,hR,hSupp⟩ := hχ j
    exact exact_piece hp inc hi j (O j) (χ j) (k j) (hPole j) (hPart j).2.2
      hCut hχS hLip hR hSupp hg hFin
  choose u hu hT using hLocal
  let f := fun n (x : X) => ∑ j : I, u j n x
  have hp0 : 0 < p := by linarith
  have huMeas (j : I) (n : ℕ) : Measurable (fun x : S => u j n (x:X)) :=
    ((hu j n).1.continuous.measurable.comp measurable_subtype_coe)
  refine ⟨f,fun n => ⟨ContDiff.sum (fun j _ => (hu j n).1),?_⟩,?_⟩
  · exact surfNorm_sum_finite hp0 _ (fun j => huMeas j n) (fun j => (hu j n).2)
  · let e : I → ℕ → S → ℝ := fun j n x => u j n (x:X) - partition j (x:X)*g x
    have he (j : I) (n : ℕ) : Measurable (e j n) :=
      (huMeas j n).sub (((hPart j).1.continuous.measurable.comp measurable_subtype_coe).mul hg)
    have hEq (n : ℕ) : (fun x : S => f n (x:X)-g x) = (fun x : S => ∑ j : I, e j n x) := by
      funext x
      change (∑ j : I, u j n (x:X)) - g x = ∑ j : I, (u j n (x:X)-partition j (x:X)*g x)
      rw [Finset.sum_sub_distrib,← Finset.sum_mul,hOne (x:X) x.property,one_mul]
    apply (surfNorm_sum_zero_limit hp0 e he hT).congr
    intro n
    exact congrArg (surfNorm p) (hEq n).symm


run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalSphereBesovDataHasActualSmoothDenseApproximants
