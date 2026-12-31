import KnotHolonomy.ProofExecution20261113.OriginalUnitSphereBesovChartsHaveTheirActualMeasureAndDistance

noncomputable section
open Filter Set MeasureTheory
open scoped _root_.Topology MeasureTheory ContDiff BigOperators InnerProductSpace ENNReal Matrix Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

namespace KnotHolonomy.ProofExecution20261113.OriginalSphereBesovNormHasItsActualReverseChartBound

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1067:{stage}:NOT_PASS {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_83b5a293a407_B1067_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B1067" then
    IO.FS.withFile "B1067_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else
    pure ()

run_cmd recordBoundary "IMPORTS_READY"


open Metric Function

-- The parent check resolves the actual linear-chord lower bound on the whole sphere.
elab "sphereAngularChord1047" : term => do
  let root := Lean.Name.num `_private.KnotHolonomy.ProofExecution20261113.OriginalUnitSphereBesovChartsHaveTheirActualMeasureAndDistance 0
  let ns := ((root.str "KnotHolonomy").str "ProofExecution20261113").str "OriginalUnitSphereBesovChartsHaveTheirActualMeasureAndDistance"
  Lean.Meta.mkConstWithFreshMVarLevels (ns.str "angular_chord")

private abbrev X := S4StereographicMetric.E4
private abbrev Y := EuclideanSpace ℝ (Fin 3)
private abbrev S := ↥(sphere (0 : X) 1)
private abbrev Disk := ball (0 : Y) 1
private abbrev m : Measure Y := volume
private abbrev volD : Measure ↥Disk := Measure.comap (Subtype.val : ↥Disk → Y) m
private abbrev σ : Measure S := (volume : Measure X).toSphere
private abbrev OMap := X ≃ₗᵢ[ℝ] X
private abbrev Inc := Y →ₗᵢ[ℝ] X
private abbrev b := S4StereographicMetric.basis
private abbrev b4 := EuclideanSpace.basisFun (Fin 4) ℝ
private abbrev b3 := EuclideanSpace.basisFun (Fin 3) ℝ
private abbrev n : Fin 4 := 3
private theorem basis_eq (i : Fin 4) : b4 i = b i := by
  simp only [EuclideanSpace.basisFun_apply]
  rfl

private theorem b_inner_zero {i j : Fin 4} (h : i ≠ j) : inner ℝ (b i) (b j) = 0 := by
  rw [← basis_eq i,← basis_eq j]
  exact OrthonormalBasis.inner_eq_zero b4 h

private theorem b_inner_one (i : Fin 4) : inner ℝ (b i) (b i) = 1 := by
  rw [← basis_eq i]
  exact OrthonormalBasis.inner_eq_one b4 i

private theorem b_norm_one (i : Fin 4) : ‖b i‖ = 1 := by
  rw [← basis_eq i]
  exact OrthonormalBasis.norm_eq_one b4 i

private abbrev t (z : X) := inner ℝ z (b n)
private abbrev tang (z : X) := z - t z • b n
private abbrev θ (O : OMap) (z : X) := O (tang z + Real.sqrt (1 - ‖tang z‖ ^ 2) • b n)
private abbrev height (O : OMap) (x : X) := inner ℝ x (O (b n))
private abbrev H (O : OMap) : Set S := {x | 0 < height O (x : X)}
private abbrev angle (x y : S) := Real.arccos (inner ℝ (x : X) (y : X))
private abbrev rad (a : ℝ) := Real.sqrt (1 - a^2)

private abbrev coordinate (O : OMap) (x : X) : Y :=
  WithLp.toLp 2 (fun i : Fin 3 => inner ℝ (O.symm x) (b i.castSucc))

private def coordinateL (O : OMap) : X →L[ℝ] Y :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun i => ((innerSL ℝ (b i.castSucc))).comp
      O.symm.toContinuousLinearEquiv.toContinuousLinearMap))

private theorem coordinateL_value (O : OMap) (x : X) : coordinateL O x = coordinate O x := by
  apply (WithLp.ext_iff 2).mpr
  funext i
  change inner ℝ (b i.castSucc) (O.symm x) = inner ℝ (O.symm x) (b i.castSucc)
  exact real_inner_comm _ _

private theorem coordinate_smooth (O : OMap) : ContDiff ℝ ∞ (coordinate O) := by
  rw [← funext (coordinateL_value O)]
  exact (coordinateL O).contDiff

private theorem height_smooth (O : OMap) : ContDiff ℝ ∞ (height O) := by
  have he : height O = fun z => (innerSL ℝ (O (b n))) z :=
    funext (fun z => real_inner_comm (O (b n)) z)
  rw [he]
  exact (innerSL ℝ (O (b n))).contDiff

private theorem H_measurable (O : OMap) : MeasurableSet (H O) :=
  measurableSet_lt measurable_const ((height_smooth O).continuous.measurable.comp measurable_subtype_coe)

private theorem normal_zero {inc : Inc}
    (hi : ∀ i : Fin 3, inc (b3 i) = b i.castSucc) (y : Y) : t (inc y) = 0 := by
  let L : Y →ₗ[ℝ] ℝ := (innerSL ℝ (b n)).toLinearMap.comp inc.toLinearMap
  have hL : L = 0 := by
    apply b3.toBasis.ext
    intro i
    change inner ℝ (b n) (inc (b3 i)) = 0
    rw [hi i]
    exact b_inner_zero (show n ≠ i.castSucc from (Fin.castSucc_ne_last i).symm)
  have he := LinearMap.congr_fun hL y
  change inner ℝ (b n) (inc y) = 0 at he
  exact (real_inner_comm _ _).trans he

private theorem chart_split {inc : Inc} (hi : ∀ i : Fin 3, inc (b3 i) = b i.castSucc)
    (O : OMap) {s : ↥Disk → S} (hs : ∀ y, (s y : X) = θ O (inc (y : Y))) (y : ↥Disk) :
    O.symm (s y : X) = inc (y : Y) + rad ‖(y : Y)‖ • b n := by
  rw [hs y]
  simp only [θ,tang,normal_zero hi,zero_smul,sub_zero,inc.norm_map,O.symm_apply_apply,rad]

private theorem coordinate_chart {inc : Inc} (hi : ∀ i : Fin 3, inc (b3 i) = b i.castSucc)
    (O : OMap) {s : ↥Disk → S} (hs : ∀ y, (s y : X) = θ O (inc (y : Y))) (y : ↥Disk) :
    coordinate O (s y : X) = (y : Y) := by
  apply (WithLp.ext_iff 2).mpr
  funext i
  change inner ℝ (O.symm (s y : X)) (b i.castSucc) = (y : Y) i
  have hz : inner ℝ (b n) (b i.castSucc) = 0 :=
    b_inner_zero (show n ≠ i.castSucc from (Fin.castSucc_ne_last i).symm)
  rw [chart_split hi O hs y,inner_add_left,real_inner_smul_left,hz,mul_zero,add_zero,← hi i,inc.inner_map_map]
  change inner ℝ (y : Y) (EuclideanSpace.basisFun (Fin 3) ℝ i) = (y:Y) i
  rw [EuclideanSpace.basisFun_apply,EuclideanSpace.inner_single_right]
  simp

private theorem height_chart {inc : Inc} (hi : ∀ i : Fin 3, inc (b3 i) = b i.castSucc)
    (O : OMap) {s : ↥Disk → S} (hs : ∀ y, (s y : X) = θ O (inc (y : Y))) (y : ↥Disk) :
    height O (s y : X) = rad ‖(y : Y)‖ := by
  change inner ℝ (s y : X) (O (b n)) = _
  have he := O.inner_map_map (O.symm (s y : X)) (b n)
  rw [O.apply_symm_apply] at he
  have hz : inner ℝ (inc (y : Y)) (b n) = 0 := normal_zero hi (y:Y)
  rw [he,chart_split hi O hs y,inner_add_left,real_inner_smul_left,hz,
    b_inner_one,mul_one,zero_add]

private theorem rad_antitone {a c : ℝ} (ha : 0 ≤ a) (hac : a ≤ c) : rad c ≤ rad a := by
  exact Real.sqrt_le_sqrt (sub_le_sub_left ((sq_le_sq₀ ha (ha.trans hac)).mpr hac) 1)

private theorem rad_pos {a : ℝ} (ha : 0 ≤ a) (h : a < 1) : 0 < rad a := by
  apply Real.sqrt_pos.mpr
  nlinarith only [mul_pos (sub_pos.mpr h) (by linarith only [ha] : 0 < 1+a)]

private theorem rad_gap {r₀ r₁ : ℝ} (h₀ : 0 < r₀) (h₀₁ : r₀ < r₁) (h₁ : r₁ < 1) :
    0 < rad r₀ - rad r₁ := by
  apply sub_pos.mpr
  apply Real.sqrt_lt_sqrt
  · nlinarith only [mul_pos (sub_pos.mpr h₁) (by linarith only [h₀,h₀₁] : 0 < 1+r₁)]
  · gcongr

private def push (O : OMap) (h : Y → ℝ) : S → ℝ :=
  (H O).indicator (fun x => h (coordinate O (x : X)))

private abbrev diskCap (r : ℝ) : Set ↥Disk := {y | ‖(y : Y)‖ ≤ r}
private abbrev cap (s : ↥Disk → S) (r : ℝ) := s '' diskCap r

private theorem diskCap_measurable (r : ℝ) : MeasurableSet (diskCap r) :=
  measurableSet_le (continuous_norm.comp continuous_subtype_val).measurable measurable_const

private theorem push_measurable (O : OMap) {h : Y → ℝ} (hh : Measurable h) :
    Measurable (push O h) :=
  (hh.comp ((coordinate_smooth O).continuous.measurable.comp measurable_subtype_coe)).indicator (H_measurable O)

private theorem push_chart {inc : Inc} (hi : ∀ i : Fin 3, inc (b3 i) = b i.castSucc)
    (O : OMap) {s : ↥Disk → S} (hs : ∀ y, (s y : X) = θ O (inc (y : Y)))
    (hH : range s = H O) (h : Y → ℝ) (y : ↥Disk) : push O h (s y) = h (y : Y) := by
  have hsy : s y ∈ H O := hH ▸ mem_range_self y
  rw [push,indicator_of_mem hsy,coordinate_chart hi O hs y]

private theorem support_in_cap {inc : Inc} (hi : ∀ i : Fin 3, inc (b3 i) = b i.castSucc)
    (O : OMap) {s : ↥Disk → S} (hs : ∀ y, (s y : X) = θ O (inc (y : Y)))
    (hH : range s = H O) {h : Y → ℝ} {r₀ : ℝ}
    (hSupp : tsupport h ⊆ closedBall 0 r₀) (x : S) (hx : push O h x ≠ 0) :
    x ∈ cap s r₀ ∧ rad r₀ ≤ height O (x : X) := by
  have hm : x ∈ H O := by
    by_contra hn
    exact hx (indicator_of_notMem hn _)
  obtain ⟨y,rfl⟩ := hH.symm ▸ hm
  have hv : h (y : Y) ≠ 0 := (push_chart hi O hs hH h y) ▸ hx
  have hr : ‖(y : Y)‖ ≤ r₀ := mem_closedBall_zero_iff.mp (hSupp (subset_tsupport _ hv))
  exact ⟨mem_image_of_mem s hr, (rad_antitone (norm_nonneg _) hr).trans_eq (height_chart hi O hs y).symm⟩

private theorem height_outside {inc : Inc} (hi : ∀ i : Fin 3, inc (b3 i) = b i.castSucc)
    (O : OMap) {s : ↥Disk → S} (hs : ∀ y, (s y : X) = θ O (inc (y : Y)))
    (hH : range s = H O) {r : ℝ} (hr : 0 ≤ r) {x : S} (hx : x ∉ cap s r) :
    height O (x : X) ≤ rad r := by
  by_cases hm : x ∈ H O
  · obtain ⟨y,rfl⟩ := hH.symm ▸ hm
    have hy : r ≤ ‖(y : Y)‖ := le_of_not_ge (fun hn => hx (mem_image_of_mem s hn))
    rw [height_chart hi O hs y]
    exact rad_antitone hr hy
  · exact (le_of_not_gt hm).trans (Real.sqrt_nonneg _)

private theorem gap_le_angle (O : OMap) {x y : S} {a c : ℝ}
    (hx : a ≤ height O (x : X)) (hy : height O (y : X) ≤ c) :
    a-c ≤ angle x y := by
  have hn : ‖O (b n)‖ = 1 := (O.norm_map _).trans (b_norm_one n)
  have hDiff : height O (x : X) - height O (y : X) ≤ ‖(x : X) - (y : X)‖ := by
    change inner ℝ (x : X) (O (b n)) - inner ℝ (y : X) (O (b n)) ≤ _
    rw [← inner_sub_left]
    have hb := abs_real_inner_le_norm ((x : X)-(y : X)) (O (b n))
    rw [hn,mul_one] at hb
    exact (le_abs_self _).trans hb
  have hChord : ‖(x : X)-(y : X)‖ ≤ angle x y := (sphereAngularChord1047 x y).1
  exact (sub_le_sub hx hy).trans (hDiff.trans hChord)

private theorem smooth_extension (O : OMap) {h : Y → ℝ} (hh : ContDiff ℝ ∞ h)
    {a : ℝ} (ha : 0 < a) (hSupport : ∀ x : S, push O h x ≠ 0 → a ≤ height O (x : X)) :
    ∃ u : X → ℝ, ContDiff ℝ ∞ u ∧ ∀ x : S, u (x : X) = push O h x := by
  let u : X → ℝ := fun x => Real.smoothTransition ((height O x - a/2) / (a/2)) * h (coordinate O x)
  have hcut : ContDiff ℝ ∞ (fun x : X => (height O x - a/2)/(a/2)) :=
    ((height_smooth O).sub contDiff_const).div_const _
  refine ⟨u,(Real.smoothTransition.contDiff.comp hcut).mul (hh.comp (coordinate_smooth O)),?_⟩
  intro x
  by_cases hx : x ∈ H O
  · by_cases hz : push O h x = 0
    · have he : h (coordinate O (x : X)) = 0 := (indicator_of_mem hx _).symm.trans hz
      simp only [u,he,mul_zero,hz]
    · have hv := hSupport x hz
      have hhgt : (1:ℝ) ≤ (height O (x : X)-a/2)/(a/2) := by
        apply (le_div_iff₀ (by linarith only [ha])).2
        linarith only [hv]
      rw [show u (x : X) = Real.smoothTransition ((height O (x : X)-a/2)/(a/2)) *
        h (coordinate O (x : X)) from rfl, Real.smoothTransition.one_of_one_le hhgt, one_mul]
      exact (indicator_of_mem hx (fun z : S => h (coordinate O (z : X)))).symm
  · have h0 : height O (x : X) ≤ 0 := le_of_not_gt hx
    have hhgt : (height O (x : X)-a/2)/(a/2) ≤ 0 := div_nonpos_of_nonpos_of_nonneg
      (by linarith only [h0,ha]) (by positivity)
    simp only [u,push,indicator_of_notMem hx,Real.smoothTransition.zero_of_nonpos hhgt,zero_mul]

run_cmd recordBoundary "ACTUAL_READBACK_HEIGHT_SUPPORT_AND_SMOOTH_PHYSICAL_REPRESENTATIVE"


private abbrev ep (a p : ℝ) := ENNReal.ofReal (a ^ p)
private abbrev pw (p a : ℝ) := ep |a| p
private abbrev sPair (p : ℝ) (g : S → ℝ) (a : S × S) :=
  ENNReal.ofReal (|g a.2-g a.1|^p / angle a.1 a.2 ^ (p+2))
private abbrev ePair (p : ℝ) (h : Y → ℝ) (a : Y × Y) :=
  ENNReal.ofReal (|h a.2-h a.1|^p / ‖a.2-a.1‖ ^ (p+2))
private abbrev dPair (p : ℝ) (h : Y → ℝ) (a : Y × Y) :=
  ENNReal.ofReal (|h (a.1+a.2)-h a.1|^p / ‖a.2‖ ^ (p+2))

private theorem meas_pw (p : ℝ) : Measurable (pw p) := by fun_prop

private theorem meas_ePair (p : ℝ) {h : Y → ℝ} (hh : Measurable h) :
    Measurable (ePair p h) := by
  have h1 := hh.comp (measurable_snd : Measurable (Prod.snd : Y × Y → Y))
  have h2 := hh.comp (measurable_fst : Measurable (Prod.fst : Y × Y → Y))
  have hd : Measurable (fun a : Y × Y => ‖a.2-a.1‖) := by fun_prop
  have hpM : Measurable (fun r : ℝ => r^p) := by fun_prop
  have hqM : Measurable (fun r : ℝ => r^(p+2)) := by fun_prop
  have hN := hpM.comp (continuous_abs.measurable.comp (h1.sub h2))
  exact ENNReal.measurable_ofReal.comp (hN.div (hqM.comp hd))

private theorem meas_sPair (p : ℝ) {g : S → ℝ} (hg : Measurable g) :
    Measurable (sPair p g) := by
  have h1 := hg.comp (measurable_snd : Measurable (Prod.snd : S × S → S))
  have h2 := hg.comp (measurable_fst : Measurable (Prod.fst : S × S → S))
  have hd : Continuous (fun a : S × S => angle a.1 a.2) :=
    Real.continuous_arccos.comp ((continuous_subtype_val.comp continuous_fst).inner
      (continuous_subtype_val.comp continuous_snd))
  have hpM : Measurable (fun r : ℝ => r^p) := by fun_prop
  have hqM : Measurable (fun r : ℝ => r^(p+2)) := by fun_prop
  have hN := hpM.comp (continuous_abs.measurable.comp (h1.sub h2))
  exact ENNReal.measurable_ofReal.comp (hN.div (hqM.comp hd.measurable))

private theorem shift_lintegral {f : Y → ℝ≥0∞} (hf : Measurable f) (x : Y) :
    (∫⁻ r : Y, f (x+r) ∂m) = ∫⁻ y : Y, f y ∂m :=
  (measurePreserving_add_left m x).lintegral_comp hf

private theorem displaced_to_pair (p : ℝ) {h : Y → ℝ} (hh : Measurable h) :
    (∫⁻ a : Y × Y, dPair p h a ∂m.prod m) = ∫⁻ a : Y × Y, ePair p h a ∂m.prod m := by
  have hE := meas_ePair p hh
  have he (x z : Y) : dPair p h (x,z) = ePair p h (x,x+z) := by
    change ENNReal.ofReal (|h (x+z)-h x|^p / ‖z‖^(p+2)) =
      ENNReal.ofReal (|h (x+z)-h x|^p / ‖(x+z)-x‖^(p+2))
    rw [add_sub_cancel_left]
  have hs : Measurable (fun a : Y × Y => (a.1,a.1+a.2)) :=
    measurable_fst.prodMk (measurable_fst.add measurable_snd)
  have hD : Measurable (dPair p h) :=
    (show dPair p h = ePair p h ∘ (fun a : Y × Y => (a.1,a.1+a.2)) from
      funext (fun x => he x.1 x.2)) ▸ hE.comp hs
  rw [lintegral_prod _ hD.aemeasurable,lintegral_prod _ hE.aemeasurable]
  apply lintegral_congr
  intro x
  simp_rw [he]
  exact shift_lintegral (hE.comp (measurable_const.prodMk measurable_id)) x

private theorem chart_integral_le {O : OMap} {s : ↥Disk → S} {ρ : ↥Disk → ℝ}
    (hs : MeasurableEmbedding s) (hH : range s = H O) (hρ : Continuous ρ)
    (hmap : Measure.map s (volD.withDensity fun y => ENNReal.ofReal (ρ y)) = σ.restrict (H O))
    {r C : ℝ} (hUpper : ∀ y : ↥Disk, ‖(y:Y)‖ ≤ r → ρ y ≤ C)
    {f : S → ℝ≥0∞} {g : Y → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g)
    (hfg : ∀ y ∈ diskCap r, f (s y) ≤ g (y : Y)) :
    (∫⁻ x in cap s r, f x ∂σ) ≤ ENNReal.ofReal C * ∫⁻ y, g y ∂m := by
  have hSub : cap s r ⊆ H O := by rw [← hH]; exact image_subset_range _ _
  have hCap : MeasurableSet (cap s r) := hs.measurableSet_image.mpr (diskCap_measurable r)
  have hRho : Measurable (fun y => ENNReal.ofReal (ρ y)) :=
    ENNReal.measurable_ofReal.comp hρ.measurable
  have hVol : (∫⁻ y in diskCap r, g (y:Y) ∂volD) =
      ∫⁻ y in (Subtype.val : ↥Disk → Y) '' diskCap r, g y ∂m :=
    setLIntegral_subtype (μ := m) isOpen_ball.measurableSet _ _
  calc
    _ = ∫⁻ y in diskCap r, ENNReal.ofReal (ρ y) * f (s y) ∂volD := by
      rw [← Measure.restrict_restrict_of_subset hSub, ← hmap,
        setLIntegral_map hCap hf hs.measurable, Set.preimage_image_eq _ hs.injective]
      exact setLIntegral_withDensity_eq_setLIntegral_mul volD hRho (hf.comp hs.measurable) (diskCap_measurable r)
    _ ≤ ∫⁻ y in diskCap r, ENNReal.ofReal C * g (y:Y) ∂volD := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := volD) (diskCap_measurable r)] with y hy
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal (hUpper y hy)) (hfg y hy)
    _ = ENNReal.ofReal C * (∫⁻ y in diskCap r, g (y:Y) ∂volD) :=
      lintegral_const_mul _ (hg.comp measurable_subtype_coe)
    _ ≤ _ := by
      rw [hVol]
      exact mul_le_mul' le_rfl (lintegral_mono' Measure.restrict_le_self le_rfl)

private theorem cap_pair_le {O : OMap} {s : ↥Disk → S} {ρ : ↥Disk → ℝ}
    (hs : MeasurableEmbedding s) (hH : range s = H O) (hρ : Continuous ρ)
    (hmap : Measure.map s (volD.withDensity fun y => ENNReal.ofReal (ρ y)) = σ.restrict (H O))
    {r C : ℝ} (hUpper : ∀ y : ↥Disk, ‖(y:Y)‖ ≤ r → ρ y ≤ C)
    {f : S × S → ℝ≥0∞} {g : Y × Y → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g)
    (hfg : ∀ x ∈ diskCap r, ∀ y ∈ diskCap r, f (s x,s y) ≤ g ((x:Y),(y:Y))) :
    (∫⁻ x in cap s r ×ˢ cap s r, f x ∂σ.prod σ) ≤
      (ENNReal.ofReal C * ENNReal.ofReal C) * ∫⁻ y, g y ∂m.prod m := by
  let P := cap s r
  let c := ENNReal.ofReal C
  have hfrow : Measurable (fun x : S => ∫⁻ y in P, f (x,y) ∂σ) := hf.lintegral_prod_right'
  have hgrow : Measurable (fun x : Y => c * ∫⁻ y, g (x,y) ∂m) :=
    measurable_const.mul hg.lintegral_prod_right'
  have hrow (x : ↥Disk) (hx : x ∈ diskCap r) :
      (∫⁻ y in P, f (s x,y) ∂σ) ≤ c * ∫⁻ y, g ((x:Y),y) ∂m :=
    chart_integral_le hs hH hρ hmap hUpper
      (hf.comp (measurable_const.prodMk measurable_id)) (hg.comp (measurable_const.prodMk measurable_id))
      (fun y hy => hfg x hx y hy)
  change (∫⁻ x in P ×ˢ P, f x ∂σ.prod σ) ≤ (c*c)*∫⁻ y, g y ∂m.prod m
  rw [← Measure.prod_restrict,lintegral_prod _ hf.aemeasurable]
  calc
    _ ≤ c * ∫⁻ x : Y, c * (∫⁻ y, g (x,y) ∂m) ∂m :=
      chart_integral_le hs hH hρ hmap hUpper hfrow hgrow hrow
    _ = _ := by
      rw [lintegral_const_mul _ hg.lintegral_prod_right',← mul_assoc,lintegral_prod _ hg.aemeasurable]

run_cmd recordBoundary "ACTUAL_DENSITY_PUSHFORWARD_ON_THE_SAME_CAP_AND_ITS_PRODUCT"


private theorem norm_quotient_le {p a d D : ℝ}
    (hp : 2 < p) (hd : 0 < d) (h : d ≤ D) :
    ENNReal.ofReal (|a|^p / D^(p+2)) ≤ ENNReal.ofReal (|a|^p / d^(p+2)) := by
  apply ENNReal.ofReal_le_ofReal
  exact div_le_div_of_nonneg_left (Real.rpow_nonneg (abs_nonneg _) _)
    (Real.rpow_pos_of_pos hd _) (Real.rpow_le_rpow hd.le h (by linarith))

private theorem on_cap_pair {p r : ℝ} (hp : 2 < p) {h : Y → ℝ} {g : S → ℝ}
    {s : ↥Disk → S} (hRead : ∀ y, g (s y) = h (y:Y))
    (hDistance : ∀ x y : ↥Disk, ‖(x:Y)‖ ≤ r → ‖(y:Y)‖ ≤ r →
        ‖(x:Y) - (y:Y)‖ ≤ angle (s x) (s y)) :
    ∀ x ∈ diskCap r, ∀ y ∈ diskCap r, sPair p g (s x,s y) ≤ ePair p h ((x:Y),(y:Y)) := by
  intro x hx y hy
  change ENNReal.ofReal (|g (s y)-g (s x)|^p / angle (s x) (s y)^(p+2)) ≤
    ENNReal.ofReal (|h (y:Y)-h (x:Y)|^p / ‖(y:Y)-(x:Y)‖^(p+2))
  rw [hRead x,hRead y]
  by_cases he : (x:Y) = (y:Y)
  · simp only [he,sub_self,abs_zero,Real.zero_rpow (by linarith : p ≠ 0),zero_div,le_rfl]
  · have hd : 0 < ‖(y:Y) - (x:Y)‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (fun eq => he eq.symm))
    have hdist := hDistance x y hx hy
    rw [norm_sub_rev] at hdist
    exact norm_quotient_le hp hd hdist

private abbrev gapFactor (p gap : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (1 / gap^(p+2))

private theorem far_quotient {p gap D : ℝ} (hp : 2 < p) (hg : 0 < gap)
    (hD : gap ≤ D) (a : ℝ) :
    ENNReal.ofReal (|a|^p / D^(p+2)) ≤ gapFactor p gap * pw p a := by
  have h₀ : 0 ≤ (1:ℝ) / gap^(p+2) := one_div_nonneg.mpr (Real.rpow_nonneg hg.le _)
  calc
    _ ≤ ENNReal.ofReal (|a|^p / gap^(p+2)) := norm_quotient_le hp hg hD
    _ = _ := by
      rw [gapFactor,pw,ep,← ENNReal.ofReal_mul h₀]
      apply congrArg ENNReal.ofReal
      rw [div_eq_mul_inv,one_div,mul_comm]

private theorem angle_comm (x y : S) : angle x y = angle y x :=
  congrArg Real.arccos (real_inner_comm _ _)

private theorem outside_cap_pair {p gap : ℝ} (hp : 2 < p) (hg : 0 < gap)
    {P : Set S} {g : S → ℝ} (hZero : ∀ x ∉ P, g x = 0)
    (hFar : ∀ x y : S, g x ≠ 0 → y ∉ P → gap ≤ angle x y)
    (q : S × S) (hq : q ∉ P ×ˢ P) :
    sPair p g q ≤ gapFactor p gap * (pw p (g q.1) + pw p (g q.2)) := by
  have hp0 : p ≠ 0 := by linarith
  have hOut : q.1 ∉ P ∨ q.2 ∉ P := by
    by_cases h₁ : q.1 ∈ P
    · exact Or.inr (fun h₂ => hq ⟨h₁,h₂⟩)
    · exact Or.inl h₁
  rcases hOut with h₁ | h₂
  · have he₁ := hZero q.1 h₁
    by_cases he₂ : g q.2 = 0
    · simp only [sPair,he₁,he₂,pw,ep,sub_self,abs_zero,Real.zero_rpow hp0,zero_div,
        ENNReal.ofReal_zero,zero_add,mul_zero,le_rfl]
    · have hD : gap ≤ angle q.1 q.2 := (hFar q.2 q.1 he₂ h₁).trans_eq (angle_comm q.2 q.1)
      simpa only [sPair,he₁,sub_zero,pw,ep,abs_zero,Real.zero_rpow hp0,ENNReal.ofReal_zero,zero_add]
        using far_quotient hp hg hD (g q.2)
  · have he₂ := hZero q.2 h₂
    by_cases he₁ : g q.1 = 0
    · simp only [sPair,he₁,he₂,pw,ep,sub_self,abs_zero,Real.zero_rpow hp0,zero_div,
        ENNReal.ofReal_zero,zero_add,mul_zero,le_rfl]
    · have hD := hFar q.1 q.2 he₁ h₂
      simpa only [sPair,he₂,zero_sub,abs_neg,pw,ep,abs_zero,Real.zero_rpow hp0,ENNReal.ofReal_zero,add_zero]
        using far_quotient hp hg hD (g q.1)

private abbrev mass (p : ℝ) (g : S → ℝ) := ∫⁻ x, pw p (g x) ∂σ
private abbrev flatMass (p : ℝ) (h : Y → ℝ) := ∫⁻ x, pw p (h x) ∂m
private abbrev flatDif (p : ℝ) (h : Y → ℝ) := ∫⁻ a : Y × Y, dPair p h a ∂m.prod m

private theorem sphere_mass_restrict {p : ℝ} (hp : 2 < p) {g : S → ℝ} {P : Set S}
    (hP : MeasurableSet P) (hZero : ∀ x ∉ P, g x = 0) :
    mass p g = ∫⁻ x in P, pw p (g x) ∂σ := by
  rw [mass,← lintegral_indicator hP]
  apply lintegral_congr
  intro x
  by_cases hx : x ∈ P
  · rw [indicator_of_mem hx]
  · rw [indicator_of_notMem hx,hZero x hx]
    simp only [pw,ep,abs_zero,Real.zero_rpow (by linarith : p ≠ 0),ENNReal.ofReal_zero]

private theorem cross_integral {p gap : ℝ} (hp : 2 < p) (hg : 0 < gap)
    {P : Set S} (hP : MeasurableSet P) {g : S → ℝ} (hm : Measurable g)
    (hZero : ∀ x ∉ P, g x = 0) (hFar : ∀ x y : S, g x ≠ 0 → y ∉ P → gap ≤ angle x y) :
    (∫⁻ q, sPair p g q ∂σ.prod σ) ≤
      (∫⁻ q in P ×ˢ P, sPair p g q ∂σ.prod σ) +
        (gapFactor p gap * (σ univ + σ univ)) * mass p g := by
  let f : S → ℝ≥0∞ := pw p ∘ g
  let F₁ : S × S → ℝ≥0∞ := fun q => f q.1
  let F₂ : S × S → ℝ≥0∞ := fun q => f q.2
  let K := gapFactor p gap
  have hf : Measurable f := (meas_pw p).comp hm
  have hf₁ : Measurable F₁ := hf.comp measurable_fst
  have hf₂ : Measurable F₂ := hf.comp measurable_snd
  have hcf : Measurable (fun q : S × S => F₁ q + F₂ q) := hf₁.add hf₂
  have hG : Measurable (sPair p g) := meas_sPair p hm
  have hPP : MeasurableSet (P ×ˢ P) := hP.prod hP
  have hDom (q : S × S) : sPair p g q ≤
      (P ×ˢ P).indicator (sPair p g) q + K * (F₁ q + F₂ q) := by
    by_cases hq : q ∈ P ×ˢ P
    · rw [indicator_of_mem hq]
      exact le_self_add
    · rw [indicator_of_notMem hq,zero_add]
      exact outside_cap_pair hp hg hZero hFar q hq
  have hone : AEMeasurable (fun _ : S => (1:ℝ≥0∞)) σ := measurable_const.aemeasurable
  have h₁ : (∫⁻ q, F₁ q ∂σ.prod σ) = mass p g * σ univ := by
    have he := lintegral_prod_mul (μ := σ) (ν := σ) hf.aemeasurable hone
    simpa only [mul_one,lintegral_const,one_mul,f,F₁,mass,Function.comp_apply] using he
  have h₂ : (∫⁻ q, F₂ q ∂σ.prod σ) = σ univ * mass p g := by
    have he := lintegral_prod_mul (μ := σ) (ν := σ) hone hf.aemeasurable
    simpa only [one_mul,lintegral_const,f,F₂,mass,Function.comp_apply] using he
  calc
    _ ≤ ∫⁻ q, (P ×ˢ P).indicator (sPair p g) q + K * (F₁ q + F₂ q) ∂σ.prod σ :=
      lintegral_mono hDom
    _ = _ := by
      rw [lintegral_add_left (hG.indicator hPP), lintegral_indicator hPP, lintegral_const_mul _ hcf,
        lintegral_add_left hf₁, h₁,h₂, mul_comm (mass p g) (σ univ),← add_mul,← mul_assoc]

private theorem bounded_push {O : OMap} {s : ↥Disk → S} {ρ : ↥Disk → ℝ}
    (hs : MeasurableEmbedding s) (hH : range s = H O) (hρ : Continuous ρ)
    (hmap : Measure.map s (volD.withDensity fun y => ENNReal.ofReal (ρ y)) = σ.restrict (H O))
    {p r C gap : ℝ} (hp : 2 < p) (hC : 1 ≤ C) (hgap : 0 < gap)
    (hUpper : ∀ y : ↥Disk, ‖(y:Y)‖ ≤ r → ρ y ≤ C)
    (hDistance : ∀ x y : ↥Disk, ‖(x:Y)‖ ≤ r → ‖(y:Y)‖ ≤ r →
      ‖(x:Y) - (y:Y)‖ ≤ angle (s x) (s y)) :
    ∃ A > (0:ℝ), ∀ (h : Y → ℝ) (g : S → ℝ), Measurable h → Measurable g →
      (∀ y, g (s y) = h (y:Y)) → (∀ x ∉ cap s r, g x = 0) →
      (∀ x y : S, g x ≠ 0 → y ∉ cap s r → gap ≤ angle x y) →
      mass p g + (∫⁻ q, sPair p g q ∂σ.prod σ) ≤ ENNReal.ofReal A * (flatMass p h + flatDif p h) := by
  let c := ENNReal.ofReal C
  let K := gapFactor p gap * (σ univ + σ univ)
  let L := K*c
  let A := (c+L)+c*c
  have hcfin : c ≠ ⊤ := ENNReal.ofReal_ne_top
  have hσ : σ univ ≠ ⊤ := measure_ne_top _ _
  have hKfin : K ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.mpr ⟨hσ,hσ⟩)
  have hAfin : A ≠ ⊤ := ENNReal.add_ne_top.mpr
    ⟨ENNReal.add_ne_top.mpr ⟨hcfin,ENNReal.mul_ne_top hKfin hcfin⟩, ENNReal.mul_ne_top hcfin hcfin⟩
  have hcpos : 0 < c := ENNReal.ofReal_pos.mpr (zero_lt_one.trans_le hC)
  have hApos : 0 < A := hcpos.trans_le (le_self_add.trans le_self_add)
  refine ⟨A.toReal, ENNReal.toReal_pos hApos.ne' hAfin, ?_⟩
  intro h g hh hm hRead hZero hFar
  have hCap : MeasurableSet (cap s r) := hs.measurableSet_image.mpr (diskCap_measurable r)
  have h₀ : mass p g ≤ c * flatMass p h := by
    rw [sphere_mass_restrict hp hCap hZero]
    exact chart_integral_le hs hH hρ hmap hUpper
      ((meas_pw p).comp hm) ((meas_pw p).comp hh)
      (fun y _ => (congrArg (pw p) (hRead y)).le)
  have hInside : (∫⁻ q in cap s r ×ˢ cap s r, sPair p g q ∂σ.prod σ) ≤ c*c*flatDif p h := by
    rw [flatDif,displaced_to_pair p hh]
    exact cap_pair_le hs hH hρ hmap hUpper (meas_sPair p hm) (meas_ePair p hh)
      (on_cap_pair hp hRead hDistance)
  have hPair : (∫⁻ q, sPair p g q ∂σ.prod σ) ≤ c*c*flatDif p h + L*flatMass p h := by
    apply (cross_integral hp hgap hCap hm hZero hFar).trans
    refine add_le_add hInside ?_
    exact (mul_le_mul' le_rfl h₀).trans_eq (mul_assoc _ _ _).symm
  have hCL : c+L ≤ A := le_self_add
  have hCC : c*c ≤ A := le_add_self
  rw [ENNReal.ofReal_toReal hAfin]
  calc
    _ ≤ c * flatMass p h + (c*c*flatDif p h + L*flatMass p h) := add_le_add h₀ hPair
    _ = (c+L)*flatMass p h + (c*c)*flatDif p h := by rw [add_mul]; ac_rfl
    _ ≤ A*flatMass p h + A*flatDif p h :=
      add_le_add (mul_le_mul' hCL le_rfl) (mul_le_mul' hCC le_rfl)
    _ = _ := (mul_add _ _ _).symm

run_cmd recordBoundary "ACTUAL_FLAT_PAIR_INTERIOR_AND_FINITE_SEPARATED_SPHERE_TAIL"


set_option linter.unusedTactic false in
theorem the_actual_zero_extended_chart_read_pushes_flat_Besov_to_the_same_sphere_norm :
let E4 := S4StereographicMetric.E4;
  let b := S4StereographicMetric.basis;
  let n : Fin 4 := 3;
  let t := fun z : E4 => inner ℝ z (b n);
  let tang := fun z : E4 => z - t z • b n;
  let S := Metric.sphere (0 : E4) 1;
  let V := fun O : E4 ≃ₗᵢ[ℝ] E4 => {x : E4 | 0 < inner ℝ x (O (b n))};
  let θ := fun (O : E4 ≃ₗᵢ[ℝ] E4) (z : E4) =>
    O (tang z + Real.sqrt (1 - ‖tang z‖ ^ 2) • b n);
  let F := fun (O : E4 ≃ₗᵢ[ℝ] E4) (z : E4) => (1 - t z) • θ O z;
  let D := fun (O : E4 ≃ₗᵢ[ℝ] E4) (z : E4) => fderiv ℝ (F O) z;
  let G : (E4 ≃ₗᵢ[ℝ] E4) → E4 → Matrix (Fin 4) (Fin 4) ℝ :=
    fun O z i j => inner ℝ (D O z (b i)) (D O z (b j));
  let E3 := EuclideanSpace ℝ (Fin 3);
  let D₃ := Metric.ball (0 : E3) 1;
  let Sphere4 := ↥S;
  let σ : Measure Sphere4 := (volume : Measure E4).toSphere;
  let volD : Measure (↥D₃) := Measure.comap (Subtype.val : ↥D₃ → E3) (volume : Measure E3);
  let dS := fun (x y : Sphere4) => Real.arccos (inner ℝ (x : E4) (y : E4));
  ∃ inc : E3 →ₗᵢ[ℝ] E4,
    (∀ i : Fin 3, inc (EuclideanSpace.basisFun (Fin 3) ℝ i) = b i.castSucc) ∧
    ∀ O : E4 ≃ₗᵢ[ℝ] E4,
      let H := {x : Sphere4 | (x : E4) ∈ V O};
      let ρ := fun y : ↥D₃ => Real.sqrt (G O (inc (y : E3))).det;
      let surfNorm := fun (p : ℝ) (g : Sphere4 → ℝ) =>
        (∫⁻ x : Sphere4, ENNReal.ofReal (|g x| ^ p) ∂σ) +
        ∫⁻ q : Sphere4 × Sphere4, ENNReal.ofReal
          (|g q.2 - g q.1| ^ p / (dS q.1 q.2) ^ (p + 2)) ∂(σ.prod σ);
      let flatNorm := fun (p : ℝ) (h : E3 → ℝ) =>
        (∫⁻ x : E3, ENNReal.ofReal (|h x| ^ p)) +
        ∫⁻ a : E3 × E3, ENNReal.ofReal (|h (a.1 + a.2) - h a.1| ^ p /
          ‖a.2‖ ^ (p + 2)) ∂((volume : Measure E3).prod volume);
      ∃ s : ↥D₃ → Sphere4,
        (∀ y, (s y : E4) = θ O (inc (y : E3))) ∧
        MeasurableEmbedding s ∧ Set.range s = H ∧
        Measure.map s (volD.withDensity fun y => ENNReal.ofReal (ρ y)) = σ.restrict H ∧
        let coordinate := fun x : E4 =>
          (WithLp.toLp 2 (fun i : Fin 3 => inner ℝ (O.symm x) (b i.castSucc)) : E3);
        ∀ (p r₀ r₁ : ℝ), 2 < p → 0 < r₀ → r₀ < r₁ → r₁ < 1 →
          ∃ A > (0 : ℝ),
          ∀ h : E3 → ℝ, Measurable h → tsupport h ⊆ Metric.closedBall 0 r₀ →
            let push : Sphere4 → ℝ := by
              classical
              exact fun x => if x ∈ H then h (coordinate (x : E4)) else 0;
            Measurable push ∧
            (∀ y : ↥D₃, push (s y) = h (y : E3)) ∧
            (∀ x : Sphere4, push x ≠ 0 →
              Real.sqrt (1 - r₀^2) ≤ inner ℝ (x : E4) (O (b n))) ∧
            surfNorm p push ≤ ENNReal.ofReal A * flatNorm p h ∧
            (ContDiff ℝ ∞ h → ∃ u : E4 → ℝ, ContDiff ℝ ∞ u ∧
              ∀ x : Sphere4, u (x : E4) = push x) := by
  classical
  intro E4 basis normal time tangent sphere V θ0 F0 derivative gram E3 disk Sphere4 surface diskVolume distance
  obtain ⟨inc,hi,hCharts⟩ :=
    OriginalUnitSphereBesovChartsHaveTheirActualMeasureAndDistance.the_literal_spherical_collar_has_original_surface_measure_and_angular_distance
  refine ⟨inc,hi,?_⟩
  intro O H₀ ρ surfNorm flatNorm
  obtain ⟨s,hs,hEmb,hRange,hρ,hMeasure,_,hBounds⟩ := hCharts O
  refine ⟨s,hs,hEmb,hRange,hMeasure,?_⟩
  intro coord p r₀ r₁ hp h₀ h₀₁ h₁
  obtain ⟨C,hC,hDensity,hDistance⟩ := hBounds r₁ (h₀.trans h₀₁) h₁
  let gap := rad r₀-rad r₁
  have gapPos : 0 < gap := rad_gap h₀ h₀₁ h₁
  obtain ⟨A,hA,hBound⟩ := bounded_push hEmb hRange hρ hMeasure hp hC gapPos
    (fun y hy => (hDensity y hy).2) (fun x y hx hy => (hDistance x y hx hy).1)
  refine ⟨A,hA,?_⟩
  intro h hh hSupp push₀
  have hMeas : Measurable (push O h) := push_measurable O hh
  have hRead : ∀ y, push O h (s y) = h (y:Y) := push_chart hi O hs hRange h
  have hSupport := support_in_cap hi O hs hRange hSupp
  have hIn : cap s r₀ ⊆ cap s r₁ :=
    Set.image_mono (fun y hy => le_trans hy h₀₁.le)
  have hZero (x : S) (hx : x ∉ cap s r₁) : push O h x = 0 := by
    by_contra hn
    exact hx (hIn (hSupport x hn).1)
  have hFar (x y : S) (hx : push O h x ≠ 0) (hy : y ∉ cap s r₁) : gap ≤ angle x y :=
    gap_le_angle O (hSupport x hx).2 (height_outside hi O hs hRange (h₀.trans h₀₁).le hy)
  refine ⟨hMeas,hRead,fun x hx => (hSupport x hx).2,
    hBound h (push O h) hh hMeas hRead hZero hFar,?_⟩
  intro hSmooth
  exact smooth_extension O hSmooth (rad_pos h₀.le (h₀₁.trans h₁)) (fun x hx => (hSupport x hx).2)


run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalSphereBesovNormHasItsActualReverseChartBound
