import KnotHolonomy.ProofExecution20261113.OriginalUnitSphereBesovChartsHaveTheirActualMeasureAndDistance
import KnotHolonomy.ProofExecution20261113.OriginalFlatBesovDataHasItsActualMollifiedNeumannLift

noncomputable section
open Filter Set MeasureTheory
open scoped _root_.Topology MeasureTheory ContDiff BigOperators InnerProductSpace ENNReal Matrix Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

namespace KnotHolonomy.ProofExecution20261113.OriginalUnitSphereBesovDataLocalizesToTheActualFlatLiftInput

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1051:{stage}:NOT_PASS {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_86987372adf2_B1051_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B1051" then
    IO.FS.withFile "B1051_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else
    pure ()

run_cmd recordBoundary "IMPORTS_READY"


open Metric Function

private abbrev X := S4StereographicMetric.E4
private abbrev Y := EuclideanSpace ℝ (Fin 3)
private abbrev Sphere4 := ↥(sphere (0 : X) 1)
private abbrev Disk : Set Y := ball 0 1
private abbrev m : Measure Y := volume
private abbrev volD : Measure (↥Disk) := Measure.comap (Subtype.val : ↥Disk → Y) m
private abbrev σ : Measure Sphere4 := (volume : Measure X).toSphere
private abbrev angle (x y : Sphere4) := Real.arccos (inner ℝ (x : X) (y : X))
private abbrev ep (a p : ℝ) := ENNReal.ofReal (a ^ p)
private abbrev pw (p a : ℝ) := ep |a| p
private abbrev sPair (p : ℝ) (g : Sphere4 → ℝ) (a : Sphere4 × Sphere4) :=
  ENNReal.ofReal (|g a.2-g a.1|^p / angle a.1 a.2 ^ (p+2))
private abbrev ePair (p : ℝ) (h : Y → ℝ) (a : Y × Y) :=
  ENNReal.ofReal (|h a.2-h a.1|^p / ‖a.2-a.1‖ ^ (p+2))
private abbrev dPair (p : ℝ) (h : Y → ℝ) (a : Y × Y) :=
  ENNReal.ofReal (|h (a.1+a.2)-h a.1|^p / ‖a.2‖ ^ (p+2))
private abbrev radialPower (T : Set ℝ) (q : ℝ) (z : Y) := T.indicator (fun r => ep r q) ‖z‖
private abbrev near (z : Y) := radialPower (Ioo (0:ℝ) 2) (-2) z
private abbrev tail (a p : ℝ) (z : Y) := radialPower (Ici a) (-(p+2)) z

private theorem meas_pw (p : ℝ) : Measurable (pw p) := by fun_prop

private theorem meas_radialPower {T : Set ℝ} (hT : MeasurableSet T) (q : ℝ) :
    Measurable (radialPower T q) := by
  have hf : Measurable (fun r => ep r q) := by fun_prop
  exact (hf.indicator hT).comp continuous_norm.measurable

private theorem meas_ePair (p : ℝ) {h : Y → ℝ} (hh : Measurable h) :
    Measurable (ePair p h) := by
  have h1 := hh.comp (measurable_snd : Measurable (Prod.snd : Y × Y → Y))
  have h2 := hh.comp (measurable_fst : Measurable (Prod.fst : Y × Y → Y))
  have hd : Measurable (fun a : Y × Y => ‖a.2-a.1‖) := by fun_prop
  have hpM : Measurable (fun r : ℝ => r^p) := by fun_prop
  have hqM : Measurable (fun r : ℝ => r^(p+2)) := by fun_prop
  have hN := hpM.comp (continuous_abs.measurable.comp (h1.sub h2))
  exact ENNReal.measurable_ofReal.comp (hN.div (hqM.comp hd))

private theorem meas_sPair (p : ℝ) {g : Sphere4 → ℝ} (hg : Measurable g) :
    Measurable (sPair p g) := by
  have h1 := hg.comp (measurable_snd : Measurable (Prod.snd : Sphere4 × Sphere4 → Sphere4))
  have h2 := hg.comp (measurable_fst : Measurable (Prod.fst : Sphere4 × Sphere4 → Sphere4))
  have hd : Continuous (fun a : Sphere4 × Sphere4 => angle a.1 a.2) :=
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

private theorem radial_lintegral (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ z : Y, f ‖z‖ ∂m) =
      m.toSphere univ * ∫⁻ r : ↥(Ioi (0:ℝ)), f (r : ℝ) ∂Measure.volumeIoiPow 2 := by
  let U : Set Y := ({(0:Y)} : Set Y)ᶜ
  let e := homeomorphUnitSphereProd Y
  let τ := Measure.volumeIoiPow 2
  have hU : MeasurableSet U := (measurableSet_singleton _).compl
  have hMP : MeasurePreserving e (Measure.comap (Subtype.val : ↥U → Y) m)
      (m.toSphere.prod τ) := by
    simpa [Y,e,τ] using m.measurePreserving_homeomorphUnitSphereProd
  have hf' : Measurable (fun r : ↥(Ioi (0:ℝ)) => f (r : ℝ)) :=
    hf.comp measurable_subtype_coe
  calc
    _ = ∫⁻ z : ↥U, f ‖(z:Y)‖ ∂Measure.comap (Subtype.val : ↥U → Y) m := by
      calc
        _ = ∫⁻ z : Y in U, f ‖z‖ ∂m := by
          change _ = ∫⁻ z : Y, f ‖z‖ ∂m.restrict ({(0:Y)} : Set Y)ᶜ
          rw [restrict_compl_singleton]
        _ = _ := (lintegral_subtype_comap (μ := m) hU (fun z : Y => f ‖z‖)).symm
    _ = ∫⁻ a, f (a.2 : ℝ) ∂m.toSphere.prod τ := by
      have he (z : ↥U) : f ‖(z : Y)‖ = f ((e z).2 : ℝ) :=
        congrArg f (homeomorphUnitSphereProd_apply_snd_coe Y z).symm
      simp_rw [he]
      exact hMP.lintegral_comp (hf'.comp measurable_snd)
    _ = _ := by
      have h1 : AEMeasurable (fun _ : ↥(sphere (0:Y) 1) => (1:ℝ≥0∞)) m.toSphere :=
        measurable_const.aemeasurable
      simpa only [one_mul,lintegral_const,one_mul] using lintegral_prod_mul h1 (hf'.aemeasurable (μ := τ))

private theorem radial_power {T : Set ℝ} (hT : MeasurableSet T) (hTpos : T ⊆ Ioi 0) (q : ℝ) :
    (∫⁻ z : Y, radialPower T q z ∂m) =
      m.toSphere univ * ∫⁻ r in T, ep r (2+q) ∂(volume : Measure ℝ) := by
  let f : ℝ → ℝ≥0∞ := T.indicator (fun r => ep r q)
  have hf : Measurable f := by
    exact (show Measurable (fun r => ep r q) by fun_prop).indicator hT
  change (∫⁻ z : Y, f ‖z‖ ∂m) = _
  rw [radial_lintegral f hf]
  congr 1
  have hd : Measurable (fun r : ↥(Ioi (0:ℝ)) => ENNReal.ofReal ((r:ℝ)^2)) := by fun_prop
  have hf' : Measurable (fun r : ↥(Ioi (0:ℝ)) => f (r:ℝ)) := hf.comp measurable_subtype_coe
  rw [Measure.volumeIoiPow,lintegral_withDensity_eq_lintegral_mul _ hd hf']
  let P := Ioi (0:ℝ)
  let w : ℝ → ℝ≥0∞ := fun r => ENNReal.ofReal (r^2) * f r
  change (∫⁻ r : ↥P, w (r:ℝ) ∂Measure.comap (Subtype.val : ↥P → ℝ) volume) = _
  rw [lintegral_subtype_comap measurableSet_Ioi]
  calc
    _ = ∫⁻ r in P, T.indicator (fun r => ep r (2+q)) r ∂(volume : Measure ℝ) := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with r hr
      by_cases hx : r ∈ T
      · have hp : 0 < r := hr
        change ENNReal.ofReal (r^2)*f r = _
        rw [show f r = ep r q from indicator_of_mem hx _,indicator_of_mem hx,
          ← ENNReal.ofReal_mul (sq_nonneg r)]
        rw [← Real.rpow_ofNat r 2,← Real.rpow_add hp]
      · simp [w,f,indicator_of_notMem hx]
    _ = _ := by
      rw [lintegral_indicator hT,Measure.restrict_restrict hT,inter_eq_left.mpr hTpos]

private theorem near_finite : (∫⁻ z : Y, near z ∂m) < ⊤ := by
  rw [radial_power measurableSet_Ioo (fun _ h => h.1)]
  have h : (2:ℝ)+(-2) = 0 := by norm_num
  rw [h]
  simp only [ep,Real.rpow_zero,ENNReal.ofReal_one,lintegral_const,one_mul,
    Measure.restrict_apply_univ]
  exact ENNReal.mul_lt_top (measure_lt_top _ _)
    (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)

private theorem tail_finite (a p : ℝ) (ha : 0 < a) (hp : 2 < p) :
    (∫⁻ z : Y, tail a p z ∂m) < ⊤ := by
  rw [radial_power measurableSet_Ici (fun _ h => ha.trans_le h)]
  rw [show (2:ℝ)+(-(p+2)) = -p by ring,
    Measure.restrict_congr_set (Ioi_ae_eq_Ici (μ := (volume : Measure ℝ))).symm]
  have hi := integrableOn_Ioi_rpow_of_lt (a := -p) (by linarith) ha
  have hnonneg : 0 ≤ᵐ[(volume : Measure ℝ).restrict (Ioi a)] fun r => r ^ (-p) := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with r hr
    exact Real.rpow_nonneg (ha.trans hr).le _
  change m.toSphere univ * (∫⁻ r in Ioi a, ENNReal.ofReal (r ^ (-p)) ∂(volume : Measure ℝ)) < ⊤
  rw [← ofReal_integral_eq_lintegral_ofReal hi hnonneg]
  exact ENNReal.mul_lt_top (measure_lt_top _ _) ENNReal.ofReal_lt_top

run_cmd recordBoundary "EXACT_TRANSLATED_PAIR_AND_FINITE_EUCLIDEAN_RADIAL_MOMENTS"


private def extendChart (s : ↥Disk → Sphere4) : Y → Sphere4 :=
  Function.extend (Subtype.val : ↥Disk → Y) s (fun _ => s ⟨0,by simp [Disk]⟩)

private theorem extendChart_value (s : ↥Disk → Sphere4) (x : ↥Disk) :
    extendChart s (x : Y) = s x := Subtype.val_injective.extend_apply _ _ x

private theorem extendChart_measurable {s : ↥Disk → Sphere4} (hs : MeasurableEmbedding s) :
    Measurable (extendChart s) :=
  (MeasurableEmbedding.subtype_coe isOpen_ball.measurableSet).measurable_extend
    hs.measurable measurable_const

private def chartValue (s : ↥Disk → Sphere4) (g : Sphere4 → ℝ) : Y → ℝ := by
  classical
  exact fun x => if h : x ∈ Disk then g (s ⟨x,h⟩) else 0

private theorem chartValue_value (s : ↥Disk → Sphere4) (g : Sphere4 → ℝ) {x : Y} (hx : x ∈ Disk) :
    chartValue s g x = g (extendChart s x) := by
  classical
  change (if h : x ∈ Disk then g (s ⟨x,h⟩) else 0) = g (extendChart s x)
  rw [dite_eq_left hx,show extendChart s x = s ⟨x,hx⟩ from extendChart_value s ⟨x,hx⟩]

private theorem chartValue_measurable {s : ↥Disk → Sphere4} (hs : MeasurableEmbedding s)
    {g : Sphere4 → ℝ} (hg : Measurable g) : Measurable (chartValue s g) := by
  classical
  have he : chartValue s g = Disk.indicator (g ∘ extendChart s) := by
    funext x
    by_cases hx : x ∈ Disk
    · rw [chartValue_value s g hx, indicator_of_mem hx]
      rfl
    · rw [indicator_of_notMem hx]
      exact dite_eq_right hx
  rw [he]
  exact (hg.comp (extendChart_measurable hs)).indicator isOpen_ball.measurableSet

private theorem chart_integral_bound {s : ↥Disk → Sphere4} {ρ : ↥Disk → ℝ} {H : Set Sphere4}
    (hs : MeasurableEmbedding s) (hρ : Continuous ρ)
    (hmap : Measure.map s (volD.withDensity fun y => ENNReal.ofReal (ρ y)) = σ.restrict H)
    {C r : ℝ} (hC : 1 ≤ C) (hr : r < 1)
    (hLo : ∀ y : ↥Disk, ‖(y : Y)‖ ≤ r → C⁻¹ ≤ ρ y)
    {f : Sphere4 → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ y in closedBall (0:Y) r, f (extendChart s y) ∂m) ≤ ENNReal.ofReal C * ∫⁻ z, f z ∂σ := by
  let W : Set (↥Disk) := {y | ‖(y:Y)‖ ≤ r}
  let c := ENNReal.ofReal C
  let d := fun y => ENNReal.ofReal (ρ y)
  have hmW : MeasurableSet W :=
    measurableSet_le (continuous_norm.comp continuous_subtype_val).measurable measurable_const
  have hi : (Subtype.val : ↥Disk → Y) '' W = closedBall 0 r := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact mem_closedBall_zero_iff.mpr hx
    · intro hy
      have h := mem_closedBall_zero_iff.mp hy
      exact ⟨⟨y,mem_ball_zero_iff.mpr (h.trans_lt hr)⟩,h,rfl⟩
  have hco : 0 < C := zero_lt_one.trans_le hC
  have hF : Measurable (f ∘ s) := hf.comp hs.measurable
  have hd : Measurable d := ENNReal.measurable_ofReal.comp hρ.measurable
  have hdf : Measurable (fun y => d y * f (s y)) := hd.mul hF
  have hDensity : (∫⁻ y : ↥Disk, f (s y) ∂volD.withDensity d) =
      ∫⁻ y : ↥Disk, d y * f (s y) ∂volD :=
    lintegral_withDensity_eq_lintegral_mul _ hd hF
  calc
    _ = ∫⁻ y in W, f (s y) ∂volD := by
      rw [← hi,← setLIntegral_subtype (μ := m) isOpen_ball.measurableSet W]
      apply lintegral_congr
      intro y
      rw [extendChart_value]
    _ ≤ ∫⁻ y in W, c * (d y * f (s y)) ∂volD := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := volD) hmW] with y hy
      have hm : 1 ≤ C*ρ y := calc
        _ = C*C⁻¹ := (mul_inv_cancel₀ hco.ne').symm
        _ ≤ _ := mul_le_mul_of_nonneg_left (hLo y hy) hco.le
      have hm' : 1 ≤ c*d y := by
        change 1 ≤ ENNReal.ofReal C * ENNReal.ofReal (ρ y)
        rw [← ENNReal.ofReal_mul hco.le,← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal hm
      rw [← mul_assoc]
      simpa only [one_mul] using
        (mul_le_mul' hm' (le_rfl : f (s y) ≤ f (s y)))
    _ ≤ c * ∫⁻ y : ↥Disk, d y * f (s y) ∂volD := by
      rw [lintegral_const_mul _ hdf]
      exact mul_le_mul' le_rfl (lintegral_mono' Measure.restrict_le_self le_rfl)
    _ = c * ∫⁻ z, f z ∂σ.restrict H := by
      rw [← hDensity,← hs.lintegral_map]
      change c * (∫⁻ z, f z ∂Measure.map s
        (volD.withDensity (fun y => ENNReal.ofReal (ρ y)))) = _
      rw [hmap]
    _ ≤ c * ∫⁻ z, f z ∂σ := mul_le_mul' le_rfl (lintegral_mono' Measure.restrict_le_self le_rfl)

private theorem chart_pair_bound {s : ↥Disk → Sphere4} {ρ : ↥Disk → ℝ} {H : Set Sphere4}
    (hs : MeasurableEmbedding s) (hρ : Continuous ρ)
    (hmap : Measure.map s (volD.withDensity fun y => ENNReal.ofReal (ρ y)) = σ.restrict H)
    {C r : ℝ} (hC : 1 ≤ C) (hr : r < 1)
    (hLo : ∀ y : ↥Disk, ‖(y : Y)‖ ≤ r → C⁻¹ ≤ ρ y)
    {f : Sphere4 × Sphere4 → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ w in closedBall (0:Y) r ×ˢ closedBall (0:Y) r,
      f (extendChart s w.1,extendChart s w.2) ∂m.prod m) ≤
      (ENNReal.ofReal C) * (ENNReal.ofReal C) *
        ∫⁻ a : Sphere4 × Sphere4, f a ∂σ.prod σ := by
  let W := closedBall (0:Y) r
  let mW := m.restrict W
  let e := extendChart s
  let c := ENNReal.ofReal C
  have he : Measurable e := extendChart_measurable hs
  have hF : Measurable (fun w : Y × Y => f (e w.1,e w.2)) :=
    hf.comp ((he.comp measurable_fst).prodMk (he.comp measurable_snd))
  have hRow (x : Y) : Measurable (fun z : Sphere4 => f (e x,z)) :=
    hf.comp (measurable_const.prodMk measurable_id)
  have hG : Measurable (fun x => ∫⁻ z : Sphere4, f (x,z) ∂σ) := hf.lintegral_prod_right'
  change (∫⁻ w in W ×ˢ W, f (e w.1,e w.2) ∂m.prod m) ≤ _
  rw [← Measure.prod_restrict,lintegral_prod _ hF.aemeasurable]
  calc
    _ ≤ ∫⁻ y : Y, c * (∫⁻ z : Sphere4, f (e y,z) ∂σ) ∂mW := by
      apply lintegral_mono
      intro x
      exact chart_integral_bound hs hρ hmap hC hr hLo (hRow x)
    _ = c * ∫⁻ y : Y, ∫⁻ z : Sphere4, f (e y,z) ∂σ ∂mW :=
      lintegral_const_mul _ (hG.comp he)
    _ ≤ c * (c * ∫⁻ x : Sphere4, ∫⁻ z : Sphere4, f (x,z) ∂σ ∂σ) :=
      mul_le_mul' le_rfl (chart_integral_bound hs hρ hmap hC hr hLo hG)
    _ = _ := by rw [← lintegral_prod _ hf.aemeasurable, ← mul_assoc]

private theorem cutoff_zero {χ : Y → ℝ} {r : ℝ} (hχ : tsupport χ ⊆ closedBall 0 r)
    {x : Y} (hx : x ∉ closedBall 0 r) : χ x = 0 :=
  notMem_support.mp fun ht => hx (hχ (subset_tsupport _ ht))

private theorem cutoff_compact {χ v : Y → ℝ} {r : ℝ} (hχ : tsupport χ ⊆ closedBall 0 r) :
    HasCompactSupport (fun x => χ x * v x) :=
  (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _)
    (tsupport_mul_subset_left.trans hχ)

private theorem cutoff_smooth {χ v : Y → ℝ} {r : ℝ} (hr : r < 1)
    (hχ : ContDiff ℝ ∞ χ) (hχS : tsupport χ ⊆ closedBall 0 r)
    (hv : ContDiffOn ℝ ∞ v Disk) : ContDiff ℝ ∞ (fun x => χ x*v x) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ Disk
  · exact (hχ.contDiffOn.mul hv).contDiffAt (isOpen_ball.mem_nhds hx)
  · have hxn : x ∈ (closedBall (0:Y) r)ᶜ := by
      intro hx'
      exact hx (mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hx').trans_lt hr))
    have hE : (fun y => χ y*v y) =ᶠ[𝓝 x] fun _ => (0:ℝ) := by
      filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hxn] with y hy
      rw [cutoff_zero hχS hy,zero_mul]
    exact contDiffAt_const.congr_of_eventuallyEq hE

run_cmd recordBoundary "LITERAL_ZERO_EXTENSION_AND_WEIGHTED_CHART_SINGLE_AND_PAIR_TRANSPORT"


private theorem two_point_product {f K : Y → ℝ≥0∞} (hf : Measurable f) (hK : Measurable K) :
    (∫⁻ w : Y × Y, f w.1 * K (w.2-w.1) ∂m.prod m) =
      (∫⁻ x, f x ∂m) * (∫⁻ z, K z ∂m) := by
  have hm : Measurable (fun w : Y × Y => f w.1 * K (w.2-w.1)) :=
    (hf.comp measurable_fst).mul (hK.comp (by fun_prop))
  rw [lintegral_prod _ hm.aemeasurable]
  calc
    _ = ∫⁻ x : Y, f x * (∫⁻ z, K z ∂m) ∂m := by
      apply lintegral_congr
      intro x
      have hM : Measurable (fun y : Y => K (y-x)) := hK.comp (by fun_prop)
      change (∫⁻ y : Y, f x * K (y-x) ∂m) = _
      rw [lintegral_const_mul _ hM]
      have he : (∫⁻ y : Y, K (y-x) ∂m) = ∫⁻ z, K z ∂m := by
        simpa only [sub_eq_add_neg,add_comm] using shift_lintegral hK (-x)
      rw [he]
    _ = _ := lintegral_mul_const _ hf

private theorem two_point_product_swap {f K : Y → ℝ≥0∞} (hf : Measurable f) (hK : Measurable K) :
    (∫⁻ w : Y × Y, f w.2 * K (w.1-w.2) ∂m.prod m) =
      (∫⁻ x, f x ∂m) * (∫⁻ z, K z ∂m) :=
  (lintegral_prod_swap (μ := m) (ν := m) (fun w : Y × Y => f w.1 * K (w.2-w.1))).trans
    (two_point_product hf hK)

private theorem real_power_add {p : ℝ} (hp : 0 ≤ p) (a b : ℝ) :
    |a+b|^p ≤ (2:ℝ)^p * (|a|^p+|b|^p) := by
  let M := max |a| |b|
  have hM : 0 ≤ M := (abs_nonneg _).trans (le_max_left _ _)
  have hSum : |a+b| ≤ 2*M := (abs_add_le _ _).trans
    (by linarith [show |a| ≤ M from le_max_left _ _,show |b| ≤ M from le_max_right _ _])
  have hPow : M^p ≤ |a|^p+|b|^p := by
    rcases le_total |a| |b| with hl | hl
    · rw [show M = |b| from max_eq_right hl]
      exact le_add_of_nonneg_left (Real.rpow_nonneg (abs_nonneg _) _)
    · rw [show M = |a| from max_eq_left hl]
      exact le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg _) _)
  calc
    _ ≤ (2*M)^p := Real.rpow_le_rpow (abs_nonneg _) hSum hp
    _ = (2:ℝ)^p * M^p := Real.mul_rpow (by norm_num) hM
    _ ≤ _ := mul_le_mul_of_nonneg_left hPow (Real.rpow_nonneg (by norm_num) _)

private theorem quotient_add_bound {p : ℝ} (hp : 0 ≤ p) (a b : ℝ) {d : ℝ} (hd : 0 ≤ d) :
    ENNReal.ofReal (|a+b|^p / d^(p+2)) ≤
      ep 2 p * (ENNReal.ofReal (|a|^p/d^(p+2)) + ENNReal.ofReal (|b|^p/d^(p+2))) := by
  have hD : 0 ≤ d^(p+2) := Real.rpow_nonneg hd _
  have ha : 0 ≤ |a|^p/d^(p+2) := div_nonneg (Real.rpow_nonneg (abs_nonneg _) _) hD
  have hb : 0 ≤ |b|^p/d^(p+2) := div_nonneg (Real.rpow_nonneg (abs_nonneg _) _) hD
  have h2 : 0 ≤ (2:ℝ)^p := Real.rpow_nonneg (by norm_num) _
  calc
    _ ≤ ENNReal.ofReal (((2:ℝ)^p*(|a|^p+|b|^p)) / d^(p+2)) :=
      ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (real_power_add hp a b) hD)
    _ = _ := by
      rw [show ((2:ℝ)^p*(|a|^p+|b|^p)) / d^(p+2) =
        (2:ℝ)^p * (|a|^p/d^(p+2) + |b|^p/d^(p+2)) by ring,
        ENNReal.ofReal_mul h2,ENNReal.ofReal_add ha hb]

private theorem angle_quotient {p C d D : ℝ} (hp : 0 ≤ p) (hC : 0 < C) (hd : 0 < d)
    (hD : 0 < D) (hCD : D ≤ C*d) {c u : ℝ} (hc : 0 ≤ c ∧ c ≤ 1) :
    ENNReal.ofReal (|c*u|^p/d^(p+2)) ≤ ep C (p+2) * ENNReal.ofReal (|u|^p/D^(p+2)) := by
  have hdq : 0 < d^(p+2) := Real.rpow_pos_of_pos hd _
  have hDq : 0 < D^(p+2) := Real.rpow_pos_of_pos hD _
  have hCq : 0 < C^(p+2) := Real.rpow_pos_of_pos hC _
  have hu : 0 ≤ |u|^p := Real.rpow_nonneg (abs_nonneg _) _
  have hN : |c*u|^p ≤ |u|^p := by
    apply Real.rpow_le_rpow (abs_nonneg _) _ hp
    rw [abs_mul,abs_of_nonneg hc.1]
    exact (mul_le_mul_of_nonneg_right hc.2 (abs_nonneg _)).trans_eq (one_mul _)
  have hScale : D^(p+2) ≤ C^(p+2)*d^(p+2) :=
    (Real.rpow_le_rpow hD.le hCD (by linarith)).trans_eq (Real.mul_rpow hC.le hd.le)
  have hInv : (d^(p+2))⁻¹ ≤ C^(p+2)*(D^(p+2))⁻¹ := by
    calc
      _ = C^(p+2)*(C^(p+2)*d^(p+2))⁻¹ := by rw [mul_inv_rev,← mul_assoc]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (inv_anti₀ hDq hScale) hCq.le
  rw [← ENNReal.ofReal_mul hCq.le]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ |u|^p / d^(p+2) := div_le_div_of_nonneg_right hN hdq.le
    _ = |u|^p * (d^(p+2))⁻¹ := div_eq_mul_inv _ _
    _ ≤ |u|^p * (C^(p+2)*(D^(p+2))⁻¹) := mul_le_mul_of_nonneg_left hInv hu
    _ = _ := by rw [div_eq_mul_inv]; ring

private theorem cutoff_quotient {p k d c u : ℝ} (hp : 0 ≤ p) (hk : 0 ≤ k)
    (hd : 0 < d) (hc : |c| ≤ k*d) :
    ENNReal.ofReal (|c*u|^p/d^(p+2)) ≤ ep k p * pw p u * ep d (-2) := by
  have hN : |c*u|^p ≤ (k^p*|u|^p)*d^p := by
    rw [abs_mul]
    refine (Real.rpow_le_rpow (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      (mul_le_mul_of_nonneg_right hc (abs_nonneg _)) hp).trans_eq ?_
    rw [Real.mul_rpow (mul_nonneg hk hd.le) (abs_nonneg _),Real.mul_rpow hk hd.le]
    ring
  have hR : d^p / d^(p+2) = d^(-2:ℝ) := by
    rw [← Real.rpow_sub hd,show p-(p+2) = -2 by ring]
  have hk' : 0 ≤ k^p := Real.rpow_nonneg hk _
  have hu' : 0 ≤ |u|^p := Real.rpow_nonneg (abs_nonneg _) _
  have hD : 0 ≤ d^(p+2) := Real.rpow_nonneg hd.le _
  unfold ep pw
  rw [← ENNReal.ofReal_mul hk',← ENNReal.ofReal_mul (mul_nonneg hk' hu')]
  apply ENNReal.ofReal_le_ofReal
  exact (div_le_div_of_nonneg_right hN hD).trans_eq (by rw [mul_div_assoc,hR])

private theorem cutoff_Lp_local {p r₀ r₁ : ℝ} (hp : 0 < p) (hr : r₀ < r₁)
    {χ v : Y → ℝ} {G : Y → ℝ} (hχ : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1)
    (hχS : tsupport χ ⊆ closedBall 0 r₀)
    (hv : ∀ x ∈ closedBall (0:Y) r₁, v x = G x) :
    (∫⁻ x, pw p (χ x*v x) ∂m) ≤ ∫⁻ x in closedBall (0:Y) r₁, pw p (G x) ∂m := by
  rw [← lintegral_indicator measurableSet_closedBall]
  apply lintegral_mono
  intro x
  by_cases hx : x ∈ closedBall (0:Y) r₁
  · rw [indicator_of_mem hx]
    change pw p (χ x*v x) ≤ pw p (G x)
    rw [hv x hx]
    unfold pw ep
    apply ENNReal.ofReal_le_ofReal
    rw [abs_mul,abs_of_nonneg (hχ x).1]
    apply Real.rpow_le_rpow (mul_nonneg (hχ x).1 (abs_nonneg _)) _ hp.le
    exact (mul_le_mul_of_nonneg_right (hχ x).2 (abs_nonneg _)).trans_eq (one_mul _)
  · have h0 : χ x = 0 := cutoff_zero hχS (fun hx₀ => hx
      (mem_closedBall_zero_iff.mpr ((mem_closedBall_zero_iff.mp hx₀).trans hr.le)))
    simp [h0,pw,ep,Real.zero_rpow hp.ne']

private theorem interaction_bound {p r₀ r₁ C : ℝ} (hp : 2 < p) (hr : r₀ < r₁) (hr' : r₁ < 1)
    (hC : 1 ≤ C) {k : NNReal} {χ v : Y → ℝ} {g : Sphere4 → ℝ} {e : Y → Sphere4}
    (hχ : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1) (hχL : LipschitzWith k χ)
    (hχS : tsupport χ ⊆ closedBall 0 r₀)
    (hv : ∀ x ∈ closedBall (0:Y) r₁, v x = g (e x))
    (hangle : ∀ x ∈ closedBall (0:Y) r₁, ∀ y ∈ closedBall (0:Y) r₁,
      ‖x-y‖ ≤ angle (e x) (e y) ∧ angle (e x) (e y) ≤ C*‖x-y‖) :
    let h : Y → ℝ := fun y => χ y*v y;
    let W := closedBall (0:Y) r₁;
    let L := W.indicator (fun y => pw p (g (e y)));
    let I := (W ×ˢ W).indicator (fun w : Y × Y => sPair p g (e w.1,e w.2));
    ∀ x y : Y, ePair p h (x,y) ≤
      (ep 2 p*ep C (p+2))*I (x,y) + (ep 2 p*ep (k:ℝ) p)*(L x*near (y-x)) +
      pw p (h x)*tail (r₁-r₀) p (y-x) + pw p (h y)*tail (r₁-r₀) p (x-y) := by
  intro h W L I x y
  have hp0 : 0 < p := by linarith
  have hzero {a : Y} (ha : a ∉ W) : h a = 0 := by
    have hz := cutoff_zero hχS (fun ha₀ => ha (mem_closedBall_zero_iff.mpr
      ((mem_closedBall_zero_iff.mp ha₀).trans hr.le)))
    simp [h,hz]
  have hGap (a b : Y) (ha : a ∈ closedBall (0:Y) r₀) (hb : b ∉ W) : r₁-r₀ ≤ ‖b-a‖ := by
    have h0 := mem_closedBall_zero_iff.mp ha
    have h1 : r₁ < ‖b‖ := lt_of_not_ge (fun hb' => hb (mem_closedBall_zero_iff.mpr hb'))
    have h2 := (le_abs_self (‖b‖-‖a‖)).trans (abs_norm_sub_norm_le b a)
    linarith
  have hExternal (a b : Y) (ha : a ∈ closedBall (0:Y) r₀) (hb : b ∉ W) :
      ENNReal.ofReal (|h a|^p/‖b-a‖^(p+2)) = pw p (h a)*tail (r₁-r₀) p (b-a) := by
    have hb' : ‖b-a‖ ∈ Ici (r₁-r₀) := hGap a b ha hb
    change _ = pw p (h a) * (Ici (r₁-r₀)).indicator (fun r => ep r (-(p+2))) ‖b-a‖
    rw [indicator_of_mem hb']
    unfold ep pw
    rw [div_eq_mul_inv,← Real.rpow_neg (norm_nonneg (b-a)),
      ENNReal.ofReal_mul (Real.rpow_nonneg (abs_nonneg _) _)]
  by_cases hx : x ∈ W
  · by_cases hy : y ∈ W
    · by_cases he : x = y
      · subst y
        simp [ePair,Real.zero_rpow hp0.ne']
      have hd : 0 < ‖y-x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm he))
      have ⟨ha₁,ha₂⟩ := hangle x hx y hy
      rw [norm_sub_rev] at ha₁ ha₂
      have hd₂ : 0 < angle (e x) (e y) := hd.trans_le ha₁
      have hClose : ‖y-x‖ ∈ Ioo (0:ℝ) 2 := by
        refine ⟨hd,?_⟩
        have h1 := mem_closedBall_zero_iff.mp hx
        have h2 := mem_closedBall_zero_iff.mp hy
        linarith [norm_sub_le y x]
      have hLip : |χ y-χ x| ≤ (k:ℝ)*‖y-x‖ := by
        simpa only [dist_eq_norm,Real.norm_eq_abs] using hχL.dist_le_mul y x
      have hD : h y-h x =
          χ y*(g (e y)-g (e x)) + (χ y-χ x)*g (e x) := by
        dsimp [h]
        rw [hv x hx,hv y hy]
        ring
      have hI : I (x,y) = sPair p g (e x,e y) := indicator_of_mem (show (x,y) ∈ W ×ˢ W from ⟨hx,hy⟩) _
      have hL : L x = pw p (g (e x)) := indicator_of_mem hx _
      have hNear : near (y-x) = ep ‖y-x‖ (-2) := indicator_of_mem hClose _
      apply le_trans ?_ (le_trans (le_add_of_nonneg_right zero_le) (le_add_of_nonneg_right zero_le))
      rw [hI,hL,hNear]
      change ENNReal.ofReal (|h y-h x|^p/‖y-x‖^(p+2)) ≤ _
      rw [hD]
      refine (quotient_add_bound hp0.le _ _ hd.le).trans ?_
      calc
        _ ≤ ep 2 p * (ep C (p+2)*sPair p g (e x,e y) +
            ep (k:ℝ) p*pw p (g (e x))*ep ‖y-x‖ (-2)) :=
          mul_le_mul' le_rfl (add_le_add
            (angle_quotient hp0.le (zero_lt_one.trans_le hC) hd hd₂ ha₂ (hχ y))
            (cutoff_quotient hp0.le (by positivity) hd hLip))
        _ = _ := by ring
    · change ENNReal.ofReal (|h y-h x|^p/‖y-x‖^(p+2)) ≤ _
      rw [hzero hy,zero_sub,abs_neg]
      by_cases hxs : x ∈ closedBall (0:Y) r₀
      · rw [hExternal x y hxs hy]
        exact le_trans (le_add_of_nonneg_left zero_le) (le_add_of_nonneg_right zero_le)
      · simp [h,cutoff_zero hχS hxs,Real.zero_rpow hp0.ne']
  · have h0x : h x = 0 := hzero hx
    by_cases hys : y ∈ closedBall (0:Y) r₀
    · change ENNReal.ofReal (|h y-h x|^p/‖y-x‖^(p+2)) ≤ _
      rw [h0x,sub_zero,norm_sub_rev,hExternal y x hys hx]
      exact le_add_of_nonneg_left zero_le
    · have h0y : h y = 0 := by simp [h,cutoff_zero hχS hys]
      change ENNReal.ofReal (|h y-h x|^p/‖y-x‖^(p+2)) ≤ _
      simp [h0x,h0y,Real.zero_rpow hp0.ne']

run_cmd recordBoundary "EXACT_INNER_ANGULAR_CUTOFF_ERROR_AND_SEPARATED_TAILS"


private theorem localizes {s : ↥Disk → Sphere4} {ρ : ↥Disk → ℝ} {H : Set Sphere4}
    (hs : MeasurableEmbedding s) (hρ : Continuous ρ)
    (hmap : Measure.map s (volD.withDensity fun y => ENNReal.ofReal (ρ y)) = σ.restrict H)
    {p r₀ r₁ C : ℝ} (hp : 2 < p) (hr : r₀ < r₁) (hr' : r₁ < 1) (hC : 1 ≤ C)
    (hLow : ∀ y : ↥Disk, ‖(y : Y)‖ ≤ r₁ → C⁻¹ ≤ ρ y)
    (hDist : ∀ x y : ↥Disk, ‖(x : Y)‖ ≤ r₁ → ‖(y : Y)‖ ≤ r₁ →
      ‖(x : Y)-(y : Y)‖ ≤ angle (s x) (s y) ∧ angle (s x) (s y) ≤ C*‖(x : Y)-(y : Y)‖)
    (k : NNReal) :
    ∃ A > (0:ℝ), ∀ χ : Y → ℝ, ContDiff ℝ ∞ χ → LipschitzWith k χ →
      (∀ y, 0 ≤ χ y ∧ χ y ≤ 1) → tsupport χ ⊆ closedBall 0 r₀ →
      ∀ g : Sphere4 → ℝ, Measurable g →
      let h : Y → ℝ := fun y => χ y * chartValue s g y;
      Measurable h ∧ HasCompactSupport h ∧
      ((∫⁻ x : Y, pw p (h x) ∂m) + ∫⁻ z : Y × Y, dPair p h z ∂m.prod m) ≤
        ENNReal.ofReal A * ((∫⁻ x : Sphere4, pw p (g x) ∂σ) +
          ∫⁻ z : Sphere4 × Sphere4, sPair p g z ∂σ.prod σ) ∧
      (ContDiffOn ℝ ∞ (chartValue s g) Disk → ContDiff ℝ ∞ h) := by
  let W := closedBall (0 : Y) r₁
  let e := extendChart s
  let c := ENNReal.ofReal C
  let P := ep 2 p * ep C (p+2)
  let R := ep 2 p * ep (k:ℝ) p
  let N := ∫⁻ y, near y ∂m
  let T := ∫⁻ y, tail (r₁-r₀) p y ∂m
  let B := 1 + c + P*(c*c) + R*(c*N) + c*T + c*T
  have hc : c ≠ ⊤ := ENNReal.ofReal_ne_top
  have hP : P ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hR : R ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hN : N ≠ ⊤ := near_finite.ne
  have hT : T ≠ ⊤ := (tail_finite (r₁-r₀) p (sub_pos.mpr hr) hp).ne
  have hBn : B ≠ ⊤ := by
    have h01 : 1+c ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨by simp,hc⟩
    have h02 : 1+c+P*(c*c) ≠ ⊤ := ENNReal.add_ne_top.mpr
      ⟨h01,ENNReal.mul_ne_top hP (ENNReal.mul_ne_top hc hc)⟩
    have h03 : 1+c+P*(c*c)+R*(c*N) ≠ ⊤ := ENNReal.add_ne_top.mpr
      ⟨h02,ENNReal.mul_ne_top hR (ENNReal.mul_ne_top hc hN)⟩
    have hcT : c*T ≠ ⊤ := ENNReal.mul_ne_top hc hT
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨h03,hcT⟩,hcT⟩
  have hBp : 0 < B := by dsimp only [B]; positivity
  refine ⟨B.toReal,ENNReal.toReal_pos hBp.ne' hBn,?_⟩
  intro χ hχ hLip hχ01 hχS g hg h
  have hV : ∀ y ∈ W, chartValue s g y = g (e y) := by
    intro y hy
    exact chartValue_value s g (mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hy).trans_lt hr'))
  have hAngle (x : Y) (hx : x ∈ W) (y : Y) (hy : y ∈ W) :
      ‖x-y‖ ≤ angle (e x) (e y) ∧ angle (e x) (e y) ≤ C*‖x-y‖ := by
    have hx' := mem_closedBall_zero_iff.mp hx
    have hy' := mem_closedBall_zero_iff.mp hy
    let Xd : ↥Disk := ⟨x,mem_ball_zero_iff.mpr (hx'.trans_lt hr')⟩
    let Yd : ↥Disk := ⟨y,mem_ball_zero_iff.mpr (hy'.trans_lt hr')⟩
    rw [show e x = s Xd from extendChart_value s Xd,show e y = s Yd from extendChart_value s Yd]
    exact hDist Xd Yd hx' hy'
  have hMeas : Measurable h := hχ.continuous.measurable.mul (chartValue_measurable hs hg)
  refine ⟨hMeas,cutoff_compact hχS,?_,cutoff_smooth (hr.trans hr') hχ hχS⟩
  let J₀ := ∫⁻ x : Sphere4, pw p (g x) ∂σ
  let J₁ := ∫⁻ z : Sphere4 × Sphere4, sPair p g z ∂σ.prod σ
  let L := W.indicator (fun y => pw p (g (e y)))
  let I := (W ×ˢ W).indicator (fun w : Y × Y => sPair p g (e w.1,e w.2))
  let J := J₀+J₁
  have he : Measurable e := extendChart_measurable hs
  have hpg : Measurable (fun y : Sphere4 => pw p (g y)) := (meas_pw p).comp hg
  have hS : Measurable (sPair p g) := meas_sPair p hg
  have hH : Measurable (fun y : Y => pw p (h y)) := (meas_pw p).comp hMeas
  have hL : Measurable L := (hpg.comp he).indicator measurableSet_closedBall
  have hI : Measurable I :=
    (hS.comp ((he.comp measurable_fst).prodMk (he.comp measurable_snd))).indicator
      (measurableSet_closedBall.prod measurableSet_closedBall)
  have hNear : Measurable near := meas_radialPower measurableSet_Ioo (-2)
  have hTail : Measurable (tail (r₁-r₀) p) := meas_radialPower measurableSet_Ici (-(p+2))
  have hJ₀ : J₀ ≤ J := le_add_of_nonneg_right zero_le
  have hJ₁ : J₁ ≤ J := le_add_of_nonneg_left zero_le
  have hLbound : (∫⁻ y : Y, L y ∂m) ≤ c*J₀ := by
    unfold L
    rw [lintegral_indicator measurableSet_closedBall]
    exact chart_integral_bound hs hρ hmap hC hr' hLow hpg
  have hIbound : (∫⁻ z : Y × Y, I z ∂m.prod m) ≤ (c*c)*J₁ := by
    unfold I
    rw [lintegral_indicator (measurableSet_closedBall.prod measurableSet_closedBall)]
    exact chart_pair_bound hs hρ hmap hC hr' hLow hS
  have hMoment : (∫⁻ y : Y, pw p (h y) ∂m) ≤ c*J₀ :=
    (cutoff_Lp_local (by linarith : 0 < p) hr hχ01 hχS hV).trans
      (chart_integral_bound hs hρ hmap hC hr' hLow hpg)
  let iTerm := fun z : Y × Y => P*I z
  let nTerm := fun z : Y × Y => R*(L z.1*near (z.2-z.1))
  let t₁Term := fun z : Y × Y => pw p (h z.1)*tail (r₁-r₀) p (z.2-z.1)
  let t₂Term := fun z : Y × Y => pw p (h z.2)*tail (r₁-r₀) p (z.1-z.2)
  have hNterm : Measurable (fun z : Y × Y => L z.1*near (z.2-z.1)) :=
    (hL.comp measurable_fst).mul (hNear.comp (by fun_prop))
  have hiM : Measurable iTerm := measurable_const.mul hI
  have hnM : Measurable nTerm := measurable_const.mul hNterm
  have htM : Measurable t₁Term := (hH.comp measurable_fst).mul (hTail.comp (by fun_prop))
  have hShape :
      (∫⁻ z, iTerm z+nTerm z+t₁Term z+t₂Term z ∂m.prod m) =
      P*(∫⁻ z, I z ∂m.prod m) + R*((∫⁻ y, L y ∂m)*N) +
      (∫⁻ y, pw p (h y) ∂m)*T + (∫⁻ y, pw p (h y) ∂m)*T := by
    have h12 : Measurable (fun z => iTerm z + nTerm z) := hiM.add hnM
    have h123 : Measurable (fun z => iTerm z + nTerm z + t₁Term z) := h12.add htM
    rw [lintegral_add_left h123 t₂Term,lintegral_add_left h12 t₁Term,
      lintegral_add_left hiM nTerm]
    unfold iTerm nTerm t₁Term t₂Term
    rw [lintegral_const_mul _ hI,lintegral_const_mul _ hNterm,
      two_point_product hL hNear,two_point_product hH hTail,two_point_product_swap hH hTail]
  have hPair : (∫⁻ z : Y × Y, ePair p h z ∂m.prod m) ≤
      P*((c*c)*J₁) + R*((c*J₀)*N) + (c*J₀)*T + (c*J₀)*T := by
    have hpoint (z : Y × Y) : ePair p h z ≤ iTerm z+nTerm z+t₁Term z+t₂Term z :=
      interaction_bound hp hr hr' hC hχ01 hLip hχS hV hAngle z.1 z.2
    calc
      _ ≤ ∫⁻ z, iTerm z+nTerm z+t₁Term z+t₂Term z ∂m.prod m := lintegral_mono hpoint
      _ = _ := hShape
      _ ≤ _ := add_le_add (add_le_add (add_le_add (mul_le_mul' le_rfl hIbound)
        (mul_le_mul' le_rfl (mul_le_mul' hLbound le_rfl))) (mul_le_mul' hMoment le_rfl))
        (mul_le_mul' hMoment le_rfl)
  change ((∫⁻ y : Y, pw p (h y) ∂m) + ∫⁻ z, dPair p h z ∂m.prod m) ≤ ENNReal.ofReal B.toReal * J
  rw [ENNReal.ofReal_toReal hBn,displaced_to_pair p hMeas]
  calc
    _ ≤ c*J₀ + (P*((c*c)*J₁) + R*((c*J₀)*N) + (c*J₀)*T + (c*J₀)*T) :=
      add_le_add hMoment hPair
    _ ≤ c*J + (P*((c*c)*J) + R*((c*J)*N) + (c*J)*T + (c*J)*T) := by
      gcongr
    _ ≤ B*J := by
      have hh : c*J + (P*((c*c)*J) + R*((c*J)*N) + (c*J)*T + (c*J)*T) + J = B*J := by
        dsimp only [B]
        ring
      exact (le_add_of_nonneg_right zero_le).trans_eq hh

run_cmd recordBoundary "SAME_CUTOFF_PRODUCT_HAS_UNIFORM_LITERAL_FLAT_BESOV_BOUND"


set_option linter.unusedTactic false in
theorem the_original_spherical_boundary_data_has_its_same_localized_flat_Besov_norm :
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
        ∀ (p r₀ r₁ : ℝ), 2 < p → 0 < r₀ → r₀ < r₁ → r₁ < 1 →
        ∀ (k : NNReal), ∃ A > (0 : ℝ),
        ∀ (χ : E3 → ℝ), ContDiff ℝ ∞ χ → LipschitzWith k χ →
          (∀ y, 0 ≤ χ y ∧ χ y ≤ 1) → tsupport χ ⊆ Metric.closedBall 0 r₀ →
        ∀ (g : Sphere4 → ℝ), Measurable g →
          let chartValue : E3 → ℝ := by
            classical
            exact fun y => if hy : y ∈ D₃ then g (s ⟨y, hy⟩) else 0;
          let h : E3 → ℝ := fun y => χ y * chartValue y;
          Measurable h ∧ HasCompactSupport h ∧
          flatNorm p h ≤ ENNReal.ofReal A * surfNorm p g ∧
          (ContDiffOn ℝ ∞ chartValue D₃ → ContDiff ℝ ∞ h) := by
  intro e4 basis normal time tangent sphere ambientHemisphere theta collar derivative gram
    e3 disk sphereType sigma diskVolume distance
  obtain ⟨inc,hInc,hO⟩ :=
    OriginalUnitSphereBesovChartsHaveTheirActualMeasureAndDistance.the_literal_spherical_collar_has_original_surface_measure_and_angular_distance
  refine ⟨inc,hInc,?_⟩
  intro O hemi rho surfNorm flatNorm
  obtain ⟨s,hs,hEmb,hRange,hρ,hMap,_,hLocal⟩ := hO O
  refine ⟨s,hs,hEmb,hRange,hMap,?_⟩
  intro p r₀ r₁ hp hr₀ hr hr' k
  obtain ⟨C,hC,hBounds,hDist⟩ := hLocal r₁ (hr₀.trans hr) hr'
  exact localizes hEmb hρ hMap hp hr hr' hC (fun y hy => (hBounds y hy).1) hDist k


run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalUnitSphereBesovDataLocalizesToTheActualFlatLiftInput
