import KnotHolonomy.ProofExecution20261113.S4OutwardRoundVolumeMeasure
import KnotHolonomy.ProofExecution20261113.S4ActualFixedAxisNormalTubeAndGaussianPhase
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import KnotHolonomy.ProofExecution20261113.S4ActualFixedAxisTubeStereographicJacobian

noncomputable section
open Set Function MeasureTheory KnotHolonomy.ProofExecution20261113
open scoped BigOperators Real InnerProductSpace _root_.Topology Matrix ENNReal
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 4096
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.S4ActualFixedAxisTubeRoundMeasure


private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B729:{stage}:NOT_PASS {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_841fa19d35ab_B729_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

private abbrev Plane := EuclideanSpace ℝ (Fin 2)
private abbrev Space := EuclideanSpace ℝ (Fin 4)

private theorem measure_preserving_split :
    MeasurePreserving (fun x : Space => ((!₂[x 0,x 1] : Plane), (x 2,x 3)))
      (volume : Measure Space) ((volume : Measure Plane).prod (volume : Measure (ℝ × ℝ))) := by
  let p₀ := PiLp.volume_preserving_ofLp (Fin 4)
  let p₁ := volume_measurePreserving_piCongrLeft (fun _ : Fin 2 ⊕ Fin 2 => ℝ)
    (finSumFinEquiv (m := 2) (n := 2)).symm
  let p₂ := volume_measurePreserving_sumPiEquivProdPi (fun _ : Fin 2 ⊕ Fin 2 => ℝ)
  let p₃ := PiLp.volume_preserving_toLp (Fin 2)
  let p₄ := volume_preserving_piFinTwo (fun _ => ℝ)
  convert (p₃.prod p₄).comp (p₂.comp (p₁.comp p₀)) using 1
  funext x
  apply Prod.ext
  · apply WithLp.ofLp_injective 2
    funext i
    fin_cases i <;> rfl
  · rfl

private theorem first_coordinate_null :
    (volume : Measure Space) {x : Space | x 0 = 0} = 0 := by
  let Z := {x : Fin 4 → ℝ | x 0 = 0}
  have hZ : MeasurableSet Z := isClosed_eq (continuous_apply 0) continuous_const |>.measurableSet
  change (volume : Measure Space) (WithLp.ofLp ⁻¹' Z) = 0
  have hV : (volume : Measure (Fin 4 → ℝ)) Z = 0 :=
    Measure.pi_hyperplane (fun _ : Fin 4 => (volume : Measure ℝ)) 0 0
  rw [(PiLp.volume_preserving_ofLp (Fin 4)).measure_preimage hZ.nullMeasurableSet, hV]

private theorem embedded_plane_norm_sq (u : Plane) :
    ‖(!₂[u 0,u 1,0,0] : Space)‖ ^ 2 = ‖u‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  simp only [Fin.sum_univ_four, Fin.sum_univ_two]
  change (u 0)^2 + (u 1)^2 + (0 : ℝ)^2 + (0 : ℝ)^2 = (u 0)^2 + (u 1)^2
  ring

private theorem integrable_axis_density :
    Integrable (fun u : Plane => (2 / (1 + ‖(!₂[u 0,u 1,0,0] : Space)‖ ^ 2)) ^ 2)
      (volume : Measure Plane) := by
  have hdim : Module.finrank ℝ Plane = 2 := by
    simpa only [Plane] using (@finrank_euclideanSpace_fin ℝ _ 2)
  have htail := integrable_rpow_neg_one_add_norm_sq
    (E := Plane) (μ := (volume : Measure Plane)) (r := (4 : ℝ)) (by rw [hdim]; norm_num)
  refine (htail.const_mul 4).congr (Filter.Eventually.of_forall fun u => ?_)
  change (4 : ℝ) * (1 + ‖u‖ ^ 2 : ℝ) ^ (-(4 : ℝ) / 2) =
    (2 / (1 + ‖(!₂[u 0,u 1,0,0] : Space)‖ ^ 2) : ℝ) ^ (2 : ℕ)
  rw [embedded_plane_norm_sq]
  rw [show -(4 : ℝ) / 2 = -((2 : ℕ) : ℝ) by norm_num,
    Real.rpow_neg (by positivity), Real.rpow_natCast, div_pow]
  norm_num [div_eq_mul_inv]

private theorem normal_weight_nonneg (r ε : ℝ) (hr : 0 ≤ r) (hlt : r < ε)
    (hε : ε < Real.pi / 2) : 0 ≤ Real.cos r ^ 2 * Real.sinc r := by
  apply mul_nonneg (sq_nonneg _)
  by_cases h : r = 0
  · simp [h]
  rw [Real.sinc_of_ne_zero h]
  have hr' : 0 < r := lt_of_le_of_ne hr (Ne.symm h)
  have hπ : r < Real.pi := hlt.trans (hε.trans (by linarith [Real.pi_pos]))
  exact div_nonneg (Real.sin_pos_of_pos_of_lt_pi hr' hπ).le hr

run_cmd recordBoundary "MEASURE_PRESERVING_SPLIT_AND_FINITE_AXIS_DENSITY"

private theorem change_chart_measure {S : Type} [MeasurableSpace S]
    (σ G : Space → S) (chart : Space → Space) (d J : Space → ℝ) (μ : Measure S)
    (U : Set Space) (C : Set S) (hσ : Measurable σ) (hG : Measurable G)
    (hd : Measurable d) (hJ : Measurable J) (hU : MeasurableSet U) (hC : MeasurableSet C)
    (hμ : μ = Measure.map σ ((volume : Measure Space).withDensity (fun x => ENNReal.ofReal (d x))))
    (hCoord : ∀ x ∈ U, σ (chart x) = G x)
    (hImage : chart '' U = σ ⁻¹' C) (hInj : InjOn chart U)
    (hFD : ∀ x ∈ U, HasFDerivAt chart (fderiv ℝ chart x) x)
    (hJac : ∀ x ∈ U, d (chart x) * |(fderiv ℝ chart x).det| = J x) :
    Measure.map G (((volume : Measure Space).restrict U).withDensity
      (fun x => ENNReal.ofReal (J x))) = μ.restrict C := by
  let w : Space → ℝ≥0∞ := fun x => ENNReal.ofReal (d x)
  let j : Space → ℝ≥0∞ := fun x => ENNReal.ofReal (J x)
  let η := ((volume : Measure Space).restrict U).withDensity j
  have hw : Measurable w := hd.ennreal_ofReal
  have hj : Measurable j := hJ.ennreal_ofReal
  have hImageMeas : MeasurableSet (chart '' U) := hImage ▸ hσ hC
  have hRestrict : μ.restrict C =
      Measure.map σ (((volume : Measure Space).restrict (chart '' U)).withDensity w) := by
    rw [hμ, Measure.restrict_map hσ hC, ← hImage, restrict_withDensity hImageMeas w]
  have hLin (g : S → ℝ≥0∞) (hg : Measurable g) :
      (∫⁻ y, g y ∂μ.restrict C) = ∫⁻ x, g x ∂Measure.map G η := by
    have hRight : (∫⁻ x, g x ∂Measure.map G η) =
        ∫⁻ x in U, j x * g (G x) := by
      rw [lintegral_map hg hG]
      exact lintegral_withDensity_eq_lintegral_mul _ hj (hg.comp hG)
    rw [hRestrict, lintegral_map hg hσ, hRight]
    have hg' : Measurable (fun u : Space => g (σ u)) := hg.comp hσ
    rw [lintegral_withDensity_eq_lintegral_mul ((volume : Measure Space).restrict (chart '' U)) hw hg']
    change (∫⁻ u in chart '' U, w u * g (σ u)) = ∫⁻ x in U, j x * g (G x)
    rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul (volume : Measure Space) hU
      (fun x hx => (hFD x hx).hasFDerivWithinAt) hInj (fun u => w u * g (σ u))]
    apply setLIntegral_congr_fun hU
    intro x hx
    change ENNReal.ofReal |(fderiv ℝ chart x).det| * (w (chart x) * g (σ (chart x))) = j x * g (G x)
    rw [hCoord x hx, ← mul_assoc]
    congr 1
    change ENNReal.ofReal |(fderiv ℝ chart x).det| * ENNReal.ofReal (d (chart x)) = ENNReal.ofReal (J x)
    rw [← ENNReal.ofReal_mul (abs_nonneg _), mul_comm, hJac x hx]
  apply Measure.ext
  intro s hs
  let g : S → ℝ≥0∞ := s.indicator 1
  have hg : Measurable g := measurable_const.indicator hs
  calc
    _ = ∫⁻ q, g q ∂Measure.map G η := (lintegral_indicator_one hs).symm
    _ = ∫⁻ q, g q ∂μ.restrict C := (hLin g hg).symm
    _ = _ := lintegral_indicator_one hs

private theorem map_comp_density {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (m : Measure X) (f : X → Y) (w : Y → ℝ≥0∞) (hf : Measurable f) (hw : Measurable w) :
    Measure.map f (m.withDensity (w ∘ f)) = (Measure.map f m).withDensity w := by
  apply Measure.ext_of_lintegral
  intro g hg
  have hg' : Measurable (fun x : X => g (f x)) := hg.comp hf
  have hprod : Measurable (fun y : Y => w y * g y) := hw.mul hg
  rw [lintegral_map hg hf, lintegral_withDensity_eq_lintegral_mul _ (hw.comp hf) hg',
    lintegral_withDensity_eq_lintegral_mul _ hw hg]
  exact (lintegral_map hprod hf).symm

private theorem factor_tube_measure {A S : Type} [MeasurableSpace A] [MeasurableSpace S]
    (split : Space → Plane × (ℝ × ℝ))
    (hsplit : MeasurePreserving split (volume : Measure Space)
      ((volume : Measure Plane).prod (volume : Measure (ℝ × ℝ))))
    (axisChart : Plane → A) (ha : Measurable axisChart)
    (F : A × (ℝ × ℝ) → S) (hF : Measurable F)
    (a : Plane → ℝ) (j : ℝ × ℝ → ℝ) (hw : Measurable a) (hj : Measurable j)
    (hpos : ∀ u, 0 ≤ a u) (D : Set (ℝ × ℝ)) (hD : MeasurableSet D) :
    let U := split ⁻¹' ((Set.univ : Set Plane) ×ˢ D)
    let B := (Set.univ : Set A) ×ˢ D
    let area := Measure.map axisChart ((volume : Measure Plane).withDensity (fun x => ENNReal.ofReal (a x)))
    let G := fun x : Space => F (axisChart (split x).1, (split x).2)
    Measure.map G (((volume : Measure Space).restrict U).withDensity
      (fun x => ENNReal.ofReal (a (split x).1 * j (split x).2))) =
      Measure.map F (((area.prod (volume : Measure (ℝ × ℝ))).restrict B).withDensity
        (fun q => ENNReal.ofReal (j q.2))) := by
  intro U B area G
  let m := (volume : Measure Plane).withDensity (fun u => ENNReal.ofReal (a u))
  let n := ((volume : Measure (ℝ × ℝ)).restrict D).withDensity (fun z => ENNReal.ofReal (j z))
  let weight : Plane × (ℝ × ℝ) → ℝ≥0∞ := fun q =>
    ENNReal.ofReal (a q.1) * ENNReal.ofReal (j q.2)
  have hm : SFinite m := by dsimp [m]; infer_instance
  have hn : SFinite n := by dsimp [n]; infer_instance
  have hweight : Measurable weight := (hw.ennreal_ofReal.comp measurable_fst).mul
    (hj.ennreal_ofReal.comp measurable_snd)
  have hRw : (fun x => ENNReal.ofReal (a (split x).1 * j (split x).2)) = weight ∘ split := by
    funext x
    exact ENNReal.ofReal_mul (hpos (split x).1)
  have hRestrict : Measure.map split ((volume : Measure Space).restrict U) =
      (volume : Measure Plane).prod ((volume : Measure (ℝ × ℝ)).restrict D) := by
    change Measure.map split ((volume : Measure Space).restrict
      (split ⁻¹' ((Set.univ : Set Plane) ×ˢ D))) = _
    rw [← Measure.restrict_map hsplit.measurable (MeasurableSet.univ.prod hD), hsplit.map_eq,
      ← Measure.prod_restrict, Measure.restrict_univ]
  have hSplit : Measure.map split (((volume : Measure Space).restrict U).withDensity (weight ∘ split)) =
      m.prod n := by
    rw [map_comp_density _ _ _ hsplit.measurable hweight, hRestrict]
    exact (prod_withDensity hw.ennreal_ofReal hj.ennreal_ofReal).symm
  have hAxis : Measure.map (Prod.map axisChart id) (m.prod n) = area.prod n := by
    rw [← Measure.map_prod_map m n ha measurable_id, Measure.map_id]
  have hProduct : area.prod n =
      (((area.prod (volume : Measure (ℝ × ℝ))).restrict B).withDensity
        (fun q => ENNReal.ofReal (j q.2))) := by
    change area.prod (((volume : Measure (ℝ × ℝ)).restrict D).withDensity _) =
      (((area.prod (volume : Measure (ℝ × ℝ))).restrict ((Set.univ : Set A) ×ˢ D)).withDensity _)
    rw [prod_withDensity_right hj.ennreal_ofReal, ← Measure.prod_restrict, Measure.restrict_univ]
  have hAxisMap : Measurable (Prod.map axisChart (id : ℝ × ℝ → ℝ × ℝ)) :=
    ha.prodMap measurable_id
  rw [hRw]
  change Measure.map (F ∘ (Prod.map axisChart id ∘ split)) _ = _
  rw [← Measure.map_map hF (hAxisMap.comp hsplit.measurable), ← Measure.map_map hAxisMap hsplit.measurable,
    hSplit, hAxis, hProduct]

run_cmd recordBoundary "JACOBIAN_AND_PRODUCT_MEASURE_TRANSPORT"

theorem actual_fixed_tube_transports_round_volume_with_exact_normal_weight :
let E2 := EuclideanSpace ℝ (Fin 2);
let E4 := S4StereographicMetric.E4;
let E5 := S4StereographicMetric.E5;
let S4 := S4StereographicMetric.S4;
let Axis := ↥RoundS4CyclicGeometry.axis;
let W := ℝ × ℝ;
letI : MeasurableSpace S4 := S4RoundVolume.borelMeasurableSpace;
letI : BorelSpace S4 := S4RoundVolume.borelSpace;
let μ := S4RoundVolume.roundVolume;
let radius := fun z : W => Real.sqrt (z.1^2 + z.2^2);
let normal := fun z : W =>
  z.1 • (EuclideanSpace.single 3 (1 : ℝ) : E5) +
    z.2 • (EuclideanSpace.single 4 (1 : ℝ) : E5);
let emb := fun u : E2 => (!₂[u 0,u 1,0,0] : E4);
let base := fun x : E4 => (!₂[x 0,x 1] : E2);
let split := fun x : E4 => (base x,((x 2,x 3) : W));
let stereoFactor := S4StereographicMetric.conformalFactor;
let σ₀ := S4StereographicMetric.sphereMap false;
let R := fun p : S4 => radius ((p : E5) 3, (p : E5) 4);
let hole := {p : S4 | (p : E5) 1 = 0 ∧ (p : E5) 2 = 0 ∧ (p : E5) 0 ≤ 0};
let j := fun z : W => (Real.cos (radius z))^2 * Real.sinc (radius z);
∀ F : Axis × W → S4,
  (∀ (y : Axis) (z : W), (F (y,z) : E5) =
    Real.cos (radius z) • ((y : S4) : E5) + Real.sinc (radius z) • normal z) →
  Measurable F ∧ μ hole = 0 ∧
  MeasurePreserving split (volume : Measure E4) ((volume : Measure E2).prod (volume : Measure W)) ∧
  ∃ axisChart : E2 → Axis,
    (∀ u : E2, (axisChart u : S4) = σ₀ (emb u)) ∧ Measurable axisChart ∧
    let area := Measure.map axisChart ((volume : Measure E2).withDensity
      (fun u : E2 => ENNReal.ofReal ((stereoFactor (emb u))^2)));
    IsFiniteMeasure area ∧ area {y : Axis | (y : S4) = S4RoundVolume.southPole} = 0 ∧
    ∀ ε : ℝ, 0 < ε → ε < Real.pi / 2 →
      let B := {q : Axis × W | radius q.2 < ε};
      let tube := {p : S4 | R p < Real.sin ε};
      let μprod := area.prod (volume : Measure W);
      Measure.map F ((μprod.restrict B).withDensity (fun q => ENNReal.ofReal (j q.2))) =
        μ.restrict tube ∧
      ∀ f : S4 → ℂ, Measurable f →
        (∫ p in tube, f p ∂μ) = ∫ q in B, (j q.2) • f (F q) ∂μprod := by
  intro E2 E4 E5 S4 Axis W
  letI : MeasurableSpace S4 := S4RoundVolume.borelMeasurableSpace
  letI : BorelSpace S4 := S4RoundVolume.borelSpace
  intro μ radius normal emb base split stereoFactor σ₀ R hole j F hFormula
  have hRadius : Continuous radius :=
    Real.continuous_sqrt.comp ((continuous_fst.pow 2).add (continuous_snd.pow 2))
  have hNormal : Continuous normal := by
    dsimp only [normal]
    fun_prop
  have hF : Measurable F := by
    have hR : Continuous (fun q : Axis × W => radius q.2) := hRadius.comp continuous_snd
    have hY : Continuous (fun q : Axis × W => ((q.1 : S4) : E5)) :=
      continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst)
    have hZ : Continuous (fun q : Axis × W => normal q.2) := hNormal.comp continuous_snd
    have hC : Continuous (fun q : Axis × W => (F q : E5)) := by
      have hEq : (fun q : Axis × W => (F q : E5)) =
          (fun q => Real.cos (radius q.2) • ((q.1 : S4) : E5) +
            Real.sinc (radius q.2) • normal q.2) := funext fun q => hFormula q.1 q.2
      rw [hEq]
      exact ((Real.continuous_cos.comp hR).smul hY).add ((Real.continuous_sinc.comp hR).smul hZ)
    have hCont : Continuous F := continuous_induced_rng.2 hC
    exact hCont.measurable
  have hSplit : MeasurePreserving split (volume : Measure E4)
      ((volume : Measure E2).prod (volume : Measure W)) := measure_preserving_split
  have hStereoFactor : Continuous stereoFactor := by
    change Continuous S4StereographicMetric.conformalFactor
    unfold S4StereographicMetric.conformalFactor
    exact continuous_const.div
      (continuous_const.add (continuous_norm.pow 2))
      (fun x => (S4StereographicMetric.denominator_positive x).ne')
  have hσ : Measurable σ₀ := (S4StereographicMetric.sphereMap_smooth false 0).continuous.measurable
  have hμ : μ = Measure.map σ₀ ((volume : Measure E4).withDensity
      (fun x => ENNReal.ofReal ((stereoFactor x)^4))) :=
    (S4OutwardRoundVolumeMeasure.roundVolume_stereographic_integral false).1
  have hp (i : Fin 5) : Continuous (fun p : S4 => (p : E5) i) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 5 => ℝ) i).comp continuous_subtype_val
  have hHoleMeas : MeasurableSet hole :=
    ((isClosed_eq (hp 1) continuous_const).inter
      ((isClosed_eq (hp 2) continuous_const).inter (isClosed_le (hp 0) continuous_const))).measurableSet
  have hHole : μ hole = 0 := by
    rw [hμ, Measure.map_apply hσ hHoleMeas]
    apply withDensity_absolutelyContinuous _ _
    apply measure_mono_null _ first_coordinate_null
    intro x hx
    have h₁ : (σ₀ x : E5) 1 = 0 := hx.1
    change 2 * x 0 / S4StereographicMetric.denominator x = 0 at h₁
    exact (mul_eq_zero.mp ((div_eq_zero_iff.mp h₁).resolve_right
      (S4StereographicMetric.denominator_positive x).ne')).resolve_left (by norm_num)
  run_tac do liftM (recordBoundary "ACTUAL_SPLIT_AND_MISSING_FIBRE_NULL")
  obtain ⟨axisChart, hAxis, hAxisCont, _, hAxisRange, _, _, hJacobian⟩ :=
    S4ActualFixedAxisTubeStereographicJacobian.actual_fixed_tube_chart_has_the_round_cos_squared_sinc_jacobian
      F hFormula
  have hA := hAxisCont.measurable
  let a : E2 → ℝ := fun u => (stereoFactor (emb u)) ^ 2
  let area := Measure.map axisChart ((volume : Measure E2).withDensity
    (fun u => ENNReal.ofReal (a u)))
  refine ⟨hF, hHole, hSplit, axisChart, hAxis, hA, ?_, ?_, ?_⟩
  · constructor
    change area Set.univ < ⊤
    rw [show area = Measure.map axisChart ((volume : Measure E2).withDensity
          (fun u => ENNReal.ofReal (a u))) from rfl,
      Measure.map_apply hA MeasurableSet.univ, Set.preimage_univ, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ]
    have hInt : Integrable a (volume : Measure E2) := integrable_axis_density
    exact (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun u => sq_nonneg (stereoFactor (emb u)))).mp
      hInt.hasFiniteIntegral
  · let poleSet : Set Axis := {y | (y : S4) = S4RoundVolume.southPole}
    have hPoleMeas : MeasurableSet poleSet :=
      measurable_subtype_coe (measurableSet_singleton S4RoundVolume.southPole)
    have hPre : axisChart ⁻¹' poleSet = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro u hu
      have hAvoid : (axisChart u : S4) ≠ S4RoundVolume.southPole := by
        have hIn : axisChart u ∈ Set.range axisChart := ⟨u,rfl⟩
        rwa [hAxisRange] at hIn
      exact hAvoid hu
    change area poleSet = 0
    rw [show area = Measure.map axisChart ((volume : Measure E2).withDensity
          (fun u => ENNReal.ofReal (a u))) from rfl,
      Measure.map_apply hA hPoleMeas, hPre, measure_empty]
  intro ε hε hHalf B tube μprod
  let D : Set W := {z | radius z < ε}
  let U : Set E4 := {x | radius (x 2,x 3) < ε}
  let G : E4 → S4 := fun x => F (axisChart (base x),(x 2,x 3))
  let chart : E4 → E4 := fun x => RoundS4CyclicGeometry.chartZeroOPH (G x)
  have hD : MeasurableSet D := (isOpen_lt hRadius continuous_const).measurableSet
  have hB : MeasurableSet B := measurable_snd hD
  have hTC : MeasurableSet tube :=
    (isOpen_lt (hRadius.comp ((hp 3).prodMk (hp 4))) continuous_const).measurableSet
  have hSub : μ.restrict (tube \ hole) = μ.restrict tube := by
    apply Measure.restrict_congr_set
    filter_upwards [compl_mem_ae_iff.mpr hHole] with p hp
    exact propext (and_iff_left hp)
  have hEmb : Continuous emb := by
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ)).comp
    apply continuous_pi
    intro i
    fin_cases i
    · exact PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0
    · exact PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1
    · exact continuous_const
    · exact continuous_const
  have ha : Measurable a := ((hStereoFactor.comp hEmb).pow 2).measurable
  have hj : Measurable j := (((Real.continuous_cos.comp hRadius).pow 2).mul
    (Real.continuous_sinc.comp hRadius)).measurable
  have hG : Measurable G := hF.comp ((hA.comp
    (measurable_fst.comp hSplit.measurable)).prodMk
    (measurable_snd.comp hSplit.measurable))
  obtain ⟨hUopen, hCdiff, hInj, hCoord, _, hImage, hJac⟩ := hJacobian ε hε hHalf
  have hFD (x : E4) (hx : x ∈ U) : HasFDerivAt chart (fderiv ℝ chart x) x :=
    ((hCdiff.contDiffAt (hUopen.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  have hJ (x : E4) (hx : x ∈ U) :
      (stereoFactor (chart x))^4 * |(fderiv ℝ chart x).det| =
        a (split x).1 * j (split x).2 := by
    exact (hJac x hx).2.2.trans ((mul_assoc _ _ _).trans (mul_left_comm _ _ _))
  have hChange := change_chart_measure σ₀ G chart (fun x => (stereoFactor x)^4)
    (fun x => a (split x).1 * j (split x).2) μ U (tube \ hole)
    hσ hG (hStereoFactor.pow 4).measurable
    ((ha.comp (measurable_fst.comp hSplit.measurable)).mul
      (hj.comp (measurable_snd.comp hSplit.measurable)))
    hUopen.measurableSet (hTC.diff hHoleMeas) hμ hCoord hImage hInj hFD hJ
  have hBProd : (Set.univ : Set Axis) ×ˢ D = B := by
    ext q
    simp [B, D]
  have hUProd : split ⁻¹' ((Set.univ : Set E2) ×ˢ D) = U := by
    ext x
    simp [split, U, D]
  have hFact := factor_tube_measure split hSplit axisChart hA F hF a j ha hj (fun _ => sq_nonneg _)
    D hD
  dsimp only at hFact
  rw [hUProd, hBProd] at hFact
  have hTrans :
      Measure.map F ((μprod.restrict B).withDensity (fun q => ENNReal.ofReal (j q.2))) =
        μ.restrict tube :=
    hFact.symm.trans (hChange.trans hSub)
  run_tac do liftM (recordBoundary "ACTUAL_B728_COV_AND_TUBE_PRODUCT_DENSITY")
  refine ⟨hTrans, ?_⟩
  intro f hf
  rw [← hTrans, integral_map hF.aemeasurable hf.aestronglyMeasurable]
  have hjMeas : Measurable (fun q : Axis × W => ENNReal.ofReal (j q.2)) :=
    hj.ennreal_ofReal.comp measurable_snd
  have hFinite : ∀ᵐ q : Axis × W ∂μprod.restrict B, ENNReal.ofReal (j q.2) < ⊤ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  rw [integral_withDensity_eq_integral_toReal_smul hjMeas hFinite]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem hB] with q hq
  have hNonneg : 0 ≤ j q.2 :=
    normal_weight_nonneg (radius q.2) ε (Real.sqrt_nonneg _) hq hHalf
  rw [ENNReal.toReal_ofReal hNonneg]

run_cmd recordBoundary "ORIGINAL_ROUND_MEASURE_AND_COMPLEX_INTEGRAL"

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4ActualFixedAxisTubeRoundMeasure
