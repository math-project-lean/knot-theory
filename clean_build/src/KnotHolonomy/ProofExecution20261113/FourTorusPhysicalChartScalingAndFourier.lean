import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import KnotHolonomy.ProofExecution20261113.FourTorusCenteredBoxFourierTransport
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 850000
set_option linter.unusedTactic false
set_option linter.style.haveILetI false
set_option linter.ambiguousOpen false

namespace KnotHolonomy.ProofExecution20261113.FourTorusPhysicalChartScalingAndFourier

open MeasureTheory Set Complex Function UnitAddTorus
open KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open scoped BigOperators ENNReal _root_.Topology InnerProductSpace

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B475:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_7742a02fc219_B475_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B475" then
    IO.FS.withFile "B475_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "BEGIN"

private theorem scaled_pi_volume (w : ℝ) (hw : 0 < w) :
    Measure.map (fun y : Fin 4 → ℝ => w • y) volume =
      ENNReal.ofReal ((w ^ 4)⁻¹) • volume := by
  let L : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) := w • LinearMap.id
  have hdet : LinearMap.det L = w ^ 4 := by
    simp only [L, LinearMap.det_smul, LinearMap.det_id, mul_one, Module.finrank_pi,
      Fintype.card_fin]
  have hdet₀ : LinearMap.det L ≠ 0 := by rw [hdet]; exact pow_ne_zero _ hw.ne'
  have h := Real.map_linearMap_volume_pi_eq_smul_volume_pi hdet₀
  rw [hdet, abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hw.le _))] at h
  exact h

private theorem physical_coordinate_mem (y : ℝ) :
    (2 * Real.pi) * y ∈ Ioc (-Real.pi) Real.pi ↔
      y ∈ Ioc (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1) := by
  have hw : 0 < 2 * Real.pi := mul_pos (by norm_num) Real.pi_pos
  have hlo : (2 * Real.pi) * (-(1 / 2 : ℝ)) = -Real.pi := by ring
  have hhi : (2 * Real.pi) * (-(1 / 2 : ℝ) + 1) = Real.pi := by ring
  constructor
  · intro hy
    exact ⟨(mul_lt_mul_iff_of_pos_left hw).mp (hlo.symm ▸ hy.1),
      (mul_le_mul_iff_of_pos_left hw).mp (hhi.symm ▸ hy.2)⟩
  · intro hy
    exact ⟨hlo ▸ mul_lt_mul_of_pos_left hy.1 hw,
      (mul_le_mul_of_nonneg_left hy.2 hw.le).trans_eq hhi⟩

private theorem physical_phase (y : Fin 4 → ℝ) (k : Fin 4 → ℤ) :
    -(2 * (Real.pi : ℂ) * Complex.I) * (∑ j : Fin 4, (k j : ℂ) * (y j : ℂ)) =
      -Complex.I * (∑ j : Fin 4, (k j : ℂ) * ((2 * Real.pi * y j : ℝ) : ℂ)) := by
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  push_cast
  ring

run_cmd recordBoundary "EXACT_DILATION_VOLUME_BOX_AND_PHASE"

theorem original_four_torus_physical_box_scaled_fourier_measure :
  letI : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩;
    let X := UnitAddTorus (Fin 4);
    let V := Fin 4 → ℝ;
    let a := fun _ : Fin 4 => -(1 / 2 : ℝ);
    let w : ℝ := 2 * Real.pi;
    let c : ℝ := (w ^ 4)⁻¹;
    let C : Set E4 := {x | ∀ j, WithLp.ofLp x j ∈ Set.Ioc (-Real.pi) Real.pi};
    let ν : Measure X := volume;
    let μ : Measure E4 := volume;
    let q : X → V := fun z => (UnitAddTorus.measurableEquivPiIoc a z).1;
    let xMap : X → E4 := fun z => WithLp.toLp 2 (w • q z);
    let zMap : E4 → X := fun x j => ((WithLp.ofLp x j / w : ℝ) : UnitAddCircle);
    MeasurableEmbedding xMap ∧
    MeasurePreserving xMap ν (ENNReal.ofReal c • μ.restrict C) ∧
    (∀ z : X, xMap z ∈ C ∧ zMap (xMap z) = z) ∧
    (∀ x : E4, x ∈ C → xMap (zMap x) = x) ∧
    (∀ u : E4 → ℂ, MemLp (u ∘ xMap) 2 ν ↔ MemLp u 2 (μ.restrict C)) ∧
    ∀ (u : E4 → ℂ) (k : Fin 4 → ℤ),
      UnitAddTorus.mFourierCoeff (u ∘ xMap) k =
        c • ∫ x : E4 in C, Complex.exp (-Complex.I *
          (∑ j : Fin 4, (k j : ℂ) * (WithLp.ofLp x j : ℂ))) * u x := by
  letI : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
  dsimp only
  let X := UnitAddTorus (Fin 4)
  let V := Fin 4 → ℝ
  let a := fun _ : Fin 4 => -(1 / 2 : ℝ)
  let w : ℝ := 2 * Real.pi
  let c : ℝ := (w ^ 4)⁻¹
  let C₀ : Set V := {y | ∀ j, y j ∈ Ioc (a j) (a j + 1)}
  let C : Set E4 := {x | ∀ j, WithLp.ofLp x j ∈ Ioc (-Real.pi) Real.pi}
  let ν : Measure X := volume
  let μ : Measure E4 := volume
  let q : X → V := fun z => (UnitAddTorus.measurableEquivPiIoc a z).1
  let mk : V → X := fun y j => (y j : UnitAddCircle)
  let T : V → E4 := fun y => WithLp.toLp 2 (w • y)
  let xMap : X → E4 := T ∘ q
  let divideCoordinates : E4 → V := fun x j => WithLp.ofLp x j / w
  have hw : 0 < w := mul_pos (by norm_num) Real.pi_pos
  have hc : 0 < c := inv_pos.mpr (pow_pos hw 4)
  have hBase := FourTorusCenteredBoxFourierTransport.original_four_torus_centered_box_exact_fourier_transport
  dsimp only at hBase
  obtain ⟨hqEmbed, hqPreserve, hqIn, hqInv, _, hCoeff⟩ := hBase
  have hC₀ : MeasurableSet C₀ := MeasurableSet.univ_pi' (fun _ => measurableSet_Ioc)
  let eScale : V ≃ᵐ V := (Homeomorph.smulOfNeZero (α := V) w hw.ne').toMeasurableEquiv
  have hLp : MeasurePreserving (WithLp.toLp 2 : V → E4) (volume : Measure V) μ :=
    PiLp.volume_preserving_toLp (Fin 4)
  have hT : MeasurableEmbedding T :=
    (MeasurableEquiv.toLp 2 V).measurableEmbedding.comp eScale.measurableEmbedding
  have hMapT : Measure.map T (volume : Measure V) = ENNReal.ofReal c • μ := by
    change Measure.map ((WithLp.toLp 2 : V → E4) ∘ (fun y : V => w • y)) volume = _
    have he : Measurable (fun y : V => w • y) := eScale.measurable
    rw [← Measure.map_map hLp.measurable he, scaled_pi_volume w hw,
      Measure.map_smul _ hLp.measurable.aemeasurable, hLp.map_eq]
  have hBox (y : V) : T y ∈ C ↔ y ∈ C₀ := by
    change (∀ j : Fin 4, (2 * Real.pi) * y j ∈ Ioc (-Real.pi) Real.pi) ↔
      (∀ j : Fin 4, y j ∈ Ioc (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1))
    exact forall_congr' (fun j => physical_coordinate_mem (y j))
  have hPreimage : T ⁻¹' C = C₀ := Set.ext hBox
  have hRestrictMap : Measure.map T ((volume : Measure V).restrict C₀) =
      ENNReal.ofReal c • μ.restrict C := by
    rw [← hPreimage, ← hT.restrict_map, hMapT, Measure.restrict_smul]
  have hEmbed : MeasurableEmbedding xMap := hT.comp hqEmbed
  have hPreserve : MeasurePreserving xMap ν (ENNReal.ofReal c • μ.restrict C) := by
    refine ⟨hEmbed.measurable, ?_⟩
    have hqMap : Measure.map q ν = (volume : Measure V).restrict C₀ := hqPreserve.map_eq
    change Measure.map (T ∘ q) ν = ENNReal.ofReal c • μ.restrict C
    rw [← Measure.map_map hT.measurable hqEmbed.measurable, hqMap, hRestrictMap]
  run_tac do
    liftM (recordBoundary "ACTUAL_SCALED_HAAR_MEASURE")
  have hDivideT (y : V) : divideCoordinates (T y) = y := by
    funext j
    change (w * y j) / w = y j
    rw [mul_comm w, mul_div_cancel_right₀ _ hw.ne']
  have hTDivide (x : E4) : T (divideCoordinates x) = x := by
    apply WithLp.ofLp_injective 2
    funext j
    change w * (WithLp.ofLp x j / w) = WithLp.ofLp x j
    rw [mul_comm w, div_mul_cancel₀ _ hw.ne']
  refine ⟨hEmbed, hPreserve, ?_, ?_, ?_, ?_⟩
  · intro z
    refine ⟨(hBox (q z)).2 (hqIn z).1, ?_⟩
    change mk (divideCoordinates (T (q z))) = z
    rw [hDivideT]
    exact (hqIn z).2
  · intro x hx
    have hx₀ : divideCoordinates x ∈ C₀ := by
      apply (hBox (divideCoordinates x)).1
      rw [hTDivide]
      exact hx
    have hqDiv : q (mk (divideCoordinates x)) = divideCoordinates x :=
      hqInv (divideCoordinates x) hx₀
    change T (q (mk (divideCoordinates x))) = x
    rw [hqDiv, hTDivide]
  · intro u
    change MemLp (u ∘ xMap) 2 ν ↔ MemLp u 2 (μ.restrict C)
    have hMapped : MemLp (u ∘ xMap) 2 ν ↔
        MemLp u 2 (ENNReal.ofReal c • μ.restrict C) := by
      rw [← hPreserve.map_eq]
      exact hEmbed.memLp_map_measure_iff.symm
    rw [hMapped]
    have hc₀ : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.mpr hc).ne'
    have hcTop : ENNReal.ofReal c ≠ ∞ := ENNReal.ofReal_ne_top
    constructor
    · intro hu
      simpa only [smul_smul, ENNReal.inv_mul_cancel hc₀ hcTop, one_smul] using
        hu.smul_measure (ENNReal.inv_ne_top.mpr hc₀)
    · intro hu
      exact hu.smul_measure hcTop
  · intro u k
    let φ : E4 → ℂ := fun x => Complex.exp (-Complex.I *
      (∑ j : Fin 4, (k j : ℂ) * (WithLp.ofLp x j : ℂ))) * u x
    change mFourierCoeff ((u ∘ T) ∘ q) k = c • ∫ x : E4 in C, φ x
    calc
      mFourierCoeff ((u ∘ T) ∘ q) k = ∫ y : V in C₀, φ (T y) := by
        rw [hCoeff (u ∘ T) k]
        apply setIntegral_congr_fun hC₀
        intro y _
        change Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I) *
            (∑ j : Fin 4, (k j : ℂ) * (y j : ℂ))) * u (T y) =
          Complex.exp (-Complex.I *
            (∑ j : Fin 4, (k j : ℂ) * ((2 * Real.pi * y j : ℝ) : ℂ))) * u (T y)
        rw [physical_phase y k]
      _ = ∫ x : E4, φ x ∂Measure.map T ((volume : Measure V).restrict C₀) :=
        (hT.integral_map φ).symm
      _ = c • ∫ x : E4 in C, φ x := by
        rw [hRestrictMap, integral_smul_measure, ENNReal.toReal_ofReal hc.le]

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.FourTorusPhysicalChartScalingAndFourier
