import KnotHolonomy.ContractRevision20261029.ActualAxisRectangleStokes
import KnotHolonomy.ContractRevision20261109.SourceTask0306
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Two staggered families of compact rectangles on the original end.
The strips are measured in the unweighted product coordinates. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
set_option maxRecDepth 8192
open Set Function MeasureTheory Filter
open scoped Topology
namespace Knot036.EndStrips
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 EndpointIndexContracts
open KnotHolonomy.ContractRevision20261029.ActualAxisRectangleStokes

def phase (b : Bool) : ℝ := if b then 1/2 else 0

theorem near_phase (t : ℝ) (ht : 0 ≤ t) :
    ∃ (n : ℕ) (b : Bool), |t - ((n : ℝ) + phase b)| ≤ 1/4 := by
  let n := ⌊t⌋₊
  have hl : (n : ℝ) ≤ t := Nat.floor_le ht
  have hu : t < (n : ℝ) + 1 := Nat.lt_floor_add_one t
  by_cases h : t ≤ n + (1:ℝ)/4
  · exact ⟨n,false,abs_le.mpr (by norm_num [phase] <;> constructor <;> linarith)⟩
  by_cases h' : t ≤ n + (3:ℝ)/4
  · refine ⟨n,true,abs_le.mpr ?_⟩
    norm_num [phase] <;> constructor <;> linarith
  · refine ⟨n+1,false,abs_le.mpr ?_⟩
    norm_num [phase] <;> constructor <;> linarith

variable (δ L : ℝ)
def strip (b : Bool) (n : ℕ) : Set (Model 2) :=
  {z | z 0 ∈ Icc 0 (2*Real.pi) ∧ |δ * z 1 - (L + n + phase b)| ≤ 1/4}

variable (hd : 0 < δ)
include hd

theorem strip_rectangle (b : Bool) (n : ℕ) :
    strip δ L b n = axisPairSplit ⁻¹' (Icc 0 (2*Real.pi) ×ˢ
      Icc ((L + n + phase b - 1/4)/δ) ((L + n + phase b + 1/4)/δ)) := by
  ext z
  change (z 0 ∈ Icc 0 (2*Real.pi) ∧ |δ * z 1 - (L + n + phase b)| ≤ 1/4) ↔
    (z 0 ∈ Icc 0 (2*Real.pi) ∧
      z 1 ∈ Icc ((L + n + phase b - 1/4)/δ) ((L + n + phase b + 1/4)/δ))
  simp only [mem_Icc, div_le_iff₀ hd, le_div_iff₀ hd, abs_le, mul_comm (z 1) δ]
  constructor
  · rintro ⟨ha,hl,hu⟩
    exact ⟨ha, by linarith, by linarith⟩
  · rintro ⟨ha,hl,hu⟩
    exact ⟨ha, by linarith, by linarith⟩

theorem compact (b : Bool) (n : ℕ) : IsCompact (strip δ L b n) := by
  rw [strip_rectangle δ L hd]
  exact axisPairSplit.toHomeomorph.isCompact_preimage.mpr (isCompact_Icc.prod isCompact_Icc)

theorem area (b : Bool) (n : ℕ) : volume.real (strip δ L b n) = Real.pi/δ := by
  have hab : (L + n + phase b - 1/4)/δ ≤ (L + n + phase b + 1/4)/δ :=
    div_le_div_of_nonneg_right (by linarith) hd.le
  rw [strip_rectangle δ L hd,
      axisPairSplit_measurePreserving.measureReal_preimage
        (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet,
      Measure.volume_eq_prod, measureReal_prod_prod,
      Real.volume_real_Icc_of_le (by positivity : (0 : ℝ) ≤ 2*Real.pi),
      Real.volume_real_Icc_of_le hab]
  field_simp [hd.ne'] <;> ring

theorem covers :
    (endParameterRegion ∩ {z | L / δ < z 1}) ⊆
      (⋃ n : ℕ, strip δ L false n) ∪ (⋃ n : ℕ, strip δ L true n) := by
  intro z hz
  have hangle : z 0 ∈ Icc 0 (2*Real.pi) := ⟨hz.1.1.le,hz.1.2.1.le⟩
  have ht := (div_lt_iff₀ hd).mp (show L / δ < z 1 from hz.2)
  obtain ⟨n,b,hb⟩ := near_phase (δ * z 1 - L) (by nlinarith)
  have he : z ∈ strip δ L b n := by
    refine ⟨hangle,?_⟩
    rw [show δ * z 1 - (L + n + phase b) = δ * z 1 - L - (n + phase b) by ring]
    exact hb
  cases b with
  | false => exact Or.inl (mem_iUnion.mpr ⟨n,he⟩)
  | true => exact Or.inr (mem_iUnion.mpr ⟨n,he⟩)

theorem positive (hL : 1/4 < L) (b : Bool) (n : ℕ)
    {z : Model 2} (hz : z ∈ strip δ L b n) : 0 < z 1 := by
  have hphase : 0 ≤ phase b := by cases b <;> norm_num [phase]
  have hn := Nat.cast_nonneg (α := ℝ) n
  have hlow := (abs_le.mp hz.2).1
  by_contra! ht
  linarith [mul_nonpos_of_nonneg_of_nonpos hd.le ht]

/-- A summable bound in the scaled time coordinate gives ordinary L1.
The starting compact strip and both families use the identical density. -/
theorem integrable_of_strips (hL : 1/4 < L)
    (f : Model 2 → ℝ) (hc : ContinuousOn f {z : Model 2 | 0 < z 1})
    (h0 : IntegrableOn f (endParameterRegion ∩ {z | z 1 ≤ L / δ}) volume)
    (a : Bool → ℕ → ℝ) (hs : ∀ b, Summable (a b))
    (hB : ∀ b n, ∀ z ∈ strip δ L b n, |f z| ≤ a b n) :
    IntegrableOn f endParameterRegion volume := by
  have hI (b : Bool) (n : ℕ) : IntegrableOn f (strip δ L b n) volume :=
    (hc.mono (fun _ hz => positive δ L hd hL b n hz)).integrableOn_compact (compact δ L hd b n)
  have hInt (b : Bool) (n : ℕ) :
      (∫ z in strip δ L b n, ‖f z‖) ≤ a b n * (Real.pi / δ) := by
    have hi := norm_setIntegral_le_of_norm_le_const
      (μ := (volume : Measure (Model 2))) (f := fun z => ‖f z‖)
      (compact δ L hd b n).measure_lt_top
      (fun z hz => (show ‖‖f z‖‖ ≤ a b n from by
        simpa only [norm_norm,Real.norm_eq_abs,abs_abs] using hB b n z hz))
    rw [Real.norm_of_nonneg (integral_nonneg (fun z => norm_nonneg (f z))), area δ L hd b n] at hi
    exact hi
  have hU (b : Bool) : IntegrableOn f (⋃ n : ℕ, strip δ L b n) volume := by
    apply integrableOn_iUnion_of_summable_integral_norm (hI b)
    exact Summable.of_nonneg_of_le (fun _ => integral_nonneg (fun z => norm_nonneg (f z)))
      (hInt b) ((hs b).mul_right (Real.pi/δ))
  have ht := (integrableOn_union.mpr ⟨hU false,hU true⟩).mono_set (covers δ L hd)
  apply (integrableOn_union.mpr ⟨h0, ht⟩).mono_set
  intro z hz
  exact (le_or_gt (z 1) (L/δ)).imp (fun H => ⟨hz,H⟩) (fun H => ⟨hz,H⟩)

#print axioms near_phase
#print axioms area
#print axioms integrable_of_strips

end Knot036.EndStrips
end
