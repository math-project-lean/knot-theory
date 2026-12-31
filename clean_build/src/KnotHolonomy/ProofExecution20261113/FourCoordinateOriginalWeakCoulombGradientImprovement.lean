import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import KnotHolonomy.ProofExecution20261113.FourCoordinateWeakSobolevGraph
import KnotHolonomy.ProofExecution20261113.FourCoordinateCoulombIntoWeakSobolevGraph
import KnotHolonomy.ProofExecution20261113.FourCoordinateWeakSobolevCoulombInjectivity
import KnotHolonomy.ProofExecution20261113.FourCoordinateCoulombGradientPerturbation
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.Topology.MetricSpace.Contracting

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

local instance b384ExponentTop : Fact (1 ≤ (⊤ : ENNReal)) := ⟨le_top⟩

namespace KnotHolonomy.ProofExecution20261113.FourCoordinateOriginalWeakCoulombGradientImprovement

open KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open KnotHolonomy.ProofExecution20261113
open MeasureTheory Set Filter
open scoped _root_.Topology MeasureTheory ContDiff ENNReal NNReal BigOperators Matrix


private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B384:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_1f45f3364821_B384_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B384" then
    IO.FS.withFile "B384_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"


private abbrev μ₀ : Measure E4 := volume
private abbrev Scalar (p : ENNReal) := Lp ℝ p μ₀
private abbrev Field (p : ENNReal) := Fin 4 → Scalar p
private abbrev Jet (p : ENNReal) := Fin 4 → Fin 4 → Scalar p
private abbrev ColorField (m : ℕ) (p : ENNReal) := Fin m → Field p
private abbrev ColorJet (m : ℕ) (p : ENNReal) := Fin m → Jet p

private abbrev metricPerturbation (m : ℕ) :=
  Fin m → Fin 4 → Fin m → Fin 4 → Fin 4 → Scalar ⊤

private abbrev coefficient (k : Fin 4) : Matrix (Fin 4) (Fin 4) ℝ :=
  let ξ : Fin 4 → ℝ := Pi.single k (1 : ℝ)
  !![-ξ 0, -ξ 1, -ξ 2, -ξ 3;
     -ξ 1,  ξ 0, -ξ 3,  ξ 2;
     -ξ 2,  ξ 3,  ξ 0, -ξ 1;
     -ξ 3, -ξ 2,  ξ 1,  ξ 0]

private abbrev coulombReadout {p : ENNReal} (w : Jet p) (a : Fin 4) (x : E4) : ℝ :=
  ∑ j : Fin 4, ∑ i : Fin 4, coefficient j a i * w j i x

private abbrev perturbationReadout {m : ℕ} {p : ENNReal}
    (E : metricPerturbation m) (w : ColorJet m p) (c : Fin m) (a : Fin 4) (x : E4) : ℝ :=
  ∑ d : Fin m, ∑ j : Fin 4, ∑ i : Fin 4, E c a d j i x * w d j i x

private abbrev FieldAgree {m : ℕ} {p q : ENNReal} (g : ColorField m p) (f : ColorField m q) : Prop :=
  ∀ c a, (fun x : E4 => g c a x) =ᵐ[μ₀] fun x : E4 => f c a x

private abbrev JetAgree {m : ℕ} {p q : ENNReal} (g : ColorJet m p) (f : ColorJet m q) : Prop :=
  ∀ c j i, (fun x : E4 => g c j i x) =ᵐ[μ₀] fun x : E4 => f c j i x

private abbrev FieldSupported {m : ℕ} {p : ENNReal} (K : Set E4) (g : ColorField m p) : Prop :=
  ∀ c a, (fun x : E4 => g c a x) =ᵐ[μ₀.restrict Kᶜ] (0 : E4 → ℝ)

private abbrev liftedField {m : ℕ} {p q : ENNReal} (g : ColorField m q)
    (h : ∀ c a, MemLp (fun x : E4 => g c a x) p μ₀) : ColorField m p :=
  fun c a => (h c a).toLp (fun x : E4 => g c a x)

private theorem liftedField_agree {m : ℕ} {p q : ENNReal} (g : ColorField m q)
    (h : ∀ c a, MemLp (fun x : E4 => g c a x) p μ₀) : FieldAgree (liftedField g h) g :=
  fun c a => (h c a).coeFn_toLp

private theorem field_agree_add {m : ℕ} {p q : ENNReal}
    {u v : ColorField m p} {s t : ColorField m q}
    (hu : FieldAgree u s) (hv : FieldAgree v t) : FieldAgree (u + v) (s + t) := by
  intro c a
  filter_upwards [Lp.coeFn_add (u c a) (v c a), Lp.coeFn_add (s c a) (t c a), hu c a, hv c a]
    with x hl hr h1 h2
  change (u c a + v c a) x = (s c a + t c a) x
  change (u c a + v c a) x = u c a x + v c a x at hl
  change (s c a + t c a) x = s c a x + t c a x at hr
  rw [hl, hr, h1, h2]

private theorem field_supported_add {m : ℕ} {p : ENNReal} {K : Set E4}
    {u v : ColorField m p} (hu : FieldSupported K u) (hv : FieldSupported K v) :
    FieldSupported K (u + v) := by
  intro c a
  have hadd := ae_restrict_of_ae (s := Kᶜ) (Lp.coeFn_add (u c a) (v c a))
  filter_upwards [hadd, hu c a, hv c a] with x h hu hv
  change (u c a + v c a) x = 0
  change (u c a + v c a) x = u c a x + v c a x at h
  rw [h, show u c a x = 0 from hu, show v c a x = 0 from hv, add_zero]

private theorem field_agree_eq {m : ℕ} {p : ENNReal} {u v : ColorField m p}
    (h : FieldAgree u v) : u = v := by
  funext c a
  exact Lp.ext (h c a)

private theorem coulomb_readout_congr {m : ℕ} {p q : ENNReal}
    {u : ColorJet m p} {v : ColorJet m q} (h : JetAgree u v) (c : Fin m) (a : Fin 4) :
    coulombReadout (u c) a =ᵐ[μ₀] coulombReadout (v c) a := by
  have hall : ∀ᵐ x : E4 ∂μ₀, ∀ j i, u c j i x = v c j i x :=
    ae_all_iff.2 fun j => ae_all_iff.2 fun i => h c j i
  filter_upwards [hall] with x hx
  simp only [coulombReadout, hx]

private theorem perturbation_readout_congr {m : ℕ} {p q : ENNReal}
    (E : metricPerturbation m) {u : ColorJet m p} {v : ColorJet m q} (h : JetAgree u v)
    (c : Fin m) (a : Fin 4) :
    perturbationReadout E u c a =ᵐ[μ₀] perturbationReadout E v c a := by
  have hall : ∀ᵐ x : E4 ∂μ₀, ∀ d j i, u d j i x = v d j i x :=
    ae_all_iff.2 fun d => ae_all_iff.2 fun j => ae_all_iff.2 fun i => h d j i
  filter_upwards [hall] with x hx
  simp only [perturbationReadout, hx]

private theorem compact_memLp_of_le {K : Set E4} (hK : IsCompact K) {f : E4 → ℝ}
    {p q : ENNReal} (hpq : p ≤ q) (hf : MemLp f q μ₀)
    (hSupp : f =ᵐ[μ₀.restrict Kᶜ] (0 : E4 → ℝ)) : MemLp f p μ₀ := by
  let : IsFiniteMeasure (μ₀.restrict K) := ⟨by
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
    exact hK.measure_lt_top⟩
  have hKmeas := hK.isClosed.measurableSet
  have hKq : MemLp f q (μ₀.restrict K) := hf.mono_measure Measure.restrict_le_self
  have hKp : MemLp f p (μ₀.restrict K) := hKq.mono_exponent hpq
  have hOutside : ∀ᵐ x ∂μ₀, x ∈ Kᶜ → f x = 0 := (ae_restrict_iff' hKmeas.compl).1 hSupp
  have hIndicator : K.indicator f =ᵐ[μ₀] f := by
    filter_upwards [hOutside] with x hx
    by_cases hMem : x ∈ K
    · exact indicator_of_mem hMem f
    · rw [indicator_of_notMem hMem f, hx hMem]
  change eLpNorm f p μ₀ < ⊤
  calc
    eLpNorm f p μ₀ = eLpNorm (K.indicator f) p μ₀ := eLpNorm_congr_ae hIndicator.symm
    _ = eLpNorm f p (μ₀.restrict K) := eLpNorm_indicator_eq_eLpNorm_restrict hKmeas
    _ < ⊤ := hKp.eLpNorm_lt_top

private theorem memLp_six_from_four_twelve {f : E4 → ℝ}
    (h4 : MemLp f 4 μ₀) (h12 : MemLp f 12 μ₀) : MemLp f 6 μ₀ := by
  have e4 : (4 : ENNReal).toReal = ((4 : ℕ) : ℝ) := by norm_num
  have e6 : (6 : ENNReal).toReal = ((6 : ℕ) : ℝ) := by norm_num
  have e12 : (12 : ENNReal).toReal = ((12 : ℕ) : ℝ) := by norm_num
  have hI4 : Integrable (fun x => ‖f x‖ ^ (4 : ℕ)) μ₀ := by
    simpa only [e4, Real.rpow_natCast] using h4.integrable_norm_rpow (by norm_num) (by simp)
  have hI12 : Integrable (fun x => ‖f x‖ ^ (12 : ℕ)) μ₀ := by
    simpa only [e12, Real.rpow_natCast] using h12.integrable_norm_rpow (by norm_num) (by simp)
  have hI6 : Integrable (fun x => ‖f x‖ ^ (6 : ℕ)) μ₀ := by
    apply (hI4.add hI12).mono_nonneg (h4.aestronglyMeasurable.norm.pow 6)
    · exact Filter.Eventually.of_forall fun _ => pow_nonneg (norm_nonneg _) _
    · refine Filter.Eventually.of_forall fun x => ?_
      change ‖f x‖ ^ (6 : ℕ) ≤ ‖f x‖ ^ (4 : ℕ) + ‖f x‖ ^ (12 : ℕ)
      rcases le_or_gt ‖f x‖ 1 with hx | hx
      · exact (pow_le_pow_of_le_one (norm_nonneg _) hx (by decide : 4 ≤ (6 : ℕ))).trans
          (le_add_of_nonneg_right (pow_nonneg (norm_nonneg _) _))
      · exact (pow_le_pow_right₀ hx.le (by decide : 6 ≤ (12 : ℕ))).trans
          (le_add_of_nonneg_left (pow_nonneg (norm_nonneg _) _))
  apply (integrable_norm_rpow_iff h4.aestronglyMeasurable (by norm_num) (by simp)).mp
  simpa only [e6, Real.rpow_natCast] using hI6

run_cmd recordBoundary "ACTUAL_REPRESENTATIVE_SUPPORT_AND_L4_L12_INTERPOLATION_END"


private abbrev Graph (p p' r r' : ENNReal)
    [Fact (1 ≤ p)] [Fact (1 ≤ p')] [Fact (1 ≤ r)] [Fact (1 ≤ r')]
    [ENNReal.HolderConjugate p p'] [ENNReal.HolderConjugate r r'] :=
  ↥(FourCoordinateWeakSobolevGraph.originalFourCoordinateWeakSobolevGraph p p' r r')

private structure OriginalSolvers (p₂' p₃' r₄' r₁₂' : ENNReal)
    [Fact (1 ≤ (3 : ENNReal))] [Fact (1 ≤ (4 : ENNReal))]
    [Fact (1 ≤ (6 : ENNReal))] [Fact (1 ≤ (12 : ENNReal))]
    [Fact (1 ≤ p₂')] [Fact (1 ≤ p₃')] [Fact (1 ≤ r₄')] [Fact (1 ≤ r₁₂')]
    [ENNReal.HolderConjugate 2 p₂'] [ENNReal.HolderConjugate 3 p₃']
    [ENNReal.HolderConjugate 4 r₄'] [ENNReal.HolderConjugate 12 r₁₂'] where
  solveTwo : Field 2 →L[ℝ] Graph 2 p₂' 4 r₄'
  solveThree : Field 3 →L[ℝ] Graph 3 p₃' 12 r₁₂'
  gradientThree : Field 3 →L[ℝ] Jet 3
  gradientSix : Field 6 →L[ℝ] Jet 6
  jetThree (g : Field 3) : (WithLp.ofLp (solveThree g).1).2 = gradientThree g
  rightThree (g : Field 3) (a : Fin 4) :
    coulombReadout (gradientThree g) a =ᵐ[μ₀] fun x : E4 => g a x
  agreeThreeSix (g : Fin 4 → E4 → ℝ)
      (h₂ : ∀ a : Fin 4, MemLp (g a) 2 μ₀) (h₃ : ∀ a : Fin 4, MemLp (g a) 3 μ₀)
      (h₆ : ∀ a : Fin 4, MemLp (g a) 6 μ₀) (j i : Fin 4) :
    (fun x : E4 => gradientThree (fun a => (h₃ a).toLp (g a)) j i x) =ᵐ[μ₀]
      fun x : E4 => gradientSix (fun a => (h₆ a).toLp (g a)) j i x
  commonPotential (K : Set E4) (hK : IsCompact K) (g : Fin 4 → E4 → ℝ)
      (hSupp : ∀ a : Fin 4, g a =ᵐ[μ₀.restrict Kᶜ] (0 : E4 → ℝ))
      (h₂ : ∀ a : Fin 4, MemLp (g a) 2 μ₀) (h₃ : ∀ a : Fin 4, MemLp (g a) 3 μ₀) (i : Fin 4) :
    (fun x : E4 => (WithLp.ofLp (solveTwo (fun a => (h₂ a).toLp (g a))).1).1 i x) =ᵐ[μ₀]
      fun x : E4 => (WithLp.ofLp (solveThree (fun a => (h₃ a).toLp (g a))).1).1 i x

private theorem original_solvers_available (p₂' p₃' r₄' r₁₂' : ENNReal)
    [Fact (1 ≤ (3 : ENNReal))] [Fact (1 ≤ (4 : ENNReal))]
    [Fact (1 ≤ (6 : ENNReal))] [Fact (1 ≤ (12 : ENNReal))]
    [Fact (1 ≤ p₂')] [Fact (1 ≤ p₃')] [Fact (1 ≤ r₄')] [Fact (1 ≤ r₁₂')]
    [ENNReal.HolderConjugate 2 p₂'] [ENNReal.HolderConjugate 3 p₃']
    [ENNReal.HolderConjugate 4 r₄'] [ENNReal.HolderConjugate 12 r₁₂'] :
    Nonempty (OriginalSolvers p₂' p₃' r₄' r₁₂') := by
  obtain ⟨_, _, Q₂, Q₃, _, G₃, G₆,
    _, _, _, _, _, _, _, _, _, _, _, _, hWeak₃, hGrad₂₃, hGrad₂₆, hCommonQ,
    T₂, T₃, hT₂, hT₃, _, _⟩ :=
    FourCoordinateCoulombIntoWeakSobolevGraph.original_common_coulomb_into_weak_sobolev_graph
      p₂' p₃' r₄' r₁₂'
  have hValue₂ (g : Field 2) : (WithLp.ofLp (T₂ g).1).1 = Q₂ g :=
    congrArg (fun z : WithLp 1 (Field 4 × Jet 2) => (WithLp.ofLp z).1) (hT₂ g)
  have hValue₃ (g : Field 3) : (WithLp.ofLp (T₃ g).1).1 = Q₃ g :=
    congrArg (fun z : WithLp 1 (Field 12 × Jet 3) => (WithLp.ofLp z).1) (hT₃ g)
  have hJet₃ (g : Field 3) : (WithLp.ofLp (T₃ g).1).2 = G₃ g :=
    congrArg (fun z : WithLp 1 (Field 12 × Jet 3) => (WithLp.ofLp z).2) (hT₃ g)
  refine ⟨⟨T₂, T₃, G₃, G₆, hJet₃, (fun g a => (hWeak₃ g).2 a), ?_, ?_⟩⟩
  · intro g h₂ h₃ h₆ j i
    exact (hGrad₂₃ g h₂ h₃ j i).symm.trans (hGrad₂₆ g h₂ h₆ j i)
  · intro K hK g hSupp h₂ h₃ i
    rw [hValue₂, hValue₃]
    exact hCommonQ K hK g hSupp h₂ h₃ i

private theorem original_graph_coulomb_injective (p p' r r' : ENNReal)
    [Fact (1 ≤ p)] [Fact (1 ≤ p')] [Fact (1 ≤ r)] [Fact (1 ≤ r')]
    [ENNReal.HolderConjugate p p'] [ENNReal.HolderConjugate r r']
    (s : ℝ) (hs : 1 < s) (hr : ENNReal.ofReal s = r)
    (u v : Graph p p' r r')
    (h : ∀ a : Fin 4,
      coulombReadout (WithLp.ofLp u.1).2 a =ᵐ[μ₀] coulombReadout (WithLp.ofLp v.1).2 a) :
    u = v := by
  subst r
  exact
    (FourCoordinateWeakSobolevCoulombInjectivity.original_weak_sobolev_coulomb_green_and_injective
      p p' s r' hs).2 u v h

private theorem graph_six_of_agreeing_readouts (p₃' r₁₂' p₆' : ENNReal)
    [Fact (1 ≤ (3 : ENNReal))] [Fact (1 ≤ (6 : ENNReal))] [Fact (1 ≤ (12 : ENNReal))]
    [Fact (1 ≤ p₃')] [Fact (1 ≤ r₁₂')] [Fact (1 ≤ p₆')]
    [ENNReal.HolderConjugate 3 p₃'] [ENNReal.HolderConjugate 12 r₁₂']
    [ENNReal.HolderConjugate 6 p₆']
    (u : Graph 3 p₃' 12 r₁₂') (v : Field 6) (w : Jet 6)
    (hv : ∀ i : Fin 4, (fun x : E4 => (WithLp.ofLp u.1).1 i x) =ᵐ[μ₀] (fun x : E4 => v i x))
    (hw : ∀ j i : Fin 4, (fun x : E4 => (WithLp.ofLp u.1).2 j i x) =ᵐ[μ₀] (fun x : E4 => w j i x)) :
    ∃ u₆ : Graph 6 p₆' 6 p₆', u₆.1 = WithLp.toLp 1 (v, w) := by
  let z := WithLp.toLp 1 (v, w)
  have hOld :=
    (FourCoordinateWeakSobolevGraph.originalFourCoordinateWeakSobolevGraph_value
      3 p₃' 12 r₁₂' u.1).mp u.2
  have hGraph : z ∈ FourCoordinateWeakSobolevGraph.originalFourCoordinateWeakSobolevGraph 6 p₆' 6 p₆' := by
    apply (FourCoordinateWeakSobolevGraph.originalFourCoordinateWeakSobolevGraph_value
      6 p₆' 6 p₆' z).mpr
    intro i j φ hφ hφc
    obtain ⟨hOldJet, hOldValue, hOldIntegral⟩ := hOld i j φ hφ hφc
    have hj : (fun x : E4 => (WithLp.ofLp u.1).2 j i x * φ x) =ᵐ[μ₀]
        (fun x : E4 => w j i x * φ x) := (hw j i).mono fun x hx => congrArg (· * φ x) hx
    have hi : (fun x : E4 => (WithLp.ofLp u.1).1 i x * fderiv ℝ φ x (basis j)) =ᵐ[μ₀]
        (fun x : E4 => v i x * fderiv ℝ φ x (basis j)) :=
      (hv i).mono fun x hx => congrArg (· * fderiv ℝ φ x (basis j)) hx
    refine ⟨hOldJet.congr hj, hOldValue.congr hi, ?_⟩
    exact (integral_congr_ae hj).symm.trans <|
      hOldIntegral.trans (congrArg Neg.neg (integral_congr_ae hi))
  exact ⟨⟨z, hGraph⟩, rfl⟩

run_cmd recordBoundary "ACTUAL_ORIGINAL_SOLVERS_INJECTIVITY_AND_GRAPH_SIX_TESTS_END"


private def colorwiseCLM {F H : Type}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup H] [NormedSpace ℝ H]
    (m : ℕ) (L : F →L[ℝ] H) : (Fin m → F) →L[ℝ] (Fin m → H) :=
  ContinuousLinearMap.pi fun c => L.comp (ContinuousLinearMap.proj (R := ℝ) c)

private theorem affine_contraction_of_bound {U V : Type}
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (G : V →L[ℝ] U) (P : U →L[ℝ] V) (f : V)
    (C B : ℝ) (hC : ‖G‖ ≤ C) (hB : ‖P‖ ≤ B) (hSmall : C * B < 1) :
    ContractingWith (‖G‖₊ * ‖P‖₊) (fun w => G (f + P w)) := by
  have hProduct : ‖G‖ * ‖P‖ < 1 :=
    (mul_le_mul hC hB (norm_nonneg P) ((norm_nonneg G).trans hC)).trans_lt hSmall
  have hProductNN : ‖G‖₊ * ‖P‖₊ < 1 := by exact_mod_cast hProduct
  refine ⟨hProductNN, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  change ‖G (f + P x) - G (f + P y)‖ ≤
    (↑(‖G‖₊ * ‖P‖₊) : ℝ) * ‖x - y‖
  have hSub : (f + P x) - (f + P y) = P (x - y) := by
    rw [P.map_sub]
    abel
  rw [← G.map_sub, hSub]
  calc
    ‖G (P (x - y))‖ ≤ ‖G‖ * ‖P (x - y)‖ := G.le_opNorm _
    _ ≤ ‖G‖ * (‖P‖ * ‖x - y‖) :=
      mul_le_mul_of_nonneg_left (P.le_opNorm _) (norm_nonneg _)
    _ = _ := by simp only [NNReal.coe_mul, coe_nnnorm, mul_assoc]

private abbrev FieldMem {m : ℕ} {q : ENNReal} (g : ColorField m q) (p : ENNReal) : Prop :=
  ∀ c a, MemLp (fun x : E4 => g c a x) p μ₀

private theorem compact_gradient_fixed_points {m : ℕ}
    [Fact (1 ≤ (3 : ENNReal))] [Fact (1 ≤ (6 : ENNReal))]
    {K : Set E4} (hK : IsCompact K)
    (G₃ : ColorField m 3 →L[ℝ] ColorJet m 3) (G₆ : ColorField m 6 →L[ℝ] ColorJet m 6)
    (P₃ : ColorJet m 3 →L[ℝ] ColorField m 3) (P₆ : ColorJet m 6 →L[ℝ] ColorField m 6)
    (f₃ : ColorField m 3) (f₆ : ColorField m 6)
    (c₃ : ContractingWith (‖G₃‖₊ * ‖P₃‖₊) (fun w => G₃ (f₃ + P₃ w)))
    (c₆ : ContractingWith (‖G₆‖₊ * ‖P₆‖₊) (fun w => G₆ (f₆ + P₆ w)))
    (hForcing : FieldAgree f₃ f₆) (hSuppForcing : FieldSupported K f₆)
    (hSuppP₆ : ∀ w, FieldSupported K (P₆ w))
    (hPerturb : ∀ w₃ w₆, JetAgree w₃ w₆ → FieldAgree (P₃ w₃) (P₆ w₆))
    (hG : ∀ (g : ColorField m 6) (_h₂ : FieldMem g 2) (h₃ : FieldMem g 3),
      JetAgree (G₃ (liftedField g h₃)) (G₆ g))
    (w₃ : ColorJet m 3) (hFixed₃ : w₃ = G₃ (f₃ + P₃ w₃)) :
    ∃ (g : ColorField m 6) (w₆ : ColorJet m 6)
        (_ : FieldSupported K g) (_ : FieldMem g 2) (h₃ : FieldMem g 3),
      g = f₆ + P₆ w₆ ∧ liftedField g h₃ = f₃ + P₃ w₃ ∧ JetAgree w₃ w₆ := by
  let F₆ : ColorJet m 6 → ColorJet m 6 := fun w => G₆ (f₆ + P₆ w)
  let w₆ := ContractingWith.fixedPoint F₆ c₆
  have hFixSix : F₆ w₆ = w₆ := c₆.fixedPoint_isFixedPt
  let g : ColorField m 6 := f₆ + P₆ w₆
  have hSupp : FieldSupported K g := field_supported_add hSuppForcing (hSuppP₆ w₆)
  have h₂ : FieldMem g 2 := fun c a =>
    compact_memLp_of_le hK (by norm_num) (Lp.memLp (g c a)) (hSupp c a)
  have h₃ : FieldMem g 3 := fun c a =>
    compact_memLp_of_le hK (by norm_num) (Lp.memLp (g c a)) (hSupp c a)
  let g₃ : ColorField m 3 := liftedField g h₃
  let w₃' : ColorJet m 3 := G₃ g₃
  have hAgree₃₆ : JetAgree w₃' w₆ := by
    have hFixSix' : G₆ g = w₆ := hFixSix
    have h := hG g h₂ h₃
    rw [hFixSix'] at h
    exact h
  have hSourceAgreement : FieldAgree (f₃ + P₃ w₃') g :=
    field_agree_add hForcing (hPerturb w₃' w₆ hAgree₃₆)
  have hSource : g₃ = f₃ + P₃ w₃' :=
    field_agree_eq fun c a => ((liftedField_agree g h₃) c a).trans (hSourceAgreement c a).symm
  have hFixedAlternative : w₃' = G₃ (f₃ + P₃ w₃') := congrArg G₃ hSource
  have hSame : w₃' = w₃ := c₃.fixedPoint_unique' hFixedAlternative.symm hFixed₃.symm
  refine ⟨g, w₆, hSupp, h₂, h₃, rfl, ?_, ?_⟩
  · exact hSource.trans (congrArg (fun w => f₃ + P₃ w) hSame)
  · exact hSame ▸ hAgree₃₆

run_cmd recordBoundary "ACTUAL_COMPACT_AFFINE_GRADIENT_FIXED_POINTS_END"

set_option linter.unusedVariables false in
theorem original_weak_coulomb_improves_from_three_to_six :
    let μ : Measure E4 := volume;
      let S := fun (ξ : Fin 4 → ℝ) =>
        (!![-ξ 0, -ξ 1, -ξ 2, -ξ 3;
           -ξ 1,  ξ 0, -ξ 3,  ξ 2;
           -ξ 2,  ξ 3,  ξ 0, -ξ 1;
           -ξ 3, -ξ 2,  ξ 1,  ξ 0] : Matrix (Fin 4) (Fin 4) ℝ);
      let A := fun k : Fin 4 => S (Pi.single k (1 : ℝ));
      let D := fun (w : E4 → ℝ) (l : Fin 4) (x : E4) => fderiv ℝ w x (basis l);
      ∀ (p₂' p₃' r₄' r₁₂' p₆' : ENNReal)
        [Fact (1 ≤ (3 : ENNReal))] [Fact (1 ≤ (4 : ENNReal))]
        [Fact (1 ≤ (6 : ENNReal))] [Fact (1 ≤ (12 : ENNReal))]
        [Fact (1 ≤ p₂')] [Fact (1 ≤ p₃')] [Fact (1 ≤ r₄')] [Fact (1 ≤ r₁₂')] [Fact (1 ≤ p₆')]
        [ENNReal.HolderConjugate 2 p₂'] [ENNReal.HolderConjugate 3 p₃']
        [ENNReal.HolderConjugate 4 r₄'] [ENNReal.HolderConjugate 12 r₁₂']
        [ENNReal.HolderConjugate 6 p₆'] [ENNReal.HolderTriple ⊤ 3 3] [ENNReal.HolderTriple ⊤ 6 6],
        let X₃ := FourCoordinateWeakSobolevGraph.originalFourCoordinateWeakSobolevGraph 3 p₃' 12 r₁₂';
        let X₆ := FourCoordinateWeakSobolevGraph.originalFourCoordinateWeakSobolevGraph 6 p₆' 6 p₆';
        ∀ (m : ℕ),
          let U₃ := Fin m → X₃;
          let U₆ := Fin m → X₆;
          let V₃ := Fin m → Fin 4 → Lp ℝ 3 μ;
          let V₆ := Fin m → Fin 4 → Lp ℝ 6 μ;
          let J₃ := fun (u : U₃) (c : Fin m) => (WithLp.ofLp (u c).1).2;
          let J₆ := fun (u : U₆) (c : Fin m) => (WithLp.ofLp (u c).1).2;
          let L₃ := fun (u : U₃) (c : Fin m) (a : Fin 4) (x : E4) =>
            ∑ j : Fin 4, ∑ i : Fin 4, A j a i * J₃ u c j i x;
          let L₆ := fun (u : U₆) (c : Fin m) (a : Fin 4) (x : E4) =>
            ∑ j : Fin 4, ∑ i : Fin 4, A j a i * J₆ u c j i x;
          ∃ C₃ C₆ : ℝ, 0 < C₃ ∧ 0 < C₆ ∧
          ∀ (K : Set E4), IsCompact K →
          ∀ (E : Fin m → Fin 4 → Fin m → Fin 4 → Fin 4 → Lp ℝ ⊤ μ) (M_E : ℝ), 0 ≤ M_E →
            (∀ c a d j i, ‖E c a d j i‖ ≤ M_E) →
            (∀ c a d j i, (fun x : E4 => E c a d j i x) =ᵐ[μ.restrict Kᶜ] (0 : E4 → ℝ)) →
            C₃ * ((m : ℝ) * (16 * M_E)) < 1 → C₆ * ((m : ℝ) * (16 * M_E)) < 1 →
            let PE₃ := fun (u : U₃) (c : Fin m) (a : Fin 4) (x : E4) =>
              ∑ d : Fin m, ∑ j : Fin 4, ∑ i : Fin 4, E c a d j i x * J₃ u d j i x;
            let PE₆ := fun (u : U₆) (c : Fin m) (a : Fin 4) (x : E4) =>
              ∑ d : Fin m, ∑ j : Fin 4, ∑ i : Fin 4, E c a d j i x * J₆ u d j i x;
            ∀ (f₃ : V₃) (f₆ : V₆),
              (∀ c a, (fun x : E4 => f₃ c a x) =ᵐ[μ] (fun x : E4 => f₆ c a x)) →
              (∀ c a, (fun x : E4 => f₆ c a x) =ᵐ[μ.restrict Kᶜ] (0 : E4 → ℝ)) →
              ∀ (u₃ : U₃),
                (∀ c a, L₃ u₃ c a =ᵐ[μ] (fun x : E4 => f₃ c a x + PE₃ u₃ c a x)) →
                ∃ u₆ : U₆,
                  (∀ c i, (fun x : E4 => (WithLp.ofLp (u₃ c).1).1 i x) =ᵐ[μ]
                    (fun x : E4 => (WithLp.ofLp (u₆ c).1).1 i x)) ∧
                  (∀ c j i, (fun x : E4 => J₃ u₃ c j i x) =ᵐ[μ]
                    (fun x : E4 => J₆ u₆ c j i x)) ∧
                  (∀ c i, MemLp (fun x : E4 => (WithLp.ofLp (u₆ c).1).1 i x) 4 μ) ∧
                  (∀ c a, L₆ u₆ c a =ᵐ[μ] (fun x : E4 => f₆ c a x + PE₆ u₆ c a x)) := by
  intro μ S A D p₂' p₃' r₄' r₁₂' p₆' h3 h4 h6 h12 hp₂' hp₃' hr₄' hr₁₂' hp₆'
    hpp₂ hpp₃ hrr₄ hrr₁₂ hpp₆ hHolder₃ hHolder₆ X₃ X₆ m U₃ U₆ V₃ V₆ J₃ J₆ L₃ L₆
  obtain ⟨solvers⟩ := original_solvers_available p₂' p₃' r₄' r₁₂'
  let G₃ : ColorField m 3 →L[ℝ] ColorJet m 3 := colorwiseCLM m solvers.gradientThree
  let G₆ : ColorField m 6 →L[ℝ] ColorJet m 6 := colorwiseCLM m solvers.gradientSix
  let C₃ : ℝ := 1 + ‖G₃‖
  let C₆ : ℝ := 1 + ‖G₆‖
  have hC₃ : 0 < C₃ := by dsimp [C₃]; positivity
  have hC₆ : 0 < C₆ := by dsimp [C₆]; positivity
  have hG₃Norm : ‖G₃‖ ≤ C₃ := le_add_of_nonneg_left zero_le_one
  have hG₆Norm : ‖G₆‖ ≤ C₆ := le_add_of_nonneg_left zero_le_one
  refine ⟨C₃, C₆, hC₃, hC₆, ?_⟩
  intro K hK E M_E hM hE hESupp hSmall₃ hSmall₆ PE₃ PE₆ f₃ f₆ hForcing hForcingSupp u₃ hOriginal
  obtain ⟨P₃, hP₃Norm, hP₃⟩ :=
    FourCoordinateCoulombGradientPerturbation.original_finite_color_coulomb_gradient_perturbation
      3 m K hK E M_E hM hE hESupp
  obtain ⟨P₆, hP₆Norm, hP₆⟩ :=
    FourCoordinateCoulombGradientPerturbation.original_finite_color_coulomb_gradient_perturbation
      6 m K hK E M_E hM hE hESupp
  let cap := (m : ℝ) * (16 * M_E)
  have c₃ : ContractingWith (‖G₃‖₊ * ‖P₃‖₊) (fun w => G₃ (f₃ + P₃ w)) :=
    affine_contraction_of_bound G₃ P₃ f₃ C₃ cap hG₃Norm hP₃Norm hSmall₃
  have c₆ : ContractingWith (‖G₆‖₊ * ‖P₆‖₊) (fun w => G₆ (f₆ + P₆ w)) :=
    affine_contraction_of_bound G₆ P₆ f₆ C₆ cap hG₆Norm hP₆Norm hSmall₆
  have hP₆Supported (w : ColorJet m 6) : FieldSupported K (P₆ w) :=
    fun c a => (hP₆ w c a).2
  have hPAgree (w : ColorJet m 3) (v : ColorJet m 6) (h : JetAgree w v) :
      FieldAgree (P₃ w) (P₆ v) := by
    intro c a
    exact (hP₃ w c a).1.trans
      ((perturbation_readout_congr E h c a).trans (hP₆ v c a).1.symm)
  let w₃ : ColorJet m 3 := J₃ u₃
  let rhs₃ : ColorField m 3 := f₃ + P₃ w₃
  have hRhs (c : Fin m) (a : Fin 4) :
      coulombReadout (w₃ c) a =ᵐ[μ₀] fun x : E4 => rhs₃ c a x := by
    have hSum : (fun x : E4 => rhs₃ c a x) =ᵐ[μ₀]
        fun x : E4 => f₃ c a x + perturbationReadout E w₃ c a x := by
      refine (Lp.coeFn_add (f₃ c a) (P₃ w₃ c a)).trans ?_
      filter_upwards [(hP₃ w₃ c a).1] with x hx
      change f₃ c a x + P₃ w₃ c a x = f₃ c a x + perturbationReadout E w₃ c a x
      exact congrArg (f₃ c a x + ·) hx
    exact (hOriginal c a).trans hSum.symm
  have hOriginalSolve (c : Fin m) : u₃ c = solvers.solveThree (rhs₃ c) := by
    apply original_graph_coulomb_injective 3 p₃' 12 r₁₂' 12 (by norm_num) (by norm_num)
    intro a
    have h := solvers.rightThree (rhs₃ c) a
    rw [← solvers.jetThree (rhs₃ c)] at h
    exact (hRhs c a).trans h.symm
  have hFixed₃ : w₃ = G₃ rhs₃ := by
    funext c
    change (WithLp.ofLp (u₃ c).1).2 = solvers.gradientThree (rhs₃ c)
    rw [hOriginalSolve c]
    exact solvers.jetThree (rhs₃ c)
  have hGradientCommon (g : ColorField m 6) (h₂ : FieldMem g 2) (h₃ : FieldMem g 3) :
      JetAgree (G₃ (liftedField g h₃)) (G₆ g) := by
    intro c j i
    have h₆ (a : Fin 4) : MemLp (fun x : E4 => g c a x) 6 μ₀ := Lp.memLp (g c a)
    have hLift₆ : (fun a : Fin 4 => (h₆ a).toLp (fun x : E4 => g c a x)) = g c := by
      funext a
      exact Lp.ext (h₆ a).coeFn_toLp
    have h := solvers.agreeThreeSix (fun a x => g c a x) (h₂ c) (h₃ c) h₆ j i
    rw [hLift₆] at h
    exact h
  obtain ⟨g, w₆, hgSupp, hg₂, hg₃, _, hLowSource, hJets⟩ :=
    compact_gradient_fixed_points hK G₃ G₆ P₃ P₆ f₃ f₆ c₃ c₆
      hForcing hForcingSupp hP₆Supported hPAgree hGradientCommon w₃ hFixed₃
  let v₄ (c : Fin m) (i : Fin 4) : Scalar 4 :=
    (WithLp.ofLp (solvers.solveTwo (liftedField g hg₂ c)).1).1 i
  have hSourceSolve (c : Fin m) : solvers.solveThree (liftedField g hg₃ c) = u₃ c := by
    rw [hLowSource]
    exact (hOriginalSolve c).symm
  have hValueFour (c : Fin m) (i : Fin 4) :
      (fun x : E4 => v₄ c i x) =ᵐ[μ₀] fun x : E4 => (WithLp.ofLp (u₃ c).1).1 i x := by
    have h := solvers.commonPotential K hK (fun a x => g c a x) (hgSupp c) (hg₂ c) (hg₃ c) i
    change (fun x : E4 => v₄ c i x) =ᵐ[μ₀]
      (fun x : E4 => (WithLp.ofLp (solvers.solveThree (liftedField g hg₃ c)).1).1 i x) at h
    rwa [hSourceSolve c] at h
  have hMemFour (c : Fin m) (i : Fin 4) :
      MemLp (fun x : E4 => (WithLp.ofLp (u₃ c).1).1 i x) 4 μ₀ :=
    (memLp_congr_ae (hValueFour c i)).mp (Lp.memLp (v₄ c i))
  have hMemSix (c : Fin m) (i : Fin 4) :
      MemLp (fun x : E4 => (WithLp.ofLp (u₃ c).1).1 i x) 6 μ₀ :=
    memLp_six_from_four_twelve (hMemFour c i) (Lp.memLp ((WithLp.ofLp (u₃ c).1).1 i))
  let v₆ (c : Fin m) (i : Fin 4) : Scalar 6 :=
    (hMemSix c i).toLp (fun x : E4 => (WithLp.ofLp (u₃ c).1).1 i x)
  have hValues (c : Fin m) (i : Fin 4) :
      (fun x : E4 => (WithLp.ofLp (u₃ c).1).1 i x) =ᵐ[μ₀] fun x : E4 => v₆ c i x :=
    (hMemSix c i).coeFn_toLp.symm
  have hRepack (c : Fin m) : ∃ u : X₆, u.1 = WithLp.toLp 1 (v₆ c, w₆ c) :=
    graph_six_of_agreeing_readouts p₃' r₁₂' p₆' (u₃ c) (v₆ c) (w₆ c) (hValues c) (hJets c)
  choose u₆ hu₆ using hRepack
  have hSixValue (c : Fin m) : (WithLp.ofLp (u₆ c).1).1 = v₆ c :=
    congrArg (fun z : WithLp 1 (Field 6 × Jet 6) => (WithLp.ofLp z).1) (hu₆ c)
  have hSixJet (c : Fin m) : J₆ u₆ c = w₆ c :=
    congrArg (fun z : WithLp 1 (Field 6 × Jet 6) => (WithLp.ofLp z).2) (hu₆ c)
  have hFinalValues (c : Fin m) (i : Fin 4) :
      (fun x : E4 => (WithLp.ofLp (u₃ c).1).1 i x) =ᵐ[μ₀]
        fun x : E4 => (WithLp.ofLp (u₆ c).1).1 i x := by
    rw [hSixValue c]
    exact hValues c i
  have hFinalJets : JetAgree w₃ (J₆ u₆) := by
    intro c j i
    rw [hSixJet c]
    exact hJets c j i
  refine ⟨u₆, hFinalValues, hFinalJets, ?_, ?_⟩
  · intro c i
    exact (memLp_congr_ae (hFinalValues c i)).mp (hMemFour c i)
  · intro c a
    change coulombReadout (J₆ u₆ c) a =ᵐ[μ₀]
      (fun x : E4 => f₆ c a x + perturbationReadout E (J₆ u₆) c a x)
    have hLeft := coulomb_readout_congr hFinalJets c a
    have hRight : (fun x : E4 => f₃ c a x + perturbationReadout E w₃ c a x) =ᵐ[μ₀]
        (fun x : E4 => f₆ c a x + perturbationReadout E (J₆ u₆) c a x) := by
      filter_upwards [hForcing c a, perturbation_readout_congr E hFinalJets c a] with x hf hp
      rw [hf, hp]
    exact hLeft.symm.trans ((hOriginal c a).trans hRight)

run_cmd recordBoundary "EXACT_ORIGINAL_GRADIENT_IMPROVEMENT_AND_WHOLE_PHYSICAL_READOUT_END"

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.FourCoordinateOriginalWeakCoulombGradientImprovement

set_option linter.ambiguousOpen false
set_option linter.unusedVariables false
