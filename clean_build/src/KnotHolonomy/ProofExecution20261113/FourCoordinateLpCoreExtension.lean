import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.MeasureTheory.Function.LpSpace.Basic

noncomputable section

open KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open MeasureTheory Set
open scoped Topology MeasureTheory ContDiff ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

namespace KnotHolonomy.ProofExecution20261113.FourCoordinateLpCoreExtension

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B354:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_420fd19e0aca_B354_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B354" then
    IO.FS.withFile "B354_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"


private abbrev μ : Measure E4 := volume
private abbrev LpReal (q : ℝ≥0∞) := Lp ℝ q μ
private abbrev L2Real := LpReal 2

private def intersectionCore (q r : ℝ≥0∞) : Submodule ℝ (LpReal q) where
  carrier := {u | MemLp (fun x : E4 => u x) r μ}
  zero_mem' := MemLp.ae_eq (Lp.coeFn_zero ℝ q μ).symm MemLp.zero
  add_mem' := by
    intro a b ha hb
    change MemLp (fun x : E4 => a x) r μ at ha
    change MemLp (fun x : E4 => b x) r μ at hb
    exact MemLp.ae_eq (Lp.coeFn_add a b).symm (ha.add hb)
  smul_mem' := by
    intro c a ha
    change MemLp (fun x : E4 => a x) r μ at ha
    exact MemLp.ae_eq (Lp.coeFn_smul c a).symm (ha.const_smul c)

private def changeValue {q r : ℝ≥0∞} (a : intersectionCore q r) : LpReal r :=
  (show MemLp (fun x : E4 => a.val x) r μ from a.property).toLp (fun x : E4 => a.val x)

private theorem changeValue_ae {q r : ℝ≥0∞} (a : intersectionCore q r) :
    (fun x : E4 => changeValue a x) =ᵐ[μ] fun x : E4 => a.val x :=
  MemLp.coeFn_toLp _

private def changeExponent (q r : ℝ≥0∞) : intersectionCore q r →ₗ[ℝ] LpReal r where
  toFun := changeValue
  map_add' a b := by
    apply Lp.ext
    filter_upwards [changeValue_ae (a + b), changeValue_ae a, changeValue_ae b,
      Lp.coeFn_add a.val b.val, Lp.coeFn_add (changeValue a) (changeValue b)]
      with x hSum ha hb hSource hTarget
    change changeValue (a + b) x = (a.val + b.val) x at hSum
    change changeValue a x = a.val x at ha
    change changeValue b x = b.val x at hb
    change (a.val + b.val) x = a.val x + b.val x at hSource
    change (changeValue a + changeValue b) x = changeValue a x + changeValue b x at hTarget
    change changeValue (a + b) x = (changeValue a + changeValue b) x
    rw [hSum, hSource, hTarget, ha, hb]
  map_smul' c a := by
    apply Lp.ext
    filter_upwards [changeValue_ae (c • a), changeValue_ae a,
      Lp.coeFn_smul c a.val, Lp.coeFn_smul c (changeValue a)]
      with x hSmul ha hSource hTarget
    change changeValue (c • a) x = (c • a.val) x at hSmul
    change changeValue a x = a.val x at ha
    change (c • a.val) x = c • a.val x at hSource
    change (c • changeValue a) x = c • changeValue a x at hTarget
    change changeValue (c • a) x = (c • changeValue a) x
    rw [hSmul, hSource, hTarget, ha]

private theorem changeExponent_ae {q r : ℝ≥0∞} (a : intersectionCore q r) :
    (fun x : E4 => changeExponent q r a x) =ᵐ[μ] fun x : E4 => a.val x :=
  changeValue_ae a

private theorem changeExponent_memLp {q r : ℝ≥0∞} (a : intersectionCore q r) :
    MemLp (fun x : E4 => changeExponent q r a x) q μ :=
  MemLp.ae_eq (changeExponent_ae a).symm (Lp.memLp a.val)

run_cmd recordBoundary "ACTUAL_LINEAR_CHANGE_OF_EXPONENT_REPRESENTATIVES_END"


private abbrev CoreBound (q : ℝ≥0∞) (K : ℝ) (T : L2Real →L[ℝ] L2Real) : Prop :=
  ∀ u : L2Real, MemLp (fun x : E4 => u x) q μ →
    MemLp (fun x : E4 => T u x) q μ ∧
      eLpNorm (fun x : E4 => T u x) q μ ≤ ENNReal.ofReal K * eLpNorm (fun x : E4 => u x) q μ

private def imageInIntersection {q : ℝ≥0∞} {K : ℝ}
    (T : L2Real →L[ℝ] L2Real) (hT : CoreBound q K T) :
    intersectionCore q 2 →ₗ[ℝ] intersectionCore 2 q :=
  LinearMap.codRestrict (intersectionCore 2 q) (T.toLinearMap.comp (changeExponent q 2))
    (fun a => (hT (changeExponent q 2 a) (changeExponent_memLp a)).1)

private def coreLinear {q : ℝ≥0∞} {K : ℝ}
    (T : L2Real →L[ℝ] L2Real) (hT : CoreBound q K T) :
    intersectionCore q 2 →ₗ[ℝ] LpReal q :=
  (changeExponent 2 q).comp (imageInIntersection T hT)

private theorem coreLinear_ae {q : ℝ≥0∞} {K : ℝ}
    (T : L2Real →L[ℝ] L2Real) (hT : CoreBound q K T) (a : intersectionCore q 2) :
    (fun x : E4 => coreLinear T hT a x) =ᵐ[μ] fun x : E4 => T (changeExponent q 2 a) x :=
  changeExponent_ae (imageInIntersection T hT a)

section NormedLp

variable {q : ℝ≥0∞} [Fact (1 ≤ q)]

private theorem coreLinear_le {K : ℝ} (hK : 0 ≤ K)
    (T : L2Real →L[ℝ] L2Real) (hT : CoreBound q K T) (a : intersectionCore q 2) :
    ‖coreLinear T hT a‖ ≤ K * ‖a‖ := by
  have hBound :
      eLpNorm (fun x : E4 => coreLinear T hT a x) q μ ≤
        ENNReal.ofReal K * eLpNorm (fun x : E4 => a.val x) q μ := by
    calc
      _ = eLpNorm (fun x : E4 => T (changeExponent q 2 a) x) q μ :=
        eLpNorm_congr_ae (coreLinear_ae T hT a)
      _ ≤ ENNReal.ofReal K * eLpNorm (fun x : E4 => changeExponent q 2 a x) q μ :=
        (hT (changeExponent q 2 a) (changeExponent_memLp a)).2
      _ = _ := congrArg (fun t => ENNReal.ofReal K * t) (eLpNorm_congr_ae (changeExponent_ae a))
  have hFinite : ENNReal.ofReal K * eLpNorm (fun x : E4 => a.val x) q μ ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top a.val)
  calc
    _ = (eLpNorm (fun x : E4 => coreLinear T hT a x) q μ).toReal := Lp.norm_def _
    _ ≤ (ENNReal.ofReal K * eLpNorm (fun x : E4 => a.val x) q μ).toReal :=
      ENNReal.toReal_mono hFinite hBound
    _ = K * ‖a‖ := by
      change _ = K * ‖a.val‖
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hK, Lp.norm_def]

private def coreContinuous {K : ℝ} (hK : 0 ≤ K)
    (T : L2Real →L[ℝ] L2Real) (hT : CoreBound q K T) :
    intersectionCore q 2 →L[ℝ] LpReal q :=
  (coreLinear T hT).mkContinuous K (coreLinear_le hK T hT)

private theorem coreContinuous_norm {K : ℝ} (hK : 0 ≤ K)
    (T : L2Real →L[ℝ] L2Real) (hT : CoreBound q K T) :
    ‖coreContinuous hK T hT‖ ≤ K :=
  ContinuousLinearMap.opNorm_le_bound _ hK (coreLinear_le hK T hT)

run_cmd recordBoundary "EXACT_E_LP_NORM_TO_CORE_OPERATOR_BOUND_END"

private theorem inclusion_dense (hq : q ≠ ⊤) :
    DenseRange ((intersectionCore q 2).subtypeL : intersectionCore q 2 → LpReal q) := by
  change Dense (Set.range ((intersectionCore q 2).subtypeL : intersectionCore q 2 → LpReal q))
  refine (Lp.dense_hasCompactSupport_contDiff (μ := μ) (p := q) hq).mono ?_
  rintro a ⟨g, hAE, hCompact, hSmooth⟩
  have hg : MemLp g 2 μ := hSmooth.continuous.memLp_of_hasCompactSupport hCompact
  exact ⟨⟨a, MemLp.ae_eq hAE.symm hg⟩, rfl⟩

private theorem inclusion_isometry :
    Isometry ((intersectionCore q 2).subtypeL : intersectionCore q 2 → LpReal q) :=
  isometry_subtype_coe

private theorem extend_from_core {K : ℝ} (hq : q ≠ ⊤) (hK : 0 ≤ K)
    (T : L2Real →L[ℝ] L2Real) (hT : CoreBound q K T) :
    ∃ S : LpReal q →L[ℝ] LpReal q, ‖S‖ ≤ K ∧
      ∀ (u : L2Real) (hu : MemLp (fun x : E4 => u x) q μ),
        (fun x : E4 => S (hu.toLp (fun y : E4 => u y)) x) =ᵐ[μ] fun x : E4 => T u x := by
  let m := coreContinuous hK T hT
  let S := m.extend (intersectionCore q 2).subtypeL
  have hNorm : ‖S‖ ≤ ‖m‖ := by
    have h := m.opNorm_extend_le (N := (1 : NNReal)) (inclusion_dense hq)
      (fun a => by change ‖a‖ ≤ (1 : ℝ) * ‖a‖; rw [one_mul])
    simpa only [NNReal.coe_one, one_mul] using h
  refine ⟨S, hNorm.trans (coreContinuous_norm hK T hT), ?_⟩
  intro u hu
  let a : intersectionCore q 2 :=
    ⟨hu.toLp (fun y : E4 => u y), MemLp.ae_eq hu.coeFn_toLp.symm (Lp.memLp u)⟩
  have hRecover : changeExponent q 2 a = u :=
    Lp.ext ((changeExponent_ae a).trans hu.coeFn_toLp)
  have hAction : S (hu.toLp (fun y : E4 => u y)) = coreLinear T hT a :=
    m.extend_eq (inclusion_dense hq) inclusion_isometry.isUniformInducing a
  rw [hAction]
  simpa only [hRecover] using coreLinear_ae T hT a

end NormedLp

run_cmd recordBoundary "ACTUAL_DENSE_EXTENSION_AND_ORIGINAL_AE_ACTION_END"

theorem original_lp_intersection_core_continuous_extension :
    let μ : Measure E4 := volume;
      let H := Lp ℝ 2 μ;
      ∀ (p : ℝ) (hp : 1 < p),
        let q := ENNReal.ofReal p;
        letI : Fact (1 ≤ q) := ⟨by simpa only [ENNReal.ofReal_one] using (ENNReal.ofReal_le_ofReal hp.le)⟩;
        let F := Lp ℝ q μ;
        ∀ (K : ℝ), 0 ≤ K → ∀ T : H →L[ℝ] H,
          (∀ u : H, MemLp (fun x : E4 => u x) q μ →
            MemLp (fun x : E4 => T u x) q μ ∧
            eLpNorm (fun x : E4 => T u x) q μ ≤
              ENNReal.ofReal K * eLpNorm (fun x : E4 => u x) q μ) →
          ∃ (S : F →L[ℝ] F), ‖S‖ ≤ K ∧
            ∀ (u : H) (hu : MemLp (fun x : E4 => u x) q μ),
              (fun x : E4 => (S (hu.toLp (fun y : E4 => u y))) x) =ᵐ[μ] fun x : E4 => T u x := by
  intro μ H p hp q F K hK T hT
  let qFact : Fact (1 ≤ q) := ⟨by simpa only [ENNReal.ofReal_one] using
    (ENNReal.ofReal_le_ofReal hp.le)⟩
  exact extend_from_core (q := q) ENNReal.ofReal_ne_top hK T hT

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.FourCoordinateLpCoreExtension
