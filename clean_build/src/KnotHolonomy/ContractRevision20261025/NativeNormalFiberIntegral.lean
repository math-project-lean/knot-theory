import Mathlib.Analysis.SpecialFunctions.PolarCoord
import KnotHolonomy.ContractRevision20261025.NativeNormalCurvatureTensor
noncomputable section
set_option autoImplicit false
open Set Function Filter MeasureTheory
open scoped Topology ContDiff ENNReal
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
namespace KnotHolonomy.ContractRevision20261025.NativeNormalFiberIntegral

/-- Polar integration in the literal original normal plane with its actual
Euclidean volume, transferred by the genuine complex-plane linear isometry. -/
theorem normal_closedBall_integral_polar (R : ℝ) (f : ℝ → ℝ) :
    (∫ z in Metric.closedBall (0 : Model 2) R, f ‖z‖) =
      (∫ r in Ioc (0 : ℝ) R, r * f r) * (2 * Real.pi) := by
  let e := Complex.orthonormalBasisOneI.repr
  let F : Model 2 → ℝ := (Metric.closedBall (0 : Model 2) R).indicator (fun z => f ‖z‖)
  have he : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
  have hv := e.measurePreserving.integral_comp he F
  have hp := Complex.integral_comp_polarCoord_symm (fun z : ℂ => F (e z))
  rw [polarCoord_target] at hp
  have hs : MeasurableSet {p : ℝ × ℝ | p.1 ≤ R} :=
    (isClosed_le continuous_fst continuous_const).measurableSet
  have heq : (∫ p in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
        p.1 • F (e (Complex.polarCoord.symm p))) =
      ∫ p in Ioc (0 : ℝ) R ×ˢ Ioo (-Real.pi) Real.pi, p.1 * f p.1 := by
    calc
      _ = ∫ p in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
          {q : ℝ × ℝ | q.1 ≤ R}.indicator (fun q => q.1 * f q.1) p := by
        apply setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
        intro p hp
        have hn : ‖e (Complex.polarCoord.symm p)‖ = p.1 := by
          rw [e.norm_map,Complex.norm_polarCoord_symm,abs_of_pos hp.1]
        have hm : e (Complex.polarCoord.symm p) ∈ Metric.closedBall (0 : Model 2) R ↔ p.1 ≤ R := by
          rw [Metric.mem_closedBall,dist_zero_right,hn]
        change p.1 * (Metric.closedBall (0 : Model 2) R).indicator
          (fun z => f ‖z‖) (e (Complex.polarCoord.symm p)) = _
        by_cases hr : p.1 ≤ R
        · rw [indicator_of_mem (hm.mpr hr),
            indicator_of_mem (show p ∈ {q : ℝ × ℝ | q.1 ≤ R} from hr),hn]
        · rw [indicator_of_notMem (fun h => hr (hm.mp h)),
            indicator_of_notMem (show p ∉ {q : ℝ × ℝ | q.1 ≤ R} from hr),mul_zero]
      _ = _ := by
        have hset : {p : ℝ × ℝ | p.1 ≤ R} ∩ (Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi) =
            Ioc (0 : ℝ) R ×ˢ Ioo (-Real.pi) Real.pi := by
          ext p
          simp only [mem_inter_iff,mem_ofPred_eq,mem_prod,mem_Ioi,mem_Ioc,mem_Ioo]
          tauto
        rw [integral_indicator hs,Measure.restrict_restrict hs,hset]
  have hres : (∫ p in Ioc (0 : ℝ) R ×ˢ Ioo (-Real.pi) Real.pi, p.1 * f p.1) =
      (∫ r in Ioc (0 : ℝ) R, r * f r) * (2 * Real.pi) := by
    change (∫ p : ℝ × ℝ in Ioc (0 : ℝ) R ×ˢ Ioo (-Real.pi) Real.pi,
      p.1 * f p.1 ∂(volume : Measure ℝ).prod volume) = _
    rw [← Measure.prod_restrict]
    have hprod := integral_prod_mul (μ := volume.restrict (Ioc (0 : ℝ) R))
      (ν := volume.restrict (Ioo (-Real.pi) Real.pi)) (fun r => r * f r) (fun _ : ℝ => (1 : ℝ))
    simp only [mul_one] at hprod
    rw [hprod]
    congr 1
    have hpi : 0 ≤ Real.pi - -Real.pi := by linarith [Real.pi_pos]
    simp only [integral_const,Measure.real,Measure.restrict_apply_univ,
      Real.volume_Ioo,ENNReal.toReal_ofReal hpi,smul_eq_mul,mul_one]
    ring
  calc
    _ = ∫ z : Model 2, F z := (integral_indicator measurableSet_closedBall).symm
    _ = ∫ z : ℂ, F (e z) := hv.symm
    _ = _ := hp.symm.trans (heq.trans hres)

/-- The actual radial cutoff density has positive period one on a normal disk
whose radius reaches the same cutoff's zero value. -/
theorem normal_cutoff_integral (chi : ℝ → ℝ) (hc : ContDiff ℝ ∞ chi)
    (R : ℝ) (hR : 0 < R) (hzero : chi 0 = 1) (htail : chi R = 0) :
    (∫ z in Metric.closedBall (0 : Model 2) R,
      -(deriv chi ‖z‖) / (2 * Real.pi * ‖z‖)) = 1 := by
  rw [normal_closedBall_integral_polar R (fun r => -(deriv chi r) / (2 * Real.pi * r))]
  have he : (∫ r in Ioc (0 : ℝ) R, r * (-(deriv chi r) / (2 * Real.pi * r))) =
      -(2 * Real.pi)⁻¹ * ∫ r in Ioc (0 : ℝ) R, deriv chi r := by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro r hr
    field_simp [Real.pi_ne_zero,ne_of_gt hr.1]
  have hd : ContDiff ℝ ∞ (deriv chi) :=
    (hc.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hft := intervalIntegral.integral_deriv_eq_sub' chi rfl
    (fun x _ => (hc.differentiable (by simp)) x) hd.continuous.continuousOn
    (a := 0) (b := R)
  rw [he,← intervalIntegral.integral_of_le hR.le,hft,htail,hzero]
  field_simp [Real.pi_ne_zero]
  norm_num

/-- The same period on the literal unit disk, with the radius retained in the
actual radial pullback density. No replacement measure or boundary radius. -/
theorem unit_normal_cutoff_integral (chi : ℝ → ℝ) (hc : ContDiff ℝ ∞ chi)
    (R : ℝ) (hzero : chi 0 = 1) (htail : chi R = 0) :
    (∫ z in Metric.closedBall (0 : Model 2) 1,
      -(R * deriv chi (R * ‖z‖)) / (2 * Real.pi * ‖z‖)) = 1 := by
  let psi : ℝ → ℝ := fun t => chi (R * t)
  have hcpsi : ContDiff ℝ ∞ psi := hc.comp (contDiff_const.mul contDiff_id)
  have h0 : psi 0 = 1 := by change chi (R * 0) = 1; rw [mul_zero,hzero]
  have h1 : psi 1 = 0 := by change chi (R * 1) = 0; rw [mul_one,htail]
  have hd (t : ℝ) : deriv psi t = deriv chi (R * t) * R := by
    convert! ((hc.differentiable (by simp) (R * t)).hasDerivAt.comp t
      ((hasDerivAt_id t).const_mul R)).deriv using 1
    simp only [mul_one]
  have h := normal_cutoff_integral psi hcpsi 1 (by norm_num) h0 h1
  calc
    _ = ∫ z in Metric.closedBall (0 : Model 2) 1,
        -(deriv psi ‖z‖) / (2 * Real.pi * ‖z‖) := by
      apply integral_congr_ae
      exact ae_of_all _ (fun z => by dsimp only; rw [hd,mul_comm R])
    _ = 1 := h

theorem unit_normal_cutoff_integrable (chi : ℝ → ℝ) (hc : ContDiff ℝ ∞ chi)
    (R : ℝ) (hzero : chi 0 = 1) (htail : chi R = 0) :
    IntegrableOn (fun z : Model 2 => -(R * deriv chi (R * ‖z‖)) / (2 * Real.pi * ‖z‖))
      (Metric.closedBall (0 : Model 2) 1) := by
  by_contra hn
  have hz := integral_undef hn
  have hp := unit_normal_cutoff_integral chi hc R hzero htail
  exact one_ne_zero (hp.symm.trans hz)

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}

/-- The SAME cutoff from the original geometry supplies the actual integrable
unit-disk density and its positive period. Identifying this density with a
global ambient Thom form's literal normalDisk pullback remains separate. -/
theorem original_unit_normal_cutoff_integral (S : ASDSetup.Raw.{u} d nu omega)
    (hS : S.GeometryConditions) (r : ℝ) (htail : S.cutoff r = 0) :
    IntegrableOn (fun z : Model 2 => -(r * deriv S.cutoff (r * ‖z‖)) / (2 * Real.pi * ‖z‖))
      (Metric.closedBall (0 : Model 2) 1) ∧
    (∫ z in Metric.closedBall (0 : Model 2) 1,
      -(r * deriv S.cutoff (r * ‖z‖)) / (2 * Real.pi * ‖z‖)) = 1 := by
  obtain ⟨R,hR,hcut⟩ := hS.angular.2.2.1
  have hzero : S.cutoff 0 = 1 := hcut 0 le_rfl hR.le
  exact ⟨unit_normal_cutoff_integrable S.cutoff hS.angular.2.1 r hzero htail,
    unit_normal_cutoff_integral S.cutoff hS.angular.2.1 r hzero htail⟩

end KnotHolonomy.ContractRevision20261025.NativeNormalFiberIntegral
