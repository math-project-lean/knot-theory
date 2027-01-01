import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC11ActualRectangularPrimitive
import TauCeti.Analysis.Calculus.ParametricIntegral
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set MeasureTheory
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC11
open External.E01
variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
def rectI (R : ℝ) (f : X × ℝ → E) (x : X) := I R (fun t => f (x,t))
def rectH (R : ℝ) (f : X × ℝ → E) (p : X × ℝ) := H R (fun t => f (p.1,t)) p.2
theorem affine_interval (a b : ℝ) (f : ℝ → E) :
    (∫ t in a..b, f t) = (b-a) • ∫ t in Icc (0:ℝ) 1, f ((b-a)*t+a) := by
  have h := intervalIntegral.smul_integral_comp_mul_add (a:=0) (b:=1) f (b-a) a
  rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),←integral_Icc_eq_integral_Ioc] at h
  simpa using h.symm
theorem variable_interval_smooth (a b : X → ℝ) (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (f : X × ℝ → E) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun x => ∫ t in a x..b x, f (x,t)) := by
  simp_rw [affine_interval]
  apply (hb.sub ha).smul
  apply contDiff_integral_Icc_of_contDiff ⊤
  change ContDiff ℝ ∞ (fun z : X × ℝ => f (z.1, (b z.1 - a z.1)*z.2 + a z.1))
  exact hf.comp (contDiff_fst.prodMk ((((hb.comp contDiff_fst).sub (ha.comp contDiff_fst)).mul contDiff_snd).add (ha.comp contDiff_fst)))
theorem rectI_smooth (R : ℝ) (f : X × ℝ → E) (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (rectI R f) :=
  variable_interval_smooth _ _ contDiff_const contDiff_const f hf
theorem rectH_smooth (R : ℝ) (f : X × ℝ → E) (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (rectH R f) := by
  unfold rectH H
  apply ContDiff.sub
  · apply variable_interval_smooth _ _ contDiff_const contDiff_snd (fun z : (X × ℝ) × ℝ => f (z.1.1,z.2))
    exact hf.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)
  · exact (cumulativeMass_smooth.comp contDiff_snd).smul ((rectI_smooth R f hf).comp contDiff_fst)
#print axioms rectI_smooth
#print axioms rectH_smooth
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC11
