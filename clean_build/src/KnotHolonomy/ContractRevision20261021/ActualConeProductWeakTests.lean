import KnotHolonomy.ContractRevision20261020.NativeConeHessianMaximalGraph
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
The SAME maximal graph pair is tested against a time-dependent member
of the original compact smooth cone core.  V and BV below are exactly the
original nativeCompactCoreValueMap and nativeCompactCoreHessianMap.
The time derivative is the derivative of that SAME Hilbert-valued V.

This proves the time integration-by-parts unit needed for the actual
product-end weak equation.  The test qualifications concern V and the
compact time cutoff only; they are not added to Raw or Task0306.Input.
In particular there is no H1 assumption on u, no zero source/scalar row,
no new operator, and no choice of a second physical witness.

The actual J_sigma/Q_sigma readout, product-measure Fubini, and the
construction of these test qualifications from an arbitrary physical
four-dimensional compact test remain separate obligations.  This file
does not yet identify a four-dimensional distribution or a closed graph.
SOURCE ONLY until exact native source and whole-owner audit pass.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Manifold MeasureTheory Bundle
open scoped Topology Manifold ContDiff InnerProductSpace LinearPMap Matrix Matrix.Norms.Elementwise

namespace KnotHolonomy.ContractRevision20261021.ActualConeProductWeakTests
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development
open SphereIntegration GaugeGeometry ManifoldConnections SingularAnalysis
open SU2HilbertTrace FixedCone
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.ContractRevision20261020.NativeFredholm

variable (K : Representative) {nu : ℝ} (hnu : 0 < nu) (z₀ : Circle)
  (A : TangentMatrixForm (𝓡 3) (M := Complement K))
  (hA : ∀ p v, A p v ∈ su2)
  (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ,Matrix2) ∞
    (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))

/-- The original core identity is available for each SAME time slice.
No time regularity, coordinate representative, or scalar projection is
needed for this statement. -/
theorem actualMaximalGraph_timeTest_slice
    (u w : H K nu)
    (huw : (u,w) ∈ (nativeClosedConeHessian K hnu z₀ A hA hreg)†.graph)
    (v : ℝ → nativeCompactSmoothCore K nu z₀) (t : ℝ) :
    inner ℝ u (nativeCompactCoreHessianMap K hnu z₀ A hA hreg (v t)) =
      inner ℝ w (nativeCompactCoreValueMap K hnu z₀ (v t)) :=
  (nativeClosedConeHessian_adjoint_graph_iff_core K hnu z₀ A hA hreg u w).mp huw (v t)

/-- Time integration by parts for the SAME actual native maximal pair.
The displayed sign may later be specialized to either actual end sign.
Neither the sign nor the nonzero source w is silently removed.

Only the actual value curve is required to have the displayed continuous
time derivative.  Continuity of BV is unnecessary: the maximal graph
identity makes its pairing with u the continuous pairing with the SAME w.
All scalar integrability used in the proof follows from the compact time
cutoff and these test qualifications. -/
theorem actualMaximalGraph_product_timeTest
    (u w : H K nu)
    (huw : (u,w) ∈ (nativeClosedConeHessian K hnu z₀ A hA hreg)†.graph)
    (v : ℝ → nativeCompactSmoothCore K nu z₀)
    (vTime : ℝ → H K nu)
    (hv : ∀ t, HasDerivAt
      (fun s => nativeCompactCoreValueMap K hnu z₀ (v s)) (vTime t) t)
    (hvTime : Continuous vTime)
    (chi chiTime : ℝ → ℝ)
    (hchi : ∀ t, HasDerivAt chi (chiTime t) t)
    (hchiTime : Continuous chiTime)
    (hchiCompact : HasCompactSupport chi)
    (sigma : ℝ) :
    (∫ t : ℝ, inner ℝ (chi t • u)
      (-vTime t + sigma • nativeCompactCoreHessianMap K hnu z₀ A hA hreg (v t))) =
      ∫ t : ℝ, inner ℝ
        (chiTime t • u + (sigma * chi t) • w)
        (nativeCompactCoreValueMap K hnu z₀ (v t)) := by
  let V : ℝ → H K nu := fun t => nativeCompactCoreValueMap K hnu z₀ (v t)
  let q : ℝ → ℝ := fun t => inner ℝ u (V t)
  let qTime : ℝ → ℝ := fun t => inner ℝ u (vTime t)
  let r : ℝ → ℝ := fun t => inner ℝ w (V t)
  have hV : Continuous V := continuous_iff_continuousAt.mpr
    (fun t => (hv t).continuousAt)
  have hc : Continuous chi := continuous_iff_continuousAt.mpr
    (fun t => (hchi t).continuousAt)
  have hq : Continuous q := continuous_const.inner hV
  have hqt : Continuous qTime := continuous_const.inner hvTime
  have hr : Continuous r := continuous_const.inner hV
  have hqDeriv (t : ℝ) : HasDerivAt q (qTime t) t := by
    simpa only [q,qTime,inner_zero_left,add_zero] using
      (hasDerivAt_const t u).inner ℝ (hv t)
  have hchiTimeCompact : HasCompactSupport chiTime := by
    have he : deriv chi = chiTime := funext (fun t => (hchi t).deriv)
    exact he ▸ hchiCompact.deriv
  have hiTime : Integrable (fun t => chi t * qTime t) :=
    (hc.mul hqt).integrable_of_hasCompactSupport hchiCompact.mul_right
  have hiDeriv : Integrable (fun t => chiTime t * q t) :=
    (hchiTime.mul hq).integrable_of_hasCompactSupport hchiTimeCompact.mul_right
  have hiValue : Integrable (fun t => chi t * q t) :=
    (hc.mul hq).integrable_of_hasCompactSupport hchiCompact.mul_right
  have hiSource : Integrable (fun t => sigma * (chi t * r t)) :=
    ((hc.mul hr).integrable_of_hasCompactSupport hchiCompact.mul_right).const_mul sigma
  have hparts : (∫ t : ℝ, chi t * qTime t) =
      -(∫ t : ℝ, chiTime t * q t) :=
    integral_mul_deriv_eq_deriv_mul_of_integrable
      (fun t _ => hchi t) (fun t _ => hqDeriv t) hiTime hiDeriv hiValue
  have hslice (t : ℝ) :
      inner ℝ u (nativeCompactCoreHessianMap K hnu z₀ A hA hreg (v t)) = r t :=
    actualMaximalGraph_timeTest_slice K hnu z₀ A hA hreg u w huw v t
  calc
    _ = ∫ t : ℝ, -(chi t * qTime t) + sigma * (chi t * r t) := by
      apply integral_congr_ae
      filter_upwards [] with t
      simp only [inner_add_right,inner_neg_right,real_inner_smul_left,
        real_inner_smul_right,hslice t,qTime]
      all_goals ring
    _ = -(∫ t : ℝ, chi t * qTime t) +
        ∫ t : ℝ, sigma * (chi t * r t) := by
      exact (integral_add hiTime.neg hiSource).trans
        (congrArg (fun v : ℝ => v + ∫ t : ℝ, sigma * (chi t * r t))
          (integral_neg (fun t : ℝ => chi t * qTime t)))
    _ = (∫ t : ℝ, chiTime t * q t) +
        ∫ t : ℝ, sigma * (chi t * r t) := by rw [hparts,neg_neg]
    _ = ∫ t : ℝ, chiTime t * q t + sigma * (chi t * r t) :=
      (integral_add hiDeriv hiSource).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [] with t
      simp only [inner_add_left,real_inner_smul_left,q,r,V]
      all_goals ring

#print axioms actualMaximalGraph_timeTest_slice
#print axioms actualMaximalGraph_product_timeTest
end KnotHolonomy.ContractRevision20261021.ActualConeProductWeakTests
