import KnotHolonomy.ContractRevision20261020.NativeConeHessianLinearGraph
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.MeasureTheory.Integral.Prod

/-!
SOURCE ONLY. The SAME original cone-Hilbert elements u and w give genuine
product L2 fields after multiplication by a compact time cutoff. In
particular chi' u + sigma chi w is the entire nonzero source of the
maximal-pair time-test identity; no derivative or H1 condition on u is
assumed. The representative below is exactly that displayed field.

This is the zeroth-order product-measure admission step. The actual
four-dimensional end map, J_sigma/Q_sigma, NEW Borel tensor coefficients,
all physical compact tests, full weak rows and completed graph equality
remain separate obligations. No product space is substituted for the
public E21 source or target, and no new Raw/Input hypothesis is introduced.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set Function MeasureTheory
open scoped Topology Manifold InnerProductSpace ENNReal

namespace KnotHolonomy.ContractRevision20261021.ActualConeProductSourceL2
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development
open SphereIntegration SingularAnalysis SU2HilbertTrace SU2OneForm FixedCone

variable (K : Representative) {nu : ℝ} (hnu : 0 < nu)

/-- The literal suspension of the SAME representative u in the retained
fixed-cone Hilbert space. It uses the original spatial measure and time. -/
def actualConeProductField (u : H K nu) (chi : ℝ → ℝ)
    (p : Complement K × ℝ) : RealForm := chi p.2 • u p.1

include hnu in
/-- Both product factors are independently AE measurable. Square
integrability follows from the actual product of their square energies. -/
theorem actualConeProductField_memLp
    (u : H K nu) (chi : ℝ → ℝ) (hchi : MemLp chi 2 (volume : Measure ℝ)) :
    MemLp (actualConeProductField K u chi) 2
      ((patchedConeMeasure K nu).prod (volume : Measure ℝ)) := by
  letI := patchedConeMeasure_isFinite K hnu
  have hu : MemLp (fun x => u x) 2 (patchedConeMeasure K nu) := Lp.memLp u
  have hm : AEStronglyMeasurable (actualConeProductField K u chi)
      ((patchedConeMeasure K nu).prod (volume : Measure ℝ)) :=
    hchi.aestronglyMeasurable.comp_snd.smul hu.aestronglyMeasurable.comp_fst
  have hu2 := (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).mp hu
  have hc2 := (memLp_two_iff_integrable_sq_norm hchi.aestronglyMeasurable).mp hchi
  apply (memLp_two_iff_integrable_sq_norm hm).mpr
  have he : (fun p : Complement K × ℝ => ‖actualConeProductField K u chi p‖^2) =
      (fun p : Complement K × ℝ => ‖u p.1‖^2 * ‖chi p.2‖^2) := by
    funext p
    simp only [actualConeProductField, norm_smul, mul_pow]
    exact mul_comm _ _
  rw [he]
  exact hu2.mul_prod hc2

include hnu in
/-- The squared norm separates with no replacement of u or its measure.
The preceding admission theorem supplies actual integrability whenever
the time cutoff is L2. This identity alone is not used as a measurability
argument. -/
theorem actualConeProductField_square_integral
    (u : H K nu) (chi : ℝ → ℝ) :
    (∫ p : Complement K × ℝ, ‖actualConeProductField K u chi p‖^2
      ∂((patchedConeMeasure K nu).prod (volume : Measure ℝ))) =
      (∫ x, ‖u x‖^2 ∂patchedConeMeasure K nu) *
        ∫ t : ℝ, ‖chi t‖^2 := by
  letI := patchedConeMeasure_isFinite K hnu
  simp_rw [actualConeProductField, norm_smul, mul_pow,
    mul_comm (‖chi _‖^2) (‖u _‖^2)]
  exact integral_prod_mul (fun x => ‖u x‖ ^ 2) (fun t : ℝ => ‖chi t‖ ^ 2)

include hnu in
theorem actualConeProductField_compact_memLp
    (u : H K nu) (chi : ℝ → ℝ) (hchi : Continuous chi)
    (hcchi : HasCompactSupport chi) :
    MemLp (actualConeProductField K u chi) 2
      ((patchedConeMeasure K nu).prod (volume : Measure ℝ)) :=
  actualConeProductField_memLp K hnu u chi (hchi.memLp_of_hasCompactSupport hcchi)

/-- The SAME pair and the SAME cutoff provide the full source, including
the scalar component of w. No projection of w is made. -/
def actualConeProductSource (u w : H K nu) (chi chiTime : ℝ → ℝ)
    (sigma : ℝ) (p : Complement K × ℝ) : RealForm :=
  chiTime p.2 • u p.1 + (sigma * chi p.2) • w p.1

include hnu in
/-- The test derivative is compact because it is the derivative of the
SAME compact cutoff. The unknown u is never differentiated. -/
theorem actualConeProductSource_memLp
    (u w : H K nu) (chi chiTime : ℝ → ℝ)
    (hchi : ∀ t, HasDerivAt chi (chiTime t) t)
    (hchiTime : Continuous chiTime) (hcchi : HasCompactSupport chi)
    (sigma : ℝ) :
    MemLp (actualConeProductSource K u w chi chiTime sigma) 2
      ((patchedConeMeasure K nu).prod (volume : Measure ℝ)) := by
  have hcont : Continuous chi := continuous_iff_continuousAt.mpr
    (fun t => (hchi t).continuousAt)
  have hcTime : HasCompactSupport chiTime := by
    have he : deriv chi = chiTime := funext (fun t => (hchi t).deriv)
    exact he ▸ hcchi.deriv
  have hu := actualConeProductField_compact_memLp K hnu u chiTime hchiTime hcTime
  have hw := (actualConeProductField_compact_memLp K hnu w chi hcont hcchi).const_smul sigma
  have he : actualConeProductSource K u w chi chiTime sigma =
      actualConeProductField K u chiTime + sigma • actualConeProductField K w chi := by
    funext p
    simp only [actualConeProductSource, actualConeProductField, Pi.add_apply,
      Pi.smul_apply, smul_smul]
  rw [he]
  exact hu.add hw

/-- The resulting literal L2 class. This auxiliary product class is not
asserted to be the public four-dimensional Sobolev carrier. -/
def actualConeProductSourceLp
    (u w : H K nu) (chi chiTime : ℝ → ℝ)
    (hchi : ∀ t, HasDerivAt chi (chiTime t) t)
    (hchiTime : Continuous chiTime) (hcchi : HasCompactSupport chi)
    (sigma : ℝ) :
    Lp RealForm 2 ((patchedConeMeasure K nu).prod (volume : Measure ℝ)) :=
  (actualConeProductSource_memLp K hnu u w chi chiTime hchi hchiTime hcchi sigma).toLp
    (actualConeProductSource K u w chi chiTime sigma)

/-- The L2 constructor retains the SAME entire displayed source. -/
theorem actualConeProductSourceLp_ae
    (u w : H K nu) (chi chiTime : ℝ → ℝ)
    (hchi : ∀ t, HasDerivAt chi (chiTime t) t)
    (hchiTime : Continuous chiTime) (hcchi : HasCompactSupport chi)
    (sigma : ℝ) :
    (actualConeProductSourceLp K hnu u w chi chiTime hchi hchiTime hcchi sigma :
      Complement K × ℝ → RealForm) =ᵐ[(patchedConeMeasure K nu).prod (volume : Measure ℝ)]
      actualConeProductSource K u w chi chiTime sigma :=
  (actualConeProductSource_memLp K hnu u w chi chiTime hchi hchiTime hcchi sigma).coeFn_toLp

#print axioms actualConeProductField_memLp
#print axioms actualConeProductField_square_integral
#print axioms actualConeProductField_compact_memLp
#print axioms actualConeProductSource_memLp
#print axioms actualConeProductSourceLp_ae
end KnotHolonomy.ContractRevision20261021.ActualConeProductSourceL2
