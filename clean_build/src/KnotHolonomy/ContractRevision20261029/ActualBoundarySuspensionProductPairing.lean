import KnotHolonomy.ContractRevision20261029.ActualBoundarySuspensionWeakTime

/-! Exact product pairings of two SAME original boundary Hilbert values.
The full source is chiTime*u + sigma*chi*w, and its transpose counterpart
subtracts twice chiTime*u. Both fields have actual product L2 and both
pairings are absolutely L1 before separating the integrals. The genuine
compact time derivative cancels by integration by parts, without any
spatial regularity or domain-equality assumption. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter MeasureTheory Manifold Bundle
open scoped Topology ContDiff Manifold InnerProductSpace LinearPMap Matrix.Norms.Elementwise

namespace KnotHolonomy.ContractRevision20261029.ActualBoundarySuspensionProductPairing
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development
open SphereIntegration GaugeGeometry ManifoldConnections SingularAnalysis
open SU2HilbertTrace SU2OneForm FixedCone
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev
open KnotHolonomy.ContractRevision20261021.ActualConeProductSourceL2
open KnotHolonomy.ContractRevision20261021.ActualProductEndMeasure
open KnotHolonomy.ContractRevision20261021.ActualProductEndCoordinateChart
open ActualConeWeakProductIntegral ActualMaximalEndTailWeak ActualEndSuspensionL2

theorem actualTimeCutoff_selfDerivative_integral_zero
    (chi chiTime : ℝ → ℝ) (hchi : ∀ t, HasDerivAt chi (chiTime t) t)
    (hchiTime : Continuous chiTime) (hc : HasCompactSupport chi) :
    Integrable (fun t => chi t * chiTime t) ∧ (∫ t, chi t * chiTime t) = 0 := by
  have hcont : Continuous chi := continuous_iff_continuousAt.mpr (fun t => (hchi t).continuousAt)
  have hcd : Integrable (chi * chiTime) := (hcont.mul hchiTime).integrable_of_hasCompactSupport hc.mul_right
  have hdc : Integrable (chiTime * chi) := (hchiTime.mul hcont).integrable_of_hasCompactSupport hc.mul_left
  have hcc : Integrable (chi * chi) := (hcont.mul hcont).integrable_of_hasCompactSupport hc.mul_right
  have hh := integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun t _ => hchi t) (fun t _ => hchi t) hcd hdc hcc
  have he : (fun t => chiTime t * chi t) = (fun t => chi t * chiTime t) :=
    funext (fun t => mul_comm _ _)
  rw [he] at hh
  exact ⟨hcd,by linarith⟩

variable (K : Representative) {nu : ℝ} (hnu : 0 < nu)

include hnu in
theorem actualConeProductField_inner_integral
    (u v : H K nu) (chi rho : ℝ → ℝ)
    (hchi : MemLp chi 2 (volume : Measure ℝ)) (hrho : MemLp rho 2 (volume : Measure ℝ)) :
    Integrable (fun p => inner ℝ (actualConeProductField K u chi p) (actualConeProductField K v rho p))
      ((patchedConeMeasure K nu).prod (volume : Measure ℝ)) ∧
    (∫ p, inner ℝ (actualConeProductField K u chi p) (actualConeProductField K v rho p)
      ∂(patchedConeMeasure K nu).prod (volume : Measure ℝ)) =
      inner ℝ u v * ∫ t, chi t * rho t := by
  letI := patchedConeMeasure_isFinite K hnu
  refine ⟨actualMemLp_two_inner_integrable _ (actualConeProductField_memLp K hnu u chi hchi)
    (actualConeProductField_memLp K hnu v rho hrho),?_⟩
  have he (p : Complement K × ℝ) :
      inner ℝ (actualConeProductField K u chi p) (actualConeProductField K v rho p) =
        inner ℝ (u p.1) (v p.1) * (chi p.2 * rho p.2) := by
    simp only [actualConeProductField,real_inner_smul_left,real_inner_smul_right]
    ring
  simp_rw [he]
  exact integral_prod_mul (μ := patchedConeMeasure K nu) (ν := (volume : Measure ℝ))
    (fun x => inner ℝ (u x) (v x)) (fun t => chi t * rho t)

def actualConeProductTransposeSource
    (u w : H K nu) (chi chiTime : ℝ → ℝ) (sigma : ℝ) (p : Complement K × ℝ) : RealForm :=
  actualConeProductSource K u w chi chiTime sigma p - (2 : ℝ) • actualConeProductField K u chiTime p

theorem actualConeProductTransposeSource_eq
    (u w : H K nu) (chi chiTime : ℝ → ℝ) (sigma : ℝ) (p : Complement K × ℝ) :
    actualConeProductTransposeSource K u w chi chiTime sigma p =
      -(chiTime p.2 • u p.1) + (sigma * chi p.2) • w p.1 := by
  simp only [actualConeProductTransposeSource,actualConeProductSource,actualConeProductField,two_smul]
  abel

include hnu in
theorem actualConeProductTransposeSource_memLp
    (u w : H K nu) (chi chiTime : ℝ → ℝ)
    (hchi : ∀ t, HasDerivAt chi (chiTime t) t) (hchiTime : Continuous chiTime)
    (hc : HasCompactSupport chi) (sigma : ℝ) :
    MemLp (actualConeProductTransposeSource K u w chi chiTime sigma) 2
      ((patchedConeMeasure K nu).prod (volume : Measure ℝ)) := by
  have hcTime : HasCompactSupport chiTime := by
    have he : deriv chi = chiTime := funext (fun t => (hchi t).deriv)
    exact he ▸ hc.deriv
  exact (actualConeProductSource_memLp K hnu u w chi chiTime hchi hchiTime hc sigma).sub
    ((actualConeProductField_compact_memLp K hnu u chiTime hchiTime hcTime).const_smul (2 : ℝ))

include hnu in
theorem actualConeProductSource_suspension_pairing
    (u w v : H K nu) (chi chiTime : ℝ → ℝ)
    (hchi : ∀ t, HasDerivAt chi (chiTime t) t) (hchiTime : Continuous chiTime)
    (hc : HasCompactSupport chi) (sigma : ℝ) :
    Integrable (fun p => inner ℝ (actualConeProductSource K u w chi chiTime sigma p)
      (actualConeProductField K v chi p)) ((patchedConeMeasure K nu).prod (volume : Measure ℝ)) ∧
    (∫ p, inner ℝ (actualConeProductSource K u w chi chiTime sigma p) (actualConeProductField K v chi p)
      ∂(patchedConeMeasure K nu).prod (volume : Measure ℝ)) =
      sigma * (∫ t, chi t ^ 2) * inner ℝ w v := by
  have hcont : Continuous chi := continuous_iff_continuousAt.mpr (fun t => (hchi t).continuousAt)
  have hcTime : HasCompactSupport chiTime := by
    have he : deriv chi = chiTime := funext (fun t => (hchi t).deriv)
    exact he ▸ hc.deriv
  have hmchi : MemLp chi 2 (volume : Measure ℝ) := hcont.memLp_of_hasCompactSupport hc
  have hmtime : MemLp chiTime 2 (volume : Measure ℝ) := hchiTime.memLp_of_hasCompactSupport hcTime
  have h1 := actualConeProductField_inner_integral K hnu u v chiTime chi hmtime hmchi
  have h2 := actualConeProductField_inner_integral K hnu w v chi chi hmchi hmchi
  have hz : (∫ t, chiTime t * chi t) = 0 := by
    simpa only [mul_comm] using (actualTimeCutoff_selfDerivative_integral_zero chi chiTime hchi hchiTime hc).2
  refine ⟨actualMemLp_two_inner_integrable _
    (actualConeProductSource_memLp K hnu u w chi chiTime hchi hchiTime hc sigma)
    (actualConeProductField_memLp K hnu v chi hmchi),?_⟩
  have he (p : Complement K × ℝ) :
      inner ℝ (actualConeProductSource K u w chi chiTime sigma p) (actualConeProductField K v chi p) =
        inner ℝ (actualConeProductField K u chiTime p) (actualConeProductField K v chi p) +
          sigma * inner ℝ (actualConeProductField K w chi p) (actualConeProductField K v chi p) := by
    simp only [actualConeProductSource,actualConeProductField,inner_add_left,
      real_inner_smul_left,real_inner_smul_right]
    ring
  simp_rw [he]
  rw [integral_add h1.1 (h2.1.const_mul sigma),integral_const_mul,h1.2,h2.2,hz,mul_zero,zero_add]
  simp only [← pow_two]
  ring

include hnu in
theorem actualConeProductTransposeSource_suspension_pairing
    (u v y : H K nu) (chi chiTime : ℝ → ℝ)
    (hchi : ∀ t, HasDerivAt chi (chiTime t) t) (hchiTime : Continuous chiTime)
    (hc : HasCompactSupport chi) (sigma : ℝ) :
    Integrable (fun p => inner ℝ (actualConeProductField K u chi p)
      (actualConeProductTransposeSource K v y chi chiTime sigma p))
      ((patchedConeMeasure K nu).prod (volume : Measure ℝ)) ∧
    (∫ p, inner ℝ (actualConeProductField K u chi p)
      (actualConeProductTransposeSource K v y chi chiTime sigma p)
      ∂(patchedConeMeasure K nu).prod (volume : Measure ℝ)) =
      sigma * (∫ t, chi t ^ 2) * inner ℝ u y := by
  have hcont : Continuous chi := continuous_iff_continuousAt.mpr (fun t => (hchi t).continuousAt)
  have hcTime : HasCompactSupport chiTime := by
    have he : deriv chi = chiTime := funext (fun t => (hchi t).deriv)
    exact he ▸ hc.deriv
  have hmchi : MemLp chi 2 (volume : Measure ℝ) := hcont.memLp_of_hasCompactSupport hc
  have hmtime : MemLp chiTime 2 (volume : Measure ℝ) := hchiTime.memLp_of_hasCompactSupport hcTime
  have hsource := actualConeProductSource_suspension_pairing K hnu v y u chi chiTime hchi hchiTime hc sigma
  have htime := actualConeProductField_inner_integral K hnu u v chi chiTime hmchi hmtime
  have hsource' : Integrable (fun p => inner ℝ (actualConeProductField K u chi p)
      (actualConeProductSource K v y chi chiTime sigma p))
      ((patchedConeMeasure K nu).prod (volume : Measure ℝ)) := by
    simpa only [real_inner_comm] using hsource.1
  have hsourceEq : (∫ p, inner ℝ (actualConeProductField K u chi p)
      (actualConeProductSource K v y chi chiTime sigma p)
      ∂(patchedConeMeasure K nu).prod (volume : Measure ℝ)) =
        sigma * (∫ t, chi t ^ 2) * inner ℝ u y := by
    simpa only [real_inner_comm] using hsource.2
  refine ⟨actualMemLp_two_inner_integrable _ (actualConeProductField_memLp K hnu u chi hmchi)
    (actualConeProductTransposeSource_memLp K hnu v y chi chiTime hchi hchiTime hc sigma),?_⟩
  simp only [actualConeProductTransposeSource,inner_sub_right,real_inner_smul_right]
  rw [integral_sub hsource' (htime.1.const_mul (2 : ℝ)),integral_const_mul,hsourceEq,htime.2,
    (actualTimeCutoff_selfDerivative_integral_zero chi chiTime hchi hchiTime hc).2,
    mul_zero,mul_zero,sub_zero]

#print axioms actualTimeCutoff_selfDerivative_integral_zero
#print axioms actualConeProductField_inner_integral
#print axioms actualConeProductTransposeSource_memLp
#print axioms actualConeProductSource_suspension_pairing
#print axioms actualConeProductTransposeSource_suspension_pairing
end KnotHolonomy.ContractRevision20261029.ActualBoundarySuspensionProductPairing
end
