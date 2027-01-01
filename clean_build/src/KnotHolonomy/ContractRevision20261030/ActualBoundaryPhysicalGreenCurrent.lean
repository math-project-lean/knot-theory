import KnotHolonomy.ContractRevision20261029.ActualBoundarySuspensionPhysicalPairing

/-! The common physical scalar expressions for the ordinary and normal
two-maximal Green callers.  The suspensions, end frame, coefficient signs,
full source, transpose source, and S.measure are the original ones. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter MeasureTheory
open scoped Topology ContDiff Manifold BigOperators Matrix InnerProductSpace

namespace KnotHolonomy.ContractRevision20261030.ActualBoundaryPhysicalGreenCurrent
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.SingularAnalysis SU2OneForm FixedCone SU2HilbertTrace
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev
open KnotHolonomy.ContractRevision20261020.NativeEndParameterGeometry
open KnotHolonomy.ContractRevision20261021.ActualProductEndParallelTime
open KnotHolonomy.ContractRevision20261029
open ActualSupportedEndSuspension ActualNormalFullSourcePairing ActualPhysicalTransposeJetMatrix
open ActualBoundarySuspensionPhysicalTime ActualBoundarySuspensionPhysicalPairing

/-- The finite transpose-row contraction, in the direction required by
both local callers.  It is purely the existing four-row scalar algebra. -/
theorem actualFiniteTransposeRows_pairing
    (c : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (A R : Fin 4 → AdjointModel) (D : Fin 4 → Fin 4 → AdjointModel)
    (hR : ∀ i, -(∑ r : Fin 4, ∑ d : Fin 4, c r i d • D d r) = R i) :
    -(∑ r : Fin 4, ∑ d : Fin 4, ∑ i : Fin 4, c r i d * inner ℝ (A i) (D d r)) =
      ∑ i : Fin 4, inner ℝ (A i) (R i) := by
  symm
  calc
    (∑ i : Fin 4, inner ℝ (A i) (R i)) =
        -(∑ i : Fin 4, ∑ r : Fin 4, ∑ d : Fin 4, c r i d * inner ℝ (A i) (D d r)) := by
      simp only [← hR, inner_neg_right, inner_sum, real_inner_smul_right,
        Finset.sum_neg_distrib]
    _ = _ := by
      congr 1
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro r _
      rw [Finset.sum_comm]

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega)
  (circle0 : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)

/-- The scalar derivative term produced by localizing the second
original suspension in the first original maximal equation. -/
def actualBoundaryPhysicalGreenCurrent
    (u v : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) (chi psi : ℝ → ℝ)
    (f : ASDGeometry.Complement S.completion → ℝ)
    (q : ASDGeometry.Complement S.completion) : ℝ := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  let A := actualSignedBoundarySuspension S (if side then 1 else -1) circle0 side anchor u chi
  let T := actualSignedBoundarySuspension S (if side then 1 else -1) circle0 side anchor v psi
  let e := fun i => actualParallelEndFrame S.completion nu circle0 side anchor i q
  exact ∑ r : Fin 4, ∑ d : Fin 4, ∑ i : Fin 4,
    actualPhysicalCoulombCoefficient (if side then 1 else -1) r i d *
      mvfderiv (𝓡 4) f q (e d) * inner ℝ (A q (fun _ => e i)) (T q (fun _ => e r))

/-- The two literal physical pairings whose equality gives symmetry of
the original boundary maximal graph after the compact time factor is cancelled. -/
def actualBoundaryPhysicalGreenDifference
    (u w v y : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ))
    (chi chiTime psi psiTime : ℝ → ℝ) (q : ASDGeometry.Complement S.completion) : ℝ :=
  actualBoundarySuspensionMetricPairing S circle0 side anchor v psi
      (actualPhysicalFullSourceEncoding S circle0 side anchor u w chi chiTime) q -
    actualBoundarySuspensionMetricPairing S circle0 side anchor u chi
      (actualPhysicalTransposeSourceEncoding S circle0 side anchor v y psi psiTime) q

theorem actualBoundaryPhysicalGreenCurrent_zero_off_support
    (u v : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) (chi psi : ℝ → ℝ)
    (f : ASDGeometry.Complement S.completion → ℝ)
    (q : ASDGeometry.Complement S.completion) (hq : q ∉ tsupport f) :
    actualBoundaryPhysicalGreenCurrent S circle0 side anchor u v chi psi f q = 0 := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  have he : f =ᶠ[𝓝 q] fun _ => (0 : ℝ) := by
    filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds hq] with x hx
    exact image_eq_zero_of_notMem_tsupport hx
  have hd : mvfderiv (𝓡 4) f q = 0 := by
    simp only [mvfderiv, he.mfderiv_eq, mfderiv_const, ContinuousLinearMap.comp_zero]
  simp only [actualBoundaryPhysicalGreenCurrent, hd, ContinuousLinearMap.zero_apply,
    mul_zero, zero_mul, Finset.sum_const_zero]

#print axioms actualFiniteTransposeRows_pairing
#print axioms actualBoundaryPhysicalGreenCurrent_zero_off_support
end KnotHolonomy.ContractRevision20261030.ActualBoundaryPhysicalGreenCurrent
end
