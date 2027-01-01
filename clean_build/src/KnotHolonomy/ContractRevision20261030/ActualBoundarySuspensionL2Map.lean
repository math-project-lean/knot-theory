import KnotHolonomy.ContractRevision20261029.ActualBoundarySuspensionPhysicalPairing

/-!
The SAME signed suspension of an original boundary Hilbert value is a
bounded linear map into the ORIGINAL physical L2 coefficient space.
Its exact scaled inner product supplies linearity and the norm; no
pointwise linearity of chosen Lp representatives is assumed.

This is the value map needed to apply the existing closed-graph H1/Rellich
argument to the original boundary graph.  Graph compactness and a gap are
not asserted by this module.
SOURCE ONLY until a matching kernel-on verification receipt is available.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators InnerProductSpace ENNReal

namespace KnotHolonomy.ContractRevision20261030.ActualBoundarySuspensionL2Map
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development
open SingularAnalysis SU2HilbertTrace SU2OneForm FixedCone
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.ContractRevision20261020
open NativeProductEndSmoothOneForm NativeEndParameterGeometry
open KnotHolonomy.ContractRevision20261021.ActualConeProductSourceL2
open KnotHolonomy.ContractRevision20261021.ActualProductEndMeasure
open KnotHolonomy.ContractRevision20261021.ActualProductEndCoordinateChart
open KnotHolonomy.ContractRevision20261029
open ActualEndSuspensionL2 ActualEndSuspensionTensor ActualEndSuspensionPairing
open ActualEndSignedL2Readback ActualSupportedEndSuspension
open ActualBoundarySuspensionProductPairing ActualBoundarySuspensionTailPairing

private def linearMapOfScaledInner
    {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (f : X → Y) (a : ℝ)
    (hf : ∀ x y, inner ℝ (f x) (f y) = a * inner ℝ x y) : X →ₗ[ℝ] Y where
  toFun := f
  map_add' x y := by
    apply sub_eq_zero.mp
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, hf]
    ring
  map_smul' c x := by
    apply sub_eq_zero.mp
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    simp only [RingHom.id_apply, inner_sub_left, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right, hf]
    ring

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)
  (circle0 : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)

local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩

abbrev ActualBoundaryPhysicalL2 :=
  Lp (EuclideanSpace ℝ ((Fin 1 → Fin 4) × Fin ASDDomains.coefficientDimension)) 2 S.measure

def actualBoundarySuspensionL2Coefficient
    (u : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) (chi : ℝ → ℝ) :
    ASDGeometry.Complement S.completion →
      EuclideanSpace ℝ ((Fin 1 → Fin 4) × Fin ASDDomains.coefficientDimension) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  exact KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor
    AdjointModel S.metricData.metric ASDDomains.coefficientBasis (fun _ => 1)
    (actualSignedBoundarySuspension S (if side then 1 else -1) circle0 side anchor u chi)

theorem actualBoundarySuspensionL2Coefficient_indicator
    (u : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) (chi : ℝ → ℝ) :
    actualBoundarySuspensionL2Coefficient S circle0 side anchor u chi =
      (actualPhysicalTailSet S side).indicator
        (actualEndReconstructionCoefficients S circle0 side anchor
          (fun p => actualScalarSignCoordinates (if side then 1 else -1)
            (chi p.2.val • u p.1))) := by
  unfold actualBoundarySuspensionL2Coefficient actualSignedBoundarySuspension
  rw [actualEndTailZeroExtension_coefficients, actualEndReconstructedTensor_coefficients]

include hS in
theorem actualBoundarySuspensionL2Coefficient_memLp
    (u : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ))
    (chi : ℝ → ℝ) (hchi : Continuous chi) (hc : HasCompactSupport chi) :
    MemLp (actualBoundarySuspensionL2Coefficient S circle0 side anchor u chi) 2 S.measure := by
  have hsign : (if side then (1 : ℝ) else -1) * (if side then 1 else -1) = 1 := by
    cases side <;> norm_num
  exact actualSignedBoundarySuspension_global_L2 S hS hS.metric.1
    (if side then 1 else -1) hsign circle0 side anchor u chi hchi hc

/-- The literal toLp class of the SAME original physical coefficient. -/
def actualBoundarySuspensionLp
    (chi : ℝ → ℝ) (hchi : Continuous chi) (hc : HasCompactSupport chi)
    (u : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) : ActualBoundaryPhysicalL2 S :=
  (actualBoundarySuspensionL2Coefficient_memLp S hS circle0 side anchor u chi hchi hc).toLp
    (actualBoundarySuspensionL2Coefficient S circle0 side anchor u chi)

theorem actualBoundarySuspensionLp_ae
    (chi : ℝ → ℝ) (hchi : Continuous chi) (hc : HasCompactSupport chi)
    (u : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) :
    (actualBoundarySuspensionLp S hS circle0 side anchor chi hchi hc u :
      ASDGeometry.Complement S.completion → _) =ᵐ[S.measure]
        actualBoundarySuspensionL2Coefficient S circle0 side anchor u chi :=
  (actualBoundarySuspensionL2Coefficient_memLp S hS circle0 side anchor u chi hchi hc).coeFn_toLp

/-- Exact original physical inner product.  The original sign is retained
twice and cancels by its proved isometry; the time factor is the SAME chi. -/
theorem actualBoundarySuspensionLp_inner
    (chi : ℝ → ℝ) (hchi : Continuous chi) (hc : HasCompactSupport chi)
    (hs : tsupport chi ⊆ Ioi (1 : ℝ))
    (u v : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) :
    inner ℝ (actualBoundarySuspensionLp S hS circle0 side anchor chi hchi hc u)
      (actualBoundarySuspensionLp S hS circle0 side anchor chi hchi hc v) =
        (∫ t, chi t ^ 2) * inner ℝ u v := by
  let wu := fun p : NativeEndProduct K side =>
    actualScalarSignCoordinates (if side then 1 else -1) (chi p.2.val • u p.1)
  let wv := fun p : NativeEndProduct K side =>
    actualScalarSignCoordinates (if side then 1 else -1) (chi p.2.val • v p.1)
  have hsign : (if side then (1 : ℝ) else -1) * (if side then 1 else -1) = 1 := by
    cases side <;> norm_num
  have hphys :
      (fun q => inner ℝ (actualBoundarySuspensionL2Coefficient S circle0 side anchor u chi q)
        (actualBoundarySuspensionL2Coefficient S circle0 side anchor v chi q)) =
      (actualPhysicalTailSet S side).indicator (fun q => inner ℝ
        (actualEndReconstructionCoefficients S circle0 side anchor wu q)
        (actualEndReconstructionCoefficients S circle0 side anchor wv q)) := by
    funext q
    rw [actualBoundarySuspensionL2Coefficient_indicator,
      actualBoundarySuspensionL2Coefficient_indicator]
    by_cases hq : q ∈ actualPhysicalTailSet S side
    · simp only [Set.indicator_of_mem hq, wu, wv]
    · simp only [Set.indicator_of_notMem hq, inner_zero_left]
  have hp := actualConeProductField_inner_integral (ASDGeometry.endKnot (K := K) side)
    (Nat.cast_pos.mpr hS.metric.1) u v chi chi
    (hchi.memLp_of_hasCompactSupport hc) (hchi.memLp_of_hasCompactSupport hc)
  have ht := actualEndTail_integral_eq_full_of_zero_off_tail (nu := nu) side _ hp.1 (by
    intro p hp
    have hn : p.2 ∉ tsupport chi := fun h => hp ⟨mem_univ _, hs h⟩
    have hz : chi p.2 = 0 := image_eq_zero_of_notMem_tsupport hn
    simp only [actualConeProductField, hz, zero_smul, inner_zero_left])
  calc
    _ = ∫ q, inner ℝ
          (actualBoundarySuspensionL2Coefficient S circle0 side anchor u chi q)
          (actualBoundarySuspensionL2Coefficient S circle0 side anchor v chi q) ∂S.measure := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [actualBoundarySuspensionLp_ae S hS circle0 side anchor chi hchi hc u,
        actualBoundarySuspensionLp_ae S hS circle0 side anchor chi hchi hc v] with q hu hv
      rw [hu, hv]
    _ = ∫ q, inner ℝ (actualEndReconstructionCoefficients S circle0 side anchor wu q)
          (actualEndReconstructionCoefficients S circle0 side anchor wv q)
          ∂S.measure.restrict (actualPhysicalTailSet S side) := by
      rw [hphys, integral_indicator (actualPhysicalTailSet_measurable S side)]
    _ = ∫ p, inner ℝ (wu p) (wv p) ∂nativeProductEndTailMeasure K (nu : ℝ) side :=
      actualEndReconstructionCoefficients_integral_inner S hS circle0 side anchor wu wv
    _ = ∫ p : NativeEndProduct K side,
          inner ℝ (actualConeProductField _ u chi (p.1, p.2.val))
            (actualConeProductField _ v chi (p.1, p.2.val))
          ∂nativeProductEndTailMeasure K (nu : ℝ) side := by
      apply integral_congr_ae
      exact ae_of_all _ (fun p => actualScalarSignCoordinates_inner _ hsign _ _)
    _ = (∫ t, chi t ^ 2) * inner ℝ u v := by
      rw [ht.2, hp.2]
      simp only [← pow_two, mul_comm]

theorem actualBoundarySuspensionLp_norm
    (chi : ℝ → ℝ) (hchi : Continuous chi) (hc : HasCompactSupport chi)
    (hs : tsupport chi ⊆ Ioi (1 : ℝ))
    (u : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) :
    ‖actualBoundarySuspensionLp S hS circle0 side anchor chi hchi hc u‖ =
      Real.sqrt (∫ t, chi t ^ 2) * ‖u‖ := by
  have hi : 0 ≤ ∫ t, chi t ^ 2 := integral_nonneg (fun t => sq_nonneg (chi t))
  apply (sq_eq_sq₀ (norm_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow, Real.sq_sqrt hi]
  simpa only [real_inner_self_eq_norm_sq] using
    actualBoundarySuspensionLp_inner S hS circle0 side anchor chi hchi hc hs u u

/-- Bounded linearity is derived from the exact SAME-value pairing,
without choosing an alternative physical representative. -/
def actualBoundarySuspensionL2Map
    (chi : ℝ → ℝ) (hchi : Continuous chi) (hc : HasCompactSupport chi)
    (hs : tsupport chi ⊆ Ioi (1 : ℝ)) :
    H (ASDGeometry.endKnot (K := K) side) (nu : ℝ) →L[ℝ] ActualBoundaryPhysicalL2 S :=
  (linearMapOfScaledInner (actualBoundarySuspensionLp S hS circle0 side anchor chi hchi hc)
    (∫ t, chi t ^ 2) (actualBoundarySuspensionLp_inner S hS circle0 side anchor chi hchi hc hs)).mkContinuous
      (Real.sqrt (∫ t, chi t ^ 2))
      (fun u => (actualBoundarySuspensionLp_norm S hS circle0 side anchor chi hchi hc hs u).le)

theorem actualBoundarySuspensionL2Map_ae
    (chi : ℝ → ℝ) (hchi : Continuous chi) (hc : HasCompactSupport chi)
    (hs : tsupport chi ⊆ Ioi (1 : ℝ))
    (u : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) :
    (actualBoundarySuspensionL2Map S hS circle0 side anchor chi hchi hc hs u :
      ASDGeometry.Complement S.completion → _) =ᵐ[S.measure]
        actualBoundarySuspensionL2Coefficient S circle0 side anchor u chi :=
  actualBoundarySuspensionLp_ae S hS circle0 side anchor chi hchi hc u

theorem actualBoundarySuspensionL2Map_norm
    (chi : ℝ → ℝ) (hchi : Continuous chi) (hc : HasCompactSupport chi)
    (hs : tsupport chi ⊆ Ioi (1 : ℝ))
    (u : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) :
    ‖actualBoundarySuspensionL2Map S hS circle0 side anchor chi hchi hc hs u‖ =
      Real.sqrt (∫ t, chi t ^ 2) * ‖u‖ :=
  actualBoundarySuspensionLp_norm S hS circle0 side anchor chi hchi hc hs u

include hS in
theorem actualBoundarySuspensionL2Coefficient_eLpNorm
    (chi : ℝ → ℝ) (hchi : Continuous chi) (hc : HasCompactSupport chi)
    (hs : tsupport chi ⊆ Ioi (1 : ℝ))
    (u : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) :
    eLpNorm (actualBoundarySuspensionL2Coefficient S circle0 side anchor u chi) 2 S.measure =
      ENNReal.ofReal (Real.sqrt (∫ t, chi t ^ 2)) * ‖u‖ₑ := by
  have he : eLpNorm (actualBoundarySuspensionL2Coefficient S circle0 side anchor u chi) 2 S.measure =
      ‖actualBoundarySuspensionLp S hS circle0 side anchor chi hchi hc u‖ₑ :=
    (Lp.enorm_toLp (actualBoundarySuspensionL2Coefficient_memLp
      S hS circle0 side anchor u chi hchi hc)).symm
  rw [he, ← ofReal_norm, actualBoundarySuspensionLp_norm S hS circle0 side anchor chi hchi hc hs u,
    ENNReal.ofReal_mul (Real.sqrt_nonneg _), ofReal_norm]

include hS in
theorem actualBoundarySuspensionL2Coefficient_add_ae
    (chi : ℝ → ℝ) (hchi : Continuous chi) (hc : HasCompactSupport chi)
    (hs : tsupport chi ⊆ Ioi (1 : ℝ))
    (u v : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) :
    actualBoundarySuspensionL2Coefficient S circle0 side anchor (u + v) chi =ᵐ[S.measure]
      actualBoundarySuspensionL2Coefficient S circle0 side anchor u chi +
        actualBoundarySuspensionL2Coefficient S circle0 side anchor v chi := by
  let L := actualBoundarySuspensionL2Map S hS circle0 side anchor chi hchi hc hs
  have ha := actualBoundarySuspensionL2Map_ae S hS circle0 side anchor chi hchi hc hs (u + v)
  change (L (u + v) : ASDGeometry.Complement S.completion → _) =ᵐ[S.measure] _ at ha
  rw [map_add] at ha
  exact ha.symm.trans ((Lp.coeFn_add (L u) (L v)).trans
    ((actualBoundarySuspensionL2Map_ae S hS circle0 side anchor chi hchi hc hs u).add
      (actualBoundarySuspensionL2Map_ae S hS circle0 side anchor chi hchi hc hs v)))

include hS in
theorem actualBoundarySuspensionL2Coefficient_smul_ae
    (chi : ℝ → ℝ) (hchi : Continuous chi) (hc : HasCompactSupport chi)
    (hs : tsupport chi ⊆ Ioi (1 : ℝ)) (c : ℝ)
    (u : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) :
    actualBoundarySuspensionL2Coefficient S circle0 side anchor (c • u) chi =ᵐ[S.measure]
      c • actualBoundarySuspensionL2Coefficient S circle0 side anchor u chi := by
  let L := actualBoundarySuspensionL2Map S hS circle0 side anchor chi hchi hc hs
  have ha := actualBoundarySuspensionL2Map_ae S hS circle0 side anchor chi hchi hc hs (c • u)
  change (L (c • u) : ASDGeometry.Complement S.completion → _) =ᵐ[S.measure] _ at ha
  rw [map_smul] at ha
  filter_upwards [ha, Lp.coeFn_smul c (L u),
    actualBoundarySuspensionL2Map_ae S hS circle0 side anchor chi hchi hc hs u]
      with q hcu hlp hu
  rw [← hcu, hlp]
  change c • (L u : ASDGeometry.Complement S.completion → _) q = _
  rw [hu]
  rfl

#print axioms actualBoundarySuspensionLp_inner
#print axioms actualBoundarySuspensionL2Map_norm
#print axioms actualBoundarySuspensionL2Map_ae
#print axioms actualBoundarySuspensionL2Coefficient_add_ae
#print axioms actualBoundarySuspensionL2Coefficient_smul_ae
end KnotHolonomy.ContractRevision20261030.ActualBoundarySuspensionL2Map
end
