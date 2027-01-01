import KnotHolonomy.ContractRevision20261031.ActualScalarAxisGram
import KnotHolonomy.ContractRevision20261031.ActualClosedScalarGramConstants

/-!
The scalar projection of the SAME original closed boundary Hessian kernel
is exactly the already admitted real diagonal gauge line. Actual weak
equations first give constant physical Gram data; the same two continuous
cover lifts force its determinant to zero on an actual axis. The auxiliary
anchor is the existing original end point at time two. Pointwise facts are
only transferred through proved AE identities in the original L2 space.

This computes only the scalar image of the kernel. It makes no claim that
the full boundary kernel has dimension one and supplies no replacement
for the remaining four-dimensional reference index/bulk comparison.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter MeasureTheory
open scoped Topology InnerProductSpace LinearPMap

namespace KnotHolonomy.ContractRevision20261031.ActualClosedScalarLine
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 EndpointIndexContracts
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.SingularAnalysis SU2HilbertTrace SU2OneForm FixedCone
open KnotHolonomy.ContractRevision20261020.NativeFredholm
open KnotHolonomy.ContractRevision20261029.NativeFlatHessianCoreEnergy
open KnotHolonomy.ContractRevision20261030.ActualBoundaryNativeSelfAdjoint
open ActualAbelianBoundaryGaugeDomain ActualAbelianScalarGram
open ActualClosedScalarDiagonalConstant ActualClosedScalarGramConstants ActualScalarAxisGram

/-- The admitted actual diagonal element is fixed by the original scalar
Hilbert projection, as an equality in the original L2 quotient. -/
theorem nativeScalarHilbertProjection_diagonalGauge (K : Representative) {nu : ℝ}
    (hnu : 0 < nu) (z0 : Circle) (c : ℝ) :
    nativeScalarHilbertProjection K nu (diagonalGaugeHilbert K hnu z0 c) =
      diagonalGaugeHilbert K hnu z0 c := by
  apply Lp.ext
  filter_upwards [nativeScalarFiberProjection.coeFn_compLpL (diagonalGaugeHilbert K hnu z0 c),
    diagonalGaugeHilbert_ae K hnu z0 c] with p hp hg
  change nativeScalarHilbertProjection K nu (diagonalGaugeHilbert K hnu z0 c) p =
    nativeScalarFiberProjection (diagonalGaugeHilbert K hnu z0 c p) at hp
  rw [hp, hg]
  rfl

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (h0 : 0 < omega) (hhalf : omega < 1/2)
  (side : Bool) (z0 : Circle)

include hS hAb h0 hhalf

/-- The original root coordinate vanishes for the SAME physical cone
measure. The constant Gram determinant and its actual axis comparison are
both supplied internally; neither is an additional contract input. -/
theorem actual_closedKernel_root_zero
    (eta : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ))
    (heta : eta ∈ (nativeClosedConeHessian (ASDGeometry.endKnot (K := K) side)
      (Nat.cast_pos.mpr hS.metric.1) z0 (S.boundary side).val
      (S.boundary side).property.1 (S.boundary side).property.2).ker) :
    ∀ᵐ p ∂patchedConeMeasure (ASDGeometry.endKnot (K := K) side) (nu : ℝ),
      (eta p 0).snd = 0 := by
  let L := ASDGeometry.endKnot (K := K) side
  let gamma := diagonalGaugeHilbert L (Nat.cast_pos.mpr hS.metric.1) z0 1
  obtain ⟨c, r, hr⟩ := actual_closedKernel_scalar_gram_constants S hS hAb side z0 eta heta
  have hgram : ∀ᵐ p ∂patchedConeMeasure L (nu : ℝ),
      realGramDet (eta p 0) (gamma p 0) = r := by
    filter_upwards [hr] with p hp
    exact hp.2.2.2.2.2
  have hz : r = 0 := actualClosedKernel_constant_scalar_gramDet_zero S hS hAb h0 hhalf
    z0 side (actualBoundaryGreenAnchor S side) eta gamma heta
    (actualAbelianBoundary_gaugeHilbert_mem_kernel S hS hAb side z0 1) r hgram
  filter_upwards [hr] with p hp
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (hp.2.1.trans hz))

/-- The scalar value of an actual closed kernel element is a single
constant diagonal value almost everywhere in the original space. -/
theorem actual_closedKernel_scalar_ae_diagonal
    (eta : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ))
    (heta : eta ∈ (nativeClosedConeHessian (ASDGeometry.endKnot (K := K) side)
      (Nat.cast_pos.mpr hS.metric.1) z0 (S.boundary side).val
      (S.boundary side).property.1 (S.boundary side).property.2).ker) :
    ∃ c : ℝ, ∀ᵐ p ∂patchedConeMeasure (ASDGeometry.endKnot (K := K) side) (nu : ℝ),
      eta p 0 = WithLp.toLp 2 (c, (0 : ℂ)) := by
  obtain ⟨c, hc⟩ := actual_closedKernel_diagonal_ae_constant S hS hAb side z0 eta heta
  refine ⟨c, ?_⟩
  filter_upwards [hc, actual_closedKernel_root_zero S hS hAb h0 hhalf side z0 eta heta]
    with p hcp hrp
  apply (WithLp.equiv 2 (ℝ × ℂ)).injective
  exact Prod.ext hcp hrp

/-- The same original scalar projection equals an already admitted
diagonal gauge element, with no new domain or representative premise. -/
theorem actual_closedKernel_scalar_projection_eq_diagonal
    (eta : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ))
    (heta : eta ∈ (nativeClosedConeHessian (ASDGeometry.endKnot (K := K) side)
      (Nat.cast_pos.mpr hS.metric.1) z0 (S.boundary side).val
      (S.boundary side).property.1 (S.boundary side).property.2).ker) :
    ∃ c : ℝ, nativeScalarHilbertProjection (ASDGeometry.endKnot (K := K) side) (nu : ℝ) eta =
      diagonalGaugeHilbert (ASDGeometry.endKnot (K := K) side)
        (Nat.cast_pos.mpr hS.metric.1) z0 c := by
  let L := ASDGeometry.endKnot (K := K) side
  obtain ⟨c, hc⟩ := actual_closedKernel_scalar_ae_diagonal S hS hAb h0 hhalf side z0 eta heta
  refine ⟨c, ?_⟩
  apply Lp.ext
  filter_upwards [nativeScalarFiberProjection.coeFn_compLpL eta, hc,
    diagonalGaugeHilbert_ae L (Nat.cast_pos.mpr hS.metric.1) z0 c] with p hp hcp hg
  change nativeScalarHilbertProjection L (nu : ℝ) eta p = nativeScalarFiberProjection (eta p) at hp
  rw [hp, hg]
  change zeroFormInclusion (eta p 0) = zeroFormInclusion (WithLp.toLp 2 (c, (0 : ℂ)))
  rw [hcp]

/-- Exactly the scalar image of the original closed kernel is computed;
the possible spatial one-form kernel is left intact. -/
theorem actual_closedKernel_scalar_projection_range :
    Submodule.map
      (nativeScalarHilbertProjection (ASDGeometry.endKnot (K := K) side) (nu : ℝ)).toLinearMap
      (nativeClosedConeHessian (ASDGeometry.endKnot (K := K) side)
        (Nat.cast_pos.mpr hS.metric.1) z0 (S.boundary side).val
        (S.boundary side).property.1 (S.boundary side).property.2).ker =
      LinearMap.range (diagonalGaugeHilbert (ASDGeometry.endKnot (K := K) side)
        (Nat.cast_pos.mpr hS.metric.1) z0) := by
  apply le_antisymm
  · intro y hy
    obtain ⟨eta, heta, hpy⟩ := Submodule.mem_map.mp hy
    obtain ⟨c, hc⟩ := actual_closedKernel_scalar_projection_eq_diagonal S hS hAb h0 hhalf
      side z0 eta heta
    exact LinearMap.mem_range.mpr ⟨c, hc.symm.trans hpy⟩
  · intro y hy
    obtain ⟨c, rfl⟩ := LinearMap.mem_range.mp hy
    refine Submodule.mem_map.mpr ⟨_,
      actualAbelianBoundary_gaugeHilbert_mem_kernel S hS hAb side z0 c, ?_⟩
    exact nativeScalarHilbertProjection_diagonalGauge _ (Nat.cast_pos.mpr hS.metric.1) z0 c

/-- The real dimension is one for the scalar image of this actual kernel.
No complex dimension or full-kernel dimension is substituted. -/
theorem actual_closedKernel_scalar_projection_finrank :
    Module.finrank ℝ
      (Submodule.map
        (nativeScalarHilbertProjection (ASDGeometry.endKnot (K := K) side) (nu : ℝ)).toLinearMap
        (nativeClosedConeHessian (ASDGeometry.endKnot (K := K) side)
          (Nat.cast_pos.mpr hS.metric.1) z0 (S.boundary side).val
          (S.boundary side).property.1 (S.boundary side).property.2).ker) = 1 := by
  rw [actual_closedKernel_scalar_projection_range S hS hAb h0 hhalf side z0]
  exact diagonalGaugeHilbert_finrank _ (Nat.cast_pos.mpr hS.metric.1) z0

#print axioms nativeScalarHilbertProjection_diagonalGauge
#print axioms actual_closedKernel_root_zero
#print axioms actual_closedKernel_scalar_ae_diagonal
#print axioms actual_closedKernel_scalar_projection_eq_diagonal
#print axioms actual_closedKernel_scalar_projection_range
#print axioms actual_closedKernel_scalar_projection_finrank

end KnotHolonomy.ContractRevision20261031.ActualClosedScalarLine
end
