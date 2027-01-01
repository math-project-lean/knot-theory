import KnotHolonomy.ContractRevision20261029.ActualPhysicalMaximalWeakPairing

/-! The literal physical weak pairings have the SAME compact carrier as
the original smooth physical test. Locality of its actual time derivative
and cone Hessian is reused; no derivative of the maximal field is assumed.
This permits restriction of the original tail integral to a normal sheet. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter MeasureTheory
open scoped Topology ContDiff Manifold BigOperators InnerProductSpace LinearPMap Matrix Matrix.Norms.Elementwise

namespace KnotHolonomy.ContractRevision20261029.ActualPhysicalMaximalPairingSupport
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis SU2OneForm FixedCone
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeFredholm NativeProductEndSmoothOneForm NativeEndParameterGeometry
open NativeProductEndInverse
open KnotHolonomy.ContractRevision20261021.ActualProductEndCoordinateChart
open KnotHolonomy.ContractRevision20261021.ActualConeProductCompactTests
open ActualEndSmoothTestReadout ActualEndCompactTestExtension ActualParametricConeHessian
open ActualConeWeakProductIntegral ActualSupportedEndSuspension ActualPhysicalEndTranspose
open ActualPhysicalMaximalWeakPairing

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
  (z₀ : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)
  (a : CovariantTensor S.bundle 1)
  (ha : letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    SmoothTensor AdjointModel a)
  (C : Set (ASDGeometry.Complement S.completion)) (hC : IsCompact C)
  (hCend : C ⊆ physicalEndOpen S.completion side) (hsupp : ∀ q, q ∉ C → a q = 0)

local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩

include anchor hC hCend hsupp in
/-- Zero extension in real time introduces no support outside the compact
image of the SAME physical carrier. -/
theorem actualEndRealTimeTest_notMem_tsupport (c : ℝ) (p : NativeEndProduct K side)
    (hp : nativeProductEndPoint S.completion side p ∉ C) :
    (p.1,p.2.val) ∉ tsupport (actualEndRealTimeTest S.bundle nu z₀ c side a) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  let toReal : NativeEndProduct K side →
      KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) side) × ℝ :=
    fun r => (r.1,r.2.val)
  have hreal : Continuous toReal :=
    continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  have hinj : Function.Injective toReal := by
    intro r t h
    change (r.1,r.2.val) = (t.1,t.2.val) at h
    apply Prod.ext
    · exact congrArg (fun x :
        KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) side) × ℝ => x.1) h
    · exact Subtype.ext (congrArg (fun x :
        KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) side) × ℝ => x.2) h)
  have himg : IsCompact (toReal '' (nativeProductEndParameter S.completion side anchor '' C)) :=
    (hC.image_of_continuousOn (fun q hq =>
      (nativeProductEndParameter_contMDiffAt S.completion side anchor q
        (hCend hq)).continuousAt.continuousWithinAt)).image hreal
  have hs : tsupport (actualEndRealTimeTest S.bundle nu z₀ c side a) ⊆
      toReal '' (nativeProductEndParameter S.completion side anchor '' C) := by
    apply closure_minimal ?_ himg.isClosed
    intro r hr
    change actualEndRealTimeTest S.bundle nu z₀ c side a r ≠ 0 at hr
    by_cases ht : 0 < r.2
    · let rp : NativeEndProduct K side := (r.1,⟨r.2,ht⟩)
      have hq : nativeProductEndPoint S.completion side rp ∈ C := by
        by_contra hn
        apply hr
        exact (actualEndRealTimeTest_atPositive S.bundle nu z₀ c side a rp).trans
          (actualEndSignedTestReadout_zero S.bundle nu z₀ c side a rp (hsupp _ hn))
      refine ⟨rp,?_,rfl⟩
      exact ⟨nativeProductEndPoint S.completion side rp,hq,
        nativeProductEndParameter_point S.completion side anchor rp⟩
    · exfalso
      apply hr
      unfold actualEndRealTimeTest
      apply Function.extend_apply'
      rintro ⟨x,hx⟩
      have hxpos : 0 < x.val.2 := x.property
      rw [hx] at hxpos
      exact ht hxpos
  intro ht
  obtain ⟨r,⟨q,hq,hqr⟩,hr⟩ := hs ht
  have hparam : nativeProductEndParameter S.completion side anchor q = p := by
    apply hinj
    exact (congrArg toReal hqr).trans hr
  have hqpoint := nativeProductEndPoint_parameter S.completion side anchor q (hCend hq)
  rw [hparam] at hqpoint
  exact hp (hqpoint.symm ▸ hq)

theorem actualPhysicalEndTestTranspose_zero (p : NativeEndProduct K side)
    (hp : nativeProductEndPoint S.completion side p ∉ C) :
    actualPhysicalEndTestTranspose S hS z₀ side anchor a ha C hC hCend hsupp p = 0 := by
  have hn := actualEndRealTimeTest_notMem_tsupport S z₀ side anchor a C hC hCend hsupp
    (if side then 1 else -1) p hp
  have ht := image_eq_zero_of_notMem_tsupport (fun h => hn
    (actualProductTestTimeDerivative_tsupport _ _ h))
  have hB := image_eq_zero_of_notMem_tsupport (fun h => hn
    (actualProductTestHessian_tsupport _ (Nat.cast_pos.mpr hS.metric.1) z₀
      (S.boundary side).val (S.boundary side).property.1 (S.boundary side).property.2
      _ (actualEndRealTimeTest_contMDiff S.bundle nu z₀ S.adjoint S.metricData hS.metric
        (if side then 1 else -1) side anchor a ha C hC hCend hsupp)
      (actualEndRealTimeTest_hasCompactSupport S.bundle nu z₀ (if side then 1 else -1)
        side anchor a C hC hCend hsupp) h))
  change -_ + (if side then (1 : ℝ) else -1) • _ = 0
  rw [ht,hB]
  simp

theorem actualPhysicalMaximalPairings_zero_outside
    (u w : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) (chi chiTime : ℝ → ℝ)
    (q : ASDGeometry.Complement S.completion)
    (hq : q ∈ actualPhysicalTailSet S side) (hn : q ∉ C) :
    actualPhysicalTransposePairing S hS z₀ side anchor a ha C hC hCend hsupp u chi q = 0 ∧
    actualPhysicalSourcePairing S z₀ side anchor a u w chi chiTime q = 0 := by
  obtain ⟨p,hp,rfl⟩ := hq
  constructor
  · rw [actualPhysicalTransposePairing_atPoint S hS z₀ side anchor a ha C hC hCend hsupp
      u chi p hp,actualPhysicalEndTestTranspose_zero S hS z₀ side anchor a ha C hC hCend hsupp p hn]
    simp
  · rw [actualPhysicalSourcePairing_atPoint S hS z₀ side anchor a u w chi chiTime p hp,
      actualEndSignedTestReadout_zero S.bundle nu z₀ (if side then 1 else -1) side a p
        (hsupp _ hn)]
    simp

variable (u w : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ))
  (chi chiTime : ℝ → ℝ) (hchi : ∀ t, HasDerivAt chi (chiTime t) t)
  (hchiTime : Continuous chiTime) (hcchi : HasCompactSupport chi)

include hchi hchiTime hcchi in
/-- Restriction to the original test carrier, with the same whole source
and original maximal pair. The carrier lies inside the actual end tail. -/
theorem actualMaximalGraph_physicalWeak_compact_integral
    (hCtail : C ⊆ actualPhysicalTailSet S side)
    (huw : (u,w) ∈ (nativeClosedConeHessian _ (Nat.cast_pos.mpr hS.metric.1) z₀
      (S.boundary side).val (S.boundary side).property.1 (S.boundary side).property.2)†.graph)
    (hs : tsupport chi ⊆ Ioi (1 : ℝ)) :
    (∫ q in C,
      actualPhysicalTransposePairing S hS z₀ side anchor a ha C hC hCend hsupp u chi q ∂S.measure) =
    ∫ q in C, actualPhysicalSourcePairing S z₀ side anchor a u w chi chiTime q ∂S.measure := by
  have h := actualMaximalGraph_physicalWeak_integral S hS z₀ side anchor a ha C hC hCend hsupp
    u w chi chiTime hchi hchiTime hcchi huw hs
  have hT := setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
    (μ := S.measure) (actualPhysicalTailSet_measurable S side) hCtail
    (fun q hq => (actualPhysicalMaximalPairings_zero_outside S hS z₀ side anchor a ha C hC hCend
      hsupp u w chi chiTime q hq.1 hq.2).1)
  have hG := setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
    (μ := S.measure) (actualPhysicalTailSet_measurable S side) hCtail
    (fun q hq => (actualPhysicalMaximalPairings_zero_outside S hS z₀ side anchor a ha C hC hCend
      hsupp u w chi chiTime q hq.1 hq.2).2)
  exact hT.symm.trans (h.trans hG)

#print axioms actualEndRealTimeTest_notMem_tsupport
#print axioms actualPhysicalEndTestTranspose_zero
#print axioms actualPhysicalMaximalPairings_zero_outside
#print axioms actualMaximalGraph_physicalWeak_compact_integral
end KnotHolonomy.ContractRevision20261029.ActualPhysicalMaximalPairingSupport
end
