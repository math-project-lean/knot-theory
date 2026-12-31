import KnotHolonomy.Dots.Development.FixedConeBridge.NativeExteriorDensityL2

/-! Exact integrable pairing transport between the unchanged native H and
ordinary Spatial L2. The actual density and reciprocal-density cutoffs are
retained until their cancellation on the genuine exterior is justified. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000
open Set Function Filter Topology Manifold MeasureTheory
open scoped Manifold ContDiff ENNReal InnerProductSpace

namespace KnotHolonomy.Dots.Development.FixedConeBridge
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubularNeighborhood
open SingularAnalysis SingularAnalysis.FixedCone SU2OneForm SpatialHessian
open SphereIntegration ReferenceConnection

/-- The genuine weighted Bochner formula for arbitrary displayed native
representatives of two elements of the unchanged original H. -/
theorem nativeSpatialPairing_of_ae (K : Representative) (nu : ℝ) (z₀ : Circle)
    (v w : H K nu) (t s : Complement K → RealForm)
    (ht : v =ᵐ[patchedConeMeasure K nu] t)
    (hs : w =ᵐ[patchedConeMeasure K nu] s) :
    Integrable (fun x : Spatial => nativeCoordinateDensityReal K nu z₀
      (nativeSpatialToCoordinate x) • complementCoordinateExtension K z₀
        (fun p => ⟪t p,s p⟫_ℝ) (nativeSpatialToCoordinate x)) volume ∧
    ⟪v,w⟫_ℝ = ∫ x : Spatial, nativeCoordinateDensityReal K nu z₀
      (nativeSpatialToCoordinate x) • complementCoordinateExtension K z₀
        (fun p => ⟪t p,s p⟫_ℝ) (nativeSpatialToCoordinate x) := by
  have he : (fun p => ⟪v p,w p⟫_ℝ) =ᵐ[patchedConeMeasure K nu]
      (fun p => ⟪t p,s p⟫_ℝ) := by
    filter_upwards [ht,hs] with p ht hs
    rw [ht,hs]
  have hi := (L2.integrable_inner (𝕜 := ℝ) v w).congr he
  obtain ⟨hi,heq⟩ := nativeSpatialBochner_of_integrable K nu z₀ _ hi
  refine ⟨hi,?_⟩
  calc
    ⟪v,w⟫_ℝ = ∫ p, ⟪t p,s p⟫_ℝ ∂patchedConeMeasure K nu := by
      rw [L2.inner_def]
      exact integral_congr_ae he
    _ = _ := heq

private theorem spatial_eq_of_coordinate (K : Representative) (z₀ : Circle)
    (p : Complement K) (x : Spatial)
    (hp : complementCoordinates K z₀ p = nativeSpatialToCoordinate x) :
    nativeSpatialCoordinates K z₀ p = x := by
  rw [nativeSpatialCoordinates,hp,ContinuousLinearEquiv.symm_apply_apply]

private theorem forward_pairing_integrand (K : Representative) {nu : ℝ}
    (hnu : nu ≠ 0) (z₀ : Circle) {R : ℝ} (hR : 0 < R) (hRt : R ≤ tubeRadius K)
    (u : H K nu) (t : Complement K → RealForm) (T : Spatial → RealForm)
    (hT : ∀ p, p ∉ complementTubeBall K R → T (nativeSpatialCoordinates K z₀ p) = t p)
    (x : Spatial) :
    nativeCoordinateDensityReal K nu z₀ (nativeSpatialToCoordinate x) •
      complementCoordinateExtension K z₀
        (fun p => ⟪t p,nativeExteriorRepresentative K nu R u p⟫_ℝ)
          (nativeSpatialToCoordinate x) =
      ⟪T x,nativeExteriorDensityWeight K hnu z₀ hR hRt x •
        nativeExteriorCoordinateRepresentative K nu z₀ R u (nativeSpatialToCoordinate x)⟫_ℝ := by
  by_cases hx : nativeSpatialToCoordinate x ∈ complementCoordinateOpen K z₀
  · let p := (complementCoordinateDiffeomorph K z₀).symm ⟨nativeSpatialToCoordinate x,hx⟩
    have hp : complementCoordinates K z₀ p = nativeSpatialToCoordinate x :=
      complementCoordinates_parametrization K z₀ ⟨nativeSpatialToCoordinate x,hx⟩
    have hpx := spatial_eq_of_coordinate K z₀ p x hp
    rw [← hpx]
    simp only [nativeSpatialCoordinates,ContinuousLinearEquiv.apply_symm_apply,
      complementCoordinateExtension_apply,nativeExteriorCoordinateRepresentative_apply]
    change nativeCoordinateDensityReal K nu z₀ (complementCoordinates K z₀ p) •
      ⟪t p,nativeExteriorRepresentative K nu R u p⟫_ℝ =
      ⟪T (nativeSpatialCoordinates K z₀ p),
        nativeExteriorDensityWeight K hnu z₀ hR hRt (nativeSpatialCoordinates K z₀ p) •
          nativeExteriorRepresentative K nu R u p⟫_ℝ
    rw [nativeCoordinateDensityReal_apply K hnu z₀ p,nativeExteriorDensityWeight_apply]
    by_cases hpt : p ∈ complementTubeBall K R
    · simp only [nativeExteriorRepresentative,indicator_of_notMem (notMem_compl_iff.mpr hpt),
        inner_zero_right,smul_zero]
    · rw [(nativeExteriorPlateau_one_germ K z₀ hR hRt p hpt).eq_of_nhds,hT p hpt]
      simp only [one_mul,real_inner_smul_right,smul_eq_mul]
  · simp only [nativeExteriorCoordinateRepresentative,
      complementCoordinateExtension_zero K z₀ _ hx,smul_zero,inner_zero_right]

/-- Exact weighted-forward pairing, with genuine integrability. The Spatial
test can be arbitrary away from the true exterior and need not be globally L2. -/
theorem nativeExteriorWeightedForward_pairing (K : Representative) {nu : ℝ}
    (hnu : nu ≠ 0) (z₀ : Circle) {R : ℝ} (hR : 0 < R) (hRt : R ≤ tubeRadius K)
    (u v : H K nu)
    (hu : ∀ᵐ p ∂patchedConeMeasure K nu, p ∈ complementTubeBall K R → u p = 0)
    (t : Complement K → RealForm) (ht : v =ᵐ[patchedConeMeasure K nu] t)
    (T : Spatial → RealForm)
    (hT : ∀ p, p ∉ complementTubeBall K R → T (nativeSpatialCoordinates K z₀ p) = t p) :
    Integrable (fun x : Spatial => ⟪T x,nativeExteriorWeightedForwardL2 K hnu z₀ hR hRt u x⟫_ℝ) volume ∧
    (∫ x : Spatial, ⟪T x,nativeExteriorWeightedForwardL2 K hnu z₀ hR hRt u x⟫_ℝ) = ⟪v,u⟫_ℝ := by
  obtain ⟨hi,he⟩ := nativeSpatialPairing_of_ae K nu z₀ v u t
    (nativeExteriorRepresentative K nu R u) ht (nativeExteriorRepresentative_ae K nu R u hu).symm
  have hae : (fun x : Spatial => nativeCoordinateDensityReal K nu z₀
      (nativeSpatialToCoordinate x) • complementCoordinateExtension K z₀
        (fun p => ⟪t p,nativeExteriorRepresentative K nu R u p⟫_ℝ) (nativeSpatialToCoordinate x))
      =ᵐ[volume] (fun x : Spatial => ⟪T x,nativeExteriorWeightedForwardL2 K hnu z₀ hR hRt u x⟫_ℝ) := by
    filter_upwards [nativeExteriorWeightedForwardL2_ae K hnu z₀ hR hRt u] with x hx
    rw [hx]
    exact forward_pairing_integrand K hnu z₀ hR hRt u t T hT x
  exact ⟨hi.congr hae,(integral_congr_ae hae).symm.trans he.symm⟩

private theorem return_pairing_integrand (K : Representative) {nu : ℝ}
    (hnu : nu ≠ 0) (z₀ : Circle) {R : ℝ} (hR : 0 < R) (hRt : R ≤ tubeRadius K)
    (F : RealSpatialL2) (t : Complement K → RealForm) (T : Spatial → RealForm)
    (hT : ∀ p, p ∉ complementTubeBall K R → T (nativeSpatialCoordinates K z₀ p) = t p)
    (x : Spatial) (hx : nativeSpatialToCoordinate x ∉ nativeExteriorCoordinateSet K z₀ R → F x = 0) :
    nativeCoordinateDensityReal K nu z₀ (nativeSpatialToCoordinate x) •
      complementCoordinateExtension K z₀
        (fun p => ⟪t p,nativeExteriorPlateau K z₀ hR hRt p •
          (nativeExteriorInverseDensityWeight K hnu z₀ hR hRt (nativeSpatialCoordinates K z₀ p) •
            F (nativeSpatialCoordinates K z₀ p))⟫_ℝ) (nativeSpatialToCoordinate x) = ⟪T x,F x⟫_ℝ := by
  by_cases hc : nativeSpatialToCoordinate x ∈ nativeExteriorCoordinateSet K z₀ R
  · obtain ⟨p,hp,hc⟩ := hc
    have hpx := spatial_eq_of_coordinate K z₀ p x hc
    rw [← hpx]
    change nativeCoordinateDensityReal K nu z₀ (complementCoordinates K z₀ p) •
      complementCoordinateExtension K z₀ _ (complementCoordinates K z₀ p) = _
    rw [complementCoordinateExtension_apply,nativeCoordinateDensityReal_apply K hnu z₀ p,
      nativeExteriorInverseDensityWeight_apply,
      (nativeExteriorPlateau_one_germ K z₀ hR hRt p hp).eq_of_nhds,hT p hp]
    simp only [one_mul,one_smul,real_inner_smul_right,smul_eq_mul,← mul_assoc,
      mul_inv_cancel₀ (nativeConeCoordinateDensity_pos K hnu z₀ p).ne']
  · have hz := hx hc
    by_cases ho : nativeSpatialToCoordinate x ∈ complementCoordinateOpen K z₀
    · let p := (complementCoordinateDiffeomorph K z₀).symm ⟨nativeSpatialToCoordinate x,ho⟩
      have hp : complementCoordinates K z₀ p = nativeSpatialToCoordinate x :=
        complementCoordinates_parametrization K z₀ ⟨nativeSpatialToCoordinate x,ho⟩
      have hpx := spatial_eq_of_coordinate K z₀ p x hp
      rw [← hp,complementCoordinateExtension_apply,hpx,hz]
      simp only [smul_zero,inner_zero_right]
    · simp only [complementCoordinateExtension_zero K z₀ _ ho,hz,inner_zero_right,smul_zero]

/-- Exact reciprocal-density return pairing for arbitrary original H tests.
Only the actual a.e. exterior support of F is required; every cutoff and the
native density is cancelled on that proved support. -/
theorem nativeExteriorWeightedReturn_pairing (K : Representative) {nu : ℝ}
    (hnu : nu ≠ 0) (z₀ : Circle) {R : ℝ} (hR : 0 < R) (hRt : R ≤ tubeRadius K)
    (F : RealSpatialL2)
    (hF : ∀ᵐ x : Spatial ∂volume, nativeSpatialToCoordinate x ∉ nativeExteriorCoordinateSet K z₀ R → F x = 0)
    (v : H K nu) (t : Complement K → RealForm) (ht : v =ᵐ[patchedConeMeasure K nu] t)
    (T : Spatial → RealForm)
    (hT : ∀ p, p ∉ complementTubeBall K R → T (nativeSpatialCoordinates K z₀ p) = t p) :
    Integrable (fun x : Spatial => ⟪T x,F x⟫_ℝ) volume ∧
    (∫ x : Spatial, ⟪T x,F x⟫_ℝ) = ⟪v,nativeExteriorWeightedReturnL2 K hnu z₀ hR hRt F⟫_ℝ := by
  obtain ⟨hi,he⟩ := nativeSpatialPairing_of_ae K nu z₀ v
    (nativeExteriorWeightedReturnL2 K hnu z₀ hR hRt F) t
    (fun p => nativeExteriorPlateau K z₀ hR hRt p •
      (nativeExteriorInverseDensityWeight K hnu z₀ hR hRt (nativeSpatialCoordinates K z₀ p) •
        F (nativeSpatialCoordinates K z₀ p))) ht
    (nativeExteriorWeightedReturnL2_ae K hnu z₀ hR hRt F)
  have hae : (fun x : Spatial => nativeCoordinateDensityReal K nu z₀ (nativeSpatialToCoordinate x) •
      complementCoordinateExtension K z₀
        (fun p => ⟪t p,nativeExteriorPlateau K z₀ hR hRt p •
          (nativeExteriorInverseDensityWeight K hnu z₀ hR hRt (nativeSpatialCoordinates K z₀ p) •
            F (nativeSpatialCoordinates K z₀ p))⟫_ℝ) (nativeSpatialToCoordinate x))
      =ᵐ[volume] (fun x : Spatial => ⟪T x,F x⟫_ℝ) := by
    filter_upwards [hF] with x hx
    exact return_pairing_integrand K hnu z₀ hR hRt F t T hT x hx
  exact ⟨hi.congr hae,(integral_congr_ae hae).symm.trans he.symm⟩

end KnotHolonomy.Dots.Development.FixedConeBridge
