import KnotHolonomy.Dots.Development.SphereIntegration.ConeCurlGreenIdentity
import KnotHolonomy.Dots.Development.SphereIntegration.ConeGaugeGreenIntegral

/-! Ordinary cone-volume symmetry of the genuine native curl on a compact smooth argument. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Module Manifold Bundle MeasureTheory
open scoped Manifold ContDiff InnerProductSpace Matrix.Norms.Elementwise
namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Geometry KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace
open KnotHolonomy.Dots.Development.ChernSimonsFunctional

/-- Compact native coordinate components make the genuine two-form current compact. -/
theorem coneCurlFlux_hasCompactSupport (K : Representative) (z₀ : Circle)
    (α β : ConeSmoothOneForm K HilbertSU2)
    (hs : ∀ i : Fin 3, HasCompactSupport
      (fun p => α p (complementCoordinateFrame K z₀ p (Pi.single i 1)))) (j k : Fin 3) :
    HasCompactSupport (coneCurlFlux K z₀ α β j k) := by
  have h (a b : Fin 3) : HasCompactSupport (fun p =>
      ⟪α p (complementCoordinateFrame K z₀ p (Pi.single a 1)),
        β p (complementCoordinateFrame K z₀ p (Pi.single b 1))⟫_ℝ) := by
    apply (hs a).mono
    intro p hp
    contrapose! hp
    simp only [mem_support, not_not] at hp ⊢
    simp [hp]
  exact (h j k).sub (h k j)

/-- A genuine smooth native one-form paired with a compact one-form is integrable in cone volume. -/
theorem nativeConeOneFormInner_integrable (K : Representative) {nu : ℝ} (hnu : 0 < nu)
    (z₀ : Circle) (α β : ConeSmoothOneForm K HilbertSU2)
    (hs : ∀ i : Fin 3, HasCompactSupport
      (fun p => α p (complementCoordinateFrame K z₀ p (Pi.single i 1)))) :
    Integrable (fun p => nativeConeOneFormInner K nu z₀ p (α p) (β p)) (patchedConeMeasure K nu) := by
  let : IsFiniteMeasure (patchedConeMeasure K nu) := patchedConeMeasure_isFinite K hnu
  simp_rw [nativeConeOneFormInner_coordinate K hnu.ne']
  apply integrable_finsetSum
  intro i _
  have hc : Continuous (fun p =>
      ⟪α p (complementCoordinateFrame K z₀ p (Pi.single i 1)),
        β p (nativeConeRaisedCoordinate K nu z₀ p i)⟫_ℝ) :=
    ((coneSmoothOneFormEvaluate K _ (complementCoordinateFrame_contMDiff K z₀ (Pi.single i 1)) α).contMDiff.inner_bundle
      (coneSmoothOneFormEvaluate K _ (nativeConeRaisedCoordinate_contMDiff K hnu.ne' z₀ i) β).contMDiff).continuous
  apply hc.integrable_of_hasCompactSupport
  apply (hs i).mono
  intro p hp
  contrapose! hp
  simp only [mem_support, not_not] at hp ⊢
  simp [hp]

/-- The actual positive native star-D1 has the ordinary compact-core symmetric pairing. -/
theorem nativeConeCurlGreen_integral (K : Representative) {nu : ℝ} (hnu : 0 < nu)
    (z₀ : Circle) (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ p u, A p u ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (α β : ConeSmoothOneForm K HilbertSU2)
    (hs : ∀ i : Fin 3, HasCompactSupport
      (fun p => α p (complementCoordinateFrame K z₀ p (Pi.single i 1)))) :
    let cov := hilbertNativeAdjointConnection (𝓡 3) A hA
    let hcov := hilbertNativeAdjointConnection_contMDiff (𝓡 3) A hA hreg
    let f := fun p => nativeConeOneFormInner K nu z₀ p (α p) (nativeSmoothHodgeD1 K hnu.ne' z₀ cov hcov β p)
    let g := fun p => nativeConeOneFormInner K nu z₀ p (β p) (nativeSmoothHodgeD1 K hnu.ne' z₀ cov hcov α p)
    Integrable f (patchedConeMeasure K nu) ∧ Integrable g (patchedConeMeasure K nu) ∧
      (∫ p, f p ∂patchedConeMeasure K nu) = ∫ p, g p ∂patchedConeMeasure K nu := by
  dsimp only
  let cov := hilbertNativeAdjointConnection (𝓡 3) A hA
  let hcov := hilbertNativeAdjointConnection_contMDiff (𝓡 3) A hA hreg
  let f := fun p => nativeConeOneFormInner K nu z₀ p (α p) (nativeSmoothHodgeD1 K hnu.ne' z₀ cov hcov β p)
  let g := fun p => nativeConeOneFormInner K nu z₀ p (β p) (nativeSmoothHodgeD1 K hnu.ne' z₀ cov hcov α p)
  let μ := patchedConeMeasure K nu
  have hfi : Integrable f μ := nativeConeOneFormInner_integrable K hnu z₀ α _ hs
  let F (i : Fin 3) := patchedConeOrientedCoefficient K nu z₀
    (complementDirectionalDerivative z₀
      (coneCurlFlux K z₀ α β (coneHodgeFirst i) (coneHodgeSecond i)) (Pi.single i 1))
  have hF (i : Fin 3) : Integrable (F i) μ ∧ (∫ p, F i p ∂μ) = 0 :=
    patchedCone_integral_coordinateDerivative_eq_zero K hnu.ne' z₀
      (coneCurlFlux_contMDiff K z₀ α β _ _)
      (coneCurlFlux_hasCompactSupport K z₀ α β hs _ _) (Pi.single i 1)
  have hid : (fun p => f p - g p) = (fun p => -(∑ i : Fin 3, F i p)) := by
    funext p
    have hp := nativeConeCurlGreen_pointwise K hnu.ne' z₀ A hA hreg α β p
    have hD := (nativeConeCoordinateDensity_pos K hnu.ne' z₀ p).ne'
    apply (mul_right_cancel₀ hD)
    rw [show (f p - g p) * nativeConeCoordinateDensity K nu z₀ p = _ from hp]
    simp only [F, patchedConeOrientedCoefficient, smul_eq_mul,
      ← Finset.mul_sum, neg_mul]
    have halg (d x : ℝ) (hd : d ≠ 0) : -x = -((d⁻¹ * x) * d) := by
      rw [mul_right_comm, inv_mul_cancel₀ hd, one_mul]
    exact halg _ _ hD
  have hsi : Integrable (fun p => -(∑ i : Fin 3, F i p)) μ :=
    (integrable_finsetSum _ (fun i _ => (hF i).1)).neg
  have hdiff : Integrable (fun p => f p - g p) μ := hid ▸ hsi
  have hgi : Integrable g μ := by
    exact (hfi.sub hdiff).congr (Filter.Eventually.of_forall (fun p => by simp))
  have hz : (∫ p, f p - g p ∂μ) = 0 := by
    rw [hid, integral_neg, integral_finsetSum _ (fun i _ => (hF i).1)]
    simp only [(hF _).2, Finset.sum_const_zero, neg_zero]
  rw [integral_sub hfi hgi] at hz
  exact ⟨hfi, hgi, sub_eq_zero.mp hz⟩

end KnotHolonomy.Dots.Development.SphereIntegration
