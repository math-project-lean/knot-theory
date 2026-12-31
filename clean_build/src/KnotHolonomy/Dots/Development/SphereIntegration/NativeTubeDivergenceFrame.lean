import KnotHolonomy.Dots.Development.SphereIntegration.NativeTubeFrameDensity
import KnotHolonomy.Dots.Development.SphereIntegration.ConeCovariantPointwise
import KnotHolonomy.Dots.Development.SphereIntegration.ConeFrameDivergenceAlgebra
import KnotHolonomy.Dots.Development.SphereIntegration.ConeSmoothDivergence
import KnotHolonomy.Dots.Development.SphereIntegration.ConeOneFormPairing

/-! Exact ordinary divergence in the actual moving tube frame, with all density derivatives retained. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Set Function Module Manifold Bundle Filter Topology
open scoped Manifold ContDiff
namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Dots.Development.GaugeGeometry

def nativeTubeFrameDivergenceCoefficient (K : Representative) (nu : ℝ) (z₀ : Circle)
    (p : Complement K) (j : Fin 3) : ℝ :=
  (nativeConeCoordinateDensity K nu z₀ p)⁻¹ * ∑ i : Fin 3,
    mvfderiv (𝓡 3) (fun q => nativeConeCoordinateDensity K nu z₀ q * nativeTubeFrameCoordinates K nu z₀ q j i)
      p (complementCoordinateFrame K z₀ p (Pi.single i 1))

/-- A genuine neighborhood stays in the actual inner product-cone region. -/
theorem eventually_nativeTube_inner (K : Representative) {p : Complement K}
    (hp : p ∈ puncturedTube K) (hr : ‖(tubeInverse K p).2‖ < innerRadius K) :
    ∀ᶠ q in 𝓝 p, q ∈ puncturedTube K ∧ ‖(tubeInverse K q).2‖ ≤ innerRadius K := by
  have hR := ((innerRadius_lt_outerRadius K).trans (outerRadius_lt_tubeRadius K)).le
  have hball : p ∈ complementTubeBall K (innerRadius K) :=
    (mem_complementTubeBall_iff K hR p).mpr ⟨hp, hr⟩
  filter_upwards [(complementTubeBall_isOpen K hR).mem_nhds hball] with q hq
  have h := (mem_complementTubeBall_iff K hR q).mp hq
  exact ⟨h.1, h.2.le⟩

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Literal moving-frame divergence; the scalar frame correction is still the actual density derivative. -/
theorem coneSmoothCoordinateDivergence_tubeFrame (K : Representative) {nu : ℝ} (hnu : 0 < nu)
    (z₀ : Circle) (cov : CovariantDerivative (𝓡 3) V (Bundle.Trivial (Complement K) V))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞)
    (α : ConeSmoothOneForm K V) {p : Complement K} (hp : p ∈ puncturedTube K)
    (hr : ‖(tubeInverse K p).2‖ < innerRadius K) :
    coneSmoothCoordinateDivergence K hnu.ne' z₀ cov hcov α p =
      (∑ j : Fin 3, cov (fun q => α q (nativeTubeConeVectorField K nu j q)) p (nativeTubeConeVectorField K nu j p)) +
      ∑ j : Fin 3, nativeTubeFrameDivergenceCoefficient K nu z₀ p j • α p (nativeTubeConeVectorField K nu j p) := by
  let D := nativeConeCoordinateDensity K nu z₀
  let C (j i : Fin 3) (q : Complement K) := nativeTubeFrameCoordinates K nu z₀ q j i
  let a (j : Fin 3) (q : Complement K) := α q (nativeTubeConeVectorField K nu j q)
  let γ (i j : Fin 3) (q : Complement K) := (D q * C j i q) • a j q
  let δ (i : Fin 3) (q : Complement K) := D q • α q (nativeConeRaisedCoordinate K nu z₀ q i)
  have hD : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ D p := nativeConeCoordinateDensity_contMDiff K hnu.ne' z₀ p
  have hC (j i : Fin 3) : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ (C j i) p :=
    nativeTubeFrameCoordinates_contMDiffAt K nu z₀ hp j i
  have ha (j : Fin 3) : ContMDiffAt (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, V)) ∞
      (fun q => (⟨q, a j q⟩ : TotalSpace V (Bundle.Trivial (Complement K) V))) p :=
    coneOneFormApplied_contMDiffAt K α _ p (nativeTubeConeVectorField_contMDiffAt K nu hp j)
  have hγ (i j : Fin 3) : ContMDiffAt (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, V)) ∞
      (fun q => (⟨q, γ i j q⟩ : TotalSpace V (Bundle.Trivial (Complement K) V))) p :=
    (hD.mul (hC j i)).smul_section (ha j)
  have hδ (i : Fin 3) : ContMDiffAt (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, V)) ∞
      (fun q => (⟨q, δ i q⟩ : TotalSpace V (Bundle.Trivial (Complement K) V))) p :=
    hD.smul_section (coneOneFormApplied_contMDiffAt K α _ p (nativeConeRaisedCoordinate_contMDiff K hnu.ne' z₀ i p))
  have he (i : Fin 3) : ∀ᶠ q in 𝓝 p, δ i q = ∑ j : Fin 3, γ i j q := by
    filter_upwards [eventually_nativeTube_inner K hp hr] with q hq
    change D q • α q (nativeConeRaisedCoordinate K nu z₀ q i) = _
    rw [nativeConeRaisedCoordinate_tubeFrame K hnu z₀ hq.1 hq.2]
    simp only [map_sum, map_smul, Finset.smul_sum, smul_smul]
    rfl
  have hc (i : Fin 3) : cov (δ i) p = cov (fun q => ∑ j : Fin 3, γ i j q) p :=
    cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      ((hδ i).mdifferentiableAt (by simp))
      ((ContMDiffAt.sum_section (fun j (_ : j ∈ Finset.univ) => hγ i j)).mdifferentiableAt (by simp))
      (by simp) (he i)
  have hrow (i : Fin 3) : cov (δ i) p (complementCoordinateFrame K z₀ p (Pi.single i 1)) =
      ∑ j : Fin 3, ((D p * C j i p) • cov (a j) p (complementCoordinateFrame K z₀ p (Pi.single i 1)) +
        mvfderiv (𝓡 3) (fun q => D q * C j i q) p (complementCoordinateFrame K z₀ p (Pi.single i 1)) • a j p) := by
    rw [hc, coneCovariant_sum_three K cov (γ i) p (hγ i)]
    apply Finset.sum_congr rfl
    intro j _
    exact coneCovariant_smul_apply K cov _ _ p ((hD.mul (hC j i)).mdifferentiableAt (by simp))
      ((ha j).mdifferentiableAt (by simp)) _
  rw [coneSmoothCoordinateDivergence_apply]
  change (D p)⁻¹ • (∑ i : Fin 3, cov (δ i) p (complementCoordinateFrame K z₀ p (Pi.single i 1))) = _
  simp only [hrow]
  apply coneFrameDivergence_sum (D p) (nativeConeCoordinateDensity_pos K hnu.ne' z₀ p).ne'
    (fun j i => C j i p) _ (fun j => a j p) (fun j => (cov (a j) p).toLinearMap)
    (fun i => complementCoordinateFrame K z₀ p (Pi.single i 1)) (fun j => nativeTubeConeVectorField K nu j p)
  intro j
  exact nativeCoordinateFrame_expansion K z₀ p (nativeTubeConeVectorField K nu j p)

end KnotHolonomy.Dots.Development.SphereIntegration
