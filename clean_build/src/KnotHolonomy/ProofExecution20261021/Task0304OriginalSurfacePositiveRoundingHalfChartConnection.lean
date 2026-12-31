import KnotHolonomy.ProofExecution20261021.Task0304OriginalSliceRoundingHalfChartConnection

noncomputable section
open scoped Manifold ContDiff Topology
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 20000
universe u

namespace KnotHolonomy.ProofExecution20261021.Task0304OriginalSurfacePositiveRoundingHalfChartConnection

open Set Manifold IsManifold
open KnotHolonomy.Geometry
open SurfaceGenus SurfaceLocalGeometry SurfaceRelativeMorse
open SurfaceBoundaryAtlas SurfaceOuterCollarField SurfaceOuterCollar
open SurfaceNativeDiskRecognition
open KnotHolonomy.Dots.SharedGeometry
open Task0304OriginalSurfaceReparametrizedTwoSidedCutCollar
open Task0304OrientedRoundingEndpointInverses
open Task0304OriginalSliceRoundingHalfChartConnection

/-- Connect the same supplied rounded cylinder to the original positive-endpoint
surface, with its actual boundary parametrization. Both the cut collar and the
scalar inverse are produced here. The nonpositive half factors through the same
compact annulus, while the nonnegative half is the retained original surface. -/
theorem original_surface_positive_rounding_halfchart_connection
    (S : CompactOrientedSurface.{u})
    (ι : S.core.carrier → E4)
    (epsS : ℝ) (hepsS : 0 < epsS)
    (c : ℝ → ℝ × ℝ) (hc : ContDiff ℝ ∞ c)
    (hcSecondZero : ∀ r : ℝ, 1 ≤ r → (c r).2 = 0)
    (hcFirstDeriv : 0 < deriv (fun r : ℝ => (c r).1) 1) :
  let f := initialRelativeFunction (S := S.core.carrier)
  let bc := core_boundary_conditions S.core
  let epsF := collarWidth f bc
  let IF := ↥(Set.Icc (0 : ℝ) epsF)
  let IS := ↥(Set.Icc (0 : ℝ) epsS)
  let zeroS : IS := ⟨0, le_rfl, hepsS.le⟩
  let qF : Circle → Boundary (S := S.core.carrier) := fun z =>
    ⟨S.boundary.map z, by
      rw [← S.boundary.wholeBoundary]
      exact ⟨z, rfl⟩⟩
  ∀ (cF : ℝ → IF) (cS : ℝ → IS),
    (∀ r : ℝ, (cF r).val = (c r).1) →
    (∀ r : ℝ, (cS r).val = (c r).2) →
    ∀ J : Circle × (ℝ × (IF × IS)) → E4,
      (∀ (z : Circle) (t : IF),
        J (z, (0, (t, zeroS))) = ι (curve f bc (qF z, t.val))) →
      let H : Circle × ℝ → E4 := fun p =>
        J (p.1, (0, (cF p.2, cS p.2)))
      ContMDiff ((𝓡 1).prod (𝓘(ℝ))) 𝓘(ℝ, E4) ∞ H →
      Function.Injective H →
      (∀ p : Circle × ℝ, Function.Injective
        (mfderiv ((𝓡 1).prod (𝓘(ℝ))) 𝓘(ℝ, E4) H p)) →
      let a := (cF 1).val
      0 < a → a < epsF →
      ∃ eta0 : ℝ, 0 < eta0 ∧ eta0 < a ∧ eta0 < epsF - a ∧
        let T0 : TopologicalSpace.Opens ℝ := ⟨Ioo (-eta0) eta0, isOpen_Ioo⟩
        let U0 : TopologicalSpace.Opens S.core.carrier :=
          ⟨{p | |(1 - f p) - a| < eta0},
            isOpen_lt (((continuous_const.sub f.contMDiff.continuous).sub
              continuous_const).abs) continuous_const⟩
        ∃ D : Diffeomorph ((𝓡 1).prod (𝓘(ℝ))) boundaryModel
            (Circle × ↥T0) ↥U0 ∞,
          (∀ p : Circle × ↥T0,
            (D p).val = curve f bc (qF p.1, a + p.2.val)) ∧
          (∀ p : Circle × ↥T0, f (D p).val = 1 - (a + p.2.val)) ∧
          (∀ p : Circle × ↥T0, f (D p).val ≤ 1 - a ↔ 0 ≤ p.2.val) ∧
          ∃ (eta : ℝ) (heta : 0 < eta) (hetaeta0 : eta < eta0),
            ∃ V : TopologicalSpace.Opens ℝ, (1 : ℝ) ∈ V ∧
              (V : Set ℝ) ⊆ Ioo (0 : ℝ) 2 ∧
              let T : TopologicalSpace.Opens ℝ := ⟨Ioo (-eta) eta, isOpen_Ioo⟩
              ∃ rho : Diffeomorph 𝓘(ℝ) 𝓘(ℝ) ↥T ↥V ∞,
                (rho ⟨0, by constructor <;> linarith⟩ : ℝ) = 1 ∧
                (∀ s : ↥T, (cF (rho s)).val = a + s.val) ∧
                (∀ s : ↥T,
                  (s.val ≤ 0 ↔ (rho s : ℝ) ≤ 1) ∧
                  (0 ≤ s.val ↔ (1 : ℝ) ≤ (rho s : ℝ))) ∧
                let lift : ↥T → ↥T0 := fun s =>
                  ⟨s.val, by
                    obtain ⟨hslo, hshi⟩ := s.property
                    constructor <;> linarith⟩
                let G : Circle × ↥T → E4 := fun p => H (p.1, (rho p.2 : ℝ))
                let A := Circle × ↥(Set.Icc (-1 : ℝ) 1)
                let F : A → E4 := fun p => H (p.1, p.2.val)
                ContMDiff ((𝓡 1).prod (𝓘(ℝ))) 𝓘(ℝ, E4) ∞ G ∧
                  Function.Injective G ∧
                  (∀ p : Circle × ↥T, Function.Injective
                    (mfderiv ((𝓡 1).prod (𝓘(ℝ))) 𝓘(ℝ, E4) G p)) ∧
                  (∀ p : Circle × ↥T, 0 ≤ p.2.val →
                    G p = ι (D (p.1, lift p.2)).val) ∧
                  (∀ p : Circle × ↥T, p.2.val ≤ 0 →
                    ∃ r : ↥(Set.Icc (-1 : ℝ) 1), r.val = (rho p.2 : ℝ) ∧
                      G p = F (p.1, r)) := by
  classical
  intro f bc epsF IF IS zeroS qF cF cS hcF hcS J hfaceF H hH hHinj hHD a ha haeps
  obtain ⟨eta0, heta0, heta0a, heta0eps, D, hD, hDvalue, hretained⟩ :=
    original_surface_reparametrized_two_sided_cut_collar S
      (Diffeomorph.refl (𝓡 1) Circle ∞) a ha haeps
  refine ⟨eta0, heta0, heta0a, heta0eps, D, ?_, hDvalue, hretained, ?_⟩
  · intro p
    exact hD p
  · obtain ⟨eta, heta, hetaeta0, V, honeV, hVwindow,
      rho, hzero, hright, _hleft, horder⟩ :=
      positive_scalar_endpoint_inverse
        (fun r : ℝ => (c r).1 - (c 1).1) (hc.fst.sub contDiff_const)
        1 eta0 1 (by simp) (by simpa only [deriv_sub_const] using hcFirstDeriv)
        heta0 (by norm_num)
    norm_num at hVwindow
    refine ⟨eta, heta, hetaeta0, V, honeV, hVwindow, rho, hzero, ?_, ?_, ?_⟩
    · intro s
      have hs := hright s
      change (c (rho s)).1 - (c 1).1 = s.val at hs
      rw [← hcF (rho s), ← hcF 1] at hs
      change (cF (rho s)).val - a = s.val at hs
      linarith
    · intro s
      exact ⟨(horder s).2.1, (horder s).2.2⟩
    · intro lift G A F
      obtain ⟨hG, hGinj, hGD⟩ := rounding_halfchart_reparametrization
        _ V rho H hH hHinj hHD
      refine ⟨hG, hGinj, hGD, ?_, ?_⟩
      · intro p hp
        have hr : (1 : ℝ) ≤ (rho p.2 : ℝ) := (horder p.2).2.2.mp hp
        have hSzero : cS (rho p.2) = zeroS := by
          apply Subtype.ext
          change (cS (rho p.2)).val = 0
          rw [hcS]
          exact hcSecondZero (rho p.2) hr
        have hcoord : (cF (rho p.2)).val = a + p.2.val := by
          have hs := hright p.2
          change (c (rho p.2)).1 - (c 1).1 = p.2.val at hs
          rw [← hcF (rho p.2), ← hcF 1] at hs
          change (cF (rho p.2)).val - a = p.2.val at hs
          linarith
        change J (p.1, (0, (cF (rho p.2), cS (rho p.2)))) =
          ι (D (p.1, lift p.2)).val
        rw [hSzero, hfaceF, hD, hcoord]
        rfl
      · intro p hp
        have hhi : (rho p.2 : ℝ) ≤ 1 := (horder p.2).2.1.mp hp
        have hlo : (-1 : ℝ) ≤ (rho p.2 : ℝ) := by
          have hw := hVwindow (rho p.2).property
          linarith [hw.1]
        exact ⟨⟨(rho p.2 : ℝ), hlo, hhi⟩, rfl, rfl⟩

end KnotHolonomy.ProofExecution20261021.Task0304OriginalSurfacePositiveRoundingHalfChartConnection
