import KnotHolonomy.ProofExecution20261021.Task0304OriginalSurfaceReparametrizedTwoSidedCutCollar
import KnotHolonomy.ProofExecution20261021.Task0304OrientedRoundingEndpointInverses
import Mathlib.Geometry.Manifold.Immersion
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

noncomputable section
open scoped Manifold ContDiff Topology
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 20000
universe u

namespace KnotHolonomy.ProofExecution20261021.Task0304OriginalSliceRoundingHalfChartConnection

open Set Manifold IsManifold
open KnotHolonomy.Geometry
open SurfaceGenus SurfaceLocalGeometry SurfaceRelativeMorse
open SurfaceBoundaryAtlas SurfaceOuterCollarField SurfaceOuterCollar
open SurfaceNativeDiskRecognition
open KnotHolonomy.Dots.SharedGeometry
open Task0304OriginalSurfaceReparametrizedTwoSidedCutCollar
open Task0304OrientedRoundingEndpointInverses

private theorem inverse_open_parameter_derivative_injective
    (T V : TopologicalSpace.Opens ℝ)
    (rho : Diffeomorph 𝓘(ℝ) 𝓘(ℝ) ↥T ↥V ∞) (s : ↥T) :
    Function.Injective
      (mfderiv 𝓘(ℝ) 𝓘(ℝ) (fun t : ↥T => (rho t : ℝ)) s) := by
  have hval : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ (Subtype.val : ↥V → ℝ) :=
    contMDiff_subtype_val
  have hvalD : Function.Injective
      (mfderiv 𝓘(ℝ) 𝓘(ℝ) (Subtype.val : ↥V → ℝ) (rho s)) :=
    (IsImmersion.of_opens (I := 𝓘(ℝ)) (n := ∞) V).mfderiv_injective
      (by simp) (rho s)
  have hrhoD : Function.Injective
      (mfderiv 𝓘(ℝ) 𝓘(ℝ) rho s) :=
    (rho.toOpenPartialHomeomorph_mdifferentiable (by simp)).mfderiv_injective
      (by trivial)
  have hchain :
      mfderiv 𝓘(ℝ) 𝓘(ℝ) (fun t : ↥T => (rho t : ℝ)) s =
        (mfderiv 𝓘(ℝ) 𝓘(ℝ) (Subtype.val : ↥V → ℝ) (rho s)).comp
          (mfderiv 𝓘(ℝ) 𝓘(ℝ) rho s) :=
    mfderiv_comp s ((hval (rho s)).mdifferentiableAt (by simp))
      ((rho.contMDiff s).mdifferentiableAt (by simp))
  intro a b hab
  rw [hchain] at hab
  exact hrhoD (hvalD hab)

/-- Reparametrizing the already supplied ambient cylinder by an actual local inverse
preserves smoothness and both forms of injectivity. This chooses no new cylinder. -/
theorem rounding_halfchart_reparametrization
    (T V : TopologicalSpace.Opens ℝ)
    (rho : Diffeomorph 𝓘(ℝ) 𝓘(ℝ) ↥T ↥V ∞)
    (H : Circle × ℝ → E4)
    (hH : ContMDiff ((𝓡 1).prod (𝓘(ℝ))) 𝓘(ℝ, E4) ∞ H)
    (hHinj : Function.Injective H)
    (hHD : ∀ p : Circle × ℝ, Function.Injective
      (mfderiv ((𝓡 1).prod (𝓘(ℝ))) 𝓘(ℝ, E4) H p)) :
    let G : Circle × ↥T → E4 := fun p => H (p.1, (rho p.2 : ℝ))
    ContMDiff ((𝓡 1).prod (𝓘(ℝ))) 𝓘(ℝ, E4) ∞ G ∧
      Function.Injective G ∧
      ∀ p : Circle × ↥T, Function.Injective
        (mfderiv ((𝓡 1).prod (𝓘(ℝ))) 𝓘(ℝ, E4) G p) := by
  intro G
  let I := (𝓡 1).prod (𝓘(ℝ))
  let r : ↥T → ℝ := fun s => (rho s : ℝ)
  let i : Circle × ↥T → Circle × ℝ := fun p => (p.1, r p.2)
  have hr : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ r :=
    contMDiff_subtype_val.comp rho.contMDiff
  have hi : ContMDiff I I ∞ i := contMDiff_id.prodMap hr
  have hG : ContMDiff I 𝓘(ℝ, E4) ∞ G := hH.comp hi
  have hiinj : Function.Injective i := by
    intro a b hab
    have hfst := congrArg Prod.fst hab
    have hsnd := congrArg Prod.snd hab
    exact Prod.ext hfst (rho.injective (Subtype.ext hsnd))
  refine ⟨hG, fun a b hab => hiinj (hHinj hab), ?_⟩
  intro p
  have hiD : Function.Injective (mfderiv I I i p) := by
    have hid : MDifferentiableAt (𝓡 1) (𝓡 1) (@id Circle) p.1 :=
      mdifferentiableAt_id
    have hrd : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ) r p.2 :=
      (hr p.2).mdifferentiableAt (by simp)
    have hfun : i = Prod.map (@id Circle) r := rfl
    rw [hfun, mfderiv_prodMap hid hrd, mfderiv_id]
    intro a b hab
    change (a.1, (mfderiv 𝓘(ℝ) 𝓘(ℝ) r p.2) a.2) =
      (b.1, (mfderiv 𝓘(ℝ) 𝓘(ℝ) r p.2) b.2) at hab
    have hcomponents := Prod.mk.inj hab
    exact Prod.ext hcomponents.1
      (inverse_open_parameter_derivative_injective T V rho p.2 hcomponents.2)
  have hchain : mfderiv I 𝓘(ℝ, E4) G p =
      (mfderiv I 𝓘(ℝ, E4) H (i p)).comp (mfderiv I I i p) :=
    mfderiv_comp p ((hH (i p)).mdifferentiableAt (by simp))
      ((hi p).mdifferentiableAt (by simp))
  intro a b hab
  rw [hchain] at hab
  exact hiD ((hHD (i p)) hab)

/-- Connect the supplied original surface, its supplied boundary parametrization,
and the supplied rounded cylinder at the slice endpoint. The scalar inverse is
produced here from the same profile; it is not assumed. The original collar is
only restricted in its scalar coordinate. No extension of `e` over `S` is used. -/
theorem original_surface_rounding_halfchart_connection
    (S : CompactOrientedSurface.{u})
    (e : Circle ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Circle)
    (ι : S.core.carrier → E4)
    (epsF : ℝ) (hepsF : 0 < epsF)
    (c : ℝ → ℝ × ℝ) (hc : ContDiff ℝ ∞ c)
    (hcFirstZero : ∀ r : ℝ, r ≤ -1 → (c r).1 = 0)
    (hcSecondDeriv : deriv (fun r : ℝ => (c r).2) (-1) < 0) :
  let f := initialRelativeFunction (S := S.core.carrier)
  let bc := core_boundary_conditions S.core
  let epsS := collarWidth f bc
  let IF := ↥(Set.Icc (0 : ℝ) epsF)
  let IS := ↥(Set.Icc (0 : ℝ) epsS)
  let zeroF : IF := ⟨0, le_rfl, hepsF.le⟩
  let qS : Circle → Boundary (S := S.core.carrier) := fun z =>
    ⟨S.boundary.map (e z), by
      rw [← S.boundary.wholeBoundary]
      exact ⟨e z, rfl⟩⟩
  ∀ (cF : ℝ → IF) (cS : ℝ → IS),
    (∀ r : ℝ, (cF r).val = (c r).1) →
    (∀ r : ℝ, (cS r).val = (c r).2) →
    ∀ J : Circle × (ℝ × (IF × IS)) → E4,
      (∀ (z : Circle) (t : IS),
        J (z, (0, (zeroF, t))) = ι (curve f bc (qS z, t.val))) →
      let H : Circle × ℝ → E4 := fun p =>
        J (p.1, (0, (cF p.2, cS p.2)))
      ContMDiff ((𝓡 1).prod (𝓘(ℝ))) 𝓘(ℝ, E4) ∞ H →
      Function.Injective H →
      (∀ p : Circle × ℝ, Function.Injective
        (mfderiv ((𝓡 1).prod (𝓘(ℝ))) 𝓘(ℝ, E4) H p)) →
      let a := (cS (-1)).val
      0 < a → a < epsS →
      ∃ eta0 : ℝ, 0 < eta0 ∧ eta0 < a ∧ eta0 < epsS - a ∧
        let T0 : TopologicalSpace.Opens ℝ := ⟨Ioo (-eta0) eta0, isOpen_Ioo⟩
        let U0 : TopologicalSpace.Opens S.core.carrier :=
          ⟨{p | |(1 - f p) - a| < eta0},
            isOpen_lt (((continuous_const.sub f.contMDiff.continuous).sub
              continuous_const).abs) continuous_const⟩
        ∃ D : Diffeomorph ((𝓡 1).prod (𝓘(ℝ))) boundaryModel
            (Circle × ↥T0) ↥U0 ∞,
          (∀ p : Circle × ↥T0,
            (D p).val = curve f bc (qS p.1, a + p.2.val)) ∧
          (∀ p : Circle × ↥T0, f (D p).val = 1 - (a + p.2.val)) ∧
          (∀ p : Circle × ↥T0, f (D p).val ≤ 1 - a ↔ 0 ≤ p.2.val) ∧
          ∃ (eta : ℝ) (heta : 0 < eta) (hetaeta0 : eta < eta0),
            ∃ V : TopologicalSpace.Opens ℝ, (-1 : ℝ) ∈ V ∧
              (V : Set ℝ) ⊆ Ioo (-2 : ℝ) 0 ∧
              let T : TopologicalSpace.Opens ℝ := ⟨Ioo (-eta) eta, isOpen_Ioo⟩
              ∃ rho : Diffeomorph 𝓘(ℝ) 𝓘(ℝ) ↥T ↥V ∞,
                (rho ⟨0, by constructor <;> linarith⟩ : ℝ) = -1 ∧
                (∀ s : ↥T, (cS (rho s)).val = a + s.val) ∧
                (∀ s : ↥T,
                  (s.val ≤ 0 ↔ (-1 : ℝ) ≤ (rho s : ℝ)) ∧
                  (0 ≤ s.val ↔ (rho s : ℝ) ≤ -1)) ∧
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
  intro f bc epsS IF IS zeroF qS cF cS hcF hcS J hfaceS H hH hHinj hHD a ha haeps
  obtain ⟨eta0, heta0, heta0a, heta0eps, D, hD, hDvalue, hretained⟩ :=
    original_surface_reparametrized_two_sided_cut_collar S e a ha haeps
  refine ⟨eta0, heta0, heta0a, heta0eps, D, hD, hDvalue, hretained, ?_⟩
  obtain ⟨eta, heta, hetaeta0, V, hminusV, hVwindow,
    rho, hzero, hright, _hleft, horder⟩ :=
    negative_scalar_endpoint_inverse
      (fun r : ℝ => (c r).2 - (c (-1)).2) (hc.snd.sub contDiff_const)
      (-1) eta0 1 (by simp) (by simpa only [deriv_sub_const] using hcSecondDeriv)
      heta0 (by norm_num)
  refine ⟨eta, heta, hetaeta0, V, hminusV, ?_, rho, hzero, ?_, ?_, ?_⟩
  · norm_num at hVwindow
    exact hVwindow
  · intro s
    have hs := hright s
    change (c (rho s)).2 - (c (-1)).2 = s.val at hs
    rw [← hcS (rho s), ← hcS (-1)] at hs
    change (cS (rho s)).val - a = s.val at hs
    linarith
  · intro s
    exact ⟨(horder s).2.1, (horder s).2.2⟩
  · intro lift G A F
    obtain ⟨hG, hGinj, hGD⟩ := rounding_halfchart_reparametrization
      _ V rho H hH hHinj hHD
    refine ⟨hG, hGinj, hGD, ?_, ?_⟩
    · intro p hp
      have hr : (rho p.2 : ℝ) ≤ -1 := (horder p.2).2.2.mp hp
      have hFzero : cF (rho p.2) = zeroF := by
        apply Subtype.ext
        change (cF (rho p.2)).val = 0
        rw [hcF]
        exact hcFirstZero (rho p.2) hr
      have hcoord : (cS (rho p.2)).val = a + p.2.val := by
        have hs := hright p.2
        change (c (rho p.2)).2 - (c (-1)).2 = p.2.val at hs
        rw [← hcS (rho p.2), ← hcS (-1)] at hs
        change (cS (rho p.2)).val - a = p.2.val at hs
        linarith
      change J (p.1, (0, (cF (rho p.2), cS (rho p.2)))) =
        ι (D (p.1, lift p.2)).val
      rw [hFzero, hfaceS, hD, hcoord]
    · intro p hp
      have hlo : (-1 : ℝ) ≤ (rho p.2 : ℝ) := (horder p.2).2.1.mp hp
      have hhi : (rho p.2 : ℝ) ≤ 1 := by
        have hw := hVwindow (rho p.2).property
        linarith [hw.2]
      exact ⟨⟨(rho p.2 : ℝ), hlo, hhi⟩, rfl, rfl⟩

end KnotHolonomy.ProofExecution20261021.Task0304OriginalSliceRoundingHalfChartConnection

