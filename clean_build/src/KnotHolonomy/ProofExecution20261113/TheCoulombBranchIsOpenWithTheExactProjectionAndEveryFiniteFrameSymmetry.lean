import KnotHolonomy.ProofExecution20261113.TheActualBilateralGaugeCorrectionLinearizesOnAllThreeSlotsWithOneCommutatorBound
import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceHasItsActualPerturbedEndRestrictions
import KnotHolonomy.ProofExecution20261113.NativeBoundaryNormalFormDescentAndHessian
import KnotHolonomy.ProofExecution20261113.OriginalASDDiagonalBoundaryHasItsActualMeridionalCartanInvariants
import KnotHolonomy.ProofExecution20261113.OriginalCompactInteriorHolonomyNativeSupport
import KnotHolonomy.ProofExecution20261113.AControlledNonlinearNeumannCorrectionForTheEntireNegativePrincipalPart

noncomputable section
open Set Function Filter Topology Manifold MeasureTheory Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.GaugeGeometry KnotHolonomy.Dots.Development.ManifoldConnections KnotHolonomy.Dots.Development.ReferenceConnection KnotHolonomy.Dots.Development.SingularAnalysis KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone KnotHolonomy.Dots.Development.FixedConeBridge KnotHolonomy.Dots.Development.FixedConeFamilyBridge KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone KnotHolonomy.Unknotting.DiagramEquivalence KnotHolonomy.FullContracts20261013
open scoped Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise BigOperators Topology
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Dots.Development.RepresentationDeformation
open KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Family.KnotBoundaryTorus
open KnotHolonomy.Family
open KnotHolonomy.Dots.Development.SmoothTorusDescent
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 16500000
set_option maxRecDepth 14000
open KnotHolonomy.Dots.Development.BoundaryTransport (planeToTorus)
open KnotHolonomy.Analysis.SU2BoundaryAngular (transportPhase boundaryTransportMatrix)
open KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover

open KnotHolonomy.Dots.Development.BoundaryTransport
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
open KnotHolonomy.FullContracts20261013.BoundaryFloerGauge
open KnotHolonomy.ProofExecution20261113.B2853CompactTupleTransport
open scoped Classical
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open scoped unitInterval
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.FullContracts20261013.CobordismPerturbations
open KnotHolonomy.Dots.Development.GaugeGeometry
open scoped ENNReal NNReal ComplexConjugate
open KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement (act)
open KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace
open KnotHolonomy.Geometry
open KnotHolonomy.ProofExecution20261113.TheActualBilateralGaugeCorrectionLinearizesOnAllThreeSlotsWithOneCommutatorBound
open KnotHolonomy.ProofExecution20261113.AControlledNonlinearNeumannCorrectionForTheEntireNegativePrincipalPart

namespace KnotHolonomy.ProofExecution20261113.TheCoulombBranchIsOpenWithTheExactProjectionAndEveryFiniteFrameSymmetry

universe u


private theorem finite_frame_fixes_branch
    {E Γ : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype Γ]
    (U : Γ → E →L[ℝ] E) (t : ℝ) (ξ : ℝ → E) (F : ℝ × E → Prop)
    (hξ₀ : ξ t = 0) (hξ : ContinuousAt ξ t)
    (hExists : ∀ᶠ s in 𝓝 t, F (s, ξ s))
    (hUnique : ∀ᶠ p in 𝓝 (t, (0 : E)), F p ↔ ξ p.1 = p.2)
    (hPreserves : ∀ᶠ p in 𝓝 (t, (0 : E)), ∀ γ, F p → F (p.1, U γ p.2)) :
    ∀ᶠ s in 𝓝 t, ∀ γ, U γ (ξ s) = ξ s := by
  have hPath : Tendsto (fun s => (s, ξ s)) (𝓝 t) (𝓝 (t, (0 : E))) := by
    rw [← hξ₀]
    exact tendsto_id.prodMk_nhds hξ
  have hImage (γ : Γ) :
      Tendsto (fun s => (s, U γ (ξ s))) (𝓝 t) (𝓝 (t, (0 : E))) := by
    have hU : ContinuousAt (fun s => U γ (ξ s)) t :=
      (U γ).continuous.continuousAt.comp hξ
    have hSecond : Tendsto (fun s => U γ (ξ s)) (𝓝 t) (𝓝 (0 : E)) := by
      simpa only [hξ₀, map_zero] using hU.tendsto
    exact tendsto_id.prodMk_nhds hSecond
  have hMatches : ∀ᶠ s in 𝓝 t, ∀ γ, F (s, U γ (ξ s)) ↔ ξ s = U γ (ξ s) :=
    eventually_all.mpr (fun γ => (hImage γ).eventually hUnique)
  filter_upwards [hExists, hPath.eventually hPreserves, hMatches] with s hs hFrame hMatch
  intro γ
  exact ((hMatch γ).mp (hFrame γ hs)).symm

theorem the_actual_nearby_corrections_have_zero_neumann_part_and_fix_each_continuous_isotropy_action :
  ∀ (E V G : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup G] [NormedSpace ℝ G],
    ∀ (P : E →L[ℝ] E) (J : E →L[ℝ] V) (S : V →L[ℝ] E)
      (D : G →L[ℝ] V) (L R : G →L[ℝ] V →L[ℝ] V) (g : E → G),
      (∀ x, P (P x) = P x) → (∀ a, S (J a) = a) →
      D (g 0) = 0 → (∀ v, L (g 0) v = v) → (∀ v, R (g 0) v = v) →
      ContDiffAt ℝ 1 g 0 → (∀ x, S (D (fderiv ℝ g 0 x)) = P x) →
      let T := fun (a x : E) => S (R (g x) (L (g x) (J a) - D (g x)))
      ∃ r : ℝ, 0 < r ∧ ∀ δ : ℝ, 0 < δ → δ ≤ r →
        ∀ (A : ℝ → E) (t : ℝ), ContinuousAt A t → P (A t) = 0 → ‖A t‖ < δ →
        ∀ (Γ : Type u) [Fintype Γ] (U : Γ → E →L[ℝ] E),
          (∀ᶠ p in 𝓝 (t, (0 : E)), ∀ γ,
            P (T (A p.1) p.2) = 0 → P p.2 = p.2 →
              P (T (A p.1) (U γ p.2)) = 0 ∧ P (U γ p.2) = U γ p.2) →
          ∃ ξ : ℝ → E, ξ t = 0 ∧ ContinuousAt ξ t ∧
            (∀ᶠ s in 𝓝 t, P (T (A s) (ξ s)) = 0 ∧ P (ξ s) = ξ s ∧
              ‖T (A s) (ξ s)‖ < δ ∧ (∀ γ, U γ (ξ s) = ξ s) ∧
              ‖ξ s‖ ≤ (2 * ‖P‖ + 1) * ‖A s - A t‖) ∧
            ∀ᶠ p in 𝓝 (t, (0 : E)),
              (P (T (A p.1) p.2) = 0 ∧ P p.2 = p.2) ↔ ξ p.1 = p.2 := by
  intro E V G _ _ _ _ _ _ _ P J S D L R g hP hSJ hD hL hR hg hPrincipal
  dsimp only
  let T := fun (a x : E) => S (R (g x) (L (g x) (J a) - D (g x)))
  let Φ := fun (p : E × E) => P (T p.1 p.2) - (p.2 - P p.2)
  obtain ⟨hT, hEquation, C, hC, hSplit⟩ :=
    the_unconstrained_gauge_equation_has_identity_principal_part_and_one_bounded_bilinear_lower_term
      E V G P J S D L R g hP hSJ hD hL hR hg hPrincipal
  have hC₁ : 0 < C + 1 := by linarith
  let r := (1 / 2 : ℝ) / (C + 1)
  have hr : 0 < r := div_pos (by norm_num) hC₁
  refine ⟨r, hr, ?_⟩
  intro δ hδ hδr A t hA hKernel hNorm Γ _ U hFrame
  let a := A t
  let N := ContinuousLinearEquiv.refl ℝ E
  have hN : ‖N.symm.toContinuousLinearMap‖ ≤ 1 := by
    change ‖ContinuousLinearMap.id ℝ E‖ ≤ 1
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    simp

  obtain ⟨hSmooth, hFirst, Q, _, hBound, hSecond⟩ := hSplit a
  have hIdentity : T a 0 = a := (hT a).1
  have hProjectedBase : P (T a 0) = 0 := by
    rw [hIdentity]
    exact hKernel
  have hBase : Φ (a, 0) = 0 :=
    (hEquation a 0).mpr ⟨hProjectedBase, map_zero P⟩
  have hSmall : ‖N.symm.toContinuousLinearMap‖ * ‖Q‖ ≤ 1 / 2 := by
    have ha : ‖a‖ ≤ r := (le_of_lt hNorm).trans hδr
    calc
      ‖N.symm.toContinuousLinearMap‖ * ‖Q‖ ≤ 1 * ‖Q‖ :=
        mul_le_mul_of_nonneg_right hN (norm_nonneg _)
      _ = ‖Q‖ := one_mul _
      _ ≤ C * ‖a‖ := hBound
      _ ≤ (C + 1) * r := mul_le_mul (by linarith) ha (norm_nonneg _) hC₁.le
      _ = 1 / 2 := by
        dsimp [r]
        field_simp [hC₁.ne']

  obtain ⟨_, _, _, ψ, hψ₀, hψ, _, hψNear, hψUnique⟩ :=
    the_negative_neumann_principal_part_has_a_unique_quantitative_nonlinear_correction
      E E E N Q a Φ hBase hSmooth hSecond hSmall

  let ξ := fun s => ψ (A s)
  have hξ₀ : ξ t = 0 := hψ₀
  have hξ : ContinuousAt ξ t := hψ.continuousAt.comp hA
  have hPair : ContinuousAt (fun p : ℝ × E => (A p.1, p.2)) (t, (0 : E)) :=
    (hA.comp continuous_fst.continuousAt).prodMk continuous_snd.continuousAt
  have hLift :
      Tendsto (fun p : ℝ × E => (A p.1, p.2)) (𝓝 (t, (0 : E))) (𝓝 (a, (0 : E))) :=
    hPair.tendsto
  let F := fun p : ℝ × E => P (T (A p.1) p.2) = 0 ∧ P p.2 = p.2
  have hUnique : ∀ᶠ p in 𝓝 (t, (0 : E)), F p ↔ ξ p.1 = p.2 := by
    filter_upwards [hLift.eventually hψUnique] with p hp
    exact (hEquation (A p.1) p.2).symm.trans hp

  have hEstimate :
      ∀ᶠ s in 𝓝 t, F (s, ξ s) ∧ ‖ξ s‖ ≤ (2 * ‖P‖ + 1) * ‖A s - A t‖ := by
    rw [hFirst] at hψNear
    have hFactor : 2 * ‖N.symm.toContinuousLinearMap‖ * ‖P‖ + 1 ≤ 2 * ‖P‖ + 1 := by
      calc
        _ ≤ 2 * (1 : ℝ) * ‖P‖ + 1 :=
          add_le_add
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hN (show 0 ≤ (2 : ℝ) by norm_num)) (norm_nonneg P)) le_rfl
        _ = _ := by ring
    filter_upwards [hA.tendsto.eventually hψNear] with s hs
    exact ⟨(hEquation (A s) (ξ s)).mp hs.1,
      hs.2.trans (mul_le_mul_of_nonneg_right hFactor (norm_nonneg _))⟩

  have hCorrected : ContinuousAt (fun s => T (A s) (ξ s)) t := by
    have hAt : ContDiffAt ℝ 1 (fun p : E × E => T p.1 p.2) (A t, ξ t) := by
      rw [hξ₀]
      exact (hT a).2
    have hParameters :
        Tendsto (fun s => (A s, ξ s)) (𝓝 t) (𝓝 (A t, ξ t)) :=
      (hA.prodMk hξ).tendsto
    have hComposition := hAt.continuousAt.tendsto.comp hParameters
    exact hComposition
  have hAtMargin : ‖T (A t) (ξ t)‖ < δ := by
    rw [hξ₀]
    change ‖T a 0‖ < δ
    rw [hIdentity]
    exact hNorm
  have hNear : ∀ᶠ s in 𝓝 t, ‖T (A s) (ξ s)‖ < δ :=
    hCorrected.norm.tendsto.eventually (Iio_mem_nhds hAtMargin)

  have hPreserves : ∀ᶠ p in 𝓝 (t, (0 : E)), ∀ γ, F p → F (p.1, U γ p.2) :=
    hFrame.mono fun _ hp γ hF => hp γ hF.1 hF.2
  have hFixed : ∀ᶠ s in 𝓝 t, ∀ γ, U γ (ξ s) = ξ s :=
    finite_frame_fixes_branch U t ξ F hξ₀ hξ
      (hEstimate.mono fun _ hs => hs.1) hUnique hPreserves
  refine ⟨ξ, hξ₀, hξ, ?_, hUnique⟩
  filter_upwards [hEstimate, hNear, hFixed] with s hs hNears hFixs
  exact ⟨hs.1.1, hs.1.2, hNears, hFixs, hs.2⟩

end KnotHolonomy.ProofExecution20261113.TheCoulombBranchIsOpenWithTheExactProjectionAndEveryFiniteFrameSymmetry

