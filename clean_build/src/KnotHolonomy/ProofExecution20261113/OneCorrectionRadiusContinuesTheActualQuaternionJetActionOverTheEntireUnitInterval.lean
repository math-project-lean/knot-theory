import KnotHolonomy.ProofExecution20261113.TheThreeComponentCoulombActionRealizesTheBilateralImplicitCorrectionWithItsTrueProjection
import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceHasItsActualPerturbedEndRestrictions
import KnotHolonomy.ProofExecution20261113.NativeBoundaryNormalFormDescentAndHessian
import KnotHolonomy.ProofExecution20261113.OriginalASDDiagonalBoundaryHasItsActualMeridionalCartanInvariants
import KnotHolonomy.ProofExecution20261113.OriginalCompactInteriorHolonomyNativeSupport
import KnotHolonomy.ProofExecution20261113.FiniteSymmetricSmallGaugeCorrectionsContinueAcrossEveryConnectedParameterInterval
import KnotHolonomy.ProofExecution20261113.TheActualBilateralGaugeCorrectionLinearizesOnAllThreeSlotsWithOneCommutatorBound
import KnotHolonomy.ProofExecution20261113.AControlledNonlinearNeumannCorrectionForTheEntireNegativePrincipalPart
import KnotHolonomy.ProofExecution20261113.TheCoulombBranchIsOpenWithTheExactProjectionAndEveryFiniteFrameSymmetry
import KnotHolonomy.ProofExecution20261113.TheBilateralGaugeActionAdmitsTheOriginalConnectedPathMethodWithOneUniformOpenRadius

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
open KnotHolonomy.ProofExecution20261113.TheThreeComponentCoulombActionRealizesTheBilateralImplicitCorrectionWithItsTrueProjection
open KnotHolonomy.ProofExecution20261113.FiniteSymmetricSmallGaugeCorrectionsContinueAcrossEveryConnectedParameterInterval
open KnotHolonomy.ProofExecution20261113.TheActualBilateralGaugeCorrectionLinearizesOnAllThreeSlotsWithOneCommutatorBound
open KnotHolonomy.ProofExecution20261113.AControlledNonlinearNeumannCorrectionForTheEntireNegativePrincipalPart
open KnotHolonomy.ProofExecution20261113.TheCoulombBranchIsOpenWithTheExactProjectionAndEveryFiniteFrameSymmetry
open KnotHolonomy.ProofExecution20261113.TheBilateralGaugeActionAdmitsTheOriginalConnectedPathMethodWithOneUniformOpenRadius

namespace KnotHolonomy.ProofExecution20261113.OneCorrectionRadiusContinuesTheActualQuaternionJetActionOverTheEntireUnitInterval

universe u

theorem the_actual_three_slot_projection_continues_every_symmetry_stable_gauge_orbit_with_one_radius :
  ∀ (X H : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H],
    let Y₀ := X × H
    let E := Fin 3 → H
    let V := Fin 4 → H
    let G := Fin 4 → Y₀
    let inj := fun (a : E) => Fin.cases (motive := fun _ : Fin 4 => H) 0 a
    let im := fun (z : V) (i : Fin 3) => z i.succ
    let d := fun (x : G) (j : Fin 4) => (x j).2
    let adj := fun (x : G) (j : Fin 4) => if j = 0 then x j else -x j
    ∀ (e₀ : X) (L : H →L[ℝ] X) (R : H →L[ℝ] H)
      (L₁ R₁ : G →L[ℝ] V →L[ℝ] V) (g : E → G),
      (∀ z, R (R z) = R z) →
      (∀ y, L₁ (Pi.single 0 (e₀,0)) y = y ∧ R₁ (Pi.single 0 (e₀,0)) y = y) →
      g 0 = Fin.cases (motive := fun _ : Fin 4 => Y₀) (e₀,0) (fun _ => 0) →
      ContDiffAt ℝ 1 g 0 →
      (∀ x, fderiv ℝ g 0 x = Fin.cases (motive := fun _ : Fin 4 => Y₀) 0
          (fun i => (L (R (x i)), R (x i)))) →
      let π₀ := fun (a : E) (i : Fin 3) => R (a i)
      let act := fun (x : G) (a : E) => im (R₁ (adj x) (L₁ x (inj a) - d x))
      let T := fun (a v : E) => act (g v) a
      ∃ r : ℝ, 0 < r ∧ ∀ δ : ℝ, 0 < δ → δ ≤ r →
        ∀ (Γ : Type u) [Fintype Γ] (U : Γ → E →L[ℝ] E) (D₀ : Set E) (G₀ : Set G),
          g 0 ∈ G₀ →
          (∀ x ∈ G₀, ∀ a ∈ D₀, act x a ∈ D₀) →
          (∀ x ∈ G₀, ∀ y ∈ G₀, ∃ z ∈ G₀, ∀ a ∈ D₀, act z a = act x (act y a)) →
          (∀ᶠ v in 𝓝 (0 : E), π₀ v = v → (∀ γ, U γ v = v) → g v ∈ G₀) →
          (∀ᶠ v in 𝓝 (0 : E), ∀ a ∈ D₀, ∀ γ,
            π₀ (T a v) = 0 → π₀ v = v → π₀ (T a (U γ v)) = 0 ∧ π₀ (U γ v) = U γ v) →
          let sol := fun (a : E) x => x ∈ G₀ ∧ π₀ (act x a) = 0 ∧ ‖act x a‖ ≤ δ
          IsClosed {a | a ∈ D₀ ∧ ∃ x, sol a x} →
          ∀ (A : ℝ → E) (h : ℝ → ℝ), Continuous A → A 0 = 0 →
            (∀ t, A t ∈ D₀) →
            (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x, sol (A t) x → ‖act x (A t)‖ ≤ h t ∧ h t < δ) →
            ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ x, sol (A t) x ∧
              ‖act x (A t)‖ ≤ h t ∧ ‖act x (A t)‖ < δ := by
  intro X H _ _ _ _ _ Y₀ E V G inj im d adj e₀ L R L₁ R₁ g
    hR hMultiply hgZero hgSmooth hgDerivative π₀ act T
  obtain ⟨P, J, S, D, B, hPPoint, _hJ, _hS, _hD, _hB, hPIdem, hSJ,
    hDZero, hLeftIdentity, hRightIdentity, hPrincipal, hActPoint, hActIdentity,
    _hPNorm, _hJNorm, _hSNorm, _hDBNorm⟩ :=
    the_four_concrete_first_jet_operators_realize_the_neumann_projection_and_signed_right_action
      X H e₀ L R L₁ R₁ g hR hMultiply hgZero hgSmooth hgDerivative

  have hProjection : (P : E → E) = π₀ := funext hPPoint
  have hAction : (fun (x : G) (a : E) => S (B x (L₁ x (J a) - D x))) = act :=
    funext fun x => funext (hActPoint x)
  have hProjectionApply (a : E) := congrFun hProjection a
  have hActionApply (x : G) (a : E) := congrFun (congrFun hAction x) a
  have hContinue :=
    the_bilateral_implicit_correction_propagates_the_actual_small_coulomb_solutions_along_the_connected_path
      E V G P J S D L₁ B g hPIdem hSJ hDZero hLeftIdentity hRightIdentity hgSmooth hPrincipal
  simp only [hProjectionApply, hActionApply] at hContinue

  obtain ⟨r, hr, hRadius⟩ := hContinue
  refine ⟨r, hr, ?_⟩
  intro δ hδ hδr Γ _ U D₀ G₀ hgMember hInvariant hCompose hNearby hSym sol
    hClosed A h hContinuous hAZero hPathMem hBound
  have hInterval : IsPreconnected (Set.Icc (0 : ℝ) 1) :=
    (convex_Icc (0 : ℝ) 1).isPreconnected
  have hSeedAction : act (g 0) (A 0) = (0 : E) :=
    (hActIdentity (A 0)).trans hAZero
  have hSeed : ∃ t ∈ Set.Icc (0 : ℝ) 1, ∃ x, sol (A t) x := by
    refine ⟨0, ⟨le_rfl, zero_le_one⟩, g 0, hgMember, ?_, ?_⟩
    · show π₀ (act (g 0) (A 0)) = 0
      rw [hSeedAction]
      exact (hProjectionApply 0).symm.trans P.map_zero
    · show ‖act (g 0) (A 0)‖ ≤ δ
      rw [hSeedAction, norm_zero]
      exact hδ.le
  exact (hRadius δ hδ hδr Γ U D₀ G₀ hInvariant hCompose hNearby hSym hClosed
    (Set.Icc (0 : ℝ) 1) A h hInterval hContinuous hPathMem hBound hSeed).1

end KnotHolonomy.ProofExecution20261113.OneCorrectionRadiusContinuesTheActualQuaternionJetActionOverTheEntireUnitInterval
