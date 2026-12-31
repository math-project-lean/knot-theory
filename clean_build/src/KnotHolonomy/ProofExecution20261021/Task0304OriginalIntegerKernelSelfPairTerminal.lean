import KnotHolonomy.ProofExecution20261021.Task0304OriginalRFAnnulusCollar
import KnotHolonomy.ProofExecution20261021.Task0304SameCollarRelativeClass
import KnotHolonomy.ProofExecution20261021.Task0304CollarGermBoundaryNonzero
import KnotHolonomy.ProofExecution20261021.Task0304BallSafeBoundaryH2Zero
import KnotHolonomy.ProofExecution20261021.Task0304BallSafeH2Consequences
import KnotHolonomy.ProofExecution20261021.Task0304OriginalRFKernelSelfPairZero
import KnotHolonomy.ProofExecution20261021.Task0304RetainedIntegralH1
import Batteries.Tactic.OpenPrivate

/-! SOURCE-ONLY terminal for the original genus-zero contradiction.
One actual collar family is chosen. The same W0, relative class, literal H,
raw annulus and original integral class are kept through the argument.
Native execution waits for Root gates, registration and accepted branch join. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
universe u
open CategoryTheory Set Function Filter
open scoped Manifold ContDiff _root_.Topology InnerProductSpace RealInnerProductSpace
open KnotHolonomy.Geometry
open KnotHolonomy.Unknotting.SphereChart (E4)
open KnotHolonomy.Geometry.SurfaceLocalGeometry
open KnotHolonomy.Family.DoubleTwistSeifertPositiveBandSurface
open KnotHolonomy.Handoff20261011
open KnotHolonomy.Handoff20261011.ClassicalGenusComparison
open KnotHolonomy.Handoff20261011.TargetConvention
open KnotHolonomy.Handoff20261011.IntegralSingularLoopClass
open KnotHolonomy.Handoff20261011.IntegralHurewiczPhysicalBasis
open KnotHolonomy.ProofContracts20261013.Classical
open KnotHolonomy.ProofExecution20261021.Task0304ActualPacketNormalPlanes
open KnotHolonomy.ProofExecution20261021.Task0304BallSafeDependentPacket
open KnotHolonomy.ProofExecution20261021.Task0304ActualH2BoundaryFilling
open KnotHolonomy.ProofExecution20261021.Task0304ActualSingularRelativePair
open KnotHolonomy.ProofExecution20261021.Task0304SameCollarRelativeClass
open KnotHolonomy.ProofExecution20261021.Task0304CollarGermBoundaryNonzero
open KnotHolonomy.ProofExecution20261021.Task0304BallSafeBoundaryH2Zero
open KnotHolonomy.ProofExecution20261021.Task0304BallSafeH2Consequences
open KnotHolonomy.ProofExecution20261021.Task0304RetainedIntegralH1
open KnotHolonomy.ProofExecution20261021.Task0304OriginalRFAnnulusCollar
  (ball_safe_packet_actual_original_rf_annulus_collar)
open private integral_loop_representative
  from KnotHolonomy.ProofExecution20261021.Task0304RetainedIntegralH1
open private same_original_rf_kernel_self_pair_zero rf_physical_map_defeq
  from KnotHolonomy.ProofExecution20261021.Task0304OriginalRFKernelSelfPairZero

namespace KnotHolonomy.ProofExecution20261021.Task0304OriginalIntegerKernelSelfPairTerminal

/-- The original Type-0 loop class is unchanged by the given ambient
homotopy from inclusion-after-retraction to the identity. -/
private theorem same_original_loopClassZ_after_retract
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (i : C(Y, X)) (r : C(X, Y))
    (hRet : (i.comp r).Homotopic (ContinuousMap.id X))
    (x : X) (γ : Path x x) :
    loopClassZ ((γ.map r.continuous).map i.continuous) =
      loopClassZ γ := by
  calc
    loopClassZ ((γ.map r.continuous).map i.continuous) =
        ((HnFunctorZ 1).map (TopCat.ofHom (i.comp r))).hom
          (loopClassZ γ) := by
      simpa only [Path.map_map] using
        (loopClassZ_map (i.comp r) γ).symm
    _ = ((HnFunctorZ 1).map (TopCat.ofHom (ContinuousMap.id X))).hom
          (loopClassZ γ) := by
      rw [Hn_map_eq_of_homotopic 1 hRet]
    _ = loopClassZ γ := by
      simpa only [Path.map_id] using
        (loopClassZ_map (ContinuousMap.id X) γ)

/-- The actual factorization is rewritten before comparing paths.
Both resulting integral classes live in Y, so no homology map between
the Type-0 RF carrier and the Type-u target is constructed. -/
private theorem same_ulift_loopClassZ_after_actual_factorization
    {X RF : Type} [TopologicalSpace X] [TopologicalSpace RF]
    {Y : Type u} [TopologicalSpace Y]
    (g : C(ULift.{u} X, Y)) (bRF : C(RF, Y)) (r : C(X, RF))
    (hBG : g =
      bRF.comp (r.comp
        (⟨ULift.down, continuous_uliftDown⟩ : C(ULift.{u} X, X))))
    (x : X) (γ : Path x x) :
    loopClassZ
        ((γ.map (continuous_uliftUp :
          Continuous (ULift.up : X → ULift.{u} X))).map g.continuous) =
      loopClassZ ((γ.map r.continuous).map bRF.continuous) := by
  rw [hBG]
  have hpath :
      (γ.map (continuous_uliftUp :
        Continuous (ULift.up : X → ULift.{u} X))).map
          (bRF.comp (r.comp
            (⟨ULift.down, continuous_uliftDown⟩ :
              C(ULift.{u} X, X)))).continuous =
        (γ.map r.continuous).map bRF.continuous := by
    ext t
    rfl
  rw [hpath]

/-- The unchanged original inputs force one nonzero class of the fixed
integral Gauss form to have zero self-pairing. -/
theorem original_genus_zero_has_nonzero_gauss_self_pair_zero :
  ∀ (e : (Plane × Plane) ≃L[ℝ] E4) (c : Plane ≃L[ℝ] ℂ)
    (m : ℕ) (hm : 0 < m) (h2 : 2 ≤ m)
    (w : ClassicalSliceWitness.{u} (targetKnot m))
    (P : BallSafeChosenPacket m hm h2 w)
    (gr0 : HasClassicalGenus w.surface.core 0),
    ∃ z : TargetSurfaceH1Z m hm,
      z ≠ 0 ∧ gaussBilinearForm m hm z z = 0 := by
  classical
  intro e c m hm h2 w P gr0
  obtain ⟨cSigma,hM,hiSmooth,hiImm,nu,J,PsiReg,hJ,hNuSmooth,hNuNormal,
    hNuContact,hClosedK,hPsiSmooth,hPsiAvoid,csW,hMW,C0,hC0,hM0,
    hCompact,hPath,hEmbedding,hBall,hSmooth,hRank,hBoundary,bC,hPhysical,hBSmooth,
    alpha,hAlphaCont,hAlphaNZ,hAlphaAnn,hAlphaNu,hAlphaJ,hContact,
    hWvec,hH,hKappa,hAlphaW,hHZero,hHBall,hHSphere,hHInterior,hDeriv,
    eps,heps,hepsOne,hSeparate,hRaw,hAnnulus,
    rho,hRho,Vc,Ccol,hCzero,hCphysical,hCoreRaw⟩ :=
      ball_safe_packet_actual_original_rf_annulus_collar e c m hm h2 w P
  letI : ChartedSpace Plane P.Sigma := cSigma
  letI : IsManifold (𝓡 2) ∞ P.Sigma := hM
  let S : Set E4 := P.K ∪ {x : E4 | ∃ hx : x ∉ P.K,
    PsiReg (ULift.up (⟨x,hx⟩ : {x : E4 // x ∉ P.K})) = 1}
  let W : Type u := ULift.{u} ↥S
  let incl : W → E4 := fun z => z.down.val
  letI : ChartedSpace (EuclideanHalfSpace 3) W := csW
  letI : IsManifold (𝓡∂ 3) ∞ W := hMW
  let W0 : Type u := ↥C0
  let incl0 : W0 → E4 := fun z => incl z.val
  let csW0 : ChartedSpace (EuclideanHalfSpace 3) W0 :=
    TopologicalSpace.Opens.instChartedSpace (H := EuclideanHalfSpace 3)
      (s := (⟨C0,hC0.isOpen⟩ : TopologicalSpace.Opens W))
  letI : ChartedSpace (EuclideanHalfSpace 3) W0 := csW0
  letI : IsManifold (𝓡∂ 3) ∞ W0 := hM0
  letI : CompactSpace W0 := hCompact
  letI : PathConnectedSpace W0 := hPath
  let n : W0 → E4 := fun z => (InnerProductSpace.toDual ℝ E4).symm (alpha z)
  let a : W0 → ℝ := fun z => ⟪incl0 z,n z⟫_ℝ
  let V : W0 → E4 := fun z => n z - a z • incl0 z
  let kappa : W0 → ℝ := fun z => 1 / (1 + 2 * |a z|)
  let Wvec : W0 → E4 := fun z => kappa z • V z
  let H : ℝ × W0 → E4 := fun q =>
    (Real.sqrt (1 + q.1 ^ 2 * ‖Wvec q.2‖ ^ 2))⁻¹ •
      (incl0 q.2 + q.1 • Wvec q.2)
  letI : T2Space W0 := inferInstance
  let A : Set W0 := ModelWithCorners.boundary («I» := (𝓡∂ 3)) W0
  let Ua : Set W0 :=
    (fun z : P.Sigma × ↥(Set.Ico (0 : ℝ) rho) => (Ccol z).val) ''
      {z | z.2.val < rho / 2}
  let K : Set W0 := Uaᶜ
  let pCollar : P.Sigma :=
    P.jA (ULift.up ((1 : Circle), ⟨0, by constructor <;> norm_num⟩))
  let rHalf : ↥(Set.Ico (0 : ℝ) rho) :=
    ⟨rho / 2, by constructor <;> linarith⟩
  let q : W0 := (Ccol (pCollar,rHalf)).val
  change IsOpen Ua ∧ IsCompact K ∧ A ⊆ Ua ∧ q ∈ K ∧ q ∉ A at hCoreRaw
  rcases hCoreRaw with ⟨hUa,hK,hAua,hqK,hqA⟩
  have hAClosed : IsClosed A := by
    change IsClosed (ModelWithCorners.boundary («I» := (𝓡∂ 3)) W0)
    rw [hBoundary]
    exact hClosedK.preimage hEmbedding.continuous
  let R : ModuleCat.{u} ℚ := ModuleCat.of ℚ (ULift.{u} ℚ)
  let PA := actualSingularPair W0 A
  -- These are property suppliers on the retained tuple, not new factories.
  have hXi := same_collar_relative_class_with_all_core_germs
    e incl0 hSmooth hRank alpha hAlphaCont hAlphaNZ hAlphaAnn
    P.Sigma rho hRho (Vc : Set W0) Vc.isOpen bC Ccol hCzero
  rcases hXi with ⟨hUaXi,hKXi,hAuaXi,hKInterior,xi,rA,hrA,hGerm⟩
  have hDeltaNZ : (PA.homologyδ R 3 2).hom xi ≠ 0 :=
    collar_germ_boundary_nonzero A hAClosed P.Sigma rho hRho
      (Vc : Set W0) Vc.isOpen bC Ccol hCzero pCollar
      xi (rA q hqK) (hrA q hqK) (hGerm q hqK)
  have hH2A : actualH2Functor.map (actualSubsetInclusion W0 A) = 0 :=
    ball_safe_nonzero_relative_boundary_forces_h2_inclusion_zero
      e c m hm h2 w P gr0 W0 A bC xi hDeltaNZ
  let b : C(P.Sigma,W0) :=
    ⟨fun p => (bC p).val,continuous_subtype_val.comp bC.continuous⟩
  have hbFactor : TopCat.ofHom b =
      (TopCat.ofHom bC.toContinuousMap) ≫ actualSubsetInclusion W0 A := by
    ext p
    rfl
  have hH2b : actualH2Functor.map (TopCat.ofHom b) = 0 := by
    rw [hbFactor,CategoryTheory.Functor.map_comp,hH2A,CategoryTheory.Limits.comp_zero]
  have hiRF : Continuous (fun p : ↥P.RF => P.iF p.val) := by
    have hc : Continuous (fun p : ↥P.RF => (p.val : PositiveCarrier m hm).val) :=
      continuous_subtype_val.comp continuous_subtype_val
    simpa only [rf_physical_map_defeq,Function.comp_def] using!
      OrientedSphereChart.ambientMap_contDiff.continuous.comp hc
  have hbRF : Continuous (fun p : ↥P.RF =>
      (bC (P.jF (ULift.up p))).val) := by
    apply hEmbedding.continuous_iff.mpr
    have hEq : (fun p : ↥P.RF => incl0 (bC (P.jF (ULift.up p))).val) =
        (fun p : ↥P.RF => P.iF p.val) := by
      funext p
      exact hPhysical (P.jF (ULift.up p))
    change Continuous (fun p : ↥P.RF => incl0 (bC (P.jF (ULift.up p))).val)
    rw [hEq]
    exact hiRF
  let bRF : C(↥P.RF,W0) := ⟨fun p => (bC (P.jF (ULift.up p))).val,hbRF⟩
  have hRFphys : ∀ p : ↥P.RF, incl0 (bRF p) = P.iF p.val := by
    intro p
    exact hPhysical (P.jF (ULift.up p))
  have hKernelSelf := same_original_rf_kernel_self_pair_zero m hm h2 w P W0
    incl0 hEmbedding hBall bRF hRFphys hContact alpha H hH hHZero hHBall hHSphere
    eps heps hepsOne hSeparate hAnnulus
  letI : PathConnectedSpace P.SF.core.carrier :=
    (show PathConnectedSpace P.SF.core.carrier from actualCarrier_pathConnectedSpace m hm)
  -- M158 retains its own literal c3/filling and original integral kernel together.
  have hM158 :=
    ball_safe_strong_half_bound_and_original_integral_kernel_of_zero_h2_map
      m hm h2 w P gr0 W0 b hH2b
  rcases hM158 with ⟨eF,hBoundaryF,hRetData⟩
  rcases hRetData with ⟨r,hr,hRet,hF0Data⟩
  rcases hF0Data with ⟨f0,hf0,hCommData⟩
  rcases hCommData with ⟨Hcomm,hGData⟩
  rcases hGData with ⟨g,hg,hLoopData⟩
  let xM := KnotHolonomy.Geometry.SurfaceClassificationHomology.actualModelVertex
    (LeanEval.Topology.ClassificationOfSurfaces.OrientableRel 1 1)
    (4 * ((1 : ℕ) : ℝ) + 3 * ((1 : ℕ) : ℝ)) (4 * ((0 : Fin 1).val : ℝ))
  let xF := eF.symm xM
  let EZF : H1Z (ULift.{u} P.SF.core.carrier) ≃ₗ[ℤ] TargetSurfaceH1Z m hm :=
    integralH1ULiftEquiv xF
  let phi : TargetSurfaceH1Z m hm →ₗ[ℤ] H1Z W0 :=
    (H1ZFunctor.map (TopCat.ofHom (b.comp g))).hom.comp EZF.symm.toLinearMap
  change
    (∀ gamma : Path xF xF,
      phi (loopClassZ gamma) =
        loopClassZ ((gamma.map continuous_uliftUp).map (b.comp g).continuous)) ∧ _
    at hLoopData
  rcases hLoopData with ⟨hLoop,hCycleData⟩
  rcases hCycleData with ⟨hc3Closed,hFillData,hHalf,hKernel⟩
  rcases hFillData with ⟨d3,hc3Fill⟩
  change ∃ z : TargetSurfaceH1Z m hm, z ≠ 0 ∧ phi z = 0 at hKernel
  rcases hKernel with ⟨z,hz,hphi⟩
  obtain ⟨gamma,hgamma⟩ := integral_loop_representative xF z
  let gammaRF : Path (r xF) (r xF) := gamma.map r.continuous
  have hGammaPhi : phi (loopClassZ gamma) = 0 := by
    rw [hgamma]
    exact hphi
  have hMappedLoopZero :
      loopClassZ ((gamma.map continuous_uliftUp).map (b.comp g).continuous) = 0 :=
    (hLoop gamma).symm.trans hGammaPhi
  have hBG : b.comp g =
      bRF.comp (r.comp
        (⟨ULift.down,continuous_uliftDown⟩ :
          C(ULift.{u} P.SF.core.carrier,P.SF.core.carrier))) := by
    apply ContinuousMap.ext
    intro p
    change (bC (g p)).val =
      (bC (P.jF (ULift.up (r p.down)))).val
    rw [hg p]
  have hKernelRF : loopClassZ (gammaRF.map bRF.continuous) = 0 :=
    (same_ulift_loopClassZ_after_actual_factorization
      (b.comp g) bRF r hBG xF gamma).symm.trans hMappedLoopZero
  have hOriginalClass :
      loopClassZ (gammaRF.map continuous_subtype_val) = z := by
    have hRetract := same_original_loopClassZ_after_retract
      (⟨Subtype.val,continuous_subtype_val⟩ : C(↥P.RF,P.SF.core.carrier))
      r hRet xF gamma
    exact hRetract.trans hgamma
  have hPair := hKernelSelf (r xF) gammaRF hKernelRF
  refine ⟨z,hz,?_⟩
  simpa only [hOriginalClass] using hPair

end KnotHolonomy.ProofExecution20261021.Task0304OriginalIntegerKernelSelfPairTerminal
