import KnotHolonomy.ProofExecution20261021.Task0304ActualPageBoundaryFactoryRecovery
import Batteries.Tactic.OpenPrivate

/-! M619 SOURCE ONLY. ONE actual M604 full producer, SAME recovered csW/b/C0/
literal OpensCS/bC. Only rank, actual coorientation and positive subatlases are
added. No identification with old opaque M549/M555 witnesses, no outward class
or fundamental-class claim, and no native/import execution has been performed. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
universe u
open Set Function Filter
open scoped Manifold ContDiff Topology
open KnotHolonomy.Unknotting.SphereChart (E4)

open private actual_open_submanifold
  from KnotHolonomy.ProofExecution20261021.Task0304ActualCompactConnectedPage

namespace M619RecoveredAmbientRank

private theorem actual_recovered_inclusion_mfderiv_injective
    {W : Type u} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 3) W]
    [IsManifold (𝓡∂ 3) ∞ W]
    (incl : W → E4) (hIncl : ContMDiff (𝓡∂ 3) 𝓘(ℝ,E4) ∞ incl)
    (Rambient : W → E4 → EuclideanSpace ℝ (Fin 3))
    (hRecovery : ∀ w : W, ContDiffAt ℝ ∞ (Rambient w) (incl w) ∧
      ∀ᶠ q in 𝓝 w, Rambient w (incl q) = extChartAt (𝓡∂ 3) w q) :
    ∀ w : W, Function.Injective (mfderiv (𝓡∂ 3) 𝓘(ℝ,E4) incl w) := by
  intro w
  have hRmd : MDifferentiableAt 𝓘(ℝ,E4) 𝓘(ℝ,EuclideanSpace ℝ (Fin 3))
      (Rambient w) (incl w) :=
    (hRecovery w).1.contMDiffAt.mdifferentiableAt (by simp)
  have hInclmd : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ,E4) incl w :=
    hIncl.mdifferentiableAt (by simp)
  let B : EuclideanSpace ℝ (Fin 3) →L[ℝ] E4 :=
    mfderiv (𝓡∂ 3) 𝓘(ℝ,E4) incl w
  let A : E4 →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    mfderiv 𝓘(ℝ,E4) 𝓘(ℝ,EuclideanSpace ℝ (Fin 3)) (Rambient w) (incl w)
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    mfderiv (𝓡∂ 3) 𝓘(ℝ,EuclideanSpace ℝ (Fin 3)) (Rambient w ∘ incl) w
  let D : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    mfderiv (𝓡∂ 3) 𝓘(ℝ,EuclideanSpace ℝ (Fin 3)) (extChartAt (𝓡∂ 3) w) w
  let T : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (tangentSpaceCast 𝓘(ℝ,EuclideanSpace ℝ (Fin 3))
      (Rambient w (incl w)) (extChartAt (𝓡∂ 3) w w) :
      TangentSpace 𝓘(ℝ,EuclideanSpace ℝ (Fin 3)) (Rambient w (incl w)) →L[ℝ]
        TangentSpace 𝓘(ℝ,EuclideanSpace ℝ (Fin 3)) (extChartAt (𝓡∂ 3) w w))
  have hChain : L = A.comp B := mfderiv_comp w hRmd hInclmd
  have hEq : (Rambient w ∘ incl) =ᶠ[𝓝 w] (extChartAt (𝓡∂ 3) w) :=
    (hRecovery w).2
  have hGerm : D = T.comp L :=
    hEq.symm.mfderiv_eq («I» := (𝓡∂ 3))
      («I'» := 𝓘(ℝ,EuclideanSpace ℝ (Fin 3)))
  have hIdentity : D = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) :=
    mfderiv_extChartAt_self («I» := (𝓡∂ 3)) (x := w)
  intro v1 v2 hB
  change B v1 = B v2 at hB
  have hL : L v1 = L v2 := by
    calc
      L v1 = (A.comp B) v1 :=
        congrArg (fun J : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) => J v1) hChain
      _ = A (B v1) := rfl
      _ = A (B v2) := congrArg A hB
      _ = (A.comp B) v2 := rfl
      _ = L v2 :=
        (congrArg (fun J : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) => J v2) hChain).symm
  have hD : D v1 = D v2 := by
    calc
      D v1 = (T.comp L) v1 :=
        congrArg (fun J : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) => J v1) hGerm
      _ = T (L v1) := rfl
      _ = T (L v2) := congrArg T hL
      _ = (T.comp L) v2 := rfl
      _ = D v2 :=
        (congrArg (fun J : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) => J v2) hGerm).symm
  calc
    v1 = (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) v1 := rfl
    _ = D v1 :=
      (congrArg (fun J : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) => J v1) hIdentity).symm
    _ = D v2 := hD
    _ = (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) v2 :=
      congrArg (fun J : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) => J v2) hIdentity
    _ = v2 := rfl

end M619RecoveredAmbientRank

namespace M619SameOpensRestriction

/-- Restrict only to the literal Opens charted space. This theorem constructs
no component, boundary homeomorphism or independent charted-space witness. -/
private theorem actual_same_opens_rank_covector_restriction
    {W : Type u} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 3) W]
    [IsManifold (𝓡∂ 3) ∞ W]
    (C : Set W) (hC : IsClopen C)
    (incl : W → E4) (hi : ContMDiff (𝓡∂ 3) 𝓘(ℝ,E4) ∞ incl)
    (hRank : ∀ x : W, Injective (mfderiv (𝓡∂ 3) 𝓘(ℝ,E4) incl x))
    (alpha : W → (E4 →L[ℝ] ℝ))
    (hAlpha : Continuous alpha) (hNZ : ∀ x, alpha x ≠ 0)
    (hAnn : ∀ x, (alpha x).comp (mfderiv (𝓡∂ 3) 𝓘(ℝ,E4) incl x) = 0) :
    letI : ChartedSpace (EuclideanHalfSpace 3) ↥C :=
      TopologicalSpace.Opens.instChartedSpace (H := EuclideanHalfSpace 3)
        (s := (⟨C,hC.isOpen⟩ : TopologicalSpace.Opens W))
    (∀ z : ↥C, Injective
      (mfderiv (𝓡∂ 3) 𝓘(ℝ,E4) (fun y : ↥C => incl y.val) z)) ∧
    Continuous (fun z : ↥C => alpha z.val) ∧
    (∀ z : ↥C, alpha z.val ≠ 0) ∧
    (∀ z : ↥C, (alpha z.val).comp
      (mfderiv (𝓡∂ 3) 𝓘(ℝ,E4) (fun y : ↥C => incl y.val) z) = 0) := by
  letI : ChartedSpace (EuclideanHalfSpace 3) ↥C :=
    TopologicalSpace.Opens.instChartedSpace (H := EuclideanHalfSpace 3)
      (s := (⟨C,hC.isOpen⟩ : TopologicalSpace.Opens W))
  have hOpen := actual_open_submanifold C hC.isOpen
  letI : IsManifold (𝓡∂ 3) ∞ ↥C := hOpen.1
  have hs : ContMDiff (𝓡∂ 3) (𝓡∂ 3) ∞ (Subtype.val : ↥C → W) := hOpen.2.1
  have hSub : ∀ z : ↥C, Injective
      (mfderiv (𝓡∂ 3) (𝓡∂ 3) (Subtype.val : ↥C → W) z) := hOpen.2.2.1
  refine ⟨?_,hAlpha.comp continuous_subtype_val,(fun z => hNZ z.val),?_⟩
  · intro z
    have hChain : mfderiv (𝓡∂ 3) 𝓘(ℝ,E4) (fun y : ↥C => incl y.val) z =
        (mfderiv (𝓡∂ 3) 𝓘(ℝ,E4) incl z.val).comp
          (mfderiv (𝓡∂ 3) (𝓡∂ 3) (Subtype.val : ↥C → W) z) :=
      mfderiv_comp z (hi.mdifferentiableAt (by simp)) (hs.mdifferentiableAt (by simp))
    rw [hChain]
    exact (hRank z.val).comp (hSub z)
  · intro z
    change (alpha z.val).comp
      (mfderiv (𝓡∂ 3) 𝓘(ℝ,E4) (incl ∘ (Subtype.val : ↥C → W)) z) = 0
    rw [mfderiv_comp z (hi.mdifferentiableAt (by simp)) (hs.mdifferentiableAt (by simp))]
    ext v
    exact congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ =>
      L ((mfderiv (𝓡∂ 3) (𝓡∂ 3) (Subtype.val : ↥C → W) z) v)) (hAnn z.val)

end M619SameOpensRestriction

open Set
open Function
open Filter
open CategoryTheory
open AlgebraicTopology
open unitInterval
open Module
open InnerProductSpace
open MeasureTheory
open MeasureTheory.Measure
open KnotHolonomy.Unknotting
open KnotHolonomy.Geometry
open SurfaceLocalGeometry
open KnotHolonomy.Handoff20261011.ClassicalGenusComparison
open KnotHolonomy.Handoff20261011.TargetConvention
open KnotHolonomy.Handoff20261011.IntegralSingularLoopClass
open KnotHolonomy.ProofExecution20261021.Task0304BallSafeDependentPacket
open KnotHolonomy.ProofExecution20261021.Task0304BallSafeNormalTransitions
open KnotHolonomy.ProofExecution20261021.Task0304ActualGeometricPathAvoidance
open KnotHolonomy.ProofExecution20261021.Task0304ActualLocalMeridianFunctional
open KnotHolonomy.ProofExecution20261021.Task0304ActualProductBallMeridianIso
open KnotHolonomy.ProofExecution20261021.Task0304ActualWholeOverlapRelativeAgreement
open KnotHolonomy.ProofExecution20261021.Task0304ActualGlobalMeridianFunctional
open KnotHolonomy.ProofExecution20261021.Task0304ActualGlobalMeridianMonodromy
open KnotHolonomy.ProofExecution20261021.Task0304ActualConvexMeridianCocycle
open KnotHolonomy.ProofExecution20261021.Task0304ActualCechPartitionCircle
open KnotHolonomy.ProofExecution20261021.Task0304ActualCircleCharacterRealization
open KnotHolonomy.ProofExecution20261021.Task0304ActualPacketCircleMeridianMap
open KnotHolonomy.ProofExecution20261021.Task0304ActualSameCirclePatchLog
open KnotHolonomy.ProofExecution20261021.Task0304ActualCutoffCircleHomotopy
open KnotHolonomy.ProofExecution20261021.Task0304ActualPacketNormalPlanes
open KnotHolonomy.ProofExecution20261021.Task0304ActualNormalTotalSpace
open KnotHolonomy.Topology.CircleFundamentalGroup
open KnotHolonomy.Topology.ComplexLinearLocalWinding
open KnotHolonomy.Handoff20261011.IntegralHurewiczBackward
open KnotHolonomy.Handoff20261011.IntegralHurewiczEquiv
open KnotHolonomy.ProofExecution20261021.Task0304BallSafePositiveNormalCircle
open KnotHolonomy.Topology.FourPuncturedPlaneSinglePoint
open KnotHolonomy.Unknotting.SphereChart
open KnotHolonomy.ProofExecution20261021.Task0304ActualSmoothNormalProjector
open KnotHolonomy.ProofExecution20261021.Task0304ActualPacketSmoothNormalFrame
open KnotHolonomy.ProofExecution20261021.Task0304ActualPacketCoherentPolarComparison
open KnotHolonomy.ProofExecution20261021.Task0304ActualPacketPolarCircleGerm
open KnotHolonomy.ProofExecution20261021.Task0304ActualPacketBoundarySafeCircle
open IsManifold
open scoped Manifold ContDiff _root_.Topology InnerProductSpace RealInnerProductSpace BigOperators

open private RetainedPhaseFields RetainedGeometry ActualW physical
  RetainedPhaseFields.mk
  RetainedPhaseFields.N RetainedPhaseFields.K RetainedPhaseFields.i RetainedPhaseFields.s
  RetainedPhaseFields.t RetainedPhaseFields.angle RetainedPhaseFields.eps RetainedPhaseFields.sigma
  RetainedPhaseFields.sigma_lt_eps RetainedPhaseFields.nu_continuous RetainedPhaseFields.nu_normal RetainedPhaseFields.nu_unit
  RetainedPhaseFields.psi RetainedPhaseFields.Ejoint RetainedPhaseFields.PsiReg RetainedPhaseFields.psi_coords
  RetainedPhaseFields.Ejoint_value RetainedPhaseFields.«protected» RetainedPhaseFields.ray_iff RetainedPhaseFields.V
  RetainedPhaseFields.V_open RetainedPhaseFields.V_off RetainedPhaseFields.V_contains_level RetainedPhaseFields.fReg
  RetainedPhaseFields.phase_value RetainedPhaseFields.quarter
  actualRetainedPhaseFieldsFromOriginalTuple actualRetainedGeometryFromActualFields
  actual_global_page_conormal
  from KnotHolonomy.ProofExecution20261021.Task0304ActualCompactPageCoorientation
open private PositiveAtlasConclusion originalAmbientBasis stdPlane
  actual_positive_atlas_from_coorientation
  from KnotHolonomy.ProofExecution20261021.Task0304ActualCompactPagePositiveAtlas

namespace KnotHolonomy.ProofExecution20261021.Task0304ActualRecoveredFactoryPositiveAtlas

run_elab do
  let err ← IO.getStderr
  err.putStrLn "M627 before-public"
  err.flush

theorem ball_safe_packet_actual_recovered_factory_positive_atlas :
∀ (e : (Plane × Plane) ≃L[ℝ] SphereChart.E4)
          (c : Plane ≃L[ℝ] ℂ)
          (m : ℕ) (hm : 0 < m) (h2 : 2 ≤ m)
          (w : ClassicalSliceWitness.{u} (targetKnot m))
          (P : BallSafeChosenPacket m hm h2 w),
          ∃ cSigma : ChartedSpace Plane P.Sigma,
            letI : ChartedSpace Plane P.Sigma := cSigma
            ∃ hM : IsManifold (𝓡 2) ∞ P.Sigma,
              letI : IsManifold (𝓡 2) ∞ P.Sigma := hM
              ContMDiff (𝓡 2) 𝓘(ℝ,SphereChart.E4) ∞ P.iSigma ∧
              (∀ p : P.Sigma, Injective
                (mfderiv (𝓡 2) 𝓘(ℝ,SphereChart.E4) P.iSigma p)) ∧
              ∃ C : Set (OpenPartialHomeomorph P.Sigma Plane),
                (∀ p : P.Sigma, ∃ d ∈ C, p ∈ d.source) ∧
                C ⊆ IsManifold.maximalAtlas (𝓡 2) ∞ P.Sigma ∧
                (∀ d1 ∈ C, ∀ d2 ∈ C,
                  ∀ y ∈ (d1.symm.trans d2).source,
                    0 < LinearMap.det (fderiv ℝ (d1.symm.trans d2) y).toLinearMap) ∧
                ∃ A : ∀ p : P.Sigma, LocalNormalChartData e P.iSigma C p,
                  ∃ hZero : ∀ p : P.Sigma, ∀ y ∈ (A p).E.source,
                      y ∈ P.K ↔ ((A p).E y).2 = 0,
                    (∀ p q : P.Sigma,
                      overlapRelativeFunctional.{u} c (A p).E (A q).E (A q).E P.K
                        (hZero q) (fun _ hx => hx.2) =
                      overlapRelativeFunctional.{u} c (A p).E (A q).E (A p).E P.K
                        (hZero p) (fun _ hx => hx.1)) ∧
                    ∃ mu : H1Z (ULift.{u} {x : SphereChart.E4 // x ∉ P.K}) →ₗ[ℤ] ℤ,
                      ∃ F : C(ULift.{u} {x : SphereChart.E4 // x ∉ P.K}, AddCircle (1 : ℝ)),
(
(
(((∀ (x : ULift.{u} {x : SphereChart.E4 // x ∉ P.K})
                                              (gamma : Path x x) (Gamma : C(I, ℝ)),
                                              (∀ s, (Gamma s : AddCircle (1 : ℝ)) = F (gamma s)) →
                                              Gamma 1 - Gamma 0 = (mu (loopClassZ gamma) : ℝ)) ∧
                                            ∀ (p : P.Sigma) (a : Plane) (D : ProductBallData c (A p).E a),
                                              mu (((H1ZFunctor.{u}).map (TopCat.ofHom
                                                  (globalPuncturedPatchInclusion.{u} c (A p).E P.K a D))).hom
                                                (loopClassZ (liftedPatchPositiveLoop.{u} c (A p).E P.K (hZero p) a D))) = 1 ∧
                                              let gamma := (liftedPatchPositiveLoop.{u} c (A p).E P.K (hZero p) a D).map
                                                (globalPuncturedPatchInclusion.{u} c (A p).E P.K a D).continuous
                                              ∀ (r : ℝ) (hr : F (gamma 0) = (r : AddCircle (1 : ℝ))),
                                                let Gamma := (AddCircle.isCoveringMap_coe (1 : ℝ)).liftPath
                                                  (F.comp gamma.toContinuousMap) r hr
                                                Gamma 0 = r ∧
                                                  (∀ s, (Gamma s : AddCircle (1 : ℝ)) = F (gamma s)) ∧
                                                  Gamma 1 - r = 1) ∧
                        ∀ (p : P.Sigma) (a : Plane) (D : ProductBallData c (A p).E a),
                          let theta : C(ULift.{u} (PuncturedPatch c (A p).E P.K a D), AddCircle (1 : ℝ)) :=
                            (AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)).symm.toContinuousMap.comp
                              ((⟨ULift.down, continuous_uliftDown⟩ : C(ULift.{u} Circle, Circle)).comp
                                (liftedPuncturedPatchCircleHomotopyEquiv c (A p).E P.K (hZero p) a D).toFun)
                          ∃ h : C(ULift.{u} (PuncturedPatch c (A p).E P.K a D), ℝ),
                            ∀ y : ULift.{u} (PuncturedPatch c (A p).E P.K a D),
                              (h y : AddCircle (1 : ℝ)) =
                                F ((globalPuncturedPatchInclusion.{u} c (A p).E P.K a D) y) - theta y) ∧
(∀ p : P.Sigma, Module.finrank ℝ (normalPlane P.Sigma P.iSigma p) = 2) ∧
(∀ p : P.Sigma, (normalProjector P.Sigma P.iSigma p).range =
  normalPlane P.Sigma P.iSigma p) ∧
Continuous (fun p : P.Sigma => normalProjector P.Sigma P.iSigma p) ∧
∀ (p : P.Sigma) (a : Plane) (D : ProductBallData c (A p).E a),
  let T : Type := ↥(Metric.ball a D.ρ)
  let R : Type := BoundedRadius D.η
  let r0 : R := ⟨D.η / 2, by constructor <;> linarith [D.normal_positive]⟩
  let theta : C(ULift.{u} (PuncturedPatch c (A p).E P.K a D), AddCircle (1 : ℝ)) :=
    (AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)).symm.toContinuousMap.comp
      ((⟨ULift.down, continuous_uliftDown⟩ : C(ULift.{u} Circle, Circle)).comp
        (liftedPuncturedPatchCircleHomotopyEquiv c (A p).E P.K (hZero p) a D).toFun)
  ∃ J : ((T × R) × AddCircle (1 : ℝ)) ≃ₜ
      ULift.{u} (PuncturedPatch c (A p).E P.K a D),
    (∀ (b : T × R) (z : AddCircle (1 : ℝ)),
      J (b,z) = ULift.up
        ((puncturedPatchHomeomorph c (A p).E P.K (hZero p) a D).symm
          (b.1,(puncturedDiskPolar D.η).symm
            ((AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)) z,b.2)))) ∧
    (∀ (b : T × R) (z : AddCircle (1 : ℝ)), theta (J (b,z)) = z) ∧
    ∃ h : C(ULift.{u} (PuncturedPatch c (A p).E P.K a D), ℝ),
      (∀ y : ULift.{u} (PuncturedPatch c (A p).E P.K a D),
        (h y : AddCircle (1 : ℝ)) =
          F ((globalPuncturedPatchInclusion.{u} c (A p).E P.K a D) y) - theta y) ∧
      ∃ k : C(T, ℝ),
        (∀ v : T, k v = h (J ((v,r0),0))) ∧
      (∀ v : T, (k v : AddCircle (1 : ℝ)) =
        F ((globalPuncturedPatchInclusion.{u} c (A p).E P.K a D) (J ((v,r0),0)))) ∧
      (∀ (v : T) (r : R) (z : AddCircle (1 : ℝ)),
        F ((globalPuncturedPatchInclusion.{u} c (A p).E P.K a D) (J ((v,r),z))) -
          (F ((globalPuncturedPatchInclusion.{u} c (A p).E P.K a D) (J ((v,r0),0))) + z) =
            ((h (J ((v,r),z)) - k v : ℝ) : AddCircle (1 : ℝ))) ∧
      ∃ H : C(I × ((T × R) × AddCircle (1 : ℝ)), AddCircle (1 : ℝ)),
        (∀ (t : I) (v : T) (r : R) (z : AddCircle (1 : ℝ)),
          H (t,((v,r),z)) =
            F ((globalPuncturedPatchInclusion.{u} c (A p).E P.K a D) (J ((v,r),z))) -
              (((t : ℝ) * (h (J ((v,r),z)) - k v) : ℝ) : AddCircle (1 : ℝ))) ∧
        (∀ (b : T × R) (z : AddCircle (1 : ℝ)), H (0,(b,z)) =
          F ((globalPuncturedPatchInclusion.{u} c (A p).E P.K a D) (J (b,z)))) ∧
        (∀ (v : T) (r : R) (z : AddCircle (1 : ℝ)), H (1,((v,r),z)) =
          F ((globalPuncturedPatchInclusion.{u} c (A p).E P.K a D) (J ((v,r0),0))) + z) ∧
        (∀ (v : T) (r : R) (z : AddCircle (1 : ℝ)),
          H (1,((v,r),z)) - z = (k v : AddCircle (1 : ℝ))) ∧
        (∀ (t : I) (v : T), H (t,((v,r0),0)) =
          F ((globalPuncturedPatchInclusion.{u} c (A p).E P.K a D) (J ((v,r0),0)))) ∧
        (∀ (v : T) (r : R) (z w : AddCircle (1 : ℝ)),
          H (1,((v,r),z+w)) = H (1,((v,r),z)) + w) ∧
        (∀ (v : T) (r1 r2 : R) (z : AddCircle (1 : ℝ)),
          H (1,((v,r1),z)) = H (1,((v,r2),z)))
) ∧
let columns : SphereChart.E4 → SphereChart.E4 → Plane →L[ℝ] SphereChart.E4 :=
  fun a b =>
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).smulRight a +
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).smulRight b
let detTN : OpenPartialHomeomorph P.Sigma Plane → P.Sigma →
    SphereChart.E4 → SphereChart.E4 → ℝ := fun d p a b =>
  LinearMap.det
    (e.symm.toContinuousLinearMap.comp
      ((fderiv ℝ (fun z : Plane => P.iSigma (d.symm z)) (d p)).comp
        (ContinuousLinearMap.fst ℝ Plane Plane) +
        (columns a b).comp (ContinuousLinearMap.snd ℝ Plane Plane))).toLinearMap
∃ (oN : (p : P.Sigma) → Orientation ℝ (normalPlane P.Sigma P.iSigma p) (Fin 2))
    (quarterTurn : P.Sigma → (SphereChart.E4 →L[ℝ] SphereChart.E4))
    (R : C(Circle × normalTotalSpace P.Sigma P.iSigma, normalTotalSpace P.Sigma P.iSigma))
    (Ru : C(Circle × unitNormalTotalSpace P.Sigma P.iSigma, unitNormalTotalSpace P.Sigma P.iSigma)),
(Continuous quarterTurn ∧
  (∀ (p : P.Sigma) (d : OpenPartialHomeomorph P.Sigma Plane), d ∈ C → p ∈ d.source →
    ∀ b : Basis (Fin 2) ℝ (normalPlane P.Sigma P.iSigma p),
      b.orientation = oN p ↔ 0 < detTN d p (b 0 : SphereChart.E4) (b 1 : SphereChart.E4)) ∧
  (∀ (p : P.Sigma) (b : OrthonormalBasis (Fin 2) ℝ (normalPlane P.Sigma P.iSigma p)),
    b.toBasis.orientation = oN p →
      quarterTurn p = InnerProductSpace.rankOne ℝ (b 1 : SphereChart.E4) (b 0 : SphereChart.E4) -
        InnerProductSpace.rankOne ℝ (b 0 : SphereChart.E4) (b 1 : SphereChart.E4)) ∧
  (∀ p : P.Sigma, (quarterTurn p).comp (quarterTurn p) = -(normalProjector P.Sigma P.iSigma p) ∧
    (quarterTurn p).range = normalPlane P.Sigma P.iSigma p ∧
    (∀ v ∈ tangentPlane P.Sigma P.iSigma p, quarterTurn p v = 0) ∧
    (∀ v w : SphereChart.E4, ⟪quarterTurn p v,w⟫_ℝ = -⟪v,quarterTurn p w⟫_ℝ) ∧
    (∀ v ∈ normalPlane P.Sigma P.iSigma p, ‖quarterTurn p v‖ = ‖v‖)) ∧
  (∀ (z : Circle) (v : normalTotalSpace P.Sigma P.iSigma),
    normalProjection P.Sigma P.iSigma (R (z,v)) = normalProjection P.Sigma P.iSigma v ∧
    (R (z,v)).val.2 = (z : ℂ).re • v.val.2 + (z : ℂ).im • quarterTurn v.val.1 v.val.2 ∧
    ‖(R (z,v)).val.2‖ = ‖v.val.2‖) ∧
  (∀ v : normalTotalSpace P.Sigma P.iSigma, R (1,v) = v) ∧
  (∀ (z w : Circle) (v : normalTotalSpace P.Sigma P.iSigma), R (z*w,v) = R (z,R (w,v))) ∧
  (∀ z : Circle, Bijective (fun v : normalTotalSpace P.Sigma P.iSigma => R (z,v))) ∧
  (∀ (z : Circle) (v : unitNormalTotalSpace P.Sigma P.iSigma),
    unitNormalProjection P.Sigma P.iSigma (Ru (z,v)) = unitNormalProjection P.Sigma P.iSigma v ∧
    (Ru (z,v)).val.2 = (z : ℂ).re • v.val.2 + (z : ℂ).im • quarterTurn v.val.1 v.val.2 ∧
    R (z,⟨v.val,v.property.1⟩) = ⟨(Ru (z,v)).val,(Ru (z,v)).property.1⟩) ∧
  (∀ v : unitNormalTotalSpace P.Sigma P.iSigma, Ru (1,v) = v) ∧
  (∀ (z w : Circle) (v : unitNormalTotalSpace P.Sigma P.iSigma), Ru (z*w,v) = Ru (z,Ru (w,v))) ∧
  (∀ z : Circle, Bijective (fun v : unitNormalTotalSpace P.Sigma P.iSigma => Ru (z,v))) ∧
  (∀ (v w : unitNormalTotalSpace P.Sigma P.iSigma),
    unitNormalProjection P.Sigma P.iSigma v = unitNormalProjection P.Sigma P.iSigma w →
      ∃! z : Circle, Ru (z,v) = w) ∧
  (∀ (z : Circle) (v : unitNormalTotalSpace P.Sigma P.iSigma), Ru (z,v) = v ↔ z = 1)) ∧
let cMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  LinearMap.toMatrix ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis)
    Complex.basisOneI c.toLinearEquiv.toLinearMap
let δc : ℝ := cMatrix.det
let «σ» : ℤ := if 0 < δc then 1 else -1
δc ≠ 0 ∧ («σ» = 1 ∨ «σ» = -1) ∧
∃ (muG : H1Z (ULift.{u} {x : SphereChart.E4 // x ∉ P.K}) →ₗ[ℤ] ℤ)
  (G : C(ULift.{u} {x : SphereChart.E4 // x ∉ P.K}, AddCircle (1 : ℝ))),
  (∀ y, G y = «σ» • F y) ∧
  (∀ z, muG z = «σ» * mu z) ∧
  LinearMap.ker muG = LinearMap.ker mu ∧
  (∀ (x : ULift.{u} {x : SphereChart.E4 // x ∉ P.K})
      (gamma : Path x x) (Gamma : C(I, ℝ)),
    (∀ s, (Gamma s : AddCircle (1 : ℝ)) = G (gamma s)) →
      Gamma 1 - Gamma 0 = (muG (loopClassZ gamma) : ℝ)) ∧
  (
  ∀ (p : P.Sigma) (D : ProductBallData c (A p).E (0 : Plane)),
    ∃ ε0 : ℝ, 0 < ε0 ∧
      ∀ (b : OrthonormalBasis (Fin 2) ℝ (normalPlane P.Sigma P.iSigma p)),
        b.toBasis.orientation = oN p →
        ∀ ε : ℝ, 0 < ε → ε < ε0 →
          ∃ nu : C(Circle, PuncturedPatch c (A p).E P.K (0 : Plane) D),
            (∀ z : Circle, (nu z).val = P.iSigma p + ε •
              ((z : ℂ).re • (b 0 : SphereChart.E4) +
                (z : ℂ).im • (b 1 : SphereChart.E4))) ∧
            quarterTurn p (b 0 : SphereChart.E4) = (b 1 : SphereChart.E4) ∧
            ∃ v0 : unitNormalTotalSpace P.Sigma P.iSigma,
              v0.val.1 = p ∧ v0.val.2 = (b 0 : SphereChart.E4) ∧
              (∀ z : Circle,
                (nu z).val = P.iSigma p + ε • (Ru (z,v0)).val.2 ∧
                (nu z).val = P.iSigma p + ε •
                  (R (z,⟨v0.val,v0.property.1⟩)).val.2) ∧
            let localGamma := (positiveLoop.map nu.continuous).map
              (continuous_uliftUp (X := PuncturedPatch c (A p).E P.K (0 : Plane) D))
            let gamma := localGamma.map
              (globalPuncturedPatchInclusion.{u} c (A p).E P.K (0 : Plane) D).continuous
            loopClassZ localGamma = «σ» • loopClassZ
              (liftedPatchPositiveLoop.{u} c (A p).E P.K (hZero p) (0 : Plane) D) ∧
            mu (loopClassZ gamma) = «σ» ∧ muG (loopClassZ gamma) = 1 ∧
            (∀ Gamma : C(I, ℝ),
              (∀ s, (Gamma s : AddCircle (1 : ℝ)) = F (gamma s)) →
                Gamma 1 - Gamma 0 = («σ» : ℝ)) ∧
            (∀ Gamma : C(I, ℝ),
              (∀ s, (Gamma s : AddCircle (1 : ℝ)) = G (gamma s)) →
                Gamma 1 - Gamma 0 = 1)
  ) ∧
let N := normalTotalSpace P.Sigma P.iSigma
let T : N → SphereChart.E4 := fun z => P.iSigma z.val.1 + z.val.2
∃ (epsilonTube : ℝ) (hEpsilonTube : 0 < epsilonTube),
  let D : Set N := {z | ‖z.val.2‖ < epsilonTube}
  ∃ hU : IsOpen (T '' D),
    let U : TopologicalSpace.Opens SphereChart.E4 := ⟨T '' D,hU⟩
    ∃ H : D ≃ₜ U,
      (∀ z : D, (H z).val = T z.val) ∧
      let piTube : U → P.Sigma := fun y => (H.symm y).val.val.1
      let nuTube : U → SphereChart.E4 := fun y => (H.symm y).val.val.2
      ContMDiff 𝓘(ℝ,SphereChart.E4) (𝓡 2) ∞ piTube ∧
      ContMDiff 𝓘(ℝ,SphereChart.E4) 𝓘(ℝ,SphereChart.E4) ∞ nuTube ∧
      (∀ y : U, nuTube y ∈ normalPlane P.Sigma P.iSigma (piTube y) ∧
        ‖nuTube y‖ < epsilonTube ∧ P.iSigma (piTube y) + nuTube y = y.val) ∧
      (∀ p : P.Sigma, ∃ hp : ‖(0 : SphereChart.E4)‖ < epsilonTube,
        let zp : D := ⟨⟨(p,0),(normalPlane P.Sigma P.iSigma p).zero_mem⟩,hp⟩
        (H zp).val = P.iSigma p ∧ piTube (H zp) = p ∧ nuTube (H zp) = 0) ∧
      (∀ z : D, z.val.val.2 ≠ 0 → (H z).val ∉ Set.range P.iSigma) ∧
      (∀ z : D, z.val.val.2 ≠ 0 → (H z).val ∉ P.K) ∧
      let Y := unitNormalTotalSpace P.Sigma P.iSigma
      let circleTime : ℝ → Circle := fun t =>
        AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)
          (t : AddCircle (1 : ℝ))
      let rho : ℝ → Y → Y := fun t v => Ru (circleTime t,v)
      Continuous (fun tv : ℝ × Y => rho tv.1 tv.2) ∧
      (∀ v : Y, rho 0 v = v) ∧
      (∀ s t : ℝ, ∀ v : Y, rho (s+t) v = rho s (rho t v)) ∧
      (∀ v : Y, rho 1 v = v) ∧
      (
      ∀ (r : ℝ), 0 < r → r < epsilonTube →
        ∃ E : C(Y, ULift.{u} {x : SphereChart.E4 // x ∉ P.K}),
          (∀ v : Y, (E v).down.val = P.iSigma v.val.1 + r • v.val.2) ∧
          (∀ v : Y, ∀ ell : C(I, ℝ),
            (∀ s : I, (ell s : AddCircle (1 : ℝ)) =
              G (E (rho (s : ℝ) v))) →
            ell 1 - ell 0 = 1) ∧
          let f : C(Y, AddCircle (1 : ℝ)) := G.comp E
          ∃ Q : C(Y, ℝ), ∃ g : C(Y, AddCircle (1 : ℝ)),
            (∀ v : Y, g v = f v + (Q v : AddCircle (1 : ℝ))) ∧
            (∀ t : ℝ, ∀ v : Y, g (rho t v) = (t : AddCircle (1 : ℝ)) + g v) ∧
             ∃ s0 : C(P.Sigma,SphereChart.E4),
               (∀ p : P.Sigma, s0 p ∈ normalPlane P.Sigma P.iSigma p ∧ ‖s0 p‖ = 1) ∧
               (∀ v : Y, g v = 0 ↔ v.val.2 = s0 v.val.1) ∧
               ∃ sInfinity : P.Sigma → SphereChart.E4,
                 ContMDiff (𝓡 2) 𝓘(ℝ,SphereChart.E4) ∞ sInfinity ∧
                 (∀ p : P.Sigma, sInfinity p ∈ normalPlane P.Sigma P.iSigma p ∧
                   ‖sInfinity p‖ = 1) ∧
                 (∀ p : P.Sigma, ‖sInfinity p - s0 p‖ < (1 / 2 : ℝ)) ∧
                  let tInfinity : P.Sigma → SphereChart.E4 :=
                    fun p => quarterTurn p (sInfinity p)
                  ContMDiff (𝓡 2) 𝓘(ℝ,SphereChart.E4) ∞ tInfinity ∧
                  (∀ p : P.Sigma, tInfinity p ∈ normalPlane P.Sigma P.iSigma p ∧
                    ‖tInfinity p‖ = 1 ∧ ⟪sInfinity p,tInfinity p⟫_ℝ = 0) ∧
                  ∀ p : P.Sigma,
                    ∃ B : OrthonormalBasis (Fin 2) ℝ (normalPlane P.Sigma P.iSigma p),
                      (B 0 : SphereChart.E4) = sInfinity p ∧
                      (B 1 : SphereChart.E4) = tInfinity p ∧
                        B.toBasis.orientation = oN p
      ) ∧
      let rAnchor : Set.Ioo (0 : ℝ) epsilonTube :=
        ⟨epsilonTube / 2, by constructor <;> linarith⟩
        ∃ E : C(Y, ULift.{u} {x : SphereChart.E4 // x ∉ P.K}),
          (∀ v : Y, (E v).down.val = P.iSigma v.val.1 + (rAnchor : ℝ) • v.val.2) ∧
          (∀ v : Y, ∀ ell : C(I, ℝ),
            (∀ s : I, (ell s : AddCircle (1 : ℝ)) =
              G (E (rho (s : ℝ) v))) →
            ell 1 - ell 0 = 1) ∧
          let f : C(Y, AddCircle (1 : ℝ)) := G.comp E
          ∃ Q : C(Y, ℝ), ∃ g : C(Y, AddCircle (1 : ℝ)),
            (∀ v : Y, g v = f v + (Q v : AddCircle (1 : ℝ))) ∧
            (∀ t : ℝ, ∀ v : Y, g (rho t v) = (t : AddCircle (1 : ℝ)) + g v) ∧
             ∃ s0 : C(P.Sigma,SphereChart.E4),
               (∀ p : P.Sigma, s0 p ∈ normalPlane P.Sigma P.iSigma p ∧ ‖s0 p‖ = 1) ∧
               (∀ v : Y, g v = 0 ↔ v.val.2 = s0 v.val.1) ∧
               ∃ sInfinity : P.Sigma → SphereChart.E4,
                 ContMDiff (𝓡 2) 𝓘(ℝ,SphereChart.E4) ∞ sInfinity ∧
                 (∀ p : P.Sigma, sInfinity p ∈ normalPlane P.Sigma P.iSigma p ∧
                   ‖sInfinity p‖ = 1) ∧
                 (∀ p : P.Sigma, ‖sInfinity p - s0 p‖ < (1 / 2 : ℝ)) ∧
                  let tInfinity : P.Sigma → SphereChart.E4 :=
                    fun p => quarterTurn p (sInfinity p)
                  ContMDiff (𝓡 2) 𝓘(ℝ,SphereChart.E4) ∞ tInfinity ∧
                  (∀ p : P.Sigma, tInfinity p ∈ normalPlane P.Sigma P.iSigma p ∧
                    ‖tInfinity p‖ = 1 ∧ ⟪sInfinity p,tInfinity p⟫_ℝ = 0) ∧
                  (
                  ∀ p : P.Sigma,
                    ∃ B : OrthonormalBasis (Fin 2) ℝ (normalPlane P.Sigma P.iSigma p),
                      (B 0 : SphereChart.E4) = sInfinity p ∧
                      (B 1 : SphereChart.E4) = tInfinity p ∧
                        B.toBasis.orientation = oN p
                  ) ∧
          ∃ unitNu : C(P.Sigma,Y),
            (∀ p : P.Sigma, (unitNu p).val = (p,sInfinity p)) ∧
          ∃ b : C(P.Sigma,ℝ),
            (∀ p : P.Sigma, (b p : AddCircle (1 : ℝ)) = g (unitNu p)) ∧
          ∃ psi : C(Y,Circle),
            (∀ v : Y, (psi v : ℂ) =
              Complex.mk ⟪sInfinity v.val.1,v.val.2⟫_ℝ
                ⟪tInfinity v.val.1,v.val.2⟫_ℝ) ∧
          ∃ phi : C(Y,AddCircle (1 : ℝ)),
            (∀ v : Y, phi v =
              (AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)).symm (psi v)) ∧
            (∀ p : P.Sigma, phi (unitNu p) = 0) ∧
            (∀ (t : ℝ) (v : Y), phi (rho t v) = (t : AddCircle (1 : ℝ)) + phi v) ∧
            (∀ v : Y, phi v = g v - (b v.val.1 : AddCircle (1 : ℝ))) ∧
          ∃ Ejoint : C((Set.Ioo (0 : ℝ) epsilonTube) × Y,
              ULift.{u} {x : SphereChart.E4 // x ∉ P.K}),
            (∀ rv : (Set.Ioo (0 : ℝ) epsilonTube) × Y,
              (Ejoint rv).down.val = P.iSigma rv.2.val.1 + rv.1.val • rv.2.val.2) ∧
            (∀ v : Y, Ejoint (rAnchor,v) = E v) ∧
          ∃ Djoint : C((Set.Ioo (0 : ℝ) epsilonTube) × Y,ℝ),
            (
            ∀ rv : (Set.Ioo (0 : ℝ) epsilonTube) × Y,
              phi rv.2 = G (Ejoint rv) + (Djoint rv : AddCircle (1 : ℝ))
            ) ∧
          let Z := ULift.{u} {x : SphereChart.E4 // x ∉ P.K}
          let Cinner : Set SphereChart.E4 :=
            (fun z : P.Sigma × SphereChart.E4 => P.iSigma z.1 + z.2) ''
              {z : P.Sigma × SphereChart.E4 |
                z.2 ∈ normalPlane P.Sigma P.iSigma z.1 ∧ ‖z.2‖ ≤ epsilonTube / 2}
          IsCompact Cinner ∧ IsClosed Cinner ∧ Cinner ⊆ (T '' D) ∧
          ∃ B : C(Z,ℝ),
            (∀ x : Z, x.down.val ∉ Cinner → B x = 0) ∧
            (∀ rv : (Set.Ioo (0 : ℝ) epsilonTube) × Y,
              B (Ejoint rv) =
                max 0 (min 1 ((epsilonTube / 2 - (rv.1 : ℝ)) / (epsilonTube / 4))) *
                  Djoint rv) ∧
          ∃ Gpolar : C(Z,AddCircle (1 : ℝ)),
            (∀ x : Z, Gpolar x = G x + (B x : AddCircle (1 : ℝ))) ∧
            (∀ x : Z, x.down.val ∉ Cinner → Gpolar x = G x) ∧
          ∃ hom : ContinuousMap.Homotopy G Gpolar,
            (∀ sx : I × Z, hom sx = G sx.2 +
              (((sx.1 : ℝ) * B sx.2 : ℝ) : AddCircle (1 : ℝ))) ∧
            (∀ rv : (Set.Ioo (0 : ℝ) epsilonTube) × Y,
              (rv.1 : ℝ) < epsilonTube / 4 → Gpolar (Ejoint rv) = phi rv.2) ∧
          ∃ PsiPolar : C(Z,Circle),
            (∀ x : Z, PsiPolar x =
              AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero) (Gpolar x)) ∧
            (
            ∀ rv : (Set.Ioo (0 : ℝ) epsilonTube) × Y,
              (rv.1 : ℝ) < epsilonTube / 4 → PsiPolar (Ejoint rv) = psi rv.2
            ) ∧
          ∃ hClosedK : IsClosed P.K,
          let O : TopologicalSpace.Opens SphereChart.E4 := ⟨P.Kᶜ,hClosedK.isOpen_compl⟩
          let Csmall : Set SphereChart.E4 :=
            (fun z : P.Sigma × SphereChart.E4 => P.iSigma z.1 + z.2) ''
              {z : P.Sigma × SphereChart.E4 |
                z.2 ∈ normalPlane P.Sigma P.iSigma z.1 ∧ ‖z.2‖ ≤ epsilonTube / 8}
          let S : Set O := {x | x.val ∈ Csmall}
          let N : Set O := {x | ∃ hx : x.val ∈ (T '' D),
            ‖nuTube ⟨x.val,hx⟩‖ < epsilonTube / 4}
          IsCompact Csmall ∧ IsClosed Csmall ∧ Csmall ⊆ (T '' D) ∧
          IsClosed S ∧ IsOpen N ∧ S ⊆ N ∧ N ∈ 𝓝ˢ S ∧
          ContMDiffOn 𝓘(ℝ,SphereChart.E4) 𝓘(ℝ,ℂ) ∞
            (fun x : O => (PsiPolar (ULift.up x) : ℂ)) N ∧
          ∃ a : C(O,ℂ),
            ContMDiff 𝓘(ℝ,SphereChart.E4) 𝓘(ℝ,ℂ) ∞ a ∧
            (∀ x : O, dist (a x) (PsiPolar (ULift.up x) : ℂ) < (1/4 : ℝ)) ∧
            EqOn a (fun x : O => (PsiPolar (ULift.up x) : ℂ)) S ∧
            (∀ x : O, a x ≠ 0) ∧
          ∃ PsiSmooth : C(Z,Circle),
            ContMDiff 𝓘(ℝ,SphereChart.E4) (𝓡 1) ∞
              (fun x : O => PsiSmooth (ULift.up x)) ∧
            (∀ x : O, (PsiSmooth (ULift.up x) : ℂ) = (‖a x‖⁻¹ : ℝ) • a x) ∧
            (∀ x : O, x ∈ S → PsiSmooth (ULift.up x) = PsiPolar (ULift.up x)) ∧
            (∀ rv : (Set.Ioo (0 : ℝ) epsilonTube) × Y,
              (rv.1 : ℝ) < epsilonTube / 8 → PsiSmooth (Ejoint rv) = psi rv.2) ∧
          ∃ homSmooth : ContinuousMap.Homotopy PsiPolar PsiSmooth,
            (∀ sx : I × Z, (homSmooth sx : ℂ) =
              (‖(PsiPolar sx.2 : ℂ) + (sx.1 : ℝ) •
                  (a sx.2.down - (PsiPolar sx.2 : ℂ))‖⁻¹ : ℝ) •
                ((PsiPolar sx.2 : ℂ) + (sx.1 : ℝ) •
                  (a sx.2.down - (PsiPolar sx.2 : ℂ)))) ∧
            (∀ (t : I) (x : Z), x.down ∈ S → homSmooth (t,x) = PsiPolar x) ∧
           let Contact : Set P.Sigma := {p | ‖P.iSigma p‖ = 1}
           let Outside : Type u := ULift.{u} {x : SphereChart.E4 // 1 < ‖x‖}
           ∃ outIncl : C(Outside,Z),
             (∀ x : Outside, (outIncl x).down.val = x.down.val) ∧
           ∃ L : C(Outside,ℝ),
             (∀ x : Outside, (L x : AddCircle (1 : ℝ)) = Gpolar (outIncl x)) ∧
           ∃ push : C(Contact,Outside),
             (∀ p : Contact,
               (push p).down.val = (1 + epsilonTube / 8) • P.iSigma p.val) ∧
           ∃ angleInfinity : P.Sigma → ℝ,
             ContMDiff (𝓡 2) 𝓘(ℝ) ∞ angleInfinity ∧
             (∀ p : Contact,
               |angleInfinity p.val - (L (push p) + (1 / 2 : ℝ))| < (1 / 8 : ℝ)) ∧
             let nuInward : P.Sigma → SphereChart.E4 := fun p =>
               Real.cos (2 * Real.pi * angleInfinity p) • sInfinity p +
                 Real.sin (2 * Real.pi * angleInfinity p) • tInfinity p
             ContMDiff (𝓡 2) 𝓘(ℝ,SphereChart.E4) ∞ nuInward ∧
             (∀ p : P.Sigma,
               nuInward p ∈ normalPlane P.Sigma P.iSigma p ∧ ‖nuInward p‖ = 1) ∧
             (∀ p : P.Sigma, ‖P.iSigma p‖ = 1 → ⟪P.iSigma p,nuInward p⟫_ℝ < 0) ∧
             ∃ delta : ℝ, 0 < delta ∧ delta < epsilonTube / 4 ∧
               (∀ p : P.Sigma, ∀ t : ℝ, 0 < t → t < delta →
                 ‖P.iSigma p + t • nuInward p‖ < 1) ∧
             let ExteriorClosed : Type := {x : O // 1 ≤ ‖x.val‖}
             ∃ Lbar : C(ExteriorClosed,ℝ),
               (∀ x : ExteriorClosed, (Lbar x : AddCircle (1 : ℝ)) =
                 Gpolar (ULift.up x.val)) ∧
               (∀ x : ExteriorClosed, ∀ y : Outside,
                 (outIncl y).down = x.val → Lbar x = L y) ∧
             ∃ Mbar : C(ExteriorClosed,ℝ),
               (∀ x : ExteriorClosed,
                 AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)
                   (Mbar x : AddCircle (1 : ℝ)) = PsiSmooth (ULift.up x.val)) ∧
               (∀ x : ExteriorClosed, x.val ∈ S → Mbar x = Lbar x) ∧
             ∃ rho : ℝ, 0 < rho ∧ rho < delta / 2 ∧ rho < epsilonTube / 32 ∧
             let Cprotect : Set SphereChart.E4 :=
               (fun z : P.Sigma × SphereChart.E4 => P.iSigma z.1 + z.2) ''
                 {z : P.Sigma × SphereChart.E4 |
                   z.2 ∈ normalPlane P.Sigma P.iSigma z.1 ∧ ‖z.2‖ ≤ rho}
             ∃ gauge : SphereChart.E4 → ℝ,
               ContDiff ℝ ∞ gauge ∧
               (∀ p : P.Sigma, ∀ v : SphereChart.E4,
                 v ∈ normalPlane P.Sigma P.iSigma p → ‖v‖ ≤ epsilonTube / 16 →
                   gauge (P.iSigma p + v) = angleInfinity p) ∧
               (∀ x : SphereChart.E4, x ∉ Csmall → gauge x = 0) ∧
             ∃ dSmooth : O → ℝ,
               ContMDiff 𝓘(ℝ,SphereChart.E4) 𝓘(ℝ) ∞ dSmooth ∧
               (∀ x : O, x.val ∈ Cprotect → dSmooth x = 0) ∧
             ∃ PsiRot : C(Z,Circle),
               (∀ x : Z, PsiRot x =
                 AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)
                   ((-gauge x.down.val : ℝ) : AddCircle (1 : ℝ)) * PsiSmooth x) ∧
             ∃ PsiSafe : C(Z,Circle),
               ContMDiff 𝓘(ℝ,SphereChart.E4) (𝓡 1) ∞
                 (fun x : O => PsiSafe (ULift.up x)) ∧
               (∀ x : Z, PsiSafe x =
                 AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)
                   ((dSmooth x.down - gauge x.down.val : ℝ) : AddCircle (1 : ℝ)) *
                     PsiSmooth x) ∧
               (∀ rv : (Set.Ioo (0 : ℝ) epsilonTube) × Y,
                 (rv.1 : ℝ) < rho → PsiSafe (Ejoint rv) =
                   AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)
                     ((-angleInfinity rv.2.val.1 : ℝ) : AddCircle (1 : ℝ)) * psi rv.2) ∧
               (∀ rv : (Set.Ioo (0 : ℝ) epsilonTube) × Y,
                 (rv.1 : ℝ) < rho →
                   (PsiSafe (Ejoint rv) = 1 ↔ rv.2.val.2 = nuInward rv.2.val.1)) ∧
               (∀ x : O, 1 ≤ ‖x.val‖ → PsiSafe (ULift.up x) ≠ 1) ∧
             ∃ Lsafe : C(ExteriorClosed,ℝ),
               (∀ x : ExteriorClosed,
                 AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)
                   (Lsafe x : AddCircle (1 : ℝ)) = PsiSafe (ULift.up x.val)) ∧
               (∀ x : ExteriorClosed,
                 -(63 / 64 : ℝ) < Lsafe x ∧ Lsafe x < -(1 / 64 : ℝ)) ∧
             ∃ homRotate : ContinuousMap.Homotopy PsiSmooth PsiRot,
               (∀ tx : I × Z, homRotate tx =
                 AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)
                   ((-(tx.1 : ℝ) * gauge tx.2.down.val : ℝ) : AddCircle (1 : ℝ)) *
                     PsiSmooth tx.2) ∧
             ∃ homSafe : ContinuousMap.Homotopy PsiRot PsiSafe,
               (∀ tx : I × Z, homSafe tx =
                 AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)
                   (((tx.1 : ℝ) * dSmooth tx.2.down : ℝ) : AddCircle (1 : ℝ)) *
                     PsiRot tx.2) ∧
               (∀ (t : I) (x : Z), x.down.val ∈ Cprotect → homSafe (t,x) = PsiRot x) ∧
               ∃ sigmaProtect : ℝ, 0 < sigmaProtect ∧ 2 * sigmaProtect < rho ∧
               let Csigma : Set SphereChart.E4 :=
                 (fun z : P.Sigma × SphereChart.E4 => P.iSigma z.1 + z.2) ''
                   {z : P.Sigma × SphereChart.E4 |
                     z.2 ∈ normalPlane P.Sigma P.iSigma z.1 ∧ ‖z.2‖ ≤ sigmaProtect}
               let Usigma : Set SphereChart.E4 :=
                 (fun z : P.Sigma × SphereChart.E4 => P.iSigma z.1 + z.2) ''
                   {z : P.Sigma × SphereChart.E4 |
                     z.2 ∈ normalPlane P.Sigma P.iSigma z.1 ∧ ‖z.2‖ < sigmaProtect}
               IsCompact Csigma ∧ IsClosed Csigma ∧ IsOpen Usigma ∧
               ∃ kappa : SphereChart.E4 → ℝ,
                 ContDiff ℝ ∞ kappa ∧ HasCompactSupport kappa ∧
                 tsupport kappa ⊆ {x : SphereChart.E4 | ‖x‖ < 1 ∧ x ∉ Csigma} ∧
                 (∀ x : SphereChart.E4, 1 ≤ ‖x‖ → kappa x = 0) ∧
                 (∀ x : SphereChart.E4, x ∈ Usigma → kappa x = 0) ∧
               ∃ PsiReg : C(Z,Circle),
                 ContMDiff 𝓘(ℝ,SphereChart.E4) (𝓡 1) ∞
                   (fun x : O => PsiReg (ULift.up x)) ∧
                 (∀ x : Z, PsiReg x =
                   AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)
                     ((-kappa x.down.val : ℝ) : AddCircle (1 : ℝ)) * PsiSafe x) ∧
                 (∀ x : Z, (1 ≤ ‖x.down.val‖ ∨ x.down.val ∈ Usigma) →
                   PsiReg x = PsiSafe x) ∧
                 (∀ rv : (Set.Ioo (0 : ℝ) epsilonTube) × Y,
                   (rv.1 : ℝ) < sigmaProtect → PsiReg (Ejoint rv) =
                     AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)
                       ((-angleInfinity rv.2.val.1 : ℝ) : AddCircle (1 : ℝ)) * psi rv.2) ∧
                 (∀ rv : (Set.Ioo (0 : ℝ) epsilonTube) × Y,
                   (rv.1 : ℝ) < sigmaProtect →
                     (PsiReg (Ejoint rv) = 1 ↔ rv.2.val.2 = nuInward rv.2.val.1)) ∧
                 (∀ x : O, 1 ≤ ‖x.val‖ → PsiReg (ULift.up x) ≠ 1) ∧
               ∃ homReg : ContinuousMap.Homotopy PsiSafe PsiReg,
                 (∀ tx : I × Z, homReg tx =
                   AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)
                     ((-(tx.1 : ℝ) * kappa tx.2.down.val : ℝ) : AddCircle (1 : ℝ)) *
                       PsiSafe tx.2) ∧
                 (∀ (t : I) (x : Z), (1 ≤ ‖x.down.val‖ ∨ x.down.val ∈ Usigma) →
                   homReg (t,x) = PsiSafe x) ∧
               ∃ (V : Set SphereChart.E4) (hV : IsOpen V) (hVO : V ⊆ P.Kᶜ),
                 (∀ x : O, PsiReg (ULift.up x) = 1 → x.val ∈ V) ∧
               ∃ fReg : SphereChart.E4 → ℝ,
                 ContDiffOn ℝ ∞ fReg V ∧
                 (∀ (x : SphereChart.E4) (hx : x ∈ V),
                   AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)
                     (fReg x : AddCircle (1 : ℝ)) =
                       PsiReg (ULift.up (⟨x,hVO hx⟩ : O))) ∧
                 (∀ x : SphereChart.E4, x ∈ V → |fReg x| < (1/4 : ℝ)) ∧
                 (∀ (x : SphereChart.E4) (hx : x ∈ V),
                   fReg x = 0 ↔ PsiReg (ULift.up (⟨x,hVO hx⟩ : O)) = 1) ∧
                 (∀ x : SphereChart.E4, x ∈ V → fReg x = 0 →
                   fderiv ℝ fReg x ≠ 0) ∧
                 let S : Set SphereChart.E4 :=
                   P.K ∪ {x : SphereChart.E4 | ∃ hx : x ∉ P.K,
                     PsiReg (ULift.up (⟨x,hx⟩ : {x : SphereChart.E4 // x ∉ P.K})) = 1}
                 let W : Type u := ULift.{u} ↥S
                 let incl : W → SphereChart.E4 := fun w => w.down.val
                 IsClosed S ∧ IsCompact S ∧
                 S ⊆ Metric.closedBall (0 : SphereChart.E4) 1 ∧
                 CompactSpace W ∧ _root_.Topology.IsEmbedding incl ∧
                 ∃ csW : ChartedSpace (EuclideanHalfSpace 3) W,
                   letI : ChartedSpace (EuclideanHalfSpace 3) W := csW
                   IsManifold (𝓡∂ 3) ∞ W ∧
                   ContMDiff (𝓡∂ 3) 𝓘(ℝ,SphereChart.E4) ∞ incl ∧
                   ModelWithCorners.boundary («I» := (𝓡∂ 3)) W =
                     {w : W | incl w ∈ P.K} ∧
                   ∃ b : P.Sigma ≃ₜ ↥(ModelWithCorners.boundary («I» := (𝓡∂ 3)) W),
                     (∀ p : P.Sigma, incl (b p).val = P.iSigma p) ∧
                     ∃ ePage : ↥S → OpenPartialHomeomorph ↥S (EuclideanHalfSpace 3),
                     ∃ Fd : ↥S → SphereChart.E4 → EuclideanSpace ℝ (Fin 3),
                     ∃ Gd : ↥S → Set SphereChart.E4,
                       (∀ x : ↥S, x ∈ (ePage x).source) ∧
                       (∀ x : ↥S, IsOpen (Gd x)) ∧
                       (∀ x : ↥S, ContDiffOn ℝ ∞ (Fd x) (Gd x)) ∧
                       (∀ x : ↥S,
                         (Subtype.val : ↥S → SphereChart.E4) '' (ePage x).source ⊆ Gd x) ∧
                       (∀ x y : ↥S, y ∈ (ePage x).source →
                         (𝓡∂ 3) ((ePage x) y) = Fd x y.val) ∧
                       let eLift : W → OpenPartialHomeomorph W (EuclideanHalfSpace 3) :=
                         fun w => (Homeomorph.ulift : W ≃ₜ ↥S).toOpenPartialHomeomorph.trans
                           (ePage w.down)
                       csW.atlas = Set.range eLift ∧
                       csW.chartAt = eLift ∧
                       let R : W → SphereChart.E4 → EuclideanSpace ℝ (Fin 3) :=
                         fun w => Fd w.down
                       (∀ w : W, ContDiffAt ℝ ∞ (R w) (incl w)) ∧
                       (∀ w : W, ∀ᶠ w' in 𝓝 w,
                         R w (incl w') = (extChartAt (𝓡∂ 3) w) w') ∧
                       ContMDiff (𝓡 2) (𝓡∂ 3) ∞ (fun p : P.Sigma => (b p).val) ∧
                       ∃ (C0 : Set W) (hC0 : IsClopen C0),
                         (∀ p : P.Sigma, C0 = connectedComponent ((b p).val)) ∧
                         ModelWithCorners.boundary («I» := (𝓡∂ 3)) W ⊆ C0 ∧
                         IsCompact C0 ∧ IsPathConnected C0 ∧
                         let W0 : Type u := ↥C0
                         let incl0 : W0 → SphereChart.E4 := fun z => incl z.val
                         CompactSpace W0 ∧ PathConnectedSpace W0 ∧
                         Topology.IsEmbedding incl0 ∧
                         (∀ z : W0, ‖incl0 z‖ ≤ 1) ∧
                         let csW0 : ChartedSpace (EuclideanHalfSpace 3) W0 :=
                           TopologicalSpace.Opens.instChartedSpace
                             (H := EuclideanHalfSpace 3)
                             (s := (⟨C0, hC0.isOpen⟩ : TopologicalSpace.Opens W))
                         letI : ChartedSpace (EuclideanHalfSpace 3) W0 := csW0
                         IsManifold (𝓡∂ 3) ∞ W0 ∧
                         ContMDiff (𝓡∂ 3) (𝓡 4) ∞ incl0 ∧
                         ModelWithCorners.boundary («I» := (𝓡∂ 3)) W0 =
                           (Subtype.val : W0 → W) ⁻¹'
                             ModelWithCorners.boundary («I» := (𝓡∂ 3)) W ∧
                         ModelWithCorners.boundary («I» := (𝓡∂ 3)) W0 =
                           {z : W0 | incl0 z ∈ P.K} ∧
                         ∃ bC : P.Sigma ≃ₜ
                             ↥(ModelWithCorners.boundary («I» := (𝓡∂ 3)) W0),
                           (∀ p : P.Sigma, ((bC p).val).val = (b p).val) ∧
                           (∀ p : P.Sigma, incl0 (bC p).val = P.iSigma p) ∧
                           ContMDiff (𝓡 2) (𝓡∂ 3) ∞ (fun p : P.Sigma => (bC p).val) ∧
                           (∀ p : W, Function.Injective
                             (mfderiv (𝓡∂ 3) 𝓘(ℝ,SphereChart.E4) incl p)) ∧
                           (∀ z : W0, Function.Injective
                             (mfderiv (𝓡∂ 3) 𝓘(ℝ,SphereChart.E4) incl0 z)) ∧
                           ∃ alpha : W → (SphereChart.E4 →L[ℝ] ℝ),
                             Continuous alpha ∧ (∀ w : W, alpha w ≠ 0) ∧
                             (∀ w : W, (alpha w).comp
                               (mfderiv (𝓡∂ 3) 𝓘(ℝ,SphereChart.E4) incl w) = 0) ∧
                             (∀ p : P.Sigma,
                               0 < alpha ((b p).val) (quarterTurn p (nuInward p))) ∧
                             let ambient : Basis (Fin 4) ℝ SphereChart.E4 :=
                               (((PiLp.basisFun 2 ℝ (Fin 2)).prod
                                 (PiLp.basisFun 2 ℝ (Fin 2))).reindex
                                   (finSumFinEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4)).map e.toLinearEquiv
                             let std3 : Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) :=
                               PiLp.basisFun 2 ℝ (Fin 3)
                             ∃ Cw : Set (OpenPartialHomeomorph W (EuclideanHalfSpace 3)),
                               Cw ⊆ IsManifold.maximalAtlas (𝓡∂ 3) ∞ W ∧
                               (∀ p : W, ∃ d ∈ Cw, p ∈ d.source) ∧
                               (∀ d1 ∈ Cw, ∀ d2 ∈ Cw,
                                 ∀ y ∈ (d1.symm.trans d2).source,
                                   0 < LinearMap.det
                                     (mfderiv (𝓡∂ 3) (𝓡∂ 3) (d1.symm.trans d2) y).toLinearMap) ∧
                               (∀ d ∈ Cw, ∀ p ∈ d.source, ∀ n : SphereChart.E4,
                                 0 < alpha p n →
                                   0 < ambient.det (Fin.cons n
                                     (fun j : Fin 3 =>
                                       (mfderiv (𝓡∂ 3) 𝓘(ℝ,SphereChart.E4)
                                         (incl ∘ d.symm) (d p)) (std3 j)))) ∧
                               let alpha0 : W0 → (SphereChart.E4 →L[ℝ] ℝ) :=
                                 fun z => alpha z.val
                               Continuous alpha0 ∧ (∀ z : W0, alpha0 z ≠ 0) ∧
                               (∀ z : W0, (alpha0 z).comp
                                 (mfderiv (𝓡∂ 3) 𝓘(ℝ,SphereChart.E4) incl0 z) = 0) ∧
                               (∀ p : P.Sigma,
                                 0 < alpha0 (bC p).val (quarterTurn p (nuInward p))) ∧
                               ∃ Cw0 : Set (OpenPartialHomeomorph W0 (EuclideanHalfSpace 3)),
                                 Cw0 ⊆ IsManifold.maximalAtlas (𝓡∂ 3) ∞ W0 ∧
                                 (∀ z : W0, ∃ d ∈ Cw0, z ∈ d.source) ∧
                                 (∀ d1 ∈ Cw0, ∀ d2 ∈ Cw0,
                                   ∀ y ∈ (d1.symm.trans d2).source,
                                     0 < LinearMap.det
                                       (mfderiv (𝓡∂ 3) (𝓡∂ 3) (d1.symm.trans d2) y).toLinearMap) ∧
                                 (∀ d ∈ Cw0, ∀ z ∈ d.source, ∀ n : SphereChart.E4,
                                   0 < alpha0 z n →
                                     0 < ambient.det (Fin.cons n
                                       (fun j : Fin 3 =>
                                         (mfderiv (𝓡∂ 3) 𝓘(ℝ,SphereChart.E4)
                                           (incl0 ∘ d.symm) (d z)) (std3 j))))
) := by
  classical
  intro e c m hm h2 w P
  have hParent :=
    Task0304ActualPageBoundaryFactoryRecovery.ball_safe_packet_actual_page_boundary_factory_recovery
      e c m hm h2 w P
  as_aux_lemma =>
    rcases hParent with ⟨cSigma,hParent⟩
    letI : ChartedSpace Plane P.Sigma := cSigma
    refine ⟨cSigma,?_⟩
    as_aux_lemma =>
      rcases hParent with ⟨hM,hParent⟩
      letI : IsManifold (𝓡 2) ∞ P.Sigma := hM
      refine ⟨hM,?_⟩
      as_aux_lemma =>
        rcases hParent with ⟨hiSmooth,hiImm,C,hCover,hMax,hPositive,A,hZero,hAgree,mu,F,hParent⟩
        refine ⟨hiSmooth,hiImm,C,hCover,hMax,hPositive,A,hZero,?_⟩
        refine ⟨hAgree,mu,F,?_⟩
        rcases hParent with ⟨hEarlier,oN,quarterTurn,R,Ru,hActions,hDeltaC,hSign,muG,G,hG,hMuG,hKer,hGAll,hLocal,epsilonTube,hParent⟩
        refine ⟨hEarlier,oN,quarterTurn,R,Ru,hActions,hDeltaC,hSign,?_⟩
        refine ⟨muG,G,hG,hMuG,hKer,hGAll,hLocal,epsilonTube,?_⟩
        as_aux_lemma =>
          rcases hParent with ⟨hEpsilonTube,hU,H,hForward,hPi,hNu,hCoordinates,hZeroSection,hOffRange,hOffK,hTimeContinuous,hTimeZero,hTimeAdd,hTimeOne,hRadius,E,hParent⟩
          refine ⟨hEpsilonTube,hU,H,hForward,hPi,hNu,hCoordinates,hZeroSection,?_⟩
          refine ⟨hOffRange,hOffK,hTimeContinuous,hTimeZero,hTimeAdd,hTimeOne,hRadius,E,?_⟩
          rcases hParent with ⟨hE,hDegree,Q,g,hCorrection,hEquiv,s0,hs0,hGZero,sInfinity,hsInfinity,hNormalInfinity,hApproxInfinity,hTauSmooth,hTauNormal,hPointBasis,hParent⟩
          refine ⟨hE,hDegree,Q,g,hCorrection,hEquiv,s0,hs0,?_⟩
          refine ⟨hGZero,sInfinity,hsInfinity,hNormalInfinity,hApproxInfinity,hTauSmooth,hTauNormal,hPointBasis,?_⟩
          as_aux_lemma =>
            rcases hParent with ⟨unitNu,hUnitNu,b,hbUnit,psi,hPsi,phi,hPhi,hPhiZero,hPhiEquiv,hPhaseCompare,Ejoint,hJointFormula,hAnchor,Djoint,hJointCompare,hParent⟩
            refine ⟨unitNu,hUnitNu,b,hbUnit,psi,hPsi,phi,hPhi,?_⟩
            refine ⟨hPhiZero,hPhiEquiv,hPhaseCompare,Ejoint,hJointFormula,hAnchor,Djoint,hJointCompare,?_⟩
            rcases hParent with ⟨hCarrierCompact,hCarrierClosed,hCarrierSubset,B,hBzero,hBradial,Gpolar,hGpolar,hGpolarOutside,hom,hHom,hNear,PsiPolar,hPsiPolar,hNearPsi,hClosedK,hParent⟩
            refine ⟨hCarrierCompact,hCarrierClosed,hCarrierSubset,B,hBzero,hBradial,Gpolar,hGpolar,?_⟩
            refine ⟨hGpolarOutside,hom,hHom,hNear,PsiPolar,hPsiPolar,hNearPsi,hClosedK,?_⟩
            as_aux_lemma =>
              rcases hParent with ⟨hCcompact,hCclosed,hCsubset,hSclosed,hNopen,hSN,hNS,hNearSmooth,aComplex,haSmooth,haClose,haEq,haNZ,PsiSmooth,hPsiSmooth,hPsiNorm,hParent⟩
              refine ⟨hCcompact,hCclosed,hCsubset,hSclosed,hNopen,hSN,hNS,hNearSmooth,?_⟩
              refine ⟨aComplex,haSmooth,haClose,haEq,haNZ,PsiSmooth,hPsiSmooth,hPsiNorm,?_⟩
              rcases hParent with ⟨hPsiEq,hNearSmoothPsi,homSmooth,hHomLiteral,hHomFixed,outIncl,hOutIncl,L,hL,push,hPush,angleInfinity,hAngleSmooth,hAngleContact,hNuSmooth,hNuNormal,hParent⟩
              refine ⟨hPsiEq,hNearSmoothPsi,homSmooth,hHomLiteral,hHomFixed,outIncl,hOutIncl,L,?_⟩
              refine ⟨hL,push,hPush,angleInfinity,hAngleSmooth,hAngleContact,hNuSmooth,hNuNormal,?_⟩
              as_aux_lemma =>
                rcases hParent with ⟨hNuInward,delta,hDeltaPos,hDeltaQuarter,hPage,Lbar,hLbar,hLbarAgree,Mbar,hMbar,hMbarFixed,rho,hRho,hRhoDelta,hRhoEps,gauge,hParent⟩
                refine ⟨hNuInward,delta,hDeltaPos,hDeltaQuarter,hPage,Lbar,hLbar,hLbarAgree,?_⟩
                refine ⟨Mbar,hMbar,hMbarFixed,rho,hRho,hRhoDelta,hRhoEps,gauge,?_⟩
                rcases hParent with ⟨hGaugeSmooth,hGaugePoint,hGaugeOutside,dSmooth,hDSmooth,hDprotect,PsiRot,hPsiRotLiteral,PsiSafe,hSafeSmooth,hSafeLiteral,hSafeGerm,hSafeRay,hAvoid,Lsafe,hLsafePhase,hParent⟩
                refine ⟨hGaugeSmooth,hGaugePoint,hGaugeOutside,dSmooth,hDSmooth,hDprotect,PsiRot,hPsiRotLiteral,?_⟩
                refine ⟨PsiSafe,hSafeSmooth,hSafeLiteral,hSafeGerm,hSafeRay,hAvoid,Lsafe,hLsafePhase,?_⟩
                as_aux_lemma =>
                  rcases hParent with ⟨hSafeSheet,homRotate,hHomRotateLiteral,homSafe,hHomSafeLiteral,hHomSafeFixed,
                    sigmaProtect,hSigma,hTwoSigma,hCsigma,hCsigmaClosed,hUsigma,kappa,hKappa,hKappaCompact,
                    hKappaSupport,hParent⟩
                  refine ⟨hSafeSheet,homRotate,hHomRotateLiteral,homSafe,hHomSafeLiteral,hHomSafeFixed,sigmaProtect,hSigma,?_⟩
                  refine ⟨hTwoSigma,hCsigma,hCsigmaClosed,hUsigma,kappa,hKappa,hKappaCompact,hKappaSupport,?_⟩
                  rcases hParent with ⟨hKappaExterior,hKappaProtected,PsiReg,hRegSmooth,hRegLiteral,hRegFixed,
                    hRegGerm,hRegRay,hRegAvoid,homReg,hHomRegLiteral,hHomRegFixed,V,hV,hVO,hFibre,hParent⟩
                  refine ⟨hKappaExterior,hKappaProtected,PsiReg,hRegSmooth,hRegLiteral,hRegFixed,hRegGerm,hRegRay,?_⟩
                  refine ⟨hRegAvoid,homReg,hHomRegLiteral,hHomRegFixed,V,hV,hVO,hFibre,?_⟩
                  as_aux_lemma =>
                    rcases hParent with ⟨fReg,hfReg,hfPhase,hfBound,hZeroiff,hRegDf,hParent⟩
                    refine ⟨fReg,hfReg,hfPhase,hfBound,hZeroiff,hRegDf,?_⟩
                    as_aux_lemma =>
                      let S : Set SphereChart.E4 := P.K ∪ {x : SphereChart.E4 | ∃ hx : x ∉ P.K,
                        PsiReg (ULift.up (⟨x,hx⟩ : {x : SphereChart.E4 // x ∉ P.K})) = 1}
                      let W : Type u := ULift.{u} ↥S
                      let incl : W → SphereChart.E4 := fun w => w.down.val
                      rcases hParent with ⟨hClosedPage,hCompactPage,hBallPage,hCompactW,hEmbeddingW,csW,hParent⟩
                      letI : ChartedSpace (EuclideanHalfSpace 3) W := csW
                      letI : CompactSpace W := hCompactW
                      refine ⟨hClosedPage,hCompactPage,hBallPage,hCompactW,hEmbeddingW,csW,?_⟩
                      rcases hParent with ⟨hManifoldW,hSmoothIncl,hBoundaryW,boundaryMap,hBoundaryMap,hParent⟩
                      letI : IsManifold (𝓡∂ 3) ∞ W := hManifoldW
                      refine ⟨hManifoldW,hSmoothIncl,hBoundaryW,boundaryMap,hBoundaryMap,?_⟩
                      rcases hParent with ⟨ePage,Fd,Gd,hPageCover,hGdOpen,hFdSmooth,hAmbient,hForwardPage,hParent⟩
                      refine ⟨ePage,Fd,Gd,hPageCover,hGdOpen,hFdSmooth,hAmbient,hForwardPage,?_⟩
                      let eLift : W → OpenPartialHomeomorph W (EuclideanHalfSpace 3) :=
                        fun w => (Homeomorph.ulift : W ≃ₜ ↥S).toOpenPartialHomeomorph.trans (ePage w.down)
                      rcases hParent with ⟨hAtlas,hChosen,hParent⟩
                      refine ⟨hAtlas,hChosen,?_⟩
                      let Rambient : W → SphereChart.E4 → EuclideanSpace ℝ (Fin 3) := fun w => Fd w.down
                      rcases hParent with ⟨hRAt,hRLocal,hSmoothBoundary,C0,hC0,hComponentAt,hAllBoundary,
                        hCompactC0,hPathC0,hParent⟩
                      refine ⟨hRAt,hRLocal,hSmoothBoundary,C0,hC0,hComponentAt,hAllBoundary,hCompactC0,hPathC0,?_⟩
                      let W0 : Type u := ↥C0
                      let incl0 : W0 → SphereChart.E4 := fun z => incl z.val
                      rcases hParent with ⟨hCompactW0,hPathW0,hEmbedding0,hBall0,hParent⟩
                      refine ⟨hCompactW0,hPathW0,hEmbedding0,hBall0,?_⟩
                      let csW0 : ChartedSpace (EuclideanHalfSpace 3) W0 :=
                        TopologicalSpace.Opens.instChartedSpace (H := EuclideanHalfSpace 3)
                          (s := (⟨C0,hC0.isOpen⟩ : TopologicalSpace.Opens W))
                      letI : ChartedSpace (EuclideanHalfSpace 3) W0 := csW0
                      rcases hParent with ⟨hM0,hSmooth0,hBoundary0,hBoundaryPhysical0,bC,hDoubleVal,
                        hPhysical0,hSmoothBoundary0⟩
                      letI : IsManifold (𝓡∂ 3) ∞ W0 := hM0
                      refine ⟨hM0,hSmooth0,hBoundary0,hBoundaryPhysical0,bC,hDoubleVal,hPhysical0,hSmoothBoundary0,?_⟩
                      as_aux_lemma =>
                        let nuInward : P.Sigma → SphereChart.E4 := fun p =>
                          Real.cos (2 * Real.pi * angleInfinity p) • sInfinity p +
                            Real.sin (2 * Real.pi * angleInfinity p) • quarterTurn p (sInfinity p)
                        have hRecovery : ∀ w : W, ContDiffAt ℝ ∞ (Rambient w) (incl w) ∧
                            ∀ᶠ q in 𝓝 w, Rambient w (incl q) = extChartAt (𝓡∂ 3) w q :=
                          fun w => ⟨hRAt w,hRLocal w⟩
                        have hRankW : ∀ w : W, Function.Injective
                            (mfderiv (𝓡∂ 3) 𝓘(ℝ,SphereChart.E4) incl w) :=
                          M619RecoveredAmbientRank.actual_recovered_inclusion_mfderiv_injective
                            incl hSmoothIncl Rambient hRecovery
                        let Nt := normalTotalSpace P.Sigma P.iSigma
                        let T : Nt → SphereChart.E4 := fun z => P.iSigma z.val.1 + z.val.2
                        let D : Set Nt := {z | ‖z.val.2‖ < epsilonTube}
                        let U : TopologicalSpace.Opens SphereChart.E4 := ⟨T '' D,hU⟩
                        let O : TopologicalSpace.Opens SphereChart.E4 := ⟨P.Kᶜ,hClosedK.isOpen_compl⟩
                        have hSigmaEps : sigmaProtect < epsilonTube := by
                          have hrho : rho < epsilonTube := by linarith
                          linarith
                        have hRange : Set.range P.iSigma = P.K := by
                          ext x
                          constructor
                          · rintro ⟨p,rfl⟩
                            exact p.down.property
                          · intro hx
                            exact ⟨ULift.up (⟨x,hx⟩ : ↥P.K),rfl⟩
                        have hKCompact : IsCompact P.K :=
                          hCompactPage.of_isClosed_subset hClosedK (fun _ hx => Or.inl hx)
                        let B : RetainedPhaseFields P.Sigma := RetainedPhaseFields.mk
                          (normalPlane P.Sigma P.iSigma) P.K P.iSigma
                          sInfinity (fun p => quarterTurn p (sInfinity p)) angleInfinity
                          epsilonTube sigmaProtect hSigmaEps
                          hNuSmooth.continuous (fun p => (hNuNormal p).1) (fun p => (hNuNormal p).2)
                          psi Ejoint PsiReg
                          hPsi hJointFormula hRegGerm
                          hRegRay V hV
                          hVO (fun x hx => hFibre (⟨x.val,x.property⟩ : O) hx) fReg
                          (fun x hx => hfPhase x hx) hfBound
                        run_tac do
                          let err ← IO.getStderr
                          err.putStrLn "M627 B-built"
                          err.flush
                        have hFin : ∀ p : P.Sigma, Module.finrank ℝ ((RetainedPhaseFields.N B) p) = 2 := by
                          intro p
                          exact Task0304ActualPacketNormalPlanes.normalPlane_finrank P.Sigma P.iSigma p (hiImm p)
                        let GData : RetainedGeometry (𝓡 2) B := actualRetainedGeometryFromActualFields B
                          U H hForward hSigma hKCompact hRange hfReg hZeroiff hRegDf hPi hNu
                          hsInfinity hTauSmooth hNuSmooth oN quarterTurn hPointBasis
                          (fun p F hF => hActions.2.2.1 p F hF) hFin
                        run_tac do
                          let err ← IO.getStderr
                          err.putStrLn "M627 G-built"
                          err.flush
                        letI : ChartedSpace (EuclideanHalfSpace 3) (ActualW B) := csW
                        letI : IsManifold (𝓡∂ 3) ∞ (ActualW B) := hManifoldW
                        letI : CompactSpace (ActualW B) := hCompactW
                        have hPhys : ContMDiff (𝓡∂ 3) 𝓘(ℝ,SphereChart.E4) ∞ (physical B) := hSmoothIncl
                        obtain ⟨alpha,hAlphaCont,hAlphaNZ,hAlphaAnn,hAlphaPositive⟩ :=
                          actual_global_page_conormal (𝓡 2) B GData hPhys
                        run_tac do
                          let err ← IO.getStderr
                          err.putStrLn "M627 alpha-built"
                          err.flush
                        have hAlphaBoundary : ∀ p : P.Sigma,
                            0 < alpha ((boundaryMap p).val) (quarterTurn p (nuInward p)) := by
                          intro p
                          exact hAlphaPositive p ((boundaryMap p).val) (hBoundaryMap p)
                        let alpha0 : W0 → (SphereChart.E4 →L[ℝ] ℝ) := fun z => alpha z.val
                        obtain ⟨hRank0,hAlpha0Cont,hAlpha0NZ,hAlpha0Ann⟩ :=
                          M619SameOpensRestriction.actual_same_opens_rank_covector_restriction
                            C0 hC0 incl hSmoothIncl hRankW alpha hAlphaCont hAlphaNZ hAlphaAnn
                        have hAlphaBoundary0 : ∀ p : P.Sigma,
                            0 < alpha0 (bC p).val (quarterTurn p (nuInward p)) := by
                          intro p
                          change 0 < alpha (((bC p).val).val) (quarterTurn p (nuInward p))
                          rw [hDoubleVal p]
                          exact hAlphaBoundary p
                        refine ⟨hRankW,hRank0,alpha,hAlphaCont,hAlphaNZ,hAlphaAnn,hAlphaBoundary,?_⟩
                        have hPositiveW := actual_positive_atlas_from_coorientation
                          e incl hSmoothIncl hRankW alpha hAlphaCont hAlphaNZ hAlphaAnn
                        dsimp only [PositiveAtlasConclusion,originalAmbientBasis,stdPlane] at hPositiveW
                        rcases hPositiveW with ⟨Cw,hCwMax,hCwCover,hCwTransition,hCwFrame⟩
                        refine ⟨Cw,hCwMax,hCwCover,hCwTransition,hCwFrame,
                          hAlpha0Cont,hAlpha0NZ,hAlpha0Ann,hAlphaBoundary0,?_⟩
                        change PositiveAtlasConclusion e incl0 alpha0
                        exact actual_positive_atlas_from_coorientation
                          e incl0 hSmooth0 hRank0 alpha0 hAlpha0Cont hAlpha0NZ hAlpha0Ann

run_elab do
  let err ← IO.getStderr
  err.putStrLn "M627 public-complete"
  err.flush


end KnotHolonomy.ProofExecution20261021.Task0304ActualRecoveredFactoryPositiveAtlas
