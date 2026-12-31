import KnotHolonomy.ProofExecution20261021.Task0304ActualSameCirclePatchLog
import KnotHolonomy.ProofExecution20261021.Task0304ActualCutoffCircleHomotopy
import KnotHolonomy.ProofExecution20261021.Task0304ActualPacketNormalPlanes
import Mathlib.Topology.Constructions.SumProd
import Mathlib.Topology.Homeomorph.Lemmas

/-!
SOURCE_ONLY_NOT_LEAN_CHECKED.

Actual local fixed-normal-radius normalization for EVERY original packet.
SAME M309 geometry, functional, single F and all old outputs are retained.
The polar homeomorphism is constructed from the actual ProductBall APIs.
The actual M309 real log supplies h; k is its fixed eta/2 angle-zero anchor.
The derived real correction h o J - k is fed to the actual M316 tool with
U=univ and rho=1. No log, J, homotopy or normal-form provider is a public input.

Only the NEW local endpoint is radial-independent and coordinate-equivariant.
The original F and intermediate homotopies may keep the 1/r defect. Only the
local real base defect k extends to the axis; the circle endpoint need not.
The SAME cSigma/hM also supply actual normalPlane rank2 and the globally
operator-continuous actual normalProjector through M319 generic lemmas.
No overlap coherence of J/N, framing, tube, smooth germ, W or Gauss claim.
M316 now has strict success; M319 is source-only. This draft has native execution 0.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
universe u
open Set Function CategoryTheory AlgebraicTopology unitInterval
open scoped Manifold ContDiff Topology InnerProductSpace
open KnotHolonomy.Unknotting

namespace KnotHolonomy.ProofExecution20261021.Task0304ActualLocalCircleNormalization

open KnotHolonomy.Geometry SurfaceLocalGeometry
open KnotHolonomy.Handoff20261011.ClassicalGenusComparison
open KnotHolonomy.Handoff20261011.TargetConvention
open KnotHolonomy.Handoff20261011.IntegralSingularLoopClass
open Task0304BallSafeDependentPacket Task0304BallSafeNormalTransitions
open Task0304ActualGeometricPathAvoidance
open Task0304ActualLocalMeridianFunctional Task0304ActualProductBallMeridianIso
open Task0304ActualWholeOverlapRelativeAgreement Task0304ActualGlobalMeridianFunctional
open Task0304ActualGlobalMeridianMonodromy
open Task0304ActualConvexMeridianCocycle Task0304ActualCechPartitionCircle
open Task0304ActualCircleCharacterRealization Task0304ActualPacketCircleMeridianMap
open Task0304ActualSameCirclePatchLog Task0304ActualCutoffCircleHomotopy
open Task0304ActualPacketNormalPlanes

private def actualTheta (c : Plane ≃L[ℝ] ℂ)
    (E : OpenPartialHomeomorph SphereChart.E4 (Plane × Plane))
    (K : Set SphereChart.E4) (hZero : ∀ y ∈ E.source, y ∈ K ↔ (E y).2 = 0)
    (a : Plane) (D : ProductBallData c E a) :
    C(ULift.{u} (PuncturedPatch c E K a D), AddCircle (1 : ℝ)) :=
  (AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)).symm.toContinuousMap.comp
    ((⟨ULift.down, continuous_uliftDown⟩ : C(ULift.{u} Circle, Circle)).comp
      (liftedPuncturedPatchCircleHomotopyEquiv c E K hZero a D).toFun)

private def actualPolarJ (c : Plane ≃L[ℝ] ℂ)
    (E : OpenPartialHomeomorph SphereChart.E4 (Plane × Plane))
    (K : Set SphereChart.E4) (hZero : ∀ y ∈ E.source, y ∈ K ↔ (E y).2 = 0)
    (a : Plane) (D : ProductBallData c E a) :
    ((↥(Metric.ball a D.ρ) × BoundedRadius D.η) × AddCircle (1 : ℝ)) ≃ₜ
      ULift.{u} (PuncturedPatch c E K a D) := by
  let e := AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)
  let rearrange :
      ((↥(Metric.ball a D.ρ) × BoundedRadius D.η) × AddCircle (1 : ℝ)) ≃ₜ
        (↥(Metric.ball a D.ρ) × (Circle × BoundedRadius D.η)) :=
    (Homeomorph.prodAssoc _ _ _).trans
      ((Homeomorph.refl _).prodCongr
        ((Homeomorph.prodComm _ _).trans (e.prodCongr (Homeomorph.refl _))))
  exact ((rearrange.trans
    ((Homeomorph.refl _).prodCongr (puncturedDiskPolar D.η).symm)).trans
      (puncturedPatchHomeomorph c E K hZero a D).symm).trans
        (Homeomorph.ulift.{u} (X := PuncturedPatch c E K a D)).symm

private theorem actualPolarJ_formula (c : Plane ≃L[ℝ] ℂ)
    (E : OpenPartialHomeomorph SphereChart.E4 (Plane × Plane))
    (K : Set SphereChart.E4) (hZero : ∀ y ∈ E.source, y ∈ K ↔ (E y).2 = 0)
    (a : Plane) (D : ProductBallData c E a)
    (b : ↥(Metric.ball a D.ρ) × BoundedRadius D.η) (z : AddCircle (1 : ℝ)) :
    actualPolarJ.{u} c E K hZero a D (b,z) = ULift.up
      ((puncturedPatchHomeomorph c E K hZero a D).symm
        (b.1,(puncturedDiskPolar D.η).symm
          ((AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)) z,b.2))) := rfl

private theorem actualTheta_polarJ (c : Plane ≃L[ℝ] ℂ)
    (E : OpenPartialHomeomorph SphereChart.E4 (Plane × Plane))
    (K : Set SphereChart.E4) (hZero : ∀ y ∈ E.source, y ∈ K ↔ (E y).2 = 0)
    (a : Plane) (D : ProductBallData c E a)
    (q : (↥(Metric.ball a D.ρ) × BoundedRadius D.η) × AddCircle (1 : ℝ)) :
    actualTheta.{u} c E K hZero a D (actualPolarJ.{u} c E K hZero a D q) = q.2 := by
  let e := AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)
  let P := puncturedPatchHomeomorph c E K hZero a D
  let R := puncturedDiskPolar D.η
  have hcoord : P ((actualPolarJ.{u} c E K hZero a D q).down) =
      (q.1.1,R.symm (e q.2,q.1.2)) := by
    change P (P.symm (q.1.1,R.symm (e q.2,q.1.2))) = _
    exact P.apply_symm_apply _
  change e.symm ((R ((P ((actualPolarJ.{u} c E K hZero a D q).down)).2)).1) = q.2
  rw [hcoord]
  simpa only [Homeomorph.apply_symm_apply] using e.symm_apply_apply q.2

/-- Concrete algebraic consumer of M316. All inputs here are private intermediates;
the public packet theorem below supplies f and g from SAME F and actual M309 h. -/
private theorem product_normalization {T R : Type} [TopologicalSpace T] [TopologicalSpace R]
    (r0 : R) (f : C((T × R) × AddCircle (1 : ℝ), AddCircle (1 : ℝ)))
    (g : C((T × R) × AddCircle (1 : ℝ), ℝ))
    (hg : ∀ y, (g y : AddCircle (1 : ℝ)) = f y - y.2) :
    ∃ k : C(T, ℝ),
      (∀ v, k v = g ((v,r0),0)) ∧
      (∀ v, (k v : AddCircle (1 : ℝ)) = f ((v,r0),0)) ∧
      (∀ (v : T) (r : R) (z : AddCircle (1 : ℝ)),
        f ((v,r),z) - (f ((v,r0),0) + z) =
          ((g ((v,r),z) - k v : ℝ) : AddCircle (1 : ℝ))) ∧
      ∃ H : C(I × ((T × R) × AddCircle (1 : ℝ)), AddCircle (1 : ℝ)),
        (∀ (t : I) (v : T) (r : R) (z : AddCircle (1 : ℝ)),
          H (t,((v,r),z)) = f ((v,r),z) -
            (((t : ℝ) * (g ((v,r),z) - k v) : ℝ) : AddCircle (1 : ℝ))) ∧
        (∀ (b : T × R) (z : AddCircle (1 : ℝ)), H (0,(b,z)) = f (b,z)) ∧
        (∀ (v : T) (r : R) (z : AddCircle (1 : ℝ)),
          H (1,((v,r),z)) = f ((v,r0),0) + z) ∧
        (∀ (v : T) (r : R) (z : AddCircle (1 : ℝ)),
          H (1,((v,r),z)) - z = (k v : AddCircle (1 : ℝ))) ∧
        (∀ (t : I) (v : T), H (t,((v,r0),0)) = f ((v,r0),0)) ∧
        (∀ (v : T) (r : R) (z w : AddCircle (1 : ℝ)),
          H (1,((v,r),z+w)) = H (1,((v,r),z)) + w) ∧
        (∀ (v : T) (r1 r2 : R) (z : AddCircle (1 : ℝ)),
          H (1,((v,r1),z)) = H (1,((v,r2),z))) := by
  let Z := (T × R) × AddCircle (1 : ℝ)
  let anchor : C(T, Z) :=
    ⟨fun v => ((v,r0),0),(continuous_id.prodMk continuous_const).prodMk continuous_const⟩
  let project : C(Z, T) := ⟨fun y => y.1.1,continuous_fst.comp continuous_fst⟩
  let k : C(T, ℝ) := g.comp anchor
  let N : C(Z, AddCircle (1 : ℝ)) :=
    ⟨fun y => f ((y.1.1,r0),0) + y.2,
      (f.continuous.comp (anchor.continuous.comp project.continuous)).add continuous_snd⟩
  let ell : C(Z, ℝ) :=
    ⟨fun y => g y - k y.1.1,g.continuous.sub (k.continuous.comp project.continuous)⟩
  have hk (v : T) : k v = g ((v,r0),0) := rfl
  have hq (v : T) : (k v : AddCircle (1 : ℝ)) = f ((v,r0),0) := by
    have hv := hg ((v,r0),0)
    change (k v : AddCircle (1 : ℝ)) = f ((v,r0),0) - 0 at hv
    simpa only [sub_zero] using hv
  have hdelta (v : T) (r : R) (z : AddCircle (1 : ℝ)) :
      f ((v,r),z) - (f ((v,r0),0) + z) =
        ((g ((v,r),z) - k v : ℝ) : AddCircle (1 : ℝ)) := by
    rw [AddCircle.coe_sub, hg, hq]
    abel
  let rho : C(Z, ℝ) := ContinuousMap.const Z 1
  let hu : C((Set.univ : Set Z), ℝ) :=
    ⟨fun y => ell y,ell.continuous.comp continuous_subtype_val⟩
  have hsupport : tsupport (rho : Z → ℝ) ⊆ (Set.univ : Set Z) := Set.subset_univ _
  let K := cutoffCircleHomotopy isOpen_univ f rho hu hsupport
  let H : C(I × Z, AddCircle (1 : ℝ)) := K.toContinuousMap
  have hreal (y : Z) : cutoffRealExtension isOpen_univ rho hu hsupport y = ell y := by
    have hon := cutoffRealExtension_on isOpen_univ rho hu hsupport (⟨y,Set.mem_univ y⟩ : Set.univ)
    change cutoffRealExtension isOpen_univ rho hu hsupport y = (1 : ℝ) * ell y at hon
    simpa only [one_mul] using hon
  have hlogU (y : (Set.univ : Set Z)) :
      f y - N y = (hu y : AddCircle (1 : ℝ)) := by
    exact hdelta y.val.1.1 y.val.1.2 y.val.2
  have hEndpoint (y : Z) : cutoffCircleEndpoint isOpen_univ f rho hu hsupport y = N y :=
    cutoffCircleEndpoint_log isOpen_univ f rho hu hsupport (fun z => N z) hlogU
      y (Set.mem_univ y) rfl
  have hformula (t : I) (v : T) (r : R) (z : AddCircle (1 : ℝ)) :
      H (t,((v,r),z)) = f ((v,r),z) -
        (((t : ℝ) * (g ((v,r),z) - k v) : ℝ) : AddCircle (1 : ℝ)) := by
    change K (t,((v,r),z)) = f ((v,r),z) -
      (((t : ℝ) * ell ((v,r),z) : ℝ) : AddCircle (1 : ℝ))
    rw [cutoffCircleHomotopy_formula, hreal]
  have hstart (b : T × R) (z : AddCircle (1 : ℝ)) : H (0,(b,z)) = f (b,z) :=
    K.map_zero_left (b,z)
  have hend (v : T) (r : R) (z : AddCircle (1 : ℝ)) :
      H (1,((v,r),z)) = f ((v,r0),0) + z := by
    exact (K.map_one_left ((v,r),z)).trans (hEndpoint ((v,r),z))
  have hdefect (v : T) (r : R) (z : AddCircle (1 : ℝ)) :
      H (1,((v,r),z)) - z = (k v : AddCircle (1 : ℝ)) := by
    rw [hend, add_sub_cancel_right]
    exact (hq v).symm
  have hfixed (t : I) (v : T) : H (t,((v,r0),0)) = f ((v,r0),0) := by
    rw [hformula, hk, sub_self, mul_zero, AddCircle.coe_zero, sub_zero]
  have hequivariant (v : T) (r : R) (z w : AddCircle (1 : ℝ)) :
      H (1,((v,r),z+w)) = H (1,((v,r),z)) + w := by
    rw [hend, hend]
    abel
  have hradial (v : T) (r1 r2 : R) (z : AddCircle (1 : ℝ)) :
      H (1,((v,r1),z)) = H (1,((v,r2),z)) := by rw [hend, hend]
  exact ⟨k,hk,hq,hdelta,H,hformula,hstart,hend,hdefect,hfixed,hequivariant,hradial⟩

/-- EVERY original witness/packet retains the SAME M309 outputs. Actual local
logs produce fixed-radius anchors and an actual M316-derived local homotopy. -/
theorem ball_safe_packet_actual_local_circle_normalization :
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
          H (1,((v,r1),z)) = H (1,((v,r2),z))) := by
  intro e c m hm h2 w P
  obtain ⟨cSigma,hM,hiSmooth,hiImm,C,hCover,hMax,hPositive,A,hZero,hAgree,mu,F,hOld,hLogs⟩ :=
    ball_safe_packet_actual_same_circle_local_phase_logs e c m hm h2 w P
  letI : ChartedSpace Plane P.Sigma := cSigma
  letI : IsManifold (𝓡 2) ∞ P.Sigma := hM
  refine ⟨cSigma,hM,hiSmooth,hiImm,C,hCover,hMax,hPositive,A,hZero,hAgree,mu,F,
    ⟨hOld,hLogs⟩,
    (fun p => normalPlane_finrank P.Sigma P.iSigma p (hiImm p)),
    (fun p => (projector_ranges P.Sigma P.iSigma p).2),
    normalProjector_continuous P.Sigma P.iSigma hiSmooth hiImm,?_⟩
  intro p a D
  let T := ↥(Metric.ball a D.ρ)
  let R := BoundedRadius D.η
  let r0 : R := ⟨D.η / 2, by constructor <;> linarith [D.normal_positive]⟩
  let J := actualPolarJ.{u} c (A p).E P.K (hZero p) a D
  have hJ := actualPolarJ_formula.{u} c (A p).E P.K (hZero p) a D
  have hTheta := actualTheta_polarJ.{u} c (A p).E P.K (hZero p) a D
  have hlocal := hLogs p a D
  change ∃ h : C(ULift.{u} (PuncturedPatch c (A p).E P.K a D), ℝ),
    ∀ y, (h y : AddCircle (1 : ℝ)) =
      F ((globalPuncturedPatchInclusion.{u} c (A p).E P.K a D) y) -
        actualTheta.{u} c (A p).E P.K (hZero p) a D y at hlocal
  obtain ⟨h,hh⟩ := hlocal
  let j : C((T × R) × AddCircle (1 : ℝ),
      ULift.{u} (PuncturedPatch c (A p).E P.K a D)) := ⟨J,J.continuous_toFun⟩
  let f : C((T × R) × AddCircle (1 : ℝ), AddCircle (1 : ℝ)) :=
    (F.comp (globalPuncturedPatchInclusion.{u} c (A p).E P.K a D)).comp j
  let g : C((T × R) × AddCircle (1 : ℝ), ℝ) := h.comp j
  have hg (y : (T × R) × AddCircle (1 : ℝ)) :
      (g y : AddCircle (1 : ℝ)) = f y - y.2 := by
    change (h (J y) : AddCircle (1 : ℝ)) = F
      ((globalPuncturedPatchInclusion.{u} c (A p).E P.K a D) (J y)) - y.2
    rw [hh, hTheta]
  obtain ⟨k,hk,hq,hdelta,H,hformula,hstart,hend,hdefect,hfixed,hequivariant,hradial⟩ :=
    product_normalization r0 f g hg
  exact ⟨J,hJ,(fun b z => hTheta (b,z)),h,hh,k,hk,hq,hdelta,H,hformula,hstart,hend,hdefect,
    hfixed,hequivariant,hradial⟩

end KnotHolonomy.ProofExecution20261021.Task0304ActualLocalCircleNormalization
