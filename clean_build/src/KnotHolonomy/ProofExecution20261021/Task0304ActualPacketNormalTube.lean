import KnotHolonomy.ProofExecution20261021.Task0304ActualNormalMeridianSign
import KnotHolonomy.ProofExecution20261021.Task0304ActualNormalTube
import Mathlib.Tactic

/-!
SOURCE-ONLY M372: the SAME original packet and all M353 witnesses/conclusions
are retained as one left conjunct. The right conjunct supplies the actual ambient
normal tube for the SAME chosen smooth structure and the SAME P.iSigma.
No unit-ball containment, equality with a chosen local frame, framing, W or Gauss
conclusion is asserted. Native/printer execution waits Root gate, registration,
and the actual strict M370 parent.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
universe u
open Set Function CategoryTheory AlgebraicTopology unitInterval Module InnerProductSpace
open scoped Manifold ContDiff _root_.Topology InnerProductSpace RealInnerProductSpace

namespace KnotHolonomy.ProofExecution20261021.Task0304ActualPacketNormalTube

open KnotHolonomy.Unknotting
open KnotHolonomy.Geometry
open SurfaceLocalGeometry
open KnotHolonomy.Handoff20261011.ClassicalGenusComparison
open KnotHolonomy.Handoff20261011.TargetConvention
open KnotHolonomy.Handoff20261011.IntegralSingularLoopClass
open Task0304BallSafeDependentPacket
open Task0304BallSafeNormalTransitions
open Task0304ActualGeometricPathAvoidance
open Task0304ActualLocalMeridianFunctional
open Task0304ActualProductBallMeridianIso
open Task0304ActualWholeOverlapRelativeAgreement
open Task0304ActualGlobalMeridianFunctional
open Task0304ActualGlobalMeridianMonodromy
open Task0304ActualConvexMeridianCocycle
open Task0304ActualCechPartitionCircle
open Task0304ActualCircleCharacterRealization
open Task0304ActualPacketCircleMeridianMap
open Task0304ActualSameCirclePatchLog
open Task0304ActualCutoffCircleHomotopy
open Task0304ActualPacketNormalPlanes
open Task0304ActualNormalTotalSpace
open KnotHolonomy.Topology.CircleFundamentalGroup
open KnotHolonomy.Topology.ComplexLinearLocalWinding
open KnotHolonomy.Handoff20261011.IntegralHurewiczBackward
open KnotHolonomy.Handoff20261011.IntegralHurewiczEquiv
open Task0304BallSafePositiveNormalCircle
open KnotHolonomy.Topology.FourPuncturedPlaneSinglePoint
open KnotHolonomy.Unknotting.SphereChart

/-- The final original packet-facts bundle supplies compactness and embedding
for EVERY input P. No fresh packet or smooth structure is selected. -/
private theorem actual_packet_tube_inputs
    (m : ℕ) (hm : 0 < m) (h2 : 2 ≤ m)
    (w : ClassicalSliceWitness.{u} (targetKnot m))
    (P : BallSafeChosenPacket m hm h2 w) :
    CompactSpace P.Sigma ∧ _root_.Topology.IsEmbedding P.iSigma := by
  have h0 := P.facts
  unfold ballSafePacketFacts at h0
  have h8 := h0.2.2.2.2.2.2.2.2
  have h16 := h8.2.2.2.2.2.2.2.2
  have h24 := h16.2.2.2.2.2.2.2.2
  have h32 := h24.2.2.2.2.2.2.2.2
  have h40 := h32.2.2.2.2.2.2.2.2
  have h48 := h40.2.2.2.2.2.2.2.2
  have h56 := h48.2.2.2.2.2.2.2.2
  have h64 := h56.2.2.2.2.2.2.2.2
  exact ⟨h64.2.1,h64.2.2.1⟩

/-- Actual inclusion range, using both literal ULift/subtype witness directions. -/
private theorem actual_packet_iSigma_range
    (m : ℕ) (hm : 0 < m) (h2 : 2 ≤ m)
    (w : ClassicalSliceWitness.{u} (targetKnot m))
    (P : BallSafeChosenPacket m hm h2 w) :
    Set.range P.iSigma = P.K := by
  ext y
  constructor
  · rintro ⟨p,rfl⟩
    exact p.down.property
  · intro hy
    exact ⟨ULift.up ⟨y,hy⟩,rfl⟩

/-- One M353 selection; the entire old proposition and SAME normal tube coexist. -/
theorem ball_safe_packet_actual_normal_tube :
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
      ∀ z : D, z.val.val.2 ≠ 0 → (H z).val ∉ P.K := by
  intro e c m hm h2 w P
  obtain ⟨cSigma,hM,hiSmooth,hiImm,C,hCover,hMax,hPositive,A,hZero,hAgree,mu,F,hOld⟩ :=
    Task0304ActualNormalMeridianSign.ball_safe_packet_actual_normal_meridian_sign
      e c m hm h2 w P
  letI : ChartedSpace Plane P.Sigma := cSigma
  letI : IsManifold (𝓡 2) ∞ P.Sigma := hM
  have hInputs := actual_packet_tube_inputs m hm h2 w P
  letI : CompactSpace P.Sigma := hInputs.1
  refine ⟨cSigma,hM,hiSmooth,hiImm,C,hCover,hMax,hPositive,A,hZero,hAgree,mu,F,hOld,?_⟩
  obtain ⟨epsilonTube,hEpsilonTube,hU,H,hForward,hPi,hNu,hCoordinates,hZeroSection,hOffRange⟩ :=
    Task0304ActualNormalTube.actual_compact_normal_tube P.Sigma P.iSigma
      hiSmooth hiImm hInputs.2
  refine ⟨epsilonTube,hEpsilonTube,hU,H,hForward,hPi,hNu,hCoordinates,hZeroSection,hOffRange,?_⟩
  intro z hz
  simpa only [actual_packet_iSigma_range m hm h2 w P] using hOffRange z hz

end KnotHolonomy.ProofExecution20261021.Task0304ActualPacketNormalTube
