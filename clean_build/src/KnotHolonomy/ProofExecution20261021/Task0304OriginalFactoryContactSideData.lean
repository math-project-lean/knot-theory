import KnotHolonomy.ProofExecution20261021.Task0304ActualSameFactoryOutwardBoundary
import KnotHolonomy.ProofExecution20261021.Task0304OriginalPacketSphereContact
import Batteries.Tactic.OpenPrivate

/-! Source-only original-P contact-side consumer.
One fullPositiveAtlas selection supplies all outputs. The accepted Outward
private collar/velocity helpers are reused; its public existential is not called.
No side push, fixed-offset comparison, Gauss vanishing or cycle filling is claimed. -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
universe u
open Set Function Filter Module
open scoped Manifold ContDiff _root_.Topology InnerProductSpace RealInnerProductSpace
open KnotHolonomy.Unknotting.SphereChart (E4)
open KnotHolonomy.Geometry.SurfaceLocalGeometry (Plane)
open KnotHolonomy.ProofExecution20261021.Task0304ActualPacketNormalPlanes
open KnotHolonomy.Unknotting
open KnotHolonomy.Handoff20261011.ClassicalGenusComparison
open KnotHolonomy.Handoff20261011.TargetConvention
open KnotHolonomy.ProofExecution20261021.Task0304BallSafeDependentPacket
open KnotHolonomy.ProofExecution20261021.Task0304OriginalPacketSphereContact

open private actual_positive_page_collar
  from KnotHolonomy.ProofExecution20261021.Task0304ActualCompactPageBoundaryAtlas
open private m660_gamma_from_actual_positive_page_collar
  m660_smoothWithin_from_actual_ambient_recovery
  m660_smoothWithin_lift_to_open
  m660_physical_derivative_of_smooth_curve
  from KnotHolonomy.ProofExecution20261021.Task0304ActualSameFactoryOutwardBoundary

namespace KnotHolonomy.ProofExecution20261021.Task0304OriginalFactoryContactSideData

/-- The ONE actual recovered factory retains all contact and pointwise side data.
No additional witness condition or desired-result provider is an input. -/
theorem ball_safe_packet_actual_original_factory_contact_side_data :
  ∀ (e : (Plane × Plane) ≃L[ℝ] E4) (c : Plane ≃L[ℝ] ℂ)
    (m : ℕ) (hm : 0 < m) (h2 : 2 ≤ m)
    (w : ClassicalSliceWitness.{u} (targetKnot m))
    (P : BallSafeChosenPacket m hm h2 w),
    ∃ cSigma : ChartedSpace Plane P.Sigma,
      letI : ChartedSpace Plane P.Sigma := cSigma
      ∃ hM : IsManifold (𝓡 2) ∞ P.Sigma,
        letI : IsManifold (𝓡 2) ∞ P.Sigma := hM
        ContMDiff (𝓡 2) 𝓘(ℝ,E4) ∞ P.iSigma ∧
        (∀ p : P.Sigma, Function.Injective
          (mfderiv (𝓡 2) 𝓘(ℝ,E4) P.iSigma p)) ∧
        ∃ (nu : P.Sigma → E4) (J : P.Sigma → (E4 →L[ℝ] E4))
          (PsiReg : C(ULift.{u} {x : E4 // x ∉ P.K}, Circle)),
          Continuous J ∧
          ContMDiff (𝓡 2) 𝓘(ℝ,E4) ∞ nu ∧
          (∀ p : P.Sigma,
            nu p ∈ normalPlane P.Sigma P.iSigma p ∧ ‖nu p‖ = 1) ∧
          (∀ p : P.Sigma, ‖P.iSigma p‖ = 1 →
            ⟪P.iSigma p,nu p⟫_ℝ < 0) ∧
          ∃ hClosedK : IsClosed P.K,
            let O : TopologicalSpace.Opens E4 := ⟨P.Kᶜ,hClosedK.isOpen_compl⟩
            ContMDiff 𝓘(ℝ,E4) (𝓡 1) ∞
              (fun x : O => PsiReg (ULift.up x)) ∧
            (∀ x : O,
              1 ≤ ‖x.val‖ → PsiReg (ULift.up x) ≠ 1) ∧
            let S : Set E4 := P.K ∪ {x : E4 | ∃ hx : x ∉ P.K,
              PsiReg (ULift.up (⟨x,hx⟩ : {x : E4 // x ∉ P.K})) = 1}
            let W : Type u := ULift.{u} ↥S
            let incl : W → E4 := fun z => z.down.val
            ∃ csW : ChartedSpace (EuclideanHalfSpace 3) W,
              letI : ChartedSpace (EuclideanHalfSpace 3) W := csW
              ∃ hMW : IsManifold (𝓡∂ 3) ∞ W,
                letI : IsManifold (𝓡∂ 3) ∞ W := hMW
                ∃ (C0 : Set W) (hC0 : IsClopen C0),
                  let W0 : Type u := ↥C0
                  let incl0 : W0 → E4 := fun z => incl z.val
                  let csW0 : ChartedSpace (EuclideanHalfSpace 3) W0 :=
                    TopologicalSpace.Opens.instChartedSpace (H := EuclideanHalfSpace 3)
                      (s := (⟨C0,hC0.isOpen⟩ : TopologicalSpace.Opens W))
                  letI : ChartedSpace (EuclideanHalfSpace 3) W0 := csW0
                  ∃ hM0 : IsManifold (𝓡∂ 3) ∞ W0,
                    letI : IsManifold (𝓡∂ 3) ∞ W0 := hM0
                    CompactSpace W0 ∧ PathConnectedSpace W0 ∧
                    Topology.IsEmbedding incl0 ∧ (∀ z : W0, ‖incl0 z‖ ≤ 1) ∧
                    ContMDiff (𝓡∂ 3) 𝓘(ℝ,E4) ∞ incl0 ∧
                    (∀ z : W0, Function.Injective
                      (mfderiv (𝓡∂ 3) 𝓘(ℝ,E4) incl0 z)) ∧
                    ModelWithCorners.boundary («I» := (𝓡∂ 3)) W0 =
                      {z : W0 | incl0 z ∈ P.K} ∧
                    ∃ bC : P.Sigma ≃ₜ
                        ↥(ModelWithCorners.boundary («I» := (𝓡∂ 3)) W0),
                      (∀ p : P.Sigma, incl0 (bC p).val = P.iSigma p) ∧
                      ContMDiff (𝓡 2) (𝓡∂ 3) ∞ (fun p : P.Sigma => (bC p).val) ∧
                    ∃ alpha0 : W0 → (E4 →L[ℝ] ℝ),
                      Continuous alpha0 ∧ (∀ z : W0, alpha0 z ≠ 0) ∧
                      (∀ z : W0, (alpha0 z).comp
                        (mfderiv (𝓡∂ 3) 𝓘(ℝ,E4) incl0 z) = 0) ∧
                      (∀ p : P.Sigma, alpha0 (bC p).val (nu p) = 0) ∧
                      (∀ p : P.Sigma, 0 < alpha0 (bC p).val (J p (nu p))) ∧
                      (∀ z : W0, ‖incl0 z‖ = 1 ↔ incl0 z ∈ P.iF '' P.RF) ∧
                      let nSide : P.Sigma → E4 := fun p =>
                        J p (nu p) -
                          (⟪P.iSigma p,J p (nu p)⟫_ℝ /
                            ⟪P.iSigma p,nu p⟫_ℝ) • nu p
                      ∀ p : P.Sigma, ‖P.iSigma p‖ = 1 →
                        ⟪P.iSigma p,nSide p⟫_ℝ = 0 ∧
                          0 < alpha0 (bC p).val (nSide p) := by

  classical
  intro e c m hm h2 w P
  have hParent :=
    KnotHolonomy.ProofExecution20261021.Task0304ActualRecoveredFactoryPositiveAtlas.ball_safe_packet_actual_recovered_factory_positive_atlas
      e c m hm h2 w P
  as_aux_lemma =>
    rcases hParent with ⟨cSigma,hParent⟩
    let : ChartedSpace Plane P.Sigma := cSigma
    refine ⟨cSigma,?_⟩
    as_aux_lemma =>
      rcases hParent with ⟨hM,hParent⟩
      let : IsManifold (𝓡 2) ∞ P.Sigma := hM
      refine ⟨hM,?_⟩
      as_aux_lemma =>
        rcases hParent with ⟨hiSmooth,hiImm,C,hCover,hMax,hPositive,A,hZero,hAgree,mu,F,hParent⟩
        refine ⟨hiSmooth,hiImm,?_⟩
        rcases hParent with ⟨hEarlier,oN,quarterTurn,R,Ru,hActions,hDeltaC,hSign,muG,G,hG,hMuG,hKer,hGAll,hLocal,epsilonTube,hParent⟩
        as_aux_lemma =>
          rcases hParent with ⟨hEpsilonTube,hU,H,hForward,hPi,hNu,hCoordinates,hZeroSection,hOffRange,hOffK,hTimeContinuous,hTimeZero,hTimeAdd,hTimeOne,hRadius,E,hParent⟩
          rcases hParent with ⟨hE,hDegree,Q,g,hCorrection,hEquiv,s0,hs0,hGZero,sInfinity,hsInfinity,hNormalInfinity,hApproxInfinity,hTauSmooth,hTauNormal,hPointBasis,hParent⟩
          as_aux_lemma =>
            rcases hParent with ⟨unitNu,hUnitNu,b,hbUnit,psi,hPsi,phi,hPhi,hPhiZero,hPhiEquiv,hPhaseCompare,Ejoint,hJointFormula,hAnchor,Djoint,hJointCompare,hParent⟩
            rcases hParent with ⟨hCarrierCompact,hCarrierClosed,hCarrierSubset,B,hBzero,hBradial,Gpolar,hGpolar,hGpolarOutside,hom,hHom,hNear,PsiPolar,hPsiPolar,hNearPsi,hClosedK,hParent⟩
            as_aux_lemma =>
              rcases hParent with ⟨hCcompact,hCclosed,hCsubset,hSclosed,hNopen,hSN,hNS,hNearSmooth,aComplex,haSmooth,haClose,haEq,haNZ,PsiSmooth,hPsiSmooth,hPsiNorm,hParent⟩
              rcases hParent with ⟨hPsiEq,hNearSmoothPsi,homSmooth,hHomLiteral,hHomFixed,outIncl,hOutIncl,L,hL,push,hPush,angleInfinity,hAngleSmooth,hAngleContact,hNuSmooth,hNuNormal,hParent⟩
              as_aux_lemma =>
                rcases hParent with ⟨hNuInward,delta,hDeltaPos,hDeltaQuarter,hPage,Lbar,hLbar,hLbarAgree,Mbar,hMbar,hMbarFixed,rho,hRho,hRhoDelta,hRhoEps,gauge,hParent⟩
                rcases hParent with ⟨hGaugeSmooth,hGaugePoint,hGaugeOutside,dSmooth,hDSmooth,hDprotect,PsiRot,hPsiRotLiteral,PsiSafe,hSafeSmooth,hSafeLiteral,hSafeGerm,hSafeRay,hAvoid,Lsafe,hLsafePhase,hParent⟩
                as_aux_lemma =>
                  rcases hParent with ⟨hSafeSheet,homRotate,hHomRotateLiteral,homSafe,hHomSafeLiteral,hHomSafeFixed,
                    sigmaProtect,hSigma,hTwoSigma,hCsigma,hCsigmaClosed,hUsigma,kappa,hKappa,hKappaCompact,
                    hKappaSupport,hParent⟩
                  rcases hParent with ⟨hKappaExterior,hKappaProtected,PsiReg,hRegSmooth,hRegLiteral,hRegFixed,
                    hRegGerm,hRegRay,hRegAvoid,homReg,hHomRegLiteral,hHomRegFixed,V,hV,hVO,hFibre,hParent⟩
                  let nuInward : P.Sigma → E4 := fun p =>
                    Real.cos (2 * Real.pi * angleInfinity p) • sInfinity p +
                      Real.sin (2 * Real.pi * angleInfinity p) • quarterTurn p (sInfinity p)
                  refine ⟨nuInward,quarterTurn,PsiReg,hActions.1,hNuSmooth,hNuNormal,hNuInward,hClosedK,hRegSmooth,hRegAvoid,?_⟩
                  as_aux_lemma =>
                    rcases hParent with ⟨fReg,hfReg,hfPhase,hfBound,hZeroiff,hRegDf,hParent⟩
                    let S : Set E4 := P.K ∪ {x : E4 | ∃ hx : x ∉ P.K,
                      PsiReg (ULift.up (⟨x,hx⟩ : {x : E4 // x ∉ P.K})) = 1}
                    let W : Type u := ULift.{u} ↥S
                    let incl : W → E4 := fun z => z.down.val
                    rcases hParent with ⟨hClosedPage,hCompactPage,hBallPage,hCompactW,hEmbeddingW,csW,hParent⟩
                    let : ChartedSpace (EuclideanHalfSpace 3) W := csW
                    let : CompactSpace W := hCompactW
                    refine ⟨csW,?_⟩
                    rcases hParent with ⟨hManifoldW,hSmoothIncl,hBoundaryW,boundaryMap,hBoundaryMap,hParent⟩
                    let : IsManifold (𝓡∂ 3) ∞ W := hManifoldW
                    refine ⟨hManifoldW,?_⟩
                    as_aux_lemma =>
                      rcases hParent with ⟨ePage,Fd,Gd,hPageCover,hGdOpen,hFdSmooth,hAmbient,hForwardPage,hParent⟩
                      let eLift : W → OpenPartialHomeomorph W (EuclideanHalfSpace 3) :=
                        fun z => (Homeomorph.ulift : W ≃ₜ ↥S).toOpenPartialHomeomorph.trans (ePage z.down)
                      rcases hParent with ⟨hAtlas,hChosen,hParent⟩
                      let Rambient : W → E4 → EuclideanSpace ℝ (Fin 3) := fun z => Fd z.down
                      rcases hParent with ⟨hRAt,hRLocal,hSmoothBoundary,C0,hC0,hComponentAt,hAllBoundary,
                        hCompactC0,hPathC0,hParent⟩
                      refine ⟨C0,hC0,?_⟩
                      let W0 : Type u := ↥C0
                      let incl0 : W0 → E4 := fun z => incl z.val
                      rcases hParent with ⟨hCompactW0,hPathW0,hEmbedding0,hBall0,hParent⟩
                      let csW0 : ChartedSpace (EuclideanHalfSpace 3) W0 :=
                        TopologicalSpace.Opens.instChartedSpace (H := EuclideanHalfSpace 3)
                          (s := (⟨C0,hC0.isOpen⟩ : TopologicalSpace.Opens W))
                      let : ChartedSpace (EuclideanHalfSpace 3) W0 := csW0
                      rcases hParent with ⟨hM0,hSmooth0,hBoundary0,hBoundaryPhysical0,bC,hDoubleVal,
                        hPhysical0,hSmoothBoundary0,hRankW,hRank0,alpha,hAlphaCont,hAlphaNZ,hAlphaAnn,hAlphaBoundary,hParent⟩
                      let : IsManifold (𝓡∂ 3) ∞ W0 := hM0
                      let alpha0 : W0 → (E4 →L[ℝ] ℝ) := fun z => alpha z.val
                      let ambient : Module.Basis (Fin 4) ℝ E4 :=
                        (((PiLp.basisFun 2 ℝ (Fin 2)).prod
                          (PiLp.basisFun 2 ℝ (Fin 2))).reindex
                            (finSumFinEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4)).map e.toLinearEquiv
                      let std3 : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) :=
                        PiLp.basisFun 2 ℝ (Fin 3)
                      rcases hParent with ⟨Cw,hCwMax,hCwCover,hCwTransition,hCwFrame,
                        hAlpha0Cont,hAlpha0NZ,hAlpha0Ann,hAlphaBoundary0,
                        Cw0,hCw0Max,hCw0Cover,hCw0Transition,hCw0Frame⟩
                      have hAlphaNu : ∀ p : P.Sigma, alpha0 (bC p).val (nuInward p) = 0 := by
                        as_aux_lemma =>
                          let Np : P.Sigma → Submodule ℝ E4 := normalPlane P.Sigma P.iSigma
                          let Nt := KnotHolonomy.ProofExecution20261021.Task0304ActualNormalTotalSpace.normalTotalSpace P.Sigma P.iSigma
                          let T : Nt → E4 := fun z => P.iSigma z.val.1 + z.val.2
                          let D : Set Nt := {z | ‖z.val.2‖ < epsilonTube}
                          let U : TopologicalSpace.Opens E4 := ⟨T '' D,hU⟩
                          let Y := KnotHolonomy.ProofExecution20261021.Task0304ActualNormalTotalSpace.unitNormalTotalSpace P.Sigma P.iSigma
                          let psiReg : C(↥(P.Kᶜ),Circle) :=
                            ⟨fun x => PsiReg (ULift.up x),PsiReg.continuous.comp continuous_uliftUp⟩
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
                          have hRay : ∀ (p : P.Sigma) (r : ℝ), 0 < r → r < sigmaProtect →
                              ∀ v : E4, v ∈ Np p → ‖v‖ = 1 →
                                ∀ hx : P.iSigma p + r • v ∈ P.Kᶜ,
                                  psiReg ⟨P.iSigma p + r • v,hx⟩ = 1 ↔ v = nuInward p := by
                            intro p r hr hrs v hv hvNorm hx
                            let vY : Y := ⟨(p,v),hv,hvNorm⟩
                            let rv : Set.Ioo (0 : ℝ) epsilonTube × Y :=
                              (⟨r,hr,hrs.trans hSigmaEps⟩,vY)
                            have heq : Ejoint rv = ULift.up (⟨P.iSigma p + r • v,hx⟩ : ↥(P.Kᶜ)) := by
                              apply ULift.ext
                              apply Subtype.ext
                              exact hJointFormula rv
                            change PsiReg (ULift.up (⟨P.iSigma p + r • v,hx⟩ : ↥(P.Kᶜ))) = 1 ↔ _
                            rw [← heq]
                            exact hRegRay rv hrs
                          obtain ⟨_hCollarOpen,_hKSmall,Cpage,hCpage,_hCzero,_hCKpage,_hInverseCoords⟩ :=
                            actual_positive_page_collar P.iSigma Np P.K psiReg nuInward
                              hiSmooth.continuous hNuSmooth.continuous
                              (fun p => (hNuNormal p).1) (fun p => (hNuNormal p).2)
                              hRange epsilonTube sigmaProtect hSigma hSigmaEps U H hForward hOffK hUsigma hRay
                          -- The next invocation is the actual subtype/ULift collar transport helper.
                          obtain ⟨Gamma,hGammaCont,hGammaZero,hGammaPhysical⟩ :=
                            m660_gamma_from_actual_positive_page_collar S
                              ((fun z : P.Sigma × E4 => P.iSigma z.1 + z.2) ''
                                {z : P.Sigma × E4 | z.2 ∈ Np z.1 ∧ ‖z.2‖ < sigmaProtect})
                              P.iSigma nuInward sigmaProtect hSigma Cpage hCpage
                              (fun p => (boundaryMap p).val) hBoundaryMap C0 hComponentAt
                              (fun p => (bC p).val) hDoubleVal
                          have hPhysicalWithin (p : P.Sigma) :
                              (incl0 ∘ (fun r : ℝ => Gamma (p,r))) =ᶠ[𝓝[Set.Ici 0] 0]
                                (fun r : ℝ => P.iSigma p + r • nuInward p) := by
                            have hLt : ∀ᶠ r : ℝ in 𝓝[Set.Ici 0] 0, r < sigmaProtect / 2 :=
                              mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (half_pos hSigma))
                            filter_upwards [self_mem_nhdsWithin,hLt] with r hr hrl
                            exact hGammaPhysical p r hr hrl
                          have hGammaSmooth : ∀ p : P.Sigma,
                              ContMDiffWithinAt 𝓘(ℝ,ℝ) (𝓡∂ 3) ∞
                                (fun r : ℝ => Gamma (p,r)) (Set.Ici 0) 0 := by
                            intro p
                            let F : ℝ → W0 := fun r => Gamma (p,r)
                            let Fval : ℝ → W := fun r => (F r).val
                            let g : ℝ → E4 := fun r => P.iSigma p + r • nuInward p
                            have hF : ContinuousWithinAt Fval (Set.Ici 0) 0 :=
                              (continuous_subtype_val.comp
                                (hGammaCont.comp (continuous_const.prodMk continuous_id))).continuousAt.continuousWithinAt
                            have hg : ContDiffAt ℝ ∞ g 0 :=
                              (contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffAt
                            have h0 : incl (Fval 0) = g 0 := by
                              change incl0 (Gamma (p,0)) = P.iSigma p + (0 : ℝ) • nuInward p
                              simp only [zero_smul,add_zero]
                              rw [hGammaZero p]
                              exact hPhysical0 p
                            have hLift : ContMDiffWithinAt 𝓘(ℝ,ℝ) (𝓡∂ 3) ∞ Fval (Set.Ici 0) 0 :=
                              m660_smoothWithin_from_actual_ambient_recovery incl Fval hF g hg h0
                                (hPhysicalWithin p) (Rambient (Fval 0)) (hRAt (Fval 0)) (hRLocal (Fval 0))
                            exact m660_smoothWithin_lift_to_open
                              (⟨C0,hC0.isOpen⟩ : TopologicalSpace.Opens W) F hLift
                          intro p
                          let F : ℝ → W0 := fun r => Gamma (p,r)
                          let v := (mfderivWithin 𝓘(ℝ,ℝ) (𝓡∂ 3) F (Set.Ici 0) 0)
                            ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℝ)).symm 1)
                          let physicalD :=
                            (NormedSpace.fromTangentSpace (𝕜 := ℝ) (incl0 (F 0))).toContinuousLinearMap.comp
                              (mfderiv (𝓡∂ 3) 𝓘(ℝ,E4) incl0 (F 0))
                          have hAt0 : incl0 (F 0) = P.iSigma p := by
                            change incl0 (Gamma (p,0)) = P.iSigma p
                            rw [hGammaZero p]
                            exact hPhysical0 p
                          have hVelocity : physicalD v = nuInward p :=
                            m660_physical_derivative_of_smooth_curve incl0 hSmooth0 F
                              (hGammaSmooth p) (P.iSigma p) (nuInward p) hAt0
                              (hPhysicalWithin p)
                          have hz : alpha0 (F 0) (physicalD v) = 0 := by
                            change ((alpha0 (F 0)).comp
                              (mfderiv (𝓡∂ 3) 𝓘(ℝ,E4) incl0 (F 0))) v = 0
                            rw [hAlpha0Ann (F 0)]
                            rfl
                          rw [hVelocity] at hz
                          simpa only [F,hGammaZero p] using hz
                      have hContact0 :
                          ∀ z : W0, ‖incl0 z‖ = 1 ↔ incl0 z ∈ P.iF '' P.RF := by
                        intro z
                        constructor
                        · intro hz
                          have hS : incl0 z ∈ S := z.val.down.property
                          have hK : incl0 z ∈ P.K := by
                            rcases hS with hK | ⟨hx,hPsi⟩
                            · exact hK
                            · exact False.elim
                                ((hRegAvoid (⟨incl0 z,hx⟩ : {x : E4 // x ∉ P.K})
                                  (le_of_eq hz.symm)) hPsi)
                          exact (original_packet_sphere_contact_iff m hm h2 w P (incl0 z)).mp
                            ⟨hK,hz⟩
                        · intro hRetained
                          exact ((original_packet_sphere_contact_iff m hm h2 w P
                            (incl0 z)).mpr hRetained).2
                      refine ⟨hM0,hCompactW0,hPathW0,hEmbedding0,hBall0,hSmooth0,hRank0,
                        hBoundaryPhysical0,bC,hPhysical0,hSmoothBoundary0,alpha0,
                        hAlpha0Cont,hAlpha0NZ,hAlpha0Ann,hAlphaNu,hAlphaBoundary0,hContact0,?_⟩
                      intro nSide p hp
                      have hDen : ⟪P.iSigma p,nuInward p⟫_ℝ ≠ 0 :=
                        ne_of_lt (hNuInward p hp)
                      constructor
                      · dsimp only [nSide]
                        rw [inner_sub_right,inner_smul_right]
                        field_simp [hDen]
                        ring
                      · dsimp only [nSide]
                        rw [map_sub,map_smul,hAlphaNu p,smul_zero,sub_zero]
                        exact hAlphaBoundary0 p

end KnotHolonomy.ProofExecution20261021.Task0304OriginalFactoryContactSideData