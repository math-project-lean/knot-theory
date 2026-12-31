import KnotHolonomy.ProofExecution20261021.Task0304ActualPatchMeridianAgreement
import Mathlib.Algebra.Homology.HomologySequenceLemmas

/-!
SOURCE_ONLY: this draft has not been registered, elaborated, kernel checked or
adopted. The original relative connecting morphism, actual integer coefficient
object, physical chart/patch carriers, and literal inclusions are retained.
The conclusion concerns the entire standard relative H2 of one chosen patch.
It supplies neither whole-overlap gluing nor a global Thom functional.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
universe u
open Set Function CategoryTheory AlgebraicTopology
open scoped Manifold ContDiff Topology InnerProductSpace
open KnotHolonomy.Unknotting

namespace KnotHolonomy.ProofExecution20261021.Task0304ActualRelativePatchBoundaryAgreement

open KnotHolonomy.Geometry SurfaceLocalGeometry
open KnotHolonomy.Handoff20261011.ClassicalGenusComparison
open KnotHolonomy.Handoff20261011.TargetConvention
open KnotHolonomy.Handoff20261011.IntegralSingularLoopClass
open Task0304BallSafeDependentPacket Task0304BallSafeNormalTransitions
open Task0304BallSafePositiveNormalCircle Task0304ActualLocalMeridianFunctional
open Task0304ActualProductBallMeridianIso Task0304ActualPatchMeridianAgreement
open Task0304ActualSingularRelativePair

/-- Only subtype/ULift parentheses change; the physical point is unchanged. -/
private def localPunctureHomeomorph
    (E : OpenPartialHomeomorph SphereChart.E4 (Plane × Plane))
    (K : Set SphereChart.E4) :
    Subtype (fun y : ULift.{u} ↥E.source => y.down.val ∉ K) ≃ₜ
      ULift.{u} (localCarrier E K) where
  toFun y := ULift.up ⟨y.val.down.val,y.val.down.property,y.property⟩
  invFun y := ⟨ULift.up ⟨y.down.val,y.down.property.1⟩,y.down.property.2⟩
  left_inv y := by cases y with | mk y hy => cases y; rfl
  right_inv y := by cases y with | up y => cases y; rfl
  continuous_toFun := continuous_uliftUp.comp
    ((continuous_subtype_val.comp
      (continuous_uliftDown.comp continuous_subtype_val)).subtype_mk _)
  continuous_invFun := (continuous_uliftUp.comp
    ((continuous_subtype_val.comp continuous_uliftDown).subtype_mk _)).subtype_mk _

/-- Definition of the actual chart-relative functional: existing µ after the
literal puncture comparison after the ORIGINAL standard-pair boundary. -/
def localRelativeMeridianFunctional (c : Plane ≃L[ℝ] ℂ)
    (E : OpenPartialHomeomorph SphereChart.E4 (Plane × Plane))
    (K : Set SphereChart.E4)
    (hZero : ∀ y ∈ E.source, y ∈ K ↔ (E y).2 = 0) :
    actualRelativeH2Z (ULift.{u} ↥E.source)
      (fun y : ULift.{u} ↥E.source => y.down.val ∉ K) →ₗ[ℤ] ℤ :=
  (localMeridianFunctional c E K hZero).comp
    (((H1ZFunctor.{u}).map (TopCat.ofHom
      (localPunctureHomeomorph.{u} E K).toContinuousMap)).hom.comp
      (actualRelativeBoundaryZ (ULift.{u} ↥E.source)
        (fun y : ULift.{u} ↥E.source => y.down.val ∉ K)).hom)

private def patchAmbientToLocal (c : Plane ≃L[ℝ] ℂ)
    (Ep Eq : OpenPartialHomeomorph SphereChart.E4 (Plane × Plane))
    (a : Plane) (D : ProductBallData c Ep a)
    (hDq : patchSet c Ep a D ⊆ Eq.source) :
    C(ULift.{u} (Patch c Ep a D), ULift.{u} ↥Eq.source) :=
  ⟨fun y => ULift.up ⟨y.down.val,hDq y.down.property⟩,
    continuous_uliftUp.comp
      ((continuous_subtype_val.comp continuous_uliftDown).subtype_mk _)⟩

private def patchPunctureToLocal (c : Plane ≃L[ℝ] ℂ)
    (Ep Eq : OpenPartialHomeomorph SphereChart.E4 (Plane × Plane))
    (K : Set SphereChart.E4) (a : Plane) (D : ProductBallData c Ep a)
    (hDq : patchSet c Ep a D ⊆ Eq.source) :
    C(↥(liftedPatchPunctureSet.{u} c Ep K a D),
      Subtype (fun y : ULift.{u} ↥Eq.source => y.down.val ∉ K)) :=
  ⟨fun y => ⟨patchAmbientToLocal.{u} c Ep Eq a D hDq y.val,y.property⟩,
    ((patchAmbientToLocal.{u} c Ep Eq a D hDq).continuous.comp
      continuous_subtype_val).subtype_mk _⟩

/-- The actual pair map induced by the two literal physical inclusions. -/
def relativePatchToLocalPair (c : Plane ≃L[ℝ] ℂ)
    (Ep Eq : OpenPartialHomeomorph SphereChart.E4 (Plane × Plane))
    (K : Set SphereChart.E4) (a : Plane) (D : ProductBallData c Ep a)
    (hDq : patchSet c Ep a D ⊆ Eq.source) :
    actualSingularPair (ULift.{u} (Patch c Ep a D))
        (liftedPatchPunctureSet.{u} c Ep K a D) ⟶
      actualSingularPair (ULift.{u} ↥Eq.source)
        (fun y : ULift.{u} ↥Eq.source => y.down.val ∉ K) :=
  SSetPair.homMk
    (TopCat.toSSet.map (TopCat.ofHom
      (patchPunctureToLocal.{u} c Ep Eq K a D hDq)))
    (TopCat.toSSet.map (TopCat.ofHom
      (patchAmbientToLocal.{u} c Ep Eq a D hDq))) (by
      change TopCat.toSSet.map (TopCat.ofHom
          (patchPunctureToLocal.{u} c Ep Eq K a D hDq)) ≫
          TopCat.toSSet.map (actualSubsetInclusion (ULift.{u} ↥Eq.source)
            (fun y : ULift.{u} ↥Eq.source => y.down.val ∉ K)) =
        TopCat.toSSet.map (actualSubsetInclusion (ULift.{u} (Patch c Ep a D))
          (liftedPatchPunctureSet.{u} c Ep K a D)) ≫
          TopCat.toSSet.map (TopCat.ofHom
            (patchAmbientToLocal.{u} c Ep Eq a D hDq))
      rw [← Functor.map_comp, ← Functor.map_comp]
      congr 1)

/-- Full DATA type guard; it asserts the type of the actual definition. -/
theorem native_data_full_type_00 :
    ((@localRelativeMeridianFunctional.{u} :
      ∀ (c : Plane ≃L[ℝ] ℂ)
        (E : OpenPartialHomeomorph SphereChart.E4 (Plane × Plane))
        (K : Set SphereChart.E4)
        (hZero : ∀ y ∈ E.source, y ∈ K ↔ (E y).2 = 0),
        actualRelativeH2Z (ULift.{u} ↥E.source)
          (fun y : ULift.{u} ↥E.source => y.down.val ∉ K) →ₗ[ℤ] ℤ) =
      @localRelativeMeridianFunctional.{u}) := rfl

/-- Full DATA type guard; no pair-map naturality conclusion is assumed. -/
theorem native_data_full_type_01 :
    ((@relativePatchToLocalPair.{u} :
      ∀ (c : Plane ≃L[ℝ] ℂ)
        (Ep Eq : OpenPartialHomeomorph SphereChart.E4 (Plane × Plane))
        (K : Set SphereChart.E4) (a : Plane) (D : ProductBallData c Ep a)
        (hDq : patchSet c Ep a D ⊆ Eq.source),
        actualSingularPair (ULift.{u} (Patch c Ep a D))
            (liftedPatchPunctureSet.{u} c Ep K a D) ⟶
          actualSingularPair (ULift.{u} ↥Eq.source)
            (fun y : ULift.{u} ↥Eq.source => y.down.val ∉ K)) =
      @relativePatchToLocalPair.{u}) := rfl

/-- The genuine map of the two standard short exact relative-chain rows. -/
private def relativeChainRowMap {P Q : SSetPair.{u}} (f : P ⟶ Q) :
    P.chainComplexShortComplex integerCoefficient.{u} ⟶
      Q.chainComplexShortComplex integerCoefficient.{u} where
  τ₁ := SSet.chainComplexMap f.left integerCoefficient.{u}
  τ₂ := SSet.chainComplexMap f.right integerCoefficient.{u}
  τ₃ := SSetPair.chainComplexMap f integerCoefficient.{u}
  comm₁₂ := by
    let F := (SSet.chainComplexFunctor (ModuleCat.{u} ℤ)).obj integerCoefficient.{u}
    change F.map f.left ≫ F.map Q.hom = F.map P.hom ≫ F.map f.right
    simpa only [← Functor.map_comp, Functor.id_map] using congrArg F.map f.w
  comm₂₃ := by
    exact ((SSetPair.chainComplexFunctorπ (ModuleCat.{u} ℤ)).app
      integerCoefficient.{u}).naturality f

private theorem actual_boundary_naturality {P Q : SSetPair.{u}} (f : P ⟶ Q) :
    P.homologyδ integerCoefficient.{u} 2 1 ≫
        SSet.homologyMap f.left integerCoefficient.{u} 1 =
      SSetPair.homologyMap f integerCoefficient.{u} 2 ≫
        Q.homologyδ integerCoefficient.{u} 2 1 := by
  exact HomologicalComplex.HomologySequence.δ_naturality
    (relativeChainRowMap f) (P.shortExact_chainComplexShortComplex integerCoefficient.{u})
      (Q.shortExact_chainComplexShortComplex integerCoefficient.{u}) 2 1 (by simp)

/-- The square only changes subtype parentheses, preserving each physical point. -/
private theorem puncture_h1_triangle (c : Plane ≃L[ℝ] ℂ)
    (Ep Eq : OpenPartialHomeomorph SphereChart.E4 (Plane × Plane))
    (K : Set SphereChart.E4) (a : Plane) (D : ProductBallData c Ep a)
    (hDq : patchSet c Ep a D ⊆ Eq.source) :
    SSet.homologyMap (relativePatchToLocalPair.{u} c Ep Eq K a D hDq).left
        integerCoefficient.{u} 1 ≫
        (H1ZFunctor.{u}).map (TopCat.ofHom
          (localPunctureHomeomorph.{u} Eq K).toContinuousMap) =
      (H1ZFunctor.{u}).map (TopCat.ofHom
        (liftedPatchPunctureHomeomorph.{u} c Ep K a D).toContinuousMap) ≫
        (H1ZFunctor.{u}).map (TopCat.ofHom
          (patchToOutgoingLocalCarrier.{u} c Ep Eq K a D hDq)) := by
  change (H1ZFunctor.{u}).map (TopCat.ofHom
      (patchPunctureToLocal.{u} c Ep Eq K a D hDq)) ≫
      (H1ZFunctor.{u}).map (TopCat.ofHom
        (localPunctureHomeomorph.{u} Eq K).toContinuousMap) = _
  rw [← Functor.map_comp, ← Functor.map_comp]
  congr 1

/-- Naturality gives the actual outgoing functional after the SAME patch delta. -/
private theorem local_relative_pullback (c : Plane ≃L[ℝ] ℂ)
    (Ep Eq : OpenPartialHomeomorph SphereChart.E4 (Plane × Plane))
    (K : Set SphereChart.E4)
    (hZeroQ : ∀ y ∈ Eq.source, y ∈ K ↔ (Eq y).2 = 0)
    (a : Plane) (D : ProductBallData c Ep a)
    (hDq : patchSet c Ep a D ⊆ Eq.source) :
    (localRelativeMeridianFunctional.{u} c Eq K hZeroQ).comp
        (SSetPair.homologyMap (relativePatchToLocalPair.{u} c Ep Eq K a D hDq)
          integerCoefficient.{u} 2).hom =
      ((localMeridianFunctional c Eq K hZeroQ).comp
        ((H1ZFunctor.{u}).map (TopCat.ofHom
          (patchToOutgoingLocalCarrier.{u} c Ep Eq K a D hDq))).hom).comp
        (patchRelativeBoundaryLinearEquiv.{u} c Ep K a D).toLinearMap := by
  let f := relativePatchToLocalPair.{u} c Ep Eq K a D hDq
  have hn := actual_boundary_naturality f
  have ht := puncture_h1_triangle.{u} c Ep Eq K a D hDq
  apply LinearMap.ext
  intro z
  have hnz := congrArg (fun g => g.hom z) hn
  have htz := congrArg (fun g => g.hom
    ((actualRelativeBoundaryZ (ULift.{u} (Patch c Ep a D))
      (liftedPatchPunctureSet.{u} c Ep K a D)).hom z)) ht
  change localMeridianFunctional c Eq K hZeroQ
      (((H1ZFunctor.{u}).map (TopCat.ofHom
        (localPunctureHomeomorph.{u} Eq K).toContinuousMap)).hom
        ((actualRelativeBoundaryZ (ULift.{u} ↥Eq.source)
          (fun y : ULift.{u} ↥Eq.source => y.down.val ∉ K)).hom
          ((SSetPair.homologyMap f integerCoefficient.{u} 2).hom z))) = _
  change ((SSet.homologyMap f.left integerCoefficient.{u} 1).hom
      ((actualRelativeBoundaryZ (ULift.{u} (Patch c Ep a D))
        (liftedPatchPunctureSet.{u} c Ep K a D)).hom z)) =
    (actualRelativeBoundaryZ (ULift.{u} ↥Eq.source)
      (fun y : ULift.{u} ↥Eq.source => y.down.val ∉ K)).hom
      ((SSetPair.homologyMap f integerCoefficient.{u} 2).hom z) at hnz
  rw [← hnz]
  exact congrArg (localMeridianFunctional c Eq K hZeroQ) htz

/-- For incoming Ep the pullback is exactly the EXISTING patch equivalence's
forward map, rather than a newly chosen relative evaluation. -/
private theorem incoming_relative_pullback (c : Plane ≃L[ℝ] ℂ)
    (Ep : OpenPartialHomeomorph SphereChart.E4 (Plane × Plane))
    (K : Set SphereChart.E4)
    (hZeroP : ∀ y ∈ Ep.source, y ∈ K ↔ (Ep y).2 = 0)
    (a : Plane) (D : ProductBallData c Ep a) :
    (localRelativeMeridianFunctional.{u} c Ep K hZeroP).comp
        (SSetPair.homologyMap
          (relativePatchToLocalPair.{u} c Ep Ep K a D (fun _ hy => hy.1))
          integerCoefficient.{u} 2).hom =
      (patchRelativeMeridianLinearEquiv.{u} c Ep K hZeroP a D).toLinearMap := by
  rw [local_relative_pullback,patchRelativeMeridianLinearEquiv_forward]
  rfl

/-- The full nonlinear positive-transition hypotheses produce agreement of
both actual chart-relative pullbacks on the ENTIRE standard patch H2. -/
theorem actual_positive_transition_relative_patch_agreement :
    ∀ (c : Plane ≃L[ℝ] ℂ)
      (Ep Eq : OpenPartialHomeomorph SphereChart.E4 (Plane × Plane))
      (K : Set SphereChart.E4)
      (hZeroP : ∀ y ∈ Ep.source, y ∈ K ↔ (Ep y).2 = 0)
      (hZeroQ : ∀ y ∈ Eq.source, y ∈ K ↔ (Eq y).2 = 0)
      (a : Plane) (D : ProductBallData c Ep a)
      (hDq : patchSet c Ep a D ⊆ Eq.source)
      (hPos : 0 < LinearMap.det
        (fderiv ℝ (fun z : Plane => (Eq (Ep.symm (a,z))).2) 0).toLinearMap)
      (h0 : (Eq (Ep.symm (a,0))).2 = 0)
      (hSmooth : ∃ V : Set Plane, IsOpen V ∧ (0 : Plane) ∈ V ∧
        (∀ z ∈ V, (a,z) ∈ Ep.target ∧ Ep.symm (a,z) ∈ Eq.source) ∧
        ContDiffOn ℝ ∞ (fun z : Plane => (Eq (Ep.symm (a,z))).2) V),
      (localRelativeMeridianFunctional.{u} c Eq K hZeroQ).comp
        (SSetPair.homologyMap (relativePatchToLocalPair.{u} c Ep Eq K a D hDq)
          integerCoefficient.{u} 2).hom =
      (localRelativeMeridianFunctional.{u} c Ep K hZeroP).comp
        (SSetPair.homologyMap
          (relativePatchToLocalPair.{u} c Ep Ep K a D (fun _ hy => hy.1))
          integerCoefficient.{u} 2).hom := by
  intro c Ep Eq K hZeroP hZeroQ a D hDq hPos h0 hSmooth
  rw [local_relative_pullback,incoming_relative_pullback,
    actual_positive_transition_product_patch_meridian_agreement
      c Ep Eq K hZeroP hZeroQ a D hDq hPos h0 hSmooth,
    patchRelativeMeridianLinearEquiv_forward]
  rfl

/-- A single positive family from M241 supplies the actual relative agreement
for ALL original broad witnesses and every SAME chosen packet. -/
theorem ball_safe_packet_actual_relative_patch_agreements :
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
                ∀ (p q : P.Sigma) (x : SphereChart.E4),
                  x ∈ P.K → x ∈ (A p).E.source → x ∈ (A q).E.source →
                  let a := ((A p).E x).1
                  ∃ D : ProductBallData c (A p).E a,
                    ∃ hDq : patchSet c (A p).E a D ⊆ (A q).E.source,
                      x ∈ patchSet c (A p).E a D ∧
                      (localRelativeMeridianFunctional.{u} c (A q).E P.K (hZero q)).comp
                        (SSetPair.homologyMap
                          (relativePatchToLocalPair.{u}
                            c (A p).E (A q).E P.K a D hDq)
                          integerCoefficient.{u} 2).hom =
                      (localRelativeMeridianFunctional.{u} c (A p).E P.K (hZero p)).comp
                        (SSetPair.homologyMap
                          (relativePatchToLocalPair.{u}
                            c (A p).E (A p).E P.K a D (fun _ hy => hy.1))
                          integerCoefficient.{u} 2).hom := by
  intro e c m hm h2 w P
  obtain ⟨cSigma,hM,hiSmooth,hiImm,C,hCover,hMax,hPositive,A,hZero,hAgrees⟩ :=
    ball_safe_packet_actual_patch_meridian_agreements e c m hm h2 w P
  letI : ChartedSpace Plane P.Sigma := cSigma
  letI : IsManifold (𝓡 2) ∞ P.Sigma := hM
  refine ⟨cSigma,hM,hiSmooth,hiImm,C,hCover,hMax,hPositive,A,hZero,?_⟩
  intro p q x hx hxP hxQ
  obtain ⟨D,hDq,hxD,hAgree⟩ := hAgrees p q x hx hxP hxQ
  refine ⟨D,hDq,hxD,?_⟩
  rw [local_relative_pullback,incoming_relative_pullback,hAgree,
    patchRelativeMeridianLinearEquiv_forward]
  rfl

end KnotHolonomy.ProofExecution20261021.Task0304ActualRelativePatchBoundaryAgreement
