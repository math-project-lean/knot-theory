import KnotHolonomy.ProofExecution20261021.Task0304ActualPositiveChartPointH3Field
import KnotHolonomy.ProofExecution20261021.Task0304ActualBallSupportTranslationField
import KnotHolonomy.ProofExecution20261021.Task0304ActualFiniteChartSupportGluing
import KnotHolonomy.ProofExecution20261021.Task0304ActualChartPointTransitionCoherence
import KnotHolonomy.ProofExecution20261021.Task0304ActualChartSupportH3Naturality
import KnotHolonomy.ProofExecution20261021.Task0304ActualConnectedChartSupportH3Span
import Batteries.Tactic.OpenPrivate

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open KnotHolonomy.ProofExecution20261021.Task0304ActualSingularRelativePair
open KnotHolonomy.ProofExecution20261021.Task0304ActualChartPointTransitionCoherence

namespace M798Internal
private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev Y3 : Type u := ULift.{u} E3
private abbrev RQ : ModuleCat.{u} ℚ := ModuleCat.of ℚ (ULift.{u} ℚ)
private abbrev CC : TopCat.{u} ⥤ ChainComplex (ModuleCat.{u} ℚ) ℕ :=
  (singularChainComplexFunctor (ModuleCat.{u} ℚ)).obj RQ.{u}
private abbrev SP (X : Type u) [TopologicalSpace X] (S : Set X) : SSetPair.{u} :=
  actualSingularPair X Sᶜ
private abbrev SC (X : Type u) [TopologicalSpace X] (S : Set X) :=
  (SP X S).chainComplex (C := ModuleCat.{u} ℚ) RQ.{u}
private abbrev H3 (X : Type u) [TopologicalSpace X] (S : Set X) : ModuleCat.{u} ℚ :=
  (SC X S).homology (C := ModuleCat.{u} ℚ) 3
private abbrev RF (X : Type u) [TopologicalSpace X] :=
  ∀ A B : Set X, A ⊆ B → (SC X B ⟶ SC X A)
private abbrev Normalized {X : Type u} [TopologicalSpace X] (r : RF X) :=
  ∀ (A B : Set X) (h : A ⊆ B),
    (SP X B).chainComplexπ (C := ModuleCat.{u} ℚ) RQ.{u} ≫ r A B h =
      (SP X A).chainComplexπ (C := ModuleCat.{u} ℚ) RQ.{u}
private def res3 {X : Type u} [TopologicalSpace X] (r : RF X)
    {A B : Set X} (h : A ⊆ B) : H3 X B →ₗ[ℚ] H3 X A :=
  (HomologicalComplex.homologyMap (r A B h) 3).hom
private abbrev PQ (x : Y3.{u}) := Q (PointPair Y3.{u} x)
private abbrev PH (x : Y3.{u}) := PointH3 Y3.{u} x
private def tau (x : Y3.{u}) : TopCat.of Y3.{u} ⟶ TopCat.of Y3.{u} :=
  TopCat.ofHom ⟨fun y : Y3.{u} => ULift.up (x.down + y.down),
    continuous_uliftUp.comp (continuous_const.add continuous_uliftDown)⟩
private abbrev TranslationNormalized
    (T : ∀ x : Y3.{u}, (PQ (ULift.up (0 : E3)) ⟶ PQ x)) :=
  ∀ x : Y3.{u}, Pi (PointPair Y3.{u} (ULift.up (0 : E3))) ≫ T x =
    CC.{u}.map (tau x) ≫ Pi (PointPair Y3.{u} x)
private abbrev Mu (g0 : PH (ULift.up (0 : E3)))
    (T : ∀ x : Y3.{u}, (PQ (ULift.up (0 : E3)) ⟶ PQ x)) (x : Y3.{u}) : PH x :=
  (HomologicalComplex.homologyMap (T x) 3).hom g0
/-!
AUTHOR SUPPORT TAIL FRAGMENT ONLY.
Insert after SHARED_PREFIX.lean while namespace M798Internal is still open.
The prefix, imports and namespace commands are intentionally not repeated.
No Lean/native execution or independent-review credit.
-/

private theorem m798BallOutsideEqCompl (r : ℝ) :
    Set.ofPred (fun y : Y3.{u} => r < ‖y.down‖) =
      (Set.ofPred (fun y : Y3.{u} => ‖y.down‖ ≤ r))ᶜ := by
  ext y
  change (r < ‖y.down‖) ↔ ¬ (‖y.down‖ ≤ r)
  exact lt_iff_not_ge

private theorem m798BallLiftToSubset
    (g0 : PH.{u} (ULift.up (0 : E3)))
    (T : ∀ y : Y3.{u}, (PQ.{u} (ULift.up (0 : E3)) ⟶ PQ.{u} y))
    (hT : TranslationNormalized.{u} T)
    (r : ℝ) (hr : 0 < r)
    (rY : RF Y3.{u}) (hrY : Normalized rY)
    (J : Set Y3.{u})
    (hJB : J ⊆ Set.ofPred (fun y : Y3.{u} => ‖y.down‖ ≤ r)) :
    ∃ b : H3 Y3.{u} J,
      ∀ (y : Y3.{u}) (hy : y ∈ J),
        res3 rY (Set.singleton_subset_iff.mpr hy) b = Mu g0 T y := by
  let B : Set Y3.{u} := Set.ofPred (fun y : Y3.{u} => ‖y.down‖ ≤ r)
  have packet :=
    KnotHolonomy.ProofExecution20261021.Task0304ActualBallSupportTranslationField.actual_ball_support_translation_field.{u}
      g0 T hT r hr
  dsimp only at packet
  -- Transport the complete dependent packet, including gB, every F and both laws.
  rw [m798BallOutsideEqCompl.{u} r] at packet
  change ∃ gB : H3 Y3.{u} B,
    ∀ (y : Y3.{u}), y ∈ B →
      ∃ F : SC Y3.{u} B ⟶ PQ.{u} y,
        (SP Y3.{u} B).chainComplexπ (C := ModuleCat.{u} ℚ) RQ.{u} ≫ F =
          Pi (PointPair Y3.{u} y) ∧
        (HomologicalComplex.homologyMap F 3).hom gB = Mu g0 T y at packet
  obtain ⟨gB, hBall⟩ := packet
  refine ⟨(HomologicalComplex.homologyMap (rY J B hJB) 3).hom gB, ?_⟩
  intro y hy
  let hsingle : ({y} : Set Y3.{u}) ⊆ J := Set.singleton_subset_iff.mpr hy
  obtain ⟨F, hFPi, hFValue⟩ := hBall y (hJB hy)
  have hChain : rY J B hJB ≫ rY {y} J hsingle = F := by
    apply (cancel_epi
      ((SP Y3.{u} B).chainComplexπ (C := ModuleCat.{u} ℚ) RQ.{u})).1
    rw [← Category.assoc, hrY J B hJB, hrY {y} J hsingle]
    exact hFPi.symm
  change (HomologicalComplex.homologyMap (rY {y} J hsingle) 3).hom
      ((HomologicalComplex.homologyMap (rY J B hJB) 3).hom gB) = Mu g0 T y
  have hValue :
      (HomologicalComplex.homologyMap (rY J B hJB ≫ rY {y} J hsingle) 3).hom gB =
        Mu g0 T y := by
    rw [hChain]
    exact hFValue
  rw [HomologicalComplex.homologyMap_comp] at hValue
  exact hValue

/- Paste inside the existing M798Internal namespace, after exact SHARED_PREFIX.
AUTHOR support only: no standalone imports or new source-global context. -/

open private M770CanonicalRestrictionFragment.m770PairRestriction
  M770CanonicalRestrictionFragment.m770PairRestriction_projection
  M770CanonicalRestrictionFragment.m770NormalizedRestrictionSquare
  M770NaturalityAlgebraFragment.m770_naturality_of_local_triangles
  from KnotHolonomy.ProofExecution20261021.Task0304ActualChartSupportH3Naturality

private abbrev m798SingleOmittedU {X : Type u} [TopologicalSpace X]
    (e : OpenPartialHomeomorph X Y3.{u}) (K : Set X) : Set ↥e.source :=
  Set.ofPred (fun z : ↥e.source => z.val ∉ K)

private abbrev m798SingleOmittedV {X : Type u} [TopologicalSpace X]
    (e : OpenPartialHomeomorph X Y3.{u}) (J : Set Y3.{u}) : Set ↥e.target :=
  Set.ofPred (fun z : ↥e.target => z.val ∉ J)

/-- A compact-support chart packet and ANY normalized direct point packet give
one actual homology square for the SAME arbitrary normalized global restrictions.
Only the actual packet normalization/triangle/FX isomorphism is used. -/
private theorem m798SingleNormalizedPacketPointSquare
    (X : Type u) [TopologicalSpace X]
    (rX : RF X) (hrX : Normalized rX)
    (rY : RF Y3.{u}) (hrY : Normalized rY)
    (e : OpenPartialHomeomorph X Y3.{u}) (K : Set X) (J : Set Y3.{u})
    (x : X) (hxK : x ∈ K) (hxJ : e x ∈ J)
    (FXK : Q (actualSingularPair ↥e.source (m798SingleOmittedU e K)) ⟶ SC X K)
    (FYK : Q (actualSingularPair ↥e.target (m798SingleOmittedV e J)) ⟶ SC Y3.{u} J)
    (PhiK : Q (actualSingularPair ↥e.source (m798SingleOmittedU e K)) ≅
      Q (actualSingularPair ↥e.target (m798SingleOmittedV e J)))
    (chiK : H3 X K ≅ H3 Y3.{u} J)
    (hFXK : Pi (actualSingularPair ↥e.source (m798SingleOmittedU e K)) ≫ FXK =
      CC.{u}.map (Inclusion X e.source) ≫
        (SP X K).chainComplexπ (C := ModuleCat.{u} ℚ) RQ.{u})
    (hFYK : Pi (actualSingularPair ↥e.target (m798SingleOmittedV e J)) ≫ FYK =
      CC.{u}.map (Inclusion Y3.{u} e.target) ≫
        (SP Y3.{u} J).chainComplexπ (C := ModuleCat.{u} ℚ) RQ.{u})
    (hPhiK : Pi (actualSingularPair ↥e.source (m798SingleOmittedU e K)) ≫ PhiK.hom =
      CC.{u}.map (ChartMap e) ≫
        Pi (actualSingularPair ↥e.target (m798SingleOmittedV e J)))
    (hIsoFXK : IsIso (HomologicalComplex.homologyMap FXK 3))
    (hTriangleK : HomologicalComplex.homologyMap FXK 3 ≫ chiK.hom =
      HomologicalComplex.homologyMap PhiK.hom 3 ≫
        HomologicalComplex.homologyMap FYK 3)
    (d : PointChartPacket X e x (e x)) :
    chiK.hom ≫ HomologicalComplex.homologyMap
        (rY {e x} J (Set.singleton_subset_iff.mpr hxJ)) 3 =
      HomologicalComplex.homologyMap
        (rX {x} K (Set.singleton_subset_iff.mpr hxK)) 3 ≫ d.chi.hom := by
  have hUX : m798SingleOmittedU e K ⊆
      Set.ofPred (fun z : ↥e.source => z.val ≠ x) := by
    intro z hz hzx
    exact hz (hzx.symm ▸ hxK)
  have hVY : m798SingleOmittedV e J ⊆
      Set.ofPred (fun z : ↥e.target => z.val ≠ e x) := by
    intro z hz hzx
    exact hz (hzx.symm ▸ hxJ)
  have hX : (Kᶜ : Set X) ⊆ Set.ofPred (fun z : X => z ≠ x) := by
    intro z hz hzx
    subst z
    exact hz hxK
  have hY : (Jᶜ : Set Y3.{u}) ⊆ Set.ofPred (fun z : Y3.{u} => z ≠ e x) := by
    intro z hz hzx
    subst z
    exact hz hxJ
  have hRX : rX {x} K (Set.singleton_subset_iff.mpr hxK) =
      M770CanonicalRestrictionFragment.m770PairRestriction X Kᶜ (Set.ofPred (fun z : X => z ≠ x)) hX RQ.{u} := by
    apply (cancel_epi ((SP X K).chainComplexπ (C := ModuleCat.{u} ℚ) RQ.{u})).1
    rw [hrX]
    exact (M770CanonicalRestrictionFragment.m770PairRestriction_projection X Kᶜ
      (Set.ofPred (fun z : X => z ≠ x)) hX RQ.{u}).symm
  have hRY : rY {e x} J (Set.singleton_subset_iff.mpr hxJ) =
      M770CanonicalRestrictionFragment.m770PairRestriction Y3.{u} Jᶜ
        (Set.ofPred (fun z : Y3.{u} => z ≠ e x)) hY RQ.{u} := by
    apply (cancel_epi ((SP Y3.{u} J).chainComplexπ
      (C := ModuleCat.{u} ℚ) RQ.{u})).1
    rw [hrY]
    exact (M770CanonicalRestrictionFragment.m770PairRestriction_projection Y3.{u} Jᶜ
      (Set.ofPred (fun z : Y3.{u} => z ≠ e x)) hY RQ.{u}).symm
  have hFXchain := M770CanonicalRestrictionFragment.m770NormalizedRestrictionSquare
    ↥e.source X RQ.{u}
    (⟨Subtype.val, continuous_subtype_val⟩ : ContinuousMap ↥e.source X)
    (m798SingleOmittedU e K) (Set.ofPred (fun z : ↥e.source => z.val ≠ x))
    Kᶜ (Set.ofPred (fun z : X => z ≠ x)) hUX hX
    FXK d.FX hFXK d.normalizeX
  rw [← hRX] at hFXchain
  have hFYchain := M770CanonicalRestrictionFragment.m770NormalizedRestrictionSquare
    ↥e.target Y3.{u} RQ.{u}
    (⟨Subtype.val, continuous_subtype_val⟩ : ContinuousMap ↥e.target Y3.{u})
    (m798SingleOmittedV e J) (Set.ofPred (fun z : ↥e.target => z.val ≠ e x))
    Jᶜ (Set.ofPred (fun z : Y3.{u} => z ≠ e x)) hVY hY
    FYK d.FY hFYK d.normalizeY
  rw [← hRY] at hFYchain
  have hPhichain := M770CanonicalRestrictionFragment.m770NormalizedRestrictionSquare
    ↥e.source ↥e.target RQ.{u}
    (⟨e.toHomeomorphSourceTarget, e.toHomeomorphSourceTarget.continuous⟩ :
      ContinuousMap ↥e.source ↥e.target)
    (m798SingleOmittedU e K) (Set.ofPred (fun z : ↥e.source => z.val ≠ x))
    (m798SingleOmittedV e J) (Set.ofPred (fun z : ↥e.target => z.val ≠ e x))
    hUX hVY PhiK.hom d.Phi.hom hPhiK d.normalizePhi
  have hFX := congrArg (fun f => HomologicalComplex.homologyMap f 3) hFXchain
  have hFY := congrArg (fun f => HomologicalComplex.homologyMap f 3) hFYchain
  have hPhi := congrArg (fun f => HomologicalComplex.homologyMap f 3) hPhichain
  simp only [HomologicalComplex.homologyMap_comp] at hFX hFY hPhi
  letI : IsIso (HomologicalComplex.homologyMap FXK 3) := hIsoFXK
  exact M770NaturalityAlgebraFragment.m770_naturality_of_local_triangles
    _ _ _ _ _ _ _ _
    (HomologicalComplex.homologyMap FXK 3)
    (HomologicalComplex.homologyMap d.FX 3)
    (HomologicalComplex.homologyMap FYK 3)
    (HomologicalComplex.homologyMap d.FY 3)
    (HomologicalComplex.homologyMap PhiK.hom 3)
    (HomologicalComplex.homologyMap d.Phi.hom 3)
    _ _
    (HomologicalComplex.homologyMap (rX {x} K
      (Set.singleton_subset_iff.mpr hxK)) 3)
    (HomologicalComplex.homologyMap (rY {e x} J
      (Set.singleton_subset_iff.mpr hxJ)) 3)
    chiK.hom d.chi.hom hFX hFY hPhi hTriangleK d.triangle

private theorem single_chart_ball_lift
    (X : Type u) [TopologicalSpace X] [T2Space X]
    (g0 : PH (ULift.up (0 : E3)))
    (T : ∀ y : Y3.{u}, (PQ (ULift.up (0 : E3)) ⟶ PQ y))
    (hT : TranslationNormalized T)
    (rX : RF X) (hrX : Normalized rX)
    (e : OpenPartialHomeomorph X Y3.{u}) (K : Set X)
    (hK : IsCompact K) (hKU : K ⊆ e.source) :
    ∃ a : H3 X K,
      ∀ (x : X) (hx : x ∈ K)
        (d : PointChartPacket X e x (e x)),
        d.chi.hom.hom (res3 rX (Set.singleton_subset_iff.mpr hx) a) =
          Mu g0 T (e x) := by
  classical
  obtain ⟨rX0, rY, hrX0, hrY, hCharts⟩ :=
    KnotHolonomy.ProofExecution20261021.Task0304ActualChartSupportH3Naturality.actual_chart_support_h3_naturality.{u}
      X
  have hRestrictionFamily : rX0 = rX := by
    funext A B hAB
    apply (cancel_epi ((SP X B).chainComplexπ RQ.{u})).1
    exact (hrX0 A B hAB).trans (hrX A B hAB).symm
  subst rX0
  obtain ⟨chi, hPackets, _hFamilyNaturality⟩ := hCharts e
  let J : Set Y3.{u} :=
    (fun a : ↥e.source => (e.toHomeomorphSourceTarget a).val) ''
      Set.ofPred (fun a : ↥e.source => a.val ∈ K)
  obtain ⟨hJImage, hJCompact, _hJTarget, FX, FY, Phi,
      hFX, hFY, hPhi, hIsoFX, _hIsoFY, hTriangle⟩ := hPackets K hK hKU
  have hJImage' : J = e '' K := hJImage
  have hJCompact' : IsCompact J := hJCompact
  obtain ⟨r, hr, hJBall⟩ :=
    hJCompact'.isBounded.subset_closedBall_lt 0 (ULift.up (0 : E3))
  have hJNorm : J ⊆ Set.ofPred (fun y : Y3.{u} => ‖y.down‖ ≤ r) := by
    intro y hy
    have hd := hJBall hy
    change dist y.down (0 : E3) ≤ r at hd
    change ‖y.down‖ ≤ r
    simpa only [dist_zero_right] using hd
  obtain ⟨b, hb⟩ := m798BallLiftToSubset g0 T hT r hr rY hrY J hJNorm
  let chiK : H3 X K ≅ H3 Y3.{u} J := chi K hK hKU
  let a : H3 X K := chiK.inv.hom b
  have ha : chiK.hom.hom a = b := by
    change (chiK.inv ≫ chiK.hom).hom b = b
    rw [chiK.inv_hom_id]
    rfl
  refine ⟨a, ?_⟩
  intro x hx d
  have hxJ : e x ∈ J := by
    rw [hJImage']
    exact ⟨x, hx, rfl⟩
  have hsquare := m798SingleNormalizedPacketPointSquare
    X rX hrX rY hrY e K J x hx hxJ
    FX FY Phi chiK hFX hFY hPhi hIsoFX hTriangle d
  have hsquareValue := congrArg
    (fun f : H3 X K ⟶ PH (e x) => f.hom a) hsquare
  calc
    d.chi.hom.hom (res3 rX (Set.singleton_subset_iff.mpr hx) a) =
        res3 rY (Set.singleton_subset_iff.mpr hxJ) (chiK.hom.hom a) :=
      hsquareValue.symm
    _ = res3 rY (Set.singleton_subset_iff.mpr hxJ) b := by rw [ha]
    _ = Mu g0 T (e x) := hb (e x) hxJ

private abbrev PositiveAction
    (g0 : PH (ULift.up (0 : E3)))
    (T : ∀ y : Y3.{u}, (PQ (ULift.up (0 : E3)) ⟶ PQ y)) : Prop :=
  ∀ (e : OpenPartialHomeomorph Y3.{u} Y3.{u}) (y : Y3.{u}), y ∈ e.source →
    let F : E3 → E3 := fun z => (e (ULift.up z)).down
    ContDiffAt ℝ 1 F y.down →
    0 < LinearMap.det (fderiv ℝ F y.down).toLinearMap →
    ∃ d : PointChartPacket Y3.{u} e y (e y),
      d.chi.hom.hom (Mu g0 T y) = Mu g0 T (e y)

private theorem restriction_comp
    (X : Type u) [TopologicalSpace X] (r : RF X) (hr : Normalized r)
    {A B D : Set X} (hAB : A ⊆ B) (hBD : B ⊆ D) :
    r B D hBD ≫ r A B hAB = r A D (hAB.trans hBD) := by
  apply (cancel_epi ((SP X D).chainComplexπ (C := ModuleCat.{u} ℚ) RQ.{u})).1
  rw [← Category.assoc, hr B D hBD, hr A B hAB, hr A D (hAB.trans hBD)]

private theorem res3_comp
    (X : Type u) [TopologicalSpace X] (r : RF X) (hr : Normalized r)
    {A B D : Set X} (hAB : A ⊆ B) (hBD : B ⊆ D) (z : H3 X D) :
    res3 r hAB (res3 r hBD z) = res3 r (hAB.trans hBD) z := by
  have h := congrArg
    (fun f : SC X D ⟶ SC X A => (HomologicalComplex.homologyMap f 3).hom z)
    (restriction_comp X r hr hAB hBD)
  simpa only [res3, HomologicalComplex.homologyMap_comp,
    ModuleCat.hom_comp, LinearMap.comp_apply] using h

/-- The source and value of the literal transition are derived from the SAME point. -/
private theorem positive_transition_packet
    (X : Type u) [TopologicalSpace X]
    (g0 : PH (ULift.up (0 : E3)))
    (T : ∀ y : Y3.{u}, (PQ (ULift.up (0 : E3)) ⟶ PQ y))
    (hPositive : PositiveAction g0 T)
    (e f : OpenPartialHomeomorph X Y3.{u}) (x : X)
    (hxE : x ∈ e.source) (hxF : x ∈ f.source)
    (hC1 : ContDiffAt ℝ 1
      (fun z : E3 => ((e.symm.trans f) (ULift.up z)).down) (e x).down)
    (hdet : 0 < LinearMap.det (fderiv ℝ
      (fun z : E3 => ((e.symm.trans f) (ULift.up z)).down) (e x).down).toLinearMap) :
    ∃ d : PointChartPacket Y3.{u} (e.symm.trans f) (e x) (f x),
      d.chi.hom.hom (Mu g0 T (e x)) = Mu g0 T (f x) := by
  have hSource : e x ∈ (e.symm.trans f).source := by
    change e x ∈ e.target ∧ e.symm (e x) ∈ f.source
    exact ⟨e.map_source hxE, by simpa only [e.left_inv hxE] using hxF⟩
  have hApply : (e.symm.trans f) (e x) = f x := by
    change f (e.symm (e x)) = f x
    rw [e.left_inv hxE]
  have h : ∃ d : PointChartPacket Y3.{u} (e.symm.trans f) (e x) ((e.symm.trans f) (e x)),
      d.chi.hom.hom (Mu g0 T (e x)) = Mu g0 T ((e.symm.trans f) (e x)) :=
    hPositive (e.symm.trans f) (e x) hSource hC1 hdet
  rw [hApply] at h
  exact h

/-- No equality of independently chosen point packets is assumed: the UNIVERSAL
    M792 clause accepts the exact positive-C1 transition packet from M781. -/
private theorem two_chart_point_compatibility
    (X : Type u) [TopologicalSpace X] [T2Space X]
    (g0 : PH (ULift.up (0 : E3)))
    (T : ∀ y : Y3.{u}, (PQ (ULift.up (0 : E3)) ⟶ PQ y))
    (hPositive : PositiveAction g0 T)
    (e f : OpenPartialHomeomorph X Y3.{u}) (x : X)
    (hxE : x ∈ e.source) (hxF : x ∈ f.source)
    (hC1 : ContDiffAt ℝ 1
      (fun z : E3 => ((e.symm.trans f) (ULift.up z)).down) (e x).down)
    (hdet : 0 < LinearMap.det (fderiv ℝ
      (fun z : E3 => ((e.symm.trans f) (ULift.up z)).down) (e x).down).toLinearMap)
    (p q : PointH3 X x)
    (hp : ∀ d : PointChartPacket X e x (e x),
      d.chi.hom.hom p = Mu g0 T (e x))
    (hq : ∀ d : PointChartPacket X f x (f x),
      d.chi.hom.hom q = Mu g0 T (f x)) : p = q := by
  obtain ⟨de, df, _dg0, _hOne, hAll⟩ :=
    KnotHolonomy.ProofExecution20261021.Task0304ActualChartPointTransitionCoherence.actual_chart_point_transition_coherence.{u}
      X e f x hxE hxF
  obtain ⟨dg, hdg⟩ := positive_transition_packet X g0 T hPositive e f x hxE hxF hC1 hdet
  have hSquare := hAll de df dg
  have hEval := congrArg
    (fun k : PointH3 X x ⟶ PH (f x) => k.hom p) hSquare
  change dg.chi.hom.hom (de.chi.hom.hom p) = df.chi.hom.hom p at hEval
  apply df.chi.toLinearEquiv.injective
  change df.chi.hom.hom p = df.chi.hom.hom q
  calc
    df.chi.hom.hom p = dg.chi.hom.hom (de.chi.hom.hom p) := hEval.symm
    _ = dg.chi.hom.hom (Mu g0 T (e x)) := congrArg dg.chi.hom.hom (hp de)
    _ = Mu g0 T (f x) := hdg
    _ = df.chi.hom.hom q := (hq df).symm

/-- Apply the actual connected-span theorem to the SAME eta already constructed.
The pointwise nonzero/generator hypotheses are derived internally by the SAME
normalized singleton chart packets, and the chosen restriction families coincide
on ALL subsets by quotient-projection epimorphism cancellation. -/
private theorem connected_span_same_eta
    (g0 : PH (ULift.up (0 : E3)))
    (T : ∀ y : Y3.{u}, (PQ (ULift.up (0 : E3)) ⟶ PQ y))
    (hMuNZ : ∀ y : Y3.{u}, Mu g0 T y ≠ 0)
    (hMuSpan : ∀ (y : Y3.{u}) (v : PH y), ∃ a : ℚ, v = a • Mu g0 T y)
    (X : Type u) [TopologicalSpace X] [T2Space X]
    (rX : RF X) (hrX : Normalized rX)
    (n : ℕ) (K : Fin n → Set X)
    (e : Fin n → OpenPartialHomeomorph X Y3.{u}) (c : Fin n → E3)
    (rad : Fin n → ℝ)
    (hK : ∀ i, IsCompact (K i)) (hKU : ∀ i, K i ⊆ (e i).source)
    (hrad : ∀ i, 0 < rad i)
    (hImage : ∀ i, (e i) '' K i ⊆
      (ULift.down : Y3.{u} → E3) ⁻¹' Metric.ball (c i) (rad i))
    (hTarget : ∀ i, (ULift.down : Y3.{u} → E3) ⁻¹' Metric.ball (c i) (rad i) ⊆
      (e i).target)
    (eta : H3 X (⋃ i, K i))
    (hValues : ∀ (i : Fin n) (x : X) (hx : x ∈ K i),
      ∃ d : PointChartPacket X (e i) x (e i x),
        d.chi.hom.hom
            (res3 rX (Set.singleton_subset_iff.mpr (Set.mem_iUnion.mpr ⟨i,hx⟩)) eta) =
          Mu g0 T (e i x)) :
    IsConnected (⋃ i, K i) → ∀ z : H3 X (⋃ i, K i), ∃ a : ℚ, z = a • eta := by
  classical
  obtain ⟨rS, hrS, hSpan⟩ :=
    KnotHolonomy.ProofExecution20261021.Task0304ActualConnectedChartSupportH3Span.actual_connected_chart_support_h3_span.{u} X
  have hFamilies : rS = rX := by
    funext A B hAB
    apply (cancel_epi ((SP X B).chainComplexπ (C := ModuleCat.{u} ℚ) RQ.{u})).1
    exact (hrS A B hAB).trans (hrX A B hAB).symm
  subst rS
  have hNonzero : ∀ x : ↥(⋃ i, K i),
      res3 rX (Set.singleton_subset_iff.mpr x.prop) eta ≠ 0 := by
    intro x hZero
    obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp x.prop
    obtain ⟨d, hd⟩ := hValues i x.val hxi
    have hValue : d.chi.hom.hom
        (res3 rX (Set.singleton_subset_iff.mpr x.prop) eta) = Mu g0 T (e i x.val) := hd
    apply hMuNZ (e i x.val)
    simpa only [hZero, map_zero] using hValue.symm
  have hSpanning : ∀ x : ↥(⋃ i, K i), ∀ v : H3 X ({x.val} : Set X),
      ∃ a : ℚ, v = a • res3 rX (Set.singleton_subset_iff.mpr x.prop) eta := by
    intro x v
    obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp x.prop
    obtain ⟨d, hd⟩ := hValues i x.val hxi
    have hValue : d.chi.hom.hom
        (res3 rX (Set.singleton_subset_iff.mpr x.prop) eta) = Mu g0 T (e i x.val) := hd
    obtain ⟨a, ha⟩ := hMuSpan (e i x.val) (d.chi.hom.hom v)
    refine ⟨a, ?_⟩
    apply d.chi.toLinearEquiv.injective
    change d.chi.hom.hom v = d.chi.hom.hom
      (a • res3 rX (Set.singleton_subset_iff.mpr x.prop) eta)
    rw [map_smul, hValue]
    exact ha
  intro hConnected
  exact hSpan n K e c rad hK hKU hrad hImage hTarget hConnected eta hNonzero hSpanning

private theorem finite_positive_gluing
    (g0 : PH (ULift.up (0 : E3)))
    (T : ∀ y : Y3.{u}, (PQ (ULift.up (0 : E3)) ⟶ PQ y))
    (hT : TranslationNormalized T) (hPositive : PositiveAction g0 T)
    (hMuNZ : ∀ y : Y3.{u}, Mu g0 T y ≠ 0)
    (hMuSpan : ∀ (y : Y3.{u}) (v : PH y), ∃ a : ℚ, v = a • Mu g0 T y)
    (X : Type u) [TopologicalSpace X] [T2Space X] :
    ∃ rX : RF X, Normalized rX ∧
      ∀ (n : ℕ) (K : Fin n → Set X)
        (e : Fin n → OpenPartialHomeomorph X Y3.{u}) (c : Fin n → E3)
        (rad : Fin n → ℝ),
        (∀ i, IsCompact (K i)) → (∀ i, K i ⊆ (e i).source) →
        (∀ i, 0 < rad i) →
        (∀ i, (e i) '' K i ⊆ (ULift.down : Y3.{u} → E3) ⁻¹' Metric.ball (c i) (rad i)) →
        (∀ i, (ULift.down : Y3.{u} → E3) ⁻¹' Metric.ball (c i) (rad i) ⊆ (e i).target) →
        (∀ (i j : Fin n) (x : X), x ∈ K i → x ∈ K j →
          let t : OpenPartialHomeomorph Y3.{u} Y3.{u} := (e i).symm.trans (e j)
          let F : E3 → E3 := fun z => (t (ULift.up z)).down
          ContDiffAt ℝ 1 F ((e i x).down) ∧
            0 < LinearMap.det (fderiv ℝ F ((e i x).down)).toLinearMap) →
        ∃ eta : H3 X (⋃ i, K i),
          (∀ (i : Fin n) (x : X) (hx : x ∈ K i),
            ∃ d : PointChartPacket X (e i) x (e i x),
              d.chi.hom.hom
                  (res3 rX (Set.singleton_subset_iff.mpr (Set.mem_iUnion.mpr ⟨i,hx⟩)) eta) =
                Mu g0 T (e i x) ∧
              ∀ d' : PointChartPacket X (e i) x (e i x),
                d'.chi.hom.hom
                    (res3 rX (Set.singleton_subset_iff.mpr (Set.mem_iUnion.mpr ⟨i,hx⟩)) eta) =
                  Mu g0 T (e i x)) ∧
          (IsConnected (⋃ i, K i) →
            ∀ z : H3 X (⋃ i, K i), ∃ q : ℚ, z = q • eta) := by
  classical
  obtain ⟨rX, hrX, hGlue⟩ :=
    KnotHolonomy.ProofExecution20261021.Task0304ActualFiniteChartSupportGluing.actual_finite_chart_support_gluing.{u} X
  refine ⟨rX, hrX, ?_⟩
  intro n K e c rad hK hKU hrad hImage hTarget hTransition
  have hLocal : ∀ i : Fin n, ∃ a : H3 X (K i),
      ∀ (x : X) (hx : x ∈ K i) (d : PointChartPacket X (e i) x (e i x)),
        d.chi.hom.hom (res3 rX (Set.singleton_subset_iff.mpr hx) a) = Mu g0 T (e i x) := by
    intro i
    exact single_chart_ball_lift X g0 T hT rX hrX (e i) (K i) (hK i) (hKU i)
  choose a ha using hLocal
  have hCompatibility : ∀ (i j : Fin n) (x : X) (hxi : x ∈ K i) (hxj : x ∈ K j),
      res3 rX (Set.singleton_subset_iff.mpr hxi) (a i) =
        res3 rX (Set.singleton_subset_iff.mpr hxj) (a j) := by
    intro i j x hxi hxj
    obtain ⟨hC1, hdet⟩ := hTransition i j x hxi hxj
    exact two_chart_point_compatibility X g0 T hPositive (e i) (e j) x
      (hKU i hxi) (hKU j hxj) hC1 hdet _ _ (ha i x hxi) (ha j x hxj)
  obtain ⟨eta, heta⟩ := hGlue n K e c rad hK hKU hrad hImage hTarget a hCompatibility
  change ∀ i : Fin n, res3 rX (Set.subset_iUnion K i) eta = a i at heta
  have hValues : ∀ (i : Fin n) (x : X) (hx : x ∈ K i),
      ∃ d : PointChartPacket X (e i) x (e i x),
        d.chi.hom.hom
            (res3 rX (Set.singleton_subset_iff.mpr (Set.mem_iUnion.mpr ⟨i,hx⟩)) eta) =
          Mu g0 T (e i x) ∧
        ∀ d' : PointChartPacket X (e i) x (e i x),
          d'.chi.hom.hom
              (res3 rX (Set.singleton_subset_iff.mpr (Set.mem_iUnion.mpr ⟨i,hx⟩)) eta) =
            Mu g0 T (e i x) := by
    intro i x hx
    have hPoint : res3 rX
        (Set.singleton_subset_iff.mpr (Set.mem_iUnion.mpr ⟨i,hx⟩)) eta =
        res3 rX (Set.singleton_subset_iff.mpr hx) (a i) := by
      calc
        _ = res3 rX (Set.singleton_subset_iff.mpr hx)
            (res3 rX (Set.subset_iUnion K i) eta) :=
          (res3_comp X rX hrX (Set.singleton_subset_iff.mpr hx) (Set.subset_iUnion K i) eta).symm
        _ = _ := by rw [heta i]
    have hAll : ∀ d : PointChartPacket X (e i) x (e i x),
        d.chi.hom.hom (res3 rX
          (Set.singleton_subset_iff.mpr (Set.mem_iUnion.mpr ⟨i,hx⟩)) eta) =
          Mu g0 T (e i x) := by
      intro d
      rw [hPoint]
      exact ha i x hx d
    obtain ⟨d, _df, _dg, _hOne, _hAll⟩ :=
      KnotHolonomy.ProofExecution20261021.Task0304ActualChartPointTransitionCoherence.actual_chart_point_transition_coherence.{u}
        X (e i) (e i) x (hKU i hx) (hKU i hx)
    exact ⟨d, hAll d, hAll⟩
  refine ⟨eta, hValues, ?_⟩
  exact connected_span_same_eta g0 T hMuNZ hMuSpan X rX hrX n K e c rad
    hK hKU hrad hImage hTarget eta (fun i x hx => by
      obtain ⟨d, hd, _hAll⟩ := hValues i x hx
      exact ⟨d, hd⟩)


end M798Internal

namespace KnotHolonomy.ProofExecution20261021.Task0304ActualFinitePositiveChartFundamentalClass
open M798Internal

/-- Finite positive chart-ball geometry supplies one actual relative H3 class.
The generator/translation field and canonical restrictions precede all finite data.
The output records every normalized full-source singleton packet, not only a choice. -/
theorem actual_finite_positive_chart_fundamental_class :
  let E := EuclideanSpace ℝ (Fin 3)
  let Y : Type u := ULift.{u} E
  let R : ModuleCat.{u} ℚ := ModuleCat.of ℚ (ULift.{u} ℚ)
  let C : TopCat.{u} ⥤ ChainComplex (ModuleCat.{u} ℚ) ℕ :=
    (singularChainComplexFunctor (ModuleCat.{u} ℚ)).obj R
  let origin : Y := ULift.up (0 : E)
  let P : Y → SSetPair.{u} := fun x =>
    KnotHolonomy.ProofExecution20261021.Task0304ActualSingularRelativePair.actualSingularPair
      Y (Set.ofPred (fun y : Y => y ≠ x))
  let Q : Y → ChainComplex (ModuleCat.{u} ℚ) ℕ := fun x =>
    (P x).chainComplex (C := ModuleCat.{u} ℚ) R
  let H : Y → ModuleCat.{u} ℚ := fun x =>
    (Q x).homology (C := ModuleCat.{u} ℚ) 3
  let tau : Y → (TopCat.of Y ⟶ TopCat.of Y) := fun x =>
    TopCat.ofHom
      ⟨fun y : Y => ULift.up (x.down + y.down),
        continuous_uliftUp.comp (continuous_const.add continuous_uliftDown)⟩
  ∃ g0 : H origin,
    g0 ≠ 0 ∧ (∀ z : H origin, ∃ a : ℚ, z = a • g0) ∧
    ∃ T : ∀ x : Y, (Q origin ⟶ Q x),
      (∀ x : Y,
        (P origin).chainComplexπ (C := ModuleCat.{u} ℚ) R ≫ T x =
          C.map (tau x) ≫ (P x).chainComplexπ (C := ModuleCat.{u} ℚ) R) ∧
      (∀ x : Y, IsIso (HomologicalComplex.homologyMap (T x) 3)) ∧
      let mu : ∀ x : Y, H x := fun x =>
        (HomologicalComplex.homologyMap (T x) 3).hom g0
      (∀ x : Y, mu x ≠ 0) ∧
      (∀ (x : Y) (z : H x), ∃ a : ℚ, z = a • mu x) ∧
    (∀ (e : OpenPartialHomeomorph Y Y) (x : Y), x ∈ e.source →
      let F : E → E := fun z => (e (ULift.up z)).down
      ContDiffAt ℝ 1 F x.down →
      0 < LinearMap.det (fderiv ℝ F x.down).toLinearMap →
      let U : Set Y := e.source
      let V : Set Y := e.target
      let h : ↥U ≃ₜ ↥V := e.toHomeomorphSourceTarget
      let PU :=
        KnotHolonomy.ProofExecution20261021.Task0304ActualSingularRelativePair.actualSingularPair
          ↥U (Set.ofPred (fun a : ↥U => a.val ≠ x))
      let PV :=
        KnotHolonomy.ProofExecution20261021.Task0304ActualSingularRelativePair.actualSingularPair
          ↥V (Set.ofPred (fun b : ↥V => b.val ≠ e x))
      let iU : TopCat.of ↥U ⟶ TopCat.of Y := TopCat.ofHom ⟨Subtype.val,continuous_subtype_val⟩
      let iV : TopCat.of ↥V ⟶ TopCat.of Y := TopCat.ofHom ⟨Subtype.val,continuous_subtype_val⟩
      let chart : TopCat.of ↥U ⟶ TopCat.of ↥V := TopCat.ofHom ⟨h,h.continuous⟩
      ∃ (FX : PU.chainComplex (C := ModuleCat.{u} ℚ) R ⟶ Q x)
        (FY : PV.chainComplex (C := ModuleCat.{u} ℚ) R ⟶ Q (e x))
        (Phi : PU.chainComplex (C := ModuleCat.{u} ℚ) R ≅
          PV.chainComplex (C := ModuleCat.{u} ℚ) R),
        PU.chainComplexπ (C := ModuleCat.{u} ℚ) R ≫ FX =
          C.map iU ≫ (P x).chainComplexπ (C := ModuleCat.{u} ℚ) R ∧
        PV.chainComplexπ (C := ModuleCat.{u} ℚ) R ≫ FY =
          C.map iV ≫ (P (e x)).chainComplexπ (C := ModuleCat.{u} ℚ) R ∧
        PU.chainComplexπ (C := ModuleCat.{u} ℚ) R ≫ Phi.hom =
          C.map chart ≫ PV.chainComplexπ (C := ModuleCat.{u} ℚ) R ∧
        IsIso (HomologicalComplex.homologyMap FX 3) ∧
        IsIso (HomologicalComplex.homologyMap FY 3) ∧
        ∃ chi : H x ≅ H (e x),
          HomologicalComplex.homologyMap FX 3 ≫ chi.hom =
            HomologicalComplex.homologyMap Phi.hom 3 ≫ HomologicalComplex.homologyMap FY 3 ∧
          chi.hom.hom (mu x) = mu (e x)) ∧
    ∀ (X : Type u) [TopologicalSpace X] [T2Space X],
      let PX : Set X → SSetPair.{u} := fun S =>
        KnotHolonomy.ProofExecution20261021.Task0304ActualSingularRelativePair.actualSingularPair X Sᶜ
      let HX : Set X → ModuleCat.{u} ℚ := fun S =>
        ((PX S).chainComplex (C := ModuleCat.{u} ℚ) R).homology (C := ModuleCat.{u} ℚ) 3
      ∃ rX : ∀ (A B : Set X), A ⊆ B →
          ((PX B).chainComplex (C := ModuleCat.{u} ℚ) R ⟶
            (PX A).chainComplex (C := ModuleCat.{u} ℚ) R),
        (∀ (A B : Set X) (hAB : A ⊆ B),
          (PX B).chainComplexπ (C := ModuleCat.{u} ℚ) R ≫ rX A B hAB =
            (PX A).chainComplexπ (C := ModuleCat.{u} ℚ) R) ∧
        let res : {A B : Set X} → A ⊆ B → HX B →ₗ[ℚ] HX A :=
          fun {A B} hAB => (HomologicalComplex.homologyMap (rX A B hAB) 3).hom
        ∀ (n : ℕ) (K : Fin n → Set X)
          (e : Fin n → OpenPartialHomeomorph X Y) (c : Fin n → E) (rad : Fin n → ℝ),
          (∀ i, IsCompact (K i)) →
          (∀ i, K i ⊆ (e i).source) →
          (∀ i, 0 < rad i) →
          (∀ i, (e i) '' K i ⊆ (ULift.down : Y → E) ⁻¹' Metric.ball (c i) (rad i)) →
          (∀ i, (ULift.down : Y → E) ⁻¹' Metric.ball (c i) (rad i) ⊆ (e i).target) →
          (∀ (i j : Fin n) (x : X), x ∈ K i → x ∈ K j →
            let t : OpenPartialHomeomorph Y Y := (e i).symm.trans (e j)
            let F : E → E := fun z => (t (ULift.up z)).down
            ContDiffAt ℝ 1 F ((e i x).down) ∧
              0 < LinearMap.det (fderiv ℝ F ((e i x).down)).toLinearMap) →
          ∃ eta : HX (⋃ i, K i),
            (∀ (i : Fin n) (x : X) (hx : x ∈ K i),
              ∃ d : PointChartPacket X (e i) x (e i x),
                d.chi.hom.hom
                    (res (Set.singleton_subset_iff.mpr (Set.mem_iUnion.mpr ⟨i, hx⟩)) eta) =
                  mu (e i x) ∧
                ∀ d' : PointChartPacket X (e i) x (e i x),
                  d'.chi.hom.hom
                      (res (Set.singleton_subset_iff.mpr (Set.mem_iUnion.mpr ⟨i, hx⟩)) eta) =
                    mu (e i x)) ∧
            (IsConnected (⋃ i, K i) →
              ∀ z : HX (⋃ i, K i), ∃ q : ℚ, z = q • eta) := by
  classical
  obtain ⟨g0, hg0, hSpan0, T, hT, hT3, hNZ, hSpan, hAction⟩ :=
    KnotHolonomy.ProofExecution20261021.Task0304ActualPositiveChartPointH3Field.actual_positive_chart_point_h3_field.{u}
  have hPositive : PositiveAction g0 T := by
    intro e y hy
    dsimp only
    intro hC1 hdet
    obtain ⟨FX, FY, Phi, hFX, hFY, hPhi, hIsoX, hIsoY, chi, hTriangle, hMu⟩ :=
      hAction e y hy hC1 hdet
    exact ⟨{
      FX := FX
      FY := FY
      Phi := Phi
      chi := chi
      normalizeX := hFX
      normalizeY := hFY
      normalizePhi := hPhi
      isoX := hIsoX
      isoY := hIsoY
      triangle := hTriangle }, hMu⟩
  refine ⟨g0, hg0, hSpan0, T, hT, hT3, hNZ, hSpan, hAction, ?_⟩
  intro X _ _
  exact finite_positive_gluing g0 T hT hPositive hNZ hSpan X

end KnotHolonomy.ProofExecution20261021.Task0304ActualFinitePositiveChartFundamentalClass
