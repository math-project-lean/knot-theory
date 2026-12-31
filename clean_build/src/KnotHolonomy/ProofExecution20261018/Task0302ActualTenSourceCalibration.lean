import KnotHolonomy.ProofExecution20261018.Task0302ActualTenTargetComparison
import KnotHolonomy.ProofExecution20261018.Task0302TorusLocalChart

/-! Calibrate the original coefficient-one B-minus-A source class on the SAME
actual U, using literal clock translation and the original positive sample chart. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Topology CategoryTheory
namespace KnotHolonomy.ProofExecution20261018.Task0302.ActualTenSourceCalibration
open DifferentialGeometry.Topology
open KnotHolonomy.Geometry KnotHolonomy.Family KnotHolonomy.Handoff20261011
open IntegralSingularLoopClass IntegralTorusGaussCycle
open IntegralHurewiczSphereEquator IntegralHurewiczSphereLocalOrientation
open SeifertPositiveSurfaceSpine DoubleTwistSeifertGlobalPortSources
open DoubleTwistSeifertPositivePortMotion OffDiagonalTenShear TorusTranslation TorusLocalChart
open TargetLinkingGaussMap (Torus LoopCircle)
local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private def quotientWindow : OpenPartialHomeomorph (ℝ × ℝ) Torus :=
  (AddCircle.openPartialHomeomorphCoe (1 : ℝ) 0).prod
    (AddCircle.openPartialHomeomorphCoe (1 : ℝ) 0)

private theorem orderedChart_quotient (x : ℝ × ℝ) (hx : x ∈ quotientWindow.source) :
    orderedTorusChart (quotientWindow x) =
      (x.1 - 3 / 4) • northEquatorVectorZ 0 + (x.2 - 1 / 4) • northEquatorVectorZ 1 := by
  change complexNorthEquatorIsometryZ (Complex.equivRealProdCLM.symm
    (quotientWindow.symm (quotientWindow x) + -((3 / 4 : ℝ), (1 / 4 : ℝ)))) = _
  rw [quotientWindow.left_inv hx]
  simpa [complexNorthEquatorIsometryZ_coordinates, Complex.equivRealProdCLM_symm_apply,
    sub_eq_add_neg] using
      northEquatorVectorZ_decomposition (complexNorthEquatorIsometryZ
        (Complex.equivRealProdCLM.symm (x + -((3 / 4 : ℝ), (1 / 4 : ℝ)))))

private theorem pointCastMap {X : Type} [TopologicalSpace X] (A : Set X)
    (y : NorthEquatorPlaneZ) (h : y = 0) (f : C(X, NorthEquatorPlaneZ))
    (hf : MapsTo f A ({y}ᶜ : Set NorthEquatorPlaneZ))
    (hf0 : MapsTo f A ({0}ᶜ : Set NorthEquatorPlaneZ)) :
    (eqToIso (congrArg (fun z : NorthEquatorPlaneZ => integralLocalHomology 2 z) h)).hom.hom.comp
      (integralRelativeHomologyMap 2 f hf) = integralRelativeHomologyMap 2 f hf0 := by
  subst y
  rfl

variable (m : ℕ) (hm : 0 < m)

/-- The exact original source class has the independently fixed positive local image under the actual centered ordered coordinates on the same U. -/
theorem exists_actual_positive_source_calibration :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (ε : ℝ)
      (hε : ε ∈ Ioo 0 (TargetPushOffSeparation.separationWidth m hm)) (hεle : ε ≤ 1), ε < δ →
      let Q := fun q : ℝ × ℝ => ((q.1 : TargetLinkingGaussMap.LoopCircle),
        (q.2 : TargetLinkingGaussMap.LoopCircle))
      let D := fun q : ℝ × ℝ => offDiagonalTenDifference m hm ε ((1 : unitInterval), Q q)
      let G := fun q : ℝ × ℝ => offDiagonalTenGaussMap m hm ε hε hεle (1 : unitInterval) (Q q)
      ∃ S V : ℝ ≃ₜ ℝ,
        (∀ y : ℝ, S y = (3 + (portClock m hm 3 0 - portClock m hm 2 y) /
          (portClock m hm 3 0 - portClock m hm 1 0)) / 4) ∧
        (∀ r : ℝ, V r = (r / (lastWidthClock m hm zeroWidth - firstWidthClock m hm zeroWidth) + 2) / 4) ∧
        ∃ rstar : ℝ, rstar ∈ Ioo (rootRadius m hm / 2) (rootRadius m hm) ∧
          rstar * Real.cos (-(Real.pi / 2) * DoubleTwistSeifertGlobalPortRotation.radialCutoff
            (rootRadius m hm) (rstar^2)) = ε ∧
          G (S 0, V rstar) = standardNorthPoleZ ∧
          ∃ U : Set (ℝ × ℝ), IsOpen U ∧ (S 0, V rstar) ∈ U ∧
            U ⊆ Ioo ((3 : ℝ) / 4) 1 ×ˢ Ioo ((1 : ℝ) / 2) ((3 : ℝ) / 4) ∧
            ∃ hSouth : ∀ q : U, G q ∈ SouthComplementZ,
              ∃ F₀ Fswap : C(U, NorthEquatorPlaneZ),
                (∀ q : U, F₀ q = spherePunctureHomeomorph (-standardNorthPoleZ)
                  ⟨G q, hSouth q⟩) ∧
                (∀ q : U, Fswap q = (q.val.2 - V rstar) • northEquatorVectorZ 0 +
                  (q.val.1 - S 0) • northEquatorVectorZ 1) ∧
                ∃ K : F₀.Homotopy Fswap,
                  (∀ (τ : unitInterval) (q : U), K (τ, q) = 0 ↔ q.val = (S 0, V rstar)) ∧
                  let A : Set U := {q | q.val ≠ (S 0, V rstar)}
                  let B : Set NorthEquatorPlaneZ := {0}ᶜ
                  ∃ hf : MapsTo F₀ A B, ∃ hs : MapsTo Fswap A B,
                    (singularPairRestriction F₀ hf).Homotopic (singularPairRestriction Fswap hs) ∧
                    integralRelativeHomologyMap 2 F₀ hf = integralRelativeHomologyMap 2 Fswap hs ∧
                    let J : Set TargetLinkingGaussMap.Torus := Q '' U
                    IsOpen J ∧ ∃ e : U ≃ₜ J,
                      (∀ q : U, (e q : TargetLinkingGaussMap.Torus) = Q q.val) ∧
                      ∃ a : U, a.val = (S 0, V rstar) ∧
                        (e a : TargetLinkingGaussMap.Torus) = Q (S 0, V rstar) ∧
                        let C : Set J := {q | q.val ≠ Q (S 0, V rstar)}
                        ∃ heA : MapsTo e A C, ∃ heA' : MapsTo e.symm C A,
                          ∃ L : integralRelativeHomology 2 A ≃ₗ[ℤ] integralRelativeHomology 2 C,
                            L.toLinearMap = integralRelativeHomologyMap 2
                              (⟨e, e.continuous⟩ : ContinuousMap U J) heA ∧
                            let Tpuncture : Set TargetLinkingGaussMap.Torus := {Q (S 0, V rstar)}ᶜ
                            ∃ FQ : C(U, TargetLinkingGaussMap.Torus),
                              (∀ q : U, FQ q = Q q.val) ∧
                              ∃ hQ : MapsTo FQ A Tpuncture,
                                ∃ M : integralRelativeHomology 2 A ≃ₗ[ℤ]
                                    integralRelativeHomology 2 Tpuncture,
                                  M.toLinearMap = integralRelativeHomologyMap 2 FQ hQ ∧
                                  let f := offDiagonalTenGaussMap m hm ε hε hεle (1 : unitInterval)
                                  ∃ hglobal : MapsTo f Tpuncture NorthComplementZ,
                                    sphereNorthLocalToPlaneZ.toLinearMap.comp
                                      ((integralRelativeHomologyMap 2 f hglobal).comp M.toLinearMap) =
                                      integralRelativeHomologyMap 2 Fswap hs ∧
                                    ∃ Fplus : C(U, NorthEquatorPlaneZ),
                                      (∀ q : U, Fplus q = (q.val.1 - S 0) • northEquatorVectorZ 0 +
                                        (q.val.2 - V rstar) • northEquatorVectorZ 1) ∧
                                      ∃ hplus : MapsTo Fplus A B,
                                        integralRelativeHomologyMap 2 Fplus hplus
                                          (M.symm (integralAbsoluteToRelative 2 Tpuncture
                                            IntegralTorusGaussCycle.torus2ClassZ)) = northPlanePositiveLocalZ := by
  obtain ⟨δ, hδ, hproducer⟩ :=
    ActualTenTargetComparison.exists_actual_target_comparison_relative_h2 m hm
  refine ⟨δ, hδ, ?_⟩
  intro ε hε hεle hsmall
  obtain ⟨S, V, hSf, hVf, rstar, hrstar, hroot, hnorth, U, hU, ha, hwin,
    hSouth, F₀, Fswap, hF₀, hFswap, K, hzero, hf, hs, hrestriction, hmaps,
    hJ, e, heq, a, haeq, hea, heA, heA', L, hL, FQ, hFQ, hQ, M, hM,
    hglobal, htarget⟩ := hproducer ε hε hεle hsmall
  refine ⟨S, V, hSf, hVf, rstar, hrstar, hroot, hnorth, U, hU, ha, hwin,
    hSouth, F₀, Fswap, hF₀, hFswap, K, hzero, hf, hs, hrestriction, hmaps,
    hJ, e, heq, a, haeq, hea, heA, heA', L, hL, FQ, hFQ, hQ, M, hM,
    hglobal, htarget, ?_⟩
  let Q : ℝ × ℝ → Torus := fun q => ((q.1 : LoopCircle), (q.2 : LoopCircle))
  let A : Set U := {q | q.val ≠ (S 0, V rstar)}
  let B : Set NorthEquatorPlaneZ := {0}ᶜ
  let Tpuncture : Set Torus := {Q (S 0, V rstar)}ᶜ
  let SamplePuncture : Set Torus := {torusSamplePoint}ᶜ
  let Tback : C(Torus, Torus) := torusTranslation (3 / 4 - S 0) (1 / 4 - V rstar)
  have hTcenter : Tback (Q (S 0, V rstar)) = torusSamplePoint :=
    torusTranslation_lifts_to_sample (S 0) (V rstar)
  have hTinj : Injective Tback := by
    intro x y h
    apply Prod.ext
    · have hx := congrArg (fun q : Torus => q.1) h
      change x.1 + (((3 / 4 : ℝ) - S 0) : LoopCircle) =
        y.1 + (((3 / 4 : ℝ) - S 0) : LoopCircle) at hx
      exact add_right_cancel hx
    · have hy := congrArg (fun q : Torus => q.2) h
      change x.2 + (((1 / 4 : ℝ) - V rstar) : LoopCircle) =
        y.2 + (((1 / 4 : ℝ) - V rstar) : LoopCircle) at hy
      exact add_right_cancel hy
  have hTpair : MapsTo Tback Tpuncture SamplePuncture := by
    intro z hz
    change z ≠ Q (S 0, V rstar) at hz
    change Tback z ≠ torusSamplePoint
    intro he
    exact hz (hTinj (he.trans hTcenter.symm))
  let Lq : U → ℝ × ℝ := fun q =>
    (q.val.1 + 3 / 4 - S 0, q.val.2 + 1 / 4 - V rstar)
  have hLq (q : U) : Lq q ∈ quotientWindow.source := by
    have hc := hwin ha
    have hq := hwin q.property
    change ((0 : ℝ) < (Lq q).1 ∧ (Lq q).1 < 0 + 1) ∧
      ((0 : ℝ) < (Lq q).2 ∧ (Lq q).2 < 0 + 1)
    dsimp only [Lq]
    constructor
    · constructor <;> linarith [hc.1.1, hc.1.2, hq.1.1, hq.1.2]
    · constructor <;> linarith [hc.2.1, hc.2.2, hq.2.1, hq.2.2]
  have hTQ (q : U) : Tback (FQ q) = quotientWindow (Lq q) := by
    rw [hFQ q]
    apply Prod.ext
    · change (q.val.1 : LoopCircle) + (((3 / 4 : ℝ) - S 0) : LoopCircle) =
        (((Lq q).1 : ℝ) : LoopCircle)
      simp only [Lq, AddCircle.coe_add, AddCircle.coe_sub, add_sub_assoc]
    · change (q.val.2 : LoopCircle) + (((1 / 4 : ℝ) - V rstar) : LoopCircle) =
        (((Lq q).2 : ℝ) : LoopCircle)
      simp only [Lq, AddCircle.coe_add, AddCircle.coe_sub, add_sub_assoc]
  let Vchart : Set Torus := orderedTorusChart.source
  let vpoint : Vchart := ⟨torusSamplePoint, sample_mem_orderedTorusChart_source⟩
  let Av : Set Vchart := {vpoint}ᶜ
  have hgSource (q : U) : Tback (FQ q) ∈ Vchart := by
    rw [hTQ q]
    change quotientWindow (Lq q) ∈ quotientWindow.target
    exact quotientWindow.map_source (hLq q)
  have hgcont : Continuous (fun q : U => Tback (FQ q)) :=
    Tback.continuous.comp' FQ.continuous
  let g : C(U, Vchart) := ⟨fun q => ⟨Tback (FQ q), hgSource q⟩, hgcont.subtype_mk _⟩
  have hg : MapsTo g A Av := by
    intro q hq
    change g q ≠ vpoint
    intro he
    have hval : Tback (FQ q) = torusSamplePoint :=
      congrArg (fun z : Vchart => (z : Torus)) he
    exact hQ hq (hTinj (hval.trans hTcenter.symm))
  let rchart : C(Vchart, NorthEquatorPlaneZ) :=
    ⟨fun q => orderedTorusChart q, orderedTorusChart.continuousOn.domRestrict⟩
  have hchartRaw : MapsTo rchart Av
      ({orderedTorusChart torusSamplePoint}ᶜ : Set NorthEquatorPlaneZ) := by
    intro q hq he
    apply hq
    apply Subtype.ext
    exact orderedTorusChart.injOn q.property sample_mem_orderedTorusChart_source he
  have hchartZero : MapsTo rchart Av B := by
    intro q hq he
    apply hq
    apply Subtype.ext
    exact orderedTorusChart.injOn q.property sample_mem_orderedTorusChart_source
      (he.trans orderedTorusChart_sample.symm)
  let Fplus : C(U, NorthEquatorPlaneZ) := rchart.comp g
  have hplus : MapsTo Fplus A B := hchartZero.comp hg
  have hFplus (q : U) : Fplus q = (q.val.1 - S 0) • northEquatorVectorZ 0 +
      (q.val.2 - V rstar) • northEquatorVectorZ 1 := by
    change orderedTorusChart (Tback (FQ q)) = _
    rw [hTQ q, orderedChart_quotient (Lq q) (hLq q)]
    have hx : (Lq q).1 - 3 / 4 = q.val.1 - S 0 := by dsimp only [Lq]; ring
    have hy : (Lq q).2 - 1 / 4 = q.val.2 - V rstar := by dsimp only [Lq]; ring
    rw [hx, hy]
  refine ⟨Fplus, hFplus, hplus, ?_⟩
  let iV : C(Vchart, Torus) := singularSubspaceInclusion Vchart
  have hiV : MapsTo iV Av SamplePuncture :=
    neighborhoodPointComplement_mapsTo torusSamplePoint Vchart sample_mem_orderedTorusChart_source
  let Jv := integralLocalHomologyNeighborhoodIso 2 torusSamplePoint Vchart
    orderedTorusChart.open_source sample_mem_orderedTorusChart_source
  have hJv : Jv.hom.hom = integralRelativeHomologyMap 2 iV hiV :=
    integralLocalHomologyNeighborhoodIso_hom 2 torusSamplePoint Vchart
      orderedTorusChart.open_source sample_mem_orderedTorusChart_source
  let Raw := integralLocalHomologyOpenPartialHomeomorphIso 2 orderedTorusChart
    torusSamplePoint sample_mem_orderedTorusChart_source
  let Cast := eqToIso (congrArg (fun y : NorthEquatorPlaneZ => integralLocalHomology 2 y)
    orderedTorusChart_sample)
  have hraw : Raw.hom.hom.comp Jv.hom.hom = integralRelativeHomologyMap 2 rchart hchartRaw := by
    have h := integralLocalHomologyOpenPartialHomeomorphIso_comp_neighborhood 2
      orderedTorusChart torusSamplePoint Vchart orderedTorusChart.open_source
      sample_mem_orderedTorusChart_source (Subset.refl Vchart)
    change Raw.hom.hom.comp Jv.hom.hom = integralRelativeHomologyMap 2 rchart hchartRaw at h
    exact h
  have hchart : orderedTorusLocalH2Iso.hom.hom.comp Jv.hom.hom =
      integralRelativeHomologyMap 2 rchart hchartZero := by
    change (Cast.hom.hom.comp Raw.hom.hom).comp Jv.hom.hom = _
    rw [LinearMap.comp_assoc, hraw]
    exact pointCastMap Av (orderedTorusChart torusSamplePoint) orderedTorusChart_sample
      rchart hchartRaw hchartZero
  have hmapSquare : (integralRelativeHomologyMap 2 iV hiV).comp
      (integralRelativeHomologyMap 2 g hg) =
      (integralRelativeHomologyMap 2 Tback hTpair).comp M.toLinearMap := by
    calc
      _ = integralRelativeHomologyMap 2 (iV.comp g) (hiV.comp hg) :=
        (integralRelativeHomologyMap_comp 2 g iV hg hiV).symm
      _ = integralRelativeHomologyMap 2 (Tback.comp FQ) (hTpair.comp hQ) := by rfl
      _ = (integralRelativeHomologyMap 2 Tback hTpair).comp
          (integralRelativeHomologyMap 2 FQ hQ) :=
        integralRelativeHomologyMap_comp 2 FQ Tback hQ hTpair
      _ = (integralRelativeHomologyMap 2 Tback hTpair).comp M.toLinearMap := by rw [hM]
  have hforward : integralRelativeHomologyMap 2 Fplus hplus =
      orderedTorusLocalH2Iso.hom.hom.comp
        ((integralRelativeHomologyMap 2 Tback hTpair).comp M.toLinearMap) := by
    calc
      _ = (integralRelativeHomologyMap 2 rchart hchartZero).comp
          (integralRelativeHomologyMap 2 g hg) := integralRelativeHomologyMap_comp 2 g rchart hg hchartZero
      _ = (orderedTorusLocalH2Iso.hom.hom.comp Jv.hom.hom).comp
          (integralRelativeHomologyMap 2 g hg) := by rw [hchart]
      _ = orderedTorusLocalH2Iso.hom.hom.comp
          ((integralRelativeHomologyMap 2 iV hiV).comp (integralRelativeHomologyMap 2 g hg)) := by rw [hJv] <;> rfl
      _ = orderedTorusLocalH2Iso.hom.hom.comp
          ((integralRelativeHomologyMap 2 Tback hTpair).comp M.toLinearMap) := by rw [hmapSquare]
  let zT := integralAbsoluteToRelative 2 Tpuncture torus2ClassZ
  have hTclass : integralSingularHomologyMap 2 Tback torus2ClassZ = torus2ClassZ := by
    change ((HnFunctorZ 2).map (TopCat.ofHom Tback)).hom torus2ClassZ = torus2ClassZ
    exact torus2ClassZ_translation (3 / 4 - S 0) (1 / 4 - V rstar)
  have htranslated : integralRelativeHomologyMap 2 Tback hTpair zT =
      integralAbsoluteToRelative 2 SamplePuncture torus2ClassZ := by
    have hnat := LinearMap.congr_fun (integralAbsoluteToRelative_natural 2 Tback hTpair) torus2ClassZ
    change integralAbsoluteToRelative 2 SamplePuncture
        (integralSingularHomologyMap 2 Tback torus2ClassZ) =
      integralRelativeHomologyMap 2 Tback hTpair zT at hnat
    rw [hTclass] at hnat
    exact hnat.symm
  have hMx : M.toLinearMap (M.symm zT) = zT := M.apply_symm_apply zT
  calc
    integralRelativeHomologyMap 2 Fplus hplus (M.symm zT) =
        orderedTorusLocalH2Iso.hom.hom
          (integralRelativeHomologyMap 2 Tback hTpair (M.toLinearMap (M.symm zT))) :=
      LinearMap.congr_fun hforward (M.symm zT)
    _ = orderedTorusLocalH2Iso.hom.hom (integralRelativeHomologyMap 2 Tback hTpair zT) := by rw [hMx]
    _ = orderedTorusLocalH2Iso.hom.hom
        (integralAbsoluteToRelative 2 SamplePuncture torus2ClassZ) := congrArg orderedTorusLocalH2Iso.hom.hom htranslated
    _ = northPlanePositiveLocalZ := torus2ClassZ_relative_to_positiveLocal

end KnotHolonomy.ProofExecution20261018.Task0302.ActualTenSourceCalibration

#check KnotHolonomy.ProofExecution20261018.Task0302.ActualTenSourceCalibration.exists_actual_positive_source_calibration
#print axioms KnotHolonomy.ProofExecution20261018.Task0302.ActualTenSourceCalibration.exists_actual_positive_source_calibration
#print KnotHolonomy.ProofExecution20261018.Task0302.ActualTenSourceCalibration.exists_actual_positive_source_calibration
