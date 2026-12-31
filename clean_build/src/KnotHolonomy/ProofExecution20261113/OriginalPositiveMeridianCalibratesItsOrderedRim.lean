import KnotHolonomy.ProofExecution20261113.OriginalGaussFillingHasItsActualGlobalIntersectionDegree
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.LocalDerivativeComparison
import KnotHolonomy.ProofExecution20261113.OriginalBasedMeridianGaussNegativePhysicalRay
import KnotHolonomy.ContractRevision20261024.SourceGaussHomotopy
import KnotHolonomy.Dots.Development.SphereIntegration.RotatedOrientation

noncomputable section
open Set Function Topology ContinuousMap DifferentialGeometry.Topology
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofExecution20261113.OriginalGaussFillingHasItsActualGlobalIntersectionDegree
open scoped Topology unitInterval
open Set Function Topology ContinuousMap
open KnotHolonomy.Family KnotHolonomy.Unknotting KnotHolonomy.Geometry
open KnotHolonomy.Family.DoubleTwistComplementInfinity
open KnotHolonomy.ContractRevision20261024.SourceGaussHomotopy
open KnotHolonomy.Family.SmoothTwistBox (Space)
open KnotHolonomy.Family.DoubleTwistLayout (period)
open KnotHolonomy.Family.DoubleTwistComplementCover (cutClock coverBasePoint)
open KnotHolonomy.Family.DoubleTwistCutMeridians (planeSpatialMap planeSpatialMap_base positiveRepresentative)
open KnotHolonomy.Family.KnotExteriorPeripheralLoops (complementMeridian)
open KnotHolonomy.Topology.FourPuncturedPlane (meridianLoop)
open KnotHolonomy.Handoff20261011
open TargetLinkingGaussMap IntegralSingularLoopClass IntegralTorusGaussCycle
open IntegralHurewiczSphereSigns IntegralHurewiczSphereEquator
open DifferentialGeometry.Topology
open KnotHolonomy.ProofContracts20261013.Classical (gaussCoordinate)
open KnotHolonomy.Dots.Development.SphereIntegration hiding E4
open KnotHolonomy.ProofExecution20261113.OriginalOutgoingGaussCoordinateAddsOnItsActualComplement
open KnotHolonomy.ProofExecution20261113.OriginalOutgoingGaussCoordinateDescendsToItsActualBasedGroup
open KnotHolonomy.ProofExecution20261113.OriginalBasedMeridianGaussNegativePhysicalRay
open Set Function Filter Topology ContinuousMap
open KnotHolonomy.Family.KnotBoundaryTorus
open KnotHolonomy.Unknotting
open KnotHolonomy.Handoff20261011.TargetLinkingGaussMap hiding E3
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 7000000

namespace KnotHolonomy.ProofExecution20261113.OriginalPositiveMeridianCalibratesItsOrderedRim


private abbrev P := ProductDiskSpace
private abbrev b₂ := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
private abbrev b₄ := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
private def orderedChart : E4 ≃L[ℝ] P :=
  ((b₄.equiv (b₂.prod b₂) (finSumFinEquiv (m := 2) (n := 2)).symm)).toContinuousLinearEquiv

private def centerAt (p : P) : C(P,E4) :=
  ⟨fun x => orderedChart.symm (x - p), orderedChart.symm.continuous.comp (continuous_id.sub continuous_const)⟩

private theorem centered_pair (p : P) :
    MapsTo (centerAt p) ({p}ᶜ : Set P) puncturedE4 := by
  intro x hx h
  change orderedChart.symm (x - p) = 0 at h
  have hx' := orderedChart.symm.injective (h.trans orderedChart.symm.map_zero.symm)
  exact hx (mem_singleton_iff.mpr (sub_eq_zero.mp hx'))

private theorem source_in_centered_chart (p : P) (hp : p ∈ Metric.closedBall (0 : P) 1) :
    ∀ h : MapsTo (centerAt p) ProductDiskExterior puncturedE4,
      integralRelativeHomologyMap 4 (centerAt p) h orderedProductClass = targetGenerator := by
  intro h
  let T : C(P,P) :=
    ⟨Homeomorph.addRight ((0 : P) - p), (Homeomorph.addRight ((0 : P) - p)).continuous⟩
  let C : C(P,E4) := ⟨orderedChart.symm,orderedChart.symm.continuous⟩
  have hTval (x : P) : T x = x - p := by
    change x + (0 - p) = x - p
    abel
  have hT : MapsTo T ({p}ᶜ : Set P) ({0}ᶜ : Set P) := by
    intro x hx hz
    exact hx (mem_singleton_iff.mpr (sub_eq_zero.mp ((hTval x).symm.trans hz)))
  have hC : MapsTo C ({0}ᶜ : Set P) puncturedE4 := by
    intro x hx hz
    change orderedChart.symm x = 0 at hz
    exact hx (mem_singleton_iff.mpr (orderedChart.symm.injective (hz.trans orderedChart.symm.map_zero.symm)))
  have hCinv : MapsTo orderedChart.toHomeomorph puncturedE4 ({0}ᶜ : Set P) := by
    intro x hx hz
    change orderedChart x = 0 at hz
    exact hx (mem_singleton_iff.mpr (orderedChart.injective (hz.trans orderedChart.map_zero.symm)))
  have hsub : MapsTo (ContinuousMap.id P) ProductDiskExterior ({p}ᶜ : Set P) := by
    intro x hx hx'
    have he : x = p := hx'
    exact hx (he.symm ▸ hp)
  have hsub0 : MapsTo (ContinuousMap.id P) ProductDiskExterior ({0}ᶜ : Set P) := by
    intro x hx hx'
    have he : x = 0 := hx'
    exact hx (he.symm ▸ Metric.mem_closedBall_self zero_le_one)
  let e := integralClosedBallLocalHomologyIso 4 (0 : P) 1 zero_le_one
  let c := integralRelativeHomologyHomeomorphIso 4 orderedChart.symm.toHomeomorph
    ({0}ᶜ : Set P) puncturedE4 hC hCinv
  have h0 : integralRelativeHomologyMap 4 (ContinuousMap.id P) hsub0 orderedProductClass =
      c.inv.hom targetGenerator := by
    change integralRelativeHomologyMap 4 (ContinuousMap.id P) hsub0
      (e.inv.hom (c.inv.hom targetGenerator)) = _
    rw [← integralClosedBallLocalHomologyIso_hom 4 (0 : P) 1 zero_le_one]
    exact LinearMap.congr_fun (congrArg (fun z => z.hom) e.inv_hom_id) _
  have hshift : integralRelativeHomologyMap 4 T hT
      (integralRelativeHomologyMap 4 (ContinuousMap.id P) hsub orderedProductClass) =
      integralRelativeHomologyMap 4 (ContinuousMap.id P) hsub0 orderedProductClass :=
    LinearMap.congr_fun (integralRelativeHomologyMap_closedBall_translation 4 (0 : P) 1 p hp) _
  have heq : (C.comp T).comp (ContinuousMap.id P) = centerAt p := by
    apply ContinuousMap.ext
    intro x
    change orderedChart.symm (T x) = orderedChart.symm (x - p)
    rw [hTval]
  calc
    _ = integralRelativeHomologyMap 4 C hC (integralRelativeHomologyMap 4 T hT
          (integralRelativeHomologyMap 4 (ContinuousMap.id P) hsub orderedProductClass)) := by
      rw [← LinearMap.comp_apply, ← integralRelativeHomologyMap_comp,
        ← LinearMap.comp_apply, ← integralRelativeHomologyMap_comp]
      have hd (g₁ g₂ : C(P,E4)) (hg₁ : MapsTo g₁ ProductDiskExterior puncturedE4)
          (hg₂ : MapsTo g₂ ProductDiskExterior puncturedE4) (hh : g₁ = g₂) :
          integralRelativeHomologyMap 4 g₁ hg₁ = integralRelativeHomologyMap 4 g₂ hg₂ := by
        cases hh
        rfl
      rw [hd _ _ _ h heq]
    _ = targetGenerator := by
      rw [hshift,h0]
      exact LinearMap.congr_fun (congrArg (fun z => z.hom) c.inv_hom_id) _

private theorem derivative_respects_literal_generator (A : E4 ≃L[ℝ] E4)
    (hdet : 0 < LinearMap.det A.toLinearMap) :
    ∀ h : MapsTo A puncturedE4 puncturedE4,
      integralRelativeHomologyMap 4 (⟨A,A.continuous⟩ : C(E4,E4)) h = LinearMap.id := by
  intro h
  have hs (n : ℕ) (hn : Module.finrank ℝ E4 = n) :
      integralRelativeHomologyMap n (⟨A,A.continuous⟩ : C(E4,E4)) h =
        (SignType.sign (LinearMap.det A.toLinearMap) : ℤ) • LinearMap.id := by
    subst n
    exact integralRelativeHomologyMap_linearEquiv_eq_det_sign A
  rw [hs 4 (by simp [E4, KnotHolonomy.Unknotting.SphereChart.E4])]
  simp [SignType.sign, hdet]

private theorem actual_unique_zero_reads_class (F : C(P,E4)) (p : P)
    (hp : p ∈ Metric.closedBall (0 : P) 1)
    (hzero : ∀ x : P, F x = 0 ↔ x = p)
    (A : E4 ≃L[ℝ] E4)
    (hA : HasFDerivAt (fun x : E4 => F (p + orderedChart x)) (A : E4 →L[ℝ] E4) 0)
    (hdet : 0 < LinearMap.det A.toLinearMap)
    (hF : MapsTo F ProductDiskExterior puncturedE4) :
    integralRelativeHomologyMap 4 F hF orderedProductClass = targetGenerator := by
  let G : C(E4,E4) := ⟨fun x => F (p + orderedChart x),
    F.continuous.comp (continuous_const.add orderedChart.continuous)⟩
  have hG0 : G 0 = 0 := (hzero _).2 (by simp)
  have hG : MapsTo G puncturedE4 puncturedE4 := by
    intro x hx hz
    have hh : p + orderedChart x = p := (hzero _).1 hz
    have hx' : orderedChart x = 0 := by simpa using hh
    exact hx (mem_singleton_iff.mpr (orderedChart.injective (hx'.trans orderedChart.map_zero.symm)))
  have hchart : MapsTo (centerAt p) ProductDiskExterior puncturedE4 :=
    fun x hx => centered_pair p (fun he => hx ((mem_singleton_iff.mp he).symm ▸ hp))
  have hc : G.comp (centerAt p) = F := by
    apply ContinuousMap.ext
    intro x
    change F (p + orderedChart (orderedChart.symm (x - p))) = F x
    rw [orderedChart.apply_symm_apply]
    congr 1
    abel
  have hlin : MapsTo A puncturedE4 puncturedE4 := by
    intro x hx hz
    exact hx (mem_singleton_iff.mpr (A.injective (hz.trans A.map_zero.symm)))
  have he : integralRelativeHomologyMap 4 G hG =
      integralRelativeHomologyMap 4 (⟨A,A.continuous⟩ : C(E4,E4)) hlin :=
    integralRelativeHomologyMap_eq_derivative G A hG0 hA hG 4
  calc
    _ = integralRelativeHomologyMap 4 G hG
        (integralRelativeHomologyMap 4 (centerAt p) hchart orderedProductClass) := by
      rw [← LinearMap.comp_apply, ← integralRelativeHomologyMap_comp]
      have hd (g₁ g₂ : C(P,E4)) (hg₁ : MapsTo g₁ ProductDiskExterior puncturedE4)
          (hg₂ : MapsTo g₂ ProductDiskExterior puncturedE4) (hh : g₁ = g₂) :
          integralRelativeHomologyMap 4 g₁ hg₁ = integralRelativeHomologyMap 4 g₂ hg₂ := by
        cases hh
        rfl
      rw [hd _ _ _ hF hc]
    _ = targetGenerator := by
      rw [source_in_centered_chart p hp,he,derivative_respects_literal_generator A hdet hlin]
      rfl

/-- An actual single interior preimage, with the derivative measured in the literal first-disk
then second-disk chart, calibrates the exact ordered product class, even if the map is only
continuous outside the germ. The entire outward translation avoids the same exterior. -/
private theorem translated_positive_local_preimage_orients_exact_product_class
    (F : C(ProductDiskSpace,E4)) (w : E4) (p : ProductDiskSpace)
    (hp : p ∈ Metric.closedBall (0 : ProductDiskSpace) 1)
    (hzero : ∀ x : ProductDiskSpace, F x = w ↔ x = p)
    (havoid : ∀ (u : unitInterval) (x : ProductDiskExterior), F x ≠ (u : ℝ) • w)
    (A : E4 ≃L[ℝ] E4)
    (hA : HasFDerivAt (fun x : E4 => F (p + orderedChart x) - w) (A : E4 →L[ℝ] E4) 0)
    (hdet : 0 < LinearMap.det A.toLinearMap)
    (hF : MapsTo F ProductDiskExterior puncturedE4) :
    integralRelativeHomologyMap 4 F hF orderedProductClass = targetGenerator := by
  let G : C(P,E4) := F - ContinuousMap.const P w
  have hG0 (x : P) : G x = 0 ↔ x = p := sub_eq_zero.trans (hzero x)
  have hG : MapsTo G ProductDiskExterior puncturedE4 := by
    intro x hx hz
    exact hx (((hG0 _).mp hz).symm ▸ hp)
  let H : (singularPairRestriction F hF).Homotopy (singularPairRestriction G hG) :=
    { 
      toContinuousMap := ⟨fun q => ⟨F q.2 - (q.1 : ℝ) • w,
      fun hz => havoid q.1 q.2 (sub_eq_zero.mp hz)⟩,
      ((F.continuous.comp (continuous_subtype_val.comp continuous_snd)).sub
        ((continuous_subtype_val.comp continuous_fst).smul continuous_const)).subtype_mk _⟩
      map_zero_left x := Subtype.ext (by
        change F x - (0 : ℝ) • w = F x
        simp)
      map_one_left x := Subtype.ext (by
        change F x - (1 : ℝ) • w = F x - w
        rw [one_smul]) }
  let _ := integralSingularHomology_subsingleton_of_contractible (3 + 1) (by decide) E4
  have hs := integralRelativeHomologyMap_eq_of_restriction_homotopic 3 F G
    ProductDiskExterior puncturedE4 hF hG ⟨H⟩
  rw [hs]
  exact actual_unique_zero_reads_class G p hp hG0 A hA hdet hG

end KnotHolonomy.ProofExecution20261113.OriginalPositiveMeridianCalibratesItsOrderedRim


noncomputable section
open Set Function Topology ContinuousMap
open KnotHolonomy.Family KnotHolonomy.Unknotting KnotHolonomy.Geometry
open KnotHolonomy.Family.DoubleTwistComplementInfinity
open KnotHolonomy.ContractRevision20261024.SourceGaussHomotopy
open KnotHolonomy.Family.SmoothTwistBox (Space)
open KnotHolonomy.Family.DoubleTwistLayout (period)
open KnotHolonomy.Family.DoubleTwistComplementCover (cutClock coverBasePoint)
open KnotHolonomy.Family.DoubleTwistCutMeridians (planeSpatialMap planeSpatialMap_base positiveRepresentative)
open KnotHolonomy.Family.KnotExteriorPeripheralLoops (complementMeridian)
open KnotHolonomy.Topology.FourPuncturedPlane (meridianLoop)
open KnotHolonomy.Handoff20261011
open TargetLinkingGaussMap IntegralSingularLoopClass IntegralTorusGaussCycle
open IntegralHurewiczSphereSigns IntegralHurewiczSphereEquator
open DifferentialGeometry.Topology
open KnotHolonomy.ProofContracts20261013.Classical (gaussCoordinate)
open KnotHolonomy.Dots.Development.SphereIntegration hiding E4
open KnotHolonomy.ProofExecution20261113.OriginalOutgoingGaussCoordinateAddsOnItsActualComplement
open KnotHolonomy.ProofExecution20261113.OriginalOutgoingGaussCoordinateDescendsToItsActualBasedGroup
open KnotHolonomy.ProofExecution20261113.OriginalBasedMeridianGaussNegativePhysicalRay
open scoped Topology unitInterval
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 7000000

namespace KnotHolonomy.ProofExecution20261113.OriginalPositiveMeridianCalibratesItsOrderedRim

private abbrev ExactTorus := Circle × Circle
private abbrev Ec := TargetLinkingGaussMap.E3
private abbrev O := OrientedSphereChart.euclideanCoordinateCorrection
private abbrev sig : ℤ := SignType.sign (LinearMap.det O.toContinuousLinearEquiv.toLinearMap)
private abbrev EClock : Torus ≃ₜ ExactTorus :=
  let h := AddCircle.homeomorphCircle (T := 1) one_ne_zero
  h.prodCongr h
private abbrev c : C(Torus,ExactTorus) := ⟨EClock,EClock.continuous⟩
private abbrev physicalMeridian (m : ℕ) :=
  ((meridianLoop 0).map (planeSpatialMap m).continuous).cast
    (planeSpatialMap_base m).symm (planeSpatialMap_base m).symm
private abbrev uvRoot (m : ℕ) : Torus :=
  ((((cutClock m 0 / period m : ℝ)) : LoopCircle), (((11/16 : ℝ)) : LoopCircle))
private abbrev actualPositiveMeridianRay : Ec :=
  SphereChart.euclideanCoordinates (![0,0,1] : Space)

private def Γmeridian (m : ℕ) : C(ExactTorus, Sphere2) :=
  (sphereAntipodal (E := Ec)).comp ((unitSphereMap O.symm).comp
    ((orderedGauss m (physicalMeridian m)).comp ⟨EClock.symm,EClock.symm.continuous⟩))

private theorem same_clock_north_difference (m : ℕ) (q : Torus) :
    (Γmeridian m (EClock q) : Ec) = -(O.symm (orderedGauss m (physicalMeridian m) q : Ec)) := by
  change -(O.symm (orderedGauss m (physicalMeridian m) (EClock.symm (EClock q)) : Ec)) = _
  rw [Homeomorph.symm_apply_apply]

private theorem comparison_recovers_original_map (m : ℕ) :
    (sphereAntipodal (E := Ec)).comp ((unitSphereMap O).comp ((Γmeridian m).comp c)) =
      orderedGauss m (physicalMeridian m) := by
  apply ContinuousMap.ext
  intro q
  apply Subtype.ext
  change -(O (Γmeridian m (EClock q) : Ec)) = _
  rw [same_clock_north_difference,map_neg,LinearIsometryEquiv.apply_symm_apply,neg_neg]

private theorem character_of_original_meridian_reads_north (m : ℕ) :
    ((actualComplementGaussCharacter m) (complementMeridian (positiveRepresentative m))).toAdd =
      -sig * sphere2EquatorCoordinatesZ
        (integralSingularHomologyMap 2 (Γmeridian m) (integralSingularHomologyMap 2 c torus2ClassZ)) := by
  have hm := (original_based_meridian_negative_ray_unique m).2.2.2
  rw [hm]
  change gaussCoordinate (orderedGauss m (physicalMeridian m)) = _
  rw [← comparison_recovers_original_map m, gaussCoordinate_postcompose_antipodal]
  unfold gaussCoordinate
  change -sphere2EquatorCoordinatesZ
    (integralSingularHomologyMap 2 ((unitSphereMap O).comp ((Γmeridian m).comp c)) torus2ClassZ) = _
  rw [integralSingularHomologyMap_comp, LinearMap.comp_apply, integralSingularHomologyMap_comp,
    LinearMap.comp_apply]
  have h := unitSphereMap_homology_sign 2 (by decide) (by simp) O
    (integralSingularHomologyMap 2 (Γmeridian m) (integralSingularHomologyMap 2 c torus2ClassZ))
  change integralSingularHomologyMap 2 (unitSphereMap O)
    (integralSingularHomologyMap 2 (Γmeridian m) (integralSingularHomologyMap 2 c torus2ClassZ)) =
      sig • (integralSingularHomologyMap 2 (Γmeridian m) (integralSingularHomologyMap 2 c torus2ClassZ)) at h
  rw [h, map_zsmul, Int.zsmul_eq_mul, neg_mul]

/-- The actual positive meridian in the original K-first and meridian-second
positive clocks. Undo the stored coordinate correction and reverse the
difference exactly once, to get the same north K−P target coordinates as
for the physical disk push-off. Keep the actual unique ray and the exact
based-character comparison, rather than choosing a primitive sign. -/
private theorem original_meridian_north_map_has_its_exact_positive_ray (m : ℕ) :
    let γ := ((meridianLoop 0).map (planeSpatialMap m).continuous).cast
      (planeSpatialMap_base m).symm (planeSpatialMap_base m).symm
    let h := AddCircle.homeomorphCircle (T := 1) one_ne_zero
    let C := h.prodCongr h
    let r : Torus := ((((cutClock m 0 / period m : ℝ)) : LoopCircle),
      (((11/16 : ℝ)) : LoopCircle))
    let v : Ec := SphereChart.euclideanCoordinates (![0,0,1] : Space)
    ∃ Γ : C(ExactTorus,Sphere2),
      (∀ q : Torus, (Γ (C q) : Ec) = -(O.symm (orderedGauss m γ q : Ec))) ∧
      (∀ q : ExactTorus, ((Γ q : Ec) = ‖v‖⁻¹ • v) ↔ q = C r) ∧
      (∀ s t : unitInterval, |period m * (s : ℝ) - cutClock m 0| < 1/2 →
        (1/2 : ℝ) < (t : ℝ) → (t : ℝ) ≤ 3/4 →
        let w : Space := ![cutClock m 0 - period m * (s : ℝ),
          (1/4) * Real.cos (2 * Real.pi * (4 * (t : ℝ) - 2)),
          (1/4) * Real.sin (2 * Real.pi * (4 * (t : ℝ) - 2))]
        let W := SphereChart.euclideanCoordinates (-w)
        (Γ (C (((s : ℝ) : LoopCircle), ((t : ℝ) : LoopCircle))) : Ec) =
          ‖W‖⁻¹ • W) ∧
      ((actualComplementGaussCharacter m) (complementMeridian (positiveRepresentative m))).toAdd =
        -sig * sphere2EquatorCoordinatesZ (integralSingularHomologyMap 2 Γ
          (integralSingularHomologyMap 2 ⟨C,C.continuous⟩ torus2ClassZ)) := by
  intro γ h C r v
  obtain ⟨_,hRay,hFormula,_⟩ := original_based_meridian_negative_ray_unique m
  have transform (w : Space) :
      -(O.symm (‖versionCoordinates .positive w‖⁻¹ • versionCoordinates .positive w)) =
        ‖SphereChart.euclideanCoordinates (-w)‖⁻¹ • SphereChart.euclideanCoordinates (-w) := by
    change -(O.symm (‖OrientedSphereChart.targetCoordinates w‖⁻¹ •
      OrientedSphereChart.targetCoordinates w)) = _
    rw [OrientedSphereChart.targetCoordinates_eq_isometry, LinearIsometryEquiv.norm_map,
      map_smul, LinearIsometryEquiv.symm_apply_apply, map_neg, norm_neg, smul_neg]
  have hAxis : -(![0,0,-1] : Space) = (![0,0,1] : Space) := by
    funext i
    fin_cases i <;> norm_num
  refine ⟨Γmeridian m,same_clock_north_difference m,?_,?_,character_of_original_meridian_reads_north m⟩
  · intro q
    obtain ⟨p,rfl⟩ := C.surjective q
    rw [show C = EClock by rfl,same_clock_north_difference]
    have hcomp := transform (![0,0,-1] : Space)
    rw [hAxis] at hcomp
    rw [show v = actualPositiveMeridianRay by rfl, ← hcomp]
    change (-(O.symm (orderedGauss m γ p : Ec)) =
      -(O.symm (‖versionCoordinates .positive (![0,0,-1] : Space)‖⁻¹ •
          versionCoordinates .positive (![0,0,-1] : Space)))) ↔ EClock p = EClock r
    rw [neg_inj, O.symm.injective.eq_iff,EClock.injective.eq_iff]
    exact hRay p
  · intro s t hs ht₁ ht₂ w W
    change (Γmeridian m (EClock _ ) : Ec) = _
    rw [same_clock_north_difference,hFormula s t hs ht₁ ht₂]
    exact transform w

end KnotHolonomy.ProofExecution20261113.OriginalPositiveMeridianCalibratesItsOrderedRim


noncomputable section
open Set Function Filter Topology ContinuousMap
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Family.KnotBoundaryTorus
open KnotHolonomy.Unknotting
open KnotHolonomy.Handoff20261011.TargetLinkingGaussMap hiding E3
open KnotHolonomy.ProofExecution20261113.OriginalGaussFillingHasItsActualGlobalIntersectionDegree
open scoped Topology unitInterval
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 7000000

namespace KnotHolonomy.ProofExecution20261113.OriginalPositiveMeridianCalibratesItsOrderedRim

private abbrev radSphere := Metric.sphere (0 : Ec) 1

private noncomputable def polarPhase (x : E2) : Circle :=
  if h : x = 0 then 1 else
    ⟨Complex.orthonormalBasisOneI.repr.symm (‖x‖⁻¹ • x), by
      change Complex.orthonormalBasisOneI.repr.symm (‖x‖⁻¹ • x) ∈ Metric.sphere (0 : ℂ) 1
      rw [mem_sphere_zero_iff_norm,LinearIsometryEquiv.norm_map,norm_smul,Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]⟩

private theorem polarPhase_read {x : E2} (h : x ≠ 0) :
    circlePoint (polarPhase x) = ‖x‖⁻¹ • x := by
  rw [polarPhase,dite_eq_right h]
  exact Complex.orthonormalBasisOneI.repr.apply_symm_apply _

private theorem polarPhase_at_pos (r : ℝ) (hr : 0 < r) (z : Circle) :
    polarPhase (r • circlePoint z) = z := by
  have hn : ‖r • circlePoint z‖ = r := by rw [norm_smul,Real.norm_of_nonneg hr.le,circlePoint_norm,mul_one]
  have h0 : r • circlePoint z ≠ 0 := by
    intro h
    have hh := hn
    rw [h,norm_zero] at hh
    exact hr.ne' hh.symm
  apply circleCoordinates_injective
  change circlePoint (polarPhase (r • circlePoint z)) = circlePoint z
  rw [polarPhase_read h0, hn, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]

private theorem phase_contAt {x : E2} (h : x ≠ 0) :
    ContinuousAt polarPhase x := by
  apply tendsto_subtype_rng.mpr
  have hv : ContinuousAt (fun y : E2 => Complex.orthonormalBasisOneI.repr.symm
      (‖y‖⁻¹ • y)) x :=
    Complex.orthonormalBasisOneI.repr.symm.continuous.continuousAt.comp
      ((continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.mpr h)).smul continuousAt_id)
  apply hv.congr_of_eventuallyEq
  filter_upwards [IsOpen.mem_nhds isOpen_compl_singleton (show x ∈ ({0}ᶜ : Set E2) from h)] with y hy
  rw [polarPhase,dite_eq_right (show y ≠ 0 from hy)]

private def hor (Γ : C(ExactTorus,radSphere)) (y : P) : Ec :=
  (4 * min ‖y.1‖ ‖y.2‖) • (Γ (polarPhase y.1,polarPhase y.2) : Ec)

private theorem hor_norm (Γ : C(ExactTorus,radSphere)) (y : P) :
    ‖hor Γ y‖ = 4 * min ‖y.1‖ ‖y.2‖ := by
  unfold hor
  rw [norm_smul,Real.norm_of_nonneg (mul_nonneg (by norm_num) (le_min (norm_nonneg _) (norm_nonneg _))),
    mem_sphere_zero_iff_norm.mp (Γ _).property,mul_one]

private theorem hor_continuous (Γ : C(ExactTorus,radSphere)) : Continuous (hor Γ) := by
  rw [continuous_iff_continuousAt]
  intro y
  have hscale : Continuous (fun x : P => 4 * min ‖x.1‖ ‖x.2‖) :=
    continuous_const.mul (continuous_fst.norm.min continuous_snd.norm)
  by_cases h : y.1 ≠ 0 ∧ y.2 ≠ 0
  · exact hscale.continuousAt.smul
      ((continuous_subtype_val.comp Γ.continuous).continuousAt.comp
        (((phase_contAt h.1).comp continuous_fst.continuousAt).prodMk
          ((phase_contAt h.2).comp continuous_snd.continuousAt)))
  · have hm : min ‖y.1‖ ‖y.2‖ = 0 := by
      by_cases h1 : y.1 = 0
      · rw [h1,norm_zero,min_eq_left (norm_nonneg _)]
      have h2 : y.2 = 0 := not_ne_iff.mp (fun hh => h ⟨h1,hh⟩)
      rw [h2,norm_zero,min_eq_right (norm_nonneg _)]
    have hz : hor Γ y = 0 := by simp [hor,hm]
    unfold ContinuousAt
    rw [hz, tendsto_iff_dist_tendsto_zero]
    have ht : Tendsto (fun x : P => 4 * min ‖x.1‖ ‖x.2‖) (𝓝 y) (𝓝 0) := by
      have hh : Tendsto (fun x : P => 4 * min ‖x.1‖ ‖x.2‖) (𝓝 y) (𝓝 (4 * min ‖y.1‖ ‖y.2‖)) :=
        hscale.continuousAt
      rwa [hm,mul_zero] at hh
    simpa only [dist_zero_right,hor_norm] using ht

private def coneAxis (Γ : C(ExactTorus,radSphere)) : C(P,ℝ × Ec) :=
  ⟨fun y => (4 * (‖y.2‖ - ‖y.1‖),hor Γ y),
    (continuous_const.mul (continuous_snd.norm.sub continuous_fst.norm)).prodMk (hor_continuous Γ)⟩

private theorem axis_at_polar (Γ : C(ExactTorus,radSphere)) (r s : ℝ)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (z v : Circle) :
    coneAxis Γ (r • circlePoint z,s • circlePoint v) =
      (4 * (s-r),(4 * min r s) • (Γ (z,v) : Ec)) := by
  have hn₁ : ‖r • circlePoint z‖ = r := by rw [norm_smul,Real.norm_of_nonneg hr,circlePoint_norm,mul_one]
  have hn₂ : ‖s • circlePoint v‖ = s := by rw [norm_smul,Real.norm_of_nonneg hs,circlePoint_norm,mul_one]
  change (4 * (‖s • circlePoint v‖ - ‖r • circlePoint z‖),
    (4 * min ‖r • circlePoint z‖ ‖s • circlePoint v‖) •
      (Γ (polarPhase (r • circlePoint z),polarPhase (s • circlePoint v)) : Ec)) = _
  rw [hn₁,hn₂]
  rcases eq_or_lt_of_le hr with h | h
  · rw [← h,min_eq_left hs]
    simp
  rcases eq_or_lt_of_le hs with h' | h'
  · rw [← h',min_eq_right hr]
    simp
  rw [polarPhase_at_pos r h,polarPhase_at_pos s h']

private theorem polar_full (x : E2) : ∃ z : Circle, ‖x‖ • circlePoint z = x := by
  by_cases hx : x = 0
  · exact ⟨1,by simp [hx]⟩
  exact ⟨polarPhase x,by rw [polarPhase_read hx,smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx),one_smul]⟩

/-- The literal B4415 axis coefficients, homogeneously extended from the
original ordered max-norm rim. At this ray their exact unique product preimage
has radii λ/2 and λ/4; the positive phase of the first and second disk is unchanged.
In particular the ray condition reduces to the original physical ray, not a
choice of generator or an abstract reference torus. -/
private theorem exact_ordered_meridian_suspension_reads_the_single_original_ray
    (Γ : C(ExactTorus,radSphere)) (q₀ : ExactTorus)
    (hq₀ : ∀ q : ExactTorus, Γ q = Γ q₀ ↔ q = q₀) :
    ∃ F : C(P,ℝ × Ec),
      (∀ (r s : ℝ), 0 ≤ r → 0 ≤ s → ∀ z v : Circle,
        F (r • circlePoint z,s • circlePoint v) =
          (4 * (s-r),(4 * min r s) • (Γ (z,v) : Ec))) ∧
      (∀ (a : ℝ), 0 ≤ a → ∀ x : P,
        F x = a • ((-1 : ℝ),(Γ q₀ : Ec)) ↔
          x = ((a/2) • circlePoint q₀.1,(a/4) • circlePoint q₀.2)) := by
  refine ⟨coneAxis Γ,axis_at_polar Γ,?_⟩
  intro a ha x
  constructor
  · intro he
    have haxis : 4 * (‖x.2‖ - ‖x.1‖) = -a := by
      have h := congrArg Prod.fst he
      change 4 * (‖x.2‖ - ‖x.1‖) = a * (-1) at h
      linarith
    have hhor : hor Γ x = a • (Γ q₀ : Ec) := congrArg Prod.snd he
    have hmin := congrArg norm hhor
    rw [hor_norm,norm_smul, Real.norm_of_nonneg ha, mem_sphere_zero_iff_norm.mp (Γ q₀).property,mul_one] at hmin
    have hlt : ‖x.2‖ ≤ ‖x.1‖ := by linarith
    rw [min_eq_right hlt] at hmin
    have h1 : ‖x.1‖ = a/2 := by linarith
    have h2 : ‖x.2‖ = a/4 := by linarith
    rcases eq_or_lt_of_le ha with hz | hz
    · have h1z : x.1 = 0 := norm_eq_zero.mp (by linarith)
      have h2z : x.2 = 0 := norm_eq_zero.mp (by linarith)
      exact Prod.ext (by rw [← hz,h1z]; simp) (by rw [← hz,h2z]; simp)
    · have heq : Γ (polarPhase x.1, polarPhase x.2) = Γ q₀ := by
        apply Subtype.ext
        change (4 * min ‖x.1‖ ‖x.2‖) • (Γ (polarPhase x.1, polarPhase x.2) : Ec) =
          a • (Γ q₀ : Ec) at hhor
        rw [min_eq_right hlt,hmin] at hhor
        exact (smul_right_injective Ec hz.ne') hhor
      have hq := (hq₀ _).mp heq
      have hp (y : E2) (hy : 0 < ‖y‖) : ‖y‖ • circlePoint (polarPhase y) = y := by
        rw [polarPhase_read (norm_pos_iff.mp hy),smul_smul,mul_inv_cancel₀ hy.ne',one_smul]
      refine Prod.ext ?_ ?_
      · rw [← h1,← congrArg Prod.fst hq,hp _ (by linarith)]
      · rw [← h2,← congrArg Prod.snd hq,hp _ (by linarith)]
  · rintro rfl
    rw [axis_at_polar Γ _ _ (by linarith : 0 ≤ a/2) (by linarith : 0 ≤ a/4),
      min_eq_right (by linarith : a/4 ≤ a/2)]
    apply Prod.ext
    · change 4 * (a/4-a/2) = a * (-1)
      ring
    · change (4 * (a/4)) • (Γ q₀ : Ec) = a • (Γ q₀ : Ec)
      congr 1
      ring

end KnotHolonomy.ProofExecution20261113.OriginalPositiveMeridianCalibratesItsOrderedRim

namespace KnotHolonomy.ProofExecution20261113.OriginalPositiveMeridianCalibratesItsOrderedRim

private def literalAxis (q : ℝ × Ec) : E4 :=
  WithLp.toLp 2 ![q.1,q.2 0,q.2 1,-q.2 2]

private theorem literalAxis_inj : Function.Injective literalAxis := by
  intro q p h
  have h0 := congrArg (fun x : E4 => x 0) h
  have h1 := congrArg (fun x : E4 => x 1) h
  have h2 := congrArg (fun x : E4 => x 2) h
  have h3 := congrArg (fun x : E4 => x 3) h
  refine Prod.ext h0 ?_
  apply PiLp.ext
  intro i
  fin_cases i
  · exact h1
  · exact h2
  · exact neg_inj.mp h3

private theorem literalAxis_smul (a : ℝ) (q : ℝ × Ec) :
    literalAxis (a • q) = a • literalAxis q := by
  apply PiLp.ext
  intro i
  fin_cases i
  · rfl
  · rfl
  · rfl
  · change -(a * q.2 2) = a * -(q.2 2)
    rw [mul_neg]

/-- The physical meridian suspension in the literal signed E4 coordinates
north, horizontal-0, horizontal-1, minus horizontal-2. Both the actual
based meridian and the actual order of the B4415 product rim are retained.
Its ray has one preimage, so translation to the distinguished value can
never hit the original exterior. -/
private theorem original_positive_meridian_suspends_in_its_same_ordered_product
    (m : ℕ) :
    let H := AddCircle.homeomorphCircle (T := 1) one_ne_zero
    let C := H.prodCongr H
    let c : C(Torus,ExactTorus) := ⟨C,C.continuous⟩
    let r : Torus := ((((cutClock m 0 / period m : ℝ)) : LoopCircle),
      (((11/16 : ℝ)) : LoopCircle))
    let q₀ := C r
    ∃ (Γ : C(ExactTorus,Sphere2)) (F : C(ProductDiskSpace,E4)),
      (∀ s t : unitInterval, |period m * (s : ℝ) - cutClock m 0| < 1/2 →
        (1/2 : ℝ) < (t : ℝ) → (t : ℝ) ≤ 3/4 →
        let w : Space := ![cutClock m 0 - period m * (s : ℝ),
          (1/4) * Real.cos (2 * Real.pi * (4 * (t : ℝ) - 2)),
          (1/4) * Real.sin (2 * Real.pi * (4 * (t : ℝ) - 2))]
        let W := SphereChart.euclideanCoordinates (-w)
        (Γ (C (((s : ℝ) : LoopCircle), ((t : ℝ) : LoopCircle))) : Ec) =
          ‖W‖⁻¹ • W) ∧
      ((actualComplementGaussCharacter m) (complementMeridian (positiveRepresentative m))).toAdd =
        -sig * sphere2EquatorCoordinatesZ (integralSingularHomologyMap 2 Γ
          (integralSingularHomologyMap 2 c torus2ClassZ)) ∧
      (∀ (a b : ℝ), 0 ≤ a → 0 ≤ b → ∀ z v : Circle,
        F (a • circlePoint z,b • circlePoint v) =
          literalAxis (4 * (b-a),(4 * min a b) • (Γ (z,v) : Ec))) ∧
      (∀ (J : C(unitInterval × ExactTorus,ProductDiskRim)),
        (∀ q, (J q : ProductDiskSpace) =
          ((min 1 (2 * (1 - (q.1 : ℝ)))) • circlePoint q.2.1,
            (min 1 (2 * (q.1 : ℝ))) • circlePoint q.2.2)) →
        ∀ q, (F ((J q : ProductDiskRim) : ProductDiskSpace)) =
          literalAxis (4 * (2 * (q.1 : ℝ) - 1),
            (4 * min 1 (2 * (1 - (q.1 : ℝ))) * min 1 (2 * (q.1 : ℝ))) • (Γ q.2 : Ec))) ∧
      let w := literalAxis (-1,(Γ q₀ : Ec))
      (∀ (a : ℝ), 0 ≤ a → ∀ x : ProductDiskSpace, F x = a • w ↔
        x = ((a/2) • circlePoint q₀.1,(a/4) • circlePoint q₀.2)) ∧
      (∀ (u : unitInterval) (x : ProductDiskExterior), F x ≠ (u : ℝ) • w) := by
  intro H C c₀ r q₀
  obtain ⟨Γ,_,hRay,hGerm,hChar⟩ := original_meridian_north_map_has_its_exact_positive_ray m
  have hq₀ (q : ExactTorus) : Γ q = Γ q₀ ↔ q = q₀ := by
    constructor
    · intro h
      exact (hRay q).mp ((congrArg Subtype.val h).trans ((hRay q₀).mpr rfl))
    · rintro rfl
      rfl
  obtain ⟨S,hS,hFib⟩ := exact_ordered_meridian_suspension_reads_the_single_original_ray Γ q₀ hq₀
  let A : C(ℝ × Ec,E4) := ⟨literalAxis,by unfold literalAxis; fun_prop⟩
  let F := A.comp S
  have hF (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (z v : Circle) :
      F (a • circlePoint z,b • circlePoint v) =
        literalAxis (4 * (b-a),(4 * min a b) • (Γ (z,v) : Ec)) := by
    exact congrArg literalAxis (hS a b ha hb z v)
  let w := literalAxis (-1,(Γ q₀ : Ec))
  have hW (a : ℝ) (ha : 0 ≤ a) (x : P) :
      F x = a • w ↔ x = ((a/2) • circlePoint q₀.1,(a/4) • circlePoint q₀.2) := by
    change literalAxis (S x) = a • literalAxis (-1,(Γ q₀ : Ec)) ↔ _
    rw [← literalAxis_smul,literalAxis_inj.eq_iff]
    exact hFib a ha x
  refine ⟨Γ,F,hGerm,hChar,hF,?_,hW,?_⟩
  · intro J hJ q
    rw [hJ]
    let u := (q.1 : ℝ)
    let a := min 1 (2 * (1 - u))
    let b := min 1 (2 * u)
    have hu₀ : 0 ≤ u := q.1.property.1
    have hu₁ : u ≤ 1 := q.1.property.2
    have ha : 0 ≤ a := le_min (by norm_num) (by linarith)
    have hb : 0 ≤ b := le_min (by norm_num) (by linarith)
    have hdiff : b-a = 2*u-1 := by
      dsimp only [a,b]
      rcases le_total u (1/2 : ℝ) with hh | hh
      · rw [min_eq_left (by linarith : 1 ≤ 2 * (1 - u)),min_eq_right (by linarith : 2*u ≤ 1)]
      · rw [min_eq_right (by linarith : 2 * (1 - u) ≤ 1),min_eq_left (by linarith : 1 ≤ 2*u)]
        ring
    have hmin : min a b = a*b := by
      dsimp only [a,b]
      rcases le_total u (1/2 : ℝ) with hh | hh
      · rw [min_eq_left (by linarith : 1 ≤ 2 * (1 - u)), min_eq_right (by linarith : 2*u ≤ 1),
          min_eq_right (by linarith : 2*u ≤ 1),one_mul]
      · rw [min_eq_right (by linarith : 2 * (1 - u) ≤ 1),min_eq_left (by linarith : 1 ≤ 2*u),
          min_eq_left (by linarith : 2 * (1-u) ≤ 1),mul_one]
    change F (a • circlePoint q.2.1,b • circlePoint q.2.2) =
      literalAxis (4 * (2*u - 1),(4*a*b) • (Γ q.2 : Ec))
    rw [hF a b ha hb,hdiff,hmin,mul_assoc]
  · intro u x h
    have he := (hW (u : ℝ) u.property.1 x.val).mp h
    have hn : ‖x.val‖ ≤ 1 := by
      rw [he,Prod.norm_def,norm_smul,norm_smul,circlePoint_norm,circlePoint_norm,
        Real.norm_of_nonneg (by linarith [u.property.1] : 0 ≤ (u : ℝ)/2),
        Real.norm_of_nonneg (by linarith [u.property.1] : 0 ≤ (u : ℝ)/4),mul_one,mul_one]
      exact max_le (by linarith [u.property.2]) (by linarith [u.property.2])
    exact x.property (Metric.mem_closedBall.mpr (by rwa [dist_zero_right]))

end KnotHolonomy.ProofExecution20261113.OriginalPositiveMeridianCalibratesItsOrderedRim

namespace KnotHolonomy.ProofExecution20261113.OriginalPositiveMeridianCalibratesItsOrderedRim


/-- The actual positive meridian's ordered suspension and the exact
relative degree gateway. The two factors retain both full statements
while forming one fixed-stock public contract. -/
theorem original_positive_meridian_calibrates_its_exact_ordered_product_rim :
  (∀ (F : C(ProductDiskSpace,E4)) (w : E4) (p : ProductDiskSpace)
    (_hp : p ∈ Metric.closedBall (0 : ProductDiskSpace) 1)
    (_hzero : ∀ x : ProductDiskSpace, F x = w ↔ x = p)
    (_havoid : ∀ (u : unitInterval) (x : ProductDiskExterior), F x ≠ (u : ℝ) • w)
    (A : E4 ≃L[ℝ] E4)
    (_hA : HasFDerivAt (fun x : E4 => F (p + (((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.equiv
          ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.prod
            (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis)
          (finSumFinEquiv (m := 2) (n := 2)).symm).toContinuousLinearEquiv : E4 ≃L[ℝ] ProductDiskSpace) x) - w) (A : E4 →L[ℝ] E4) 0)
    (_hdet : 0 < LinearMap.det A.toLinearMap)
    (hF : MapsTo F ProductDiskExterior puncturedE4),
    integralRelativeHomologyMap 4 F hF orderedProductClass = targetGenerator) ∧
  (∀ (m : ℕ),
    let H := AddCircle.homeomorphCircle (T := 1) one_ne_zero
    let C := H.prodCongr H
    let c : C(Torus,(Circle × Circle)) := ⟨C,C.continuous⟩
    let r : Torus := ((((cutClock m 0 / period m : ℝ)) : LoopCircle),
      (((11/16 : ℝ)) : LoopCircle))
    let q₀ := C r
    ∃ (Γ : C((Circle × Circle),Sphere2)) (F : C(ProductDiskSpace,E4)),
      (∀ s t : unitInterval, |period m * (s : ℝ) - cutClock m 0| < 1/2 →
        (1/2 : ℝ) < (t : ℝ) → (t : ℝ) ≤ 3/4 →
        let w : Space := ![cutClock m 0 - period m * (s : ℝ),
          (1/4) * Real.cos (2 * Real.pi * (4 * (t : ℝ) - 2)),
          (1/4) * Real.sin (2 * Real.pi * (4 * (t : ℝ) - 2))]
        let W := SphereChart.euclideanCoordinates (-w)
        (Γ (C (((s : ℝ) : LoopCircle), ((t : ℝ) : LoopCircle))) : TargetLinkingGaussMap.E3) =
          ‖W‖⁻¹ • W) ∧
      ((actualComplementGaussCharacter m) (complementMeridian (positiveRepresentative m))).toAdd =
        -(SignType.sign (LinearMap.det
          OrientedSphereChart.euclideanCoordinateCorrection.toContinuousLinearEquiv.toLinearMap) : ℤ) * sphere2EquatorCoordinatesZ (integralSingularHomologyMap 2 Γ
          (integralSingularHomologyMap 2 c torus2ClassZ)) ∧
      (∀ (a b : ℝ), 0 ≤ a → 0 ≤ b → ∀ z v : Circle,
        F (a • circlePoint z,b • circlePoint v) =
          (fun q : ℝ × TargetLinkingGaussMap.E3 =>
          (WithLp.toLp 2 ![q.1,q.2 0,q.2 1,-q.2 2] : E4)) (4 * (b-a),(4 * min a b) • (Γ (z,v) : TargetLinkingGaussMap.E3))) ∧
      (∀ (J : C(unitInterval × (Circle × Circle),ProductDiskRim)),
        (∀ q, (J q : ProductDiskSpace) =
          ((min 1 (2 * (1 - (q.1 : ℝ)))) • circlePoint q.2.1,
            (min 1 (2 * (q.1 : ℝ))) • circlePoint q.2.2)) →
        ∀ q, (F ((J q : ProductDiskRim) : ProductDiskSpace)) =
          (fun q : ℝ × TargetLinkingGaussMap.E3 =>
          (WithLp.toLp 2 ![q.1,q.2 0,q.2 1,-q.2 2] : E4)) (4 * (2 * (q.1 : ℝ) - 1),
            (4 * min 1 (2 * (1 - (q.1 : ℝ))) * min 1 (2 * (q.1 : ℝ))) • (Γ q.2 : TargetLinkingGaussMap.E3))) ∧
      let w := (fun q : ℝ × TargetLinkingGaussMap.E3 =>
          (WithLp.toLp 2 ![q.1,q.2 0,q.2 1,-q.2 2] : E4)) (-1,(Γ q₀ : TargetLinkingGaussMap.E3))
      (∀ (a : ℝ), 0 ≤ a → ∀ x : ProductDiskSpace, F x = a • w ↔
        x = ((a/2) • circlePoint q₀.1,(a/4) • circlePoint q₀.2)) ∧
      (∀ (u : unitInterval) (x : ProductDiskExterior), F x ≠ (u : ℝ) • w)) := by
  exact ⟨@translated_positive_local_preimage_orients_exact_product_class,@original_positive_meridian_suspends_in_its_same_ordered_product⟩

end KnotHolonomy.ProofExecution20261113.OriginalPositiveMeridianCalibratesItsOrderedRim
