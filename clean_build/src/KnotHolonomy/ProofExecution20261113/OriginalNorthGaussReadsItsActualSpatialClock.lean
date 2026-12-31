import KnotHolonomy.ContractRevision20261024.SourceGaussHomotopy
import KnotHolonomy.Family.DoubleTwistComplementPushout
import KnotHolonomy.Dots.Development.SphereIntegration.RotatedOrientation
import KnotHolonomy.ProofExecution20261018.Task0302StemRemoval

noncomputable section
open CategoryTheory Set Function
open scoped Topology unitInterval
open KnotHolonomy.Family
open KnotHolonomy.Family.DoubleTwistCurve (circleCurve circleCurve_smooth)
open KnotHolonomy.Family.DoubleTwistComplementCover (SpatialComplement coverBasePoint)
open KnotHolonomy.Family.DoubleTwistComplementInfinity
open KnotHolonomy.Family.KnotComplement (Complement)
open KnotHolonomy.Family.DoubleTwistComplementPushout (positiveBoundaryGroupEquiv)
open KnotHolonomy.Family.DoubleTwistCutMeridianComparison (cutPeripheralWhisker basedTransport_trans)
open KnotHolonomy.Family.KnotExteriorPeripheralLoops (ComplementGroup)
open KnotHolonomy.Unknotting
open KnotHolonomy.Unknotting.KnotType (S3)
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Geometry
open KnotHolonomy.Handoff20261011
open TargetLinkingGaussMap IntegralSingularLoopClass IntegralTorusGaussCycle
open IntegralHurewiczSphereSigns IntegralHurewiczSphereEquator
open DifferentialGeometry.Topology
open KnotHolonomy.ProofContracts20261013.Classical (gaussCoordinate)
open KnotHolonomy.ContractRevision20261024.SourceGaussHomotopy
open KnotHolonomy.Topology.CircleFundamentalGroup (positiveLoop positiveLoop_apply positiveClass)
open KnotHolonomy.ProofExecution20261018.Task0302.StemRemoval (conjugateClosedLoopHomotopy)

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2500000

namespace KnotHolonomy.ProofExecution20261113.OriginalNorthGaussReadsItsActualSpatialClock

private abbrev Ec := TargetLinkingGaussMap.E3
end KnotHolonomy.ProofExecution20261113.OriginalNorthGaussReadsItsActualSpatialClock

namespace KnotHolonomy.ProofExecution20261113.OriginalNorthGaussReadsItsActualSpatialClock

local notation "tr" => FundamentalGroup.fundamentalGroupMulEquivOfPath


private abbrev K (m : ℕ) := OrientedDoubleTwistEmbedding.actualRepresentative m
private abbrev N : S3 := SphereChart.northPole
private abbrev Ctorus := Circle × Circle
private abbrev O := OrientedSphereChart.euclideanCoordinateCorrection
private abbrev BSign : ℤ := SignType.sign (LinearMap.det O.toContinuousLinearEquiv.toLinearMap)

private def clock : LoopCircle ≃ₜ Circle :=
  AddCircle.homeomorphCircle (T := 1) one_ne_zero

private abbrev pairClock : C(Torus,Ctorus) := ⟨clock.prodCongr clock, (clock.prodCongr clock).continuous⟩

private theorem clock_reads_positive :
    (closedLoopMap positiveLoop : LoopCircle → Circle) = clock := by
  funext s
  obtain ⟨u, rfl⟩ := unitInterval_coe_surjective s
  rw [closedLoopMap_apply, positiveLoop_apply]
  rw [clock, AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk, div_one]

private theorem actual_north_chart (v : SphereChart.R3) :
    rotatedChartInverse N (OrientedSphereChart.embedding v) = v := by
  have h : rotatedChart N v = OrientedSphereChart.embedding v := by
    apply Subtype.ext
    rw [rotatedChart, sphereRotation_coe, poleRotation, ite_eq_left rfl]
    rfl
  rw [← h, rotatedChart_left_inv]

private def spatialLift (m : ℕ) (P : C(Circle,Complement (K m)))
    (hn : ∀ z, (P z : S3) ≠ N) : C(Circle,SpatialComplement m) :=
  (⟨(positivePuncturedComplementHomeomorph m).symm,
    (positivePuncturedComplementHomeomorph m).symm.continuous⟩ : C(_,SpatialComplement m)).comp
    ⟨fun z => ⟨P z, hn z⟩,
      P.continuous.subtype_mk (fun z => hn z)⟩

private theorem spatialLift_chart (m : ℕ) (P : C(Circle,Complement (K m)))
    (hn : ∀ z, (P z : S3) ≠ N) (z : Circle) :
    positiveChartComplementMap m (spatialLift m P hn z) = P z := by
  rw [← positivePuncturedComplementHomeomorph_apply]
  exact congrArg Subtype.val
    ((positivePuncturedComplementHomeomorph m).apply_symm_apply ⟨P z,hn z⟩)

private def sourceDifference (m : ℕ) (q : LoopCircle × SpatialComplement m) : Ec :=
  versionCoordinates .positive (q.2.1 - circleCurve m (clock q.1))

private def sourceGauss (m : ℕ) : C(LoopCircle × SpatialComplement m,Sphere2) :=
  normalizeToSphere2 (sourceDifference m)
    ((versionCoordinates .positive).continuous.comp
      ((continuous_subtype_val.comp continuous_snd).sub
        ((circleCurve_smooth m).continuous.comp
          (clock.continuous.comp continuous_fst))))
    (fun q h => by
      have hz := (versionCoordinates .positive).injective
        (h.trans (map_zero (versionCoordinates .positive)).symm)
      exact q.2.property ⟨clock q.1,(sub_eq_zero.mp hz).symm⟩)

private def gaussThrough (m : ℕ) (g : C(LoopCircle,SpatialComplement m)) :
    C(Torus,Sphere2) :=
  (sourceGauss m).comp ((ContinuousMap.id LoopCircle).prodMap g)

private theorem north_postcomp_value (m : ℕ) (P : C(Circle,Complement (K m)))
    (hn : ∀ z, (P z : S3) ≠ N) (Γ : C(Ctorus,Sphere2))
    (hΓ : ∀ q : Ctorus, (Γ q : Ec) =
      ‖SphereChart.euclideanCoordinates
        (rotatedChartInverse N (K m q.1) - rotatedChartInverse N (P q.2 : S3))‖⁻¹ •
      SphereChart.euclideanCoordinates
        (rotatedChartInverse N (K m q.1) - rotatedChartInverse N (P q.2 : S3))) :
    gaussThrough m (closedLoopMap (positiveLoop.map (spatialLift m P hn).continuous)) =
      (sphereAntipodal (E := Ec)).comp ((unitSphereMap O).comp (Γ.comp pairClock)) := by
  apply ContinuousMap.ext
  intro q
  apply Subtype.ext
  have hK : rotatedChartInverse N (K m (clock q.1)) = circleCurve m (clock q.1) := by
    change rotatedChartInverse N (OrientedSphereChart.embedding _) = _
    exact actual_north_chart _
  have hP : rotatedChartInverse N (P (clock q.2) : S3) = (spatialLift m P hn (clock q.2)).1 := by
    rw [← spatialLift_chart m P hn (clock q.2), positiveChartComplementMap_apply,
      actual_north_chart]
  let v := SphereChart.euclideanCoordinates
    (circleCurve m (clock q.1) - (spatialLift m P hn (clock q.2)).1)
  have hΓv : (Γ (pairClock q) : Ec) = ‖v‖⁻¹ • v := by
    change (Γ (clock q.1,clock q.2) : Ec) = _
    rw [hΓ, hK, hP]
  have hD : sourceDifference m (q.1,
      closedLoopMap (positiveLoop.map (spatialLift m P hn).continuous) q.2) = -(O v) := by
    rw [closedLoopMap_map, congrFun clock_reads_positive]
    change OrientedSphereChart.targetCoordinates
        ((spatialLift m P hn (clock q.2)).1 - circleCurve m (clock q.1)) = _
    rw [OrientedSphereChart.targetCoordinates_eq_isometry]
    change O (SphereChart.euclideanCoordinates
      ((spatialLift m P hn (clock q.2)).1 - circleCurve m (clock q.1))) = -(O v)
    rw [← map_neg O, ← map_neg (SphereChart.euclideanCoordinates), neg_sub]
  change ‖sourceDifference m (q.1,_)‖⁻¹ • sourceDifference m (q.1,_) = -(O (Γ (pairClock q) : Ec))
  rw [hD, hΓv, map_smul, norm_neg, LinearIsometryEquiv.norm_map, smul_neg]

private theorem original_clock_degree (Γ : C(Ctorus,Sphere2)) :
    gaussCoordinate ((sphereAntipodal (E := Ec)).comp ((unitSphereMap O).comp (Γ.comp pairClock))) =
      -BSign * sphere2EquatorCoordinatesZ
        (integralSingularHomologyMap 2 Γ (integralSingularHomologyMap 2 pairClock torus2ClassZ)) := by
  rw [gaussCoordinate_postcompose_antipodal]
  unfold gaussCoordinate
  change -sphere2EquatorCoordinatesZ
    (integralSingularHomologyMap 2 ((unitSphereMap O).comp (Γ.comp pairClock)) torus2ClassZ) = _
  rw [integralSingularHomologyMap_comp, LinearMap.comp_apply, integralSingularHomologyMap_comp,
    LinearMap.comp_apply]
  have h := unitSphereMap_homology_sign 2 (by decide) (by simp) O
    (integralSingularHomologyMap 2 Γ (integralSingularHomologyMap 2 pairClock torus2ClassZ))
  change integralSingularHomologyMap 2 (unitSphereMap O)
    (integralSingularHomologyMap 2 Γ (integralSingularHomologyMap 2 pairClock torus2ClassZ)) =
      BSign • (integralSingularHomologyMap 2 Γ
        (integralSingularHomologyMap 2 pairClock torus2ClassZ)) at h
  rw [h, map_zsmul, Int.zsmul_eq_mul, neg_mul]


private def gaussThroughHomotopy (m : ℕ) {f g : C(LoopCircle,SpatialComplement m)}
    (H : f.Homotopy g) : (gaussThrough m f).Homotopy (gaussThrough m g) where
  toContinuousMap := (sourceGauss m).comp
    ⟨fun q => (q.2.1,H (q.1,q.2.2)), by
      exact (continuous_fst.comp continuous_snd).prodMk
        (H.continuous.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))⟩
  map_zero_left q := by
    change sourceGauss m (q.1,H (0,q.2)) = sourceGauss m (q.1,f q.2)
    rw [H.apply_zero]
  map_one_left q := by
    change sourceGauss m (q.1,H (1,q.2)) = sourceGauss m (q.1,g q.2)
    rw [H.apply_one]

private theorem transport_reverse {X : Type} [TopologicalSpace X] {a b : X}
    (w : Path a b) (g : FundamentalGroup X b) :
    tr w.symm g = (tr w).symm g := by
  apply (tr w).injective
  rw [← basedTransport_trans, MulEquiv.apply_symm_apply]
  have he : (⟦w.symm.trans w⟧ : Path.Homotopic.Quotient b b) = ⟦Path.refl b⟧ :=
    Quotient.sound (Path.Homotopic.symm_trans w)
  change ((Groupoid.isoEquivHom (FundamentalGroupoid.mk b) (FundamentalGroupoid.mk b)).symm
    ⟦w.symm.trans w⟧).conj g = _
  rw [he]
  change (Iso.refl (FundamentalGroupoid.mk b)).conj g = _
  exact Iso.refl_conj g

private theorem transport_pull {X : Type} [TopologicalSpace X] {a b : X}
    (w : Path a b) (ℓ : Path b b) :
    (tr w).symm (FundamentalGroup.fromPath ⟦ℓ⟧) =
      FundamentalGroup.fromPath ⟦w.trans (ℓ.trans w.symm)⟧ := rfl

private theorem character_ignores_access {X : Type} [TopologicalSpace X] {a b : X}
    (u v : Path a b) (A : FundamentalGroup X b →* Multiplicative ℤ)
    (g : FundamentalGroup X a) : A (tr u g) = A (tr v g) := by
  let U : FundamentalGroupoid.mk a ≅ FundamentalGroupoid.mk b :=
    (Groupoid.isoEquivHom ..).symm ⟦u⟧
  let V : FundamentalGroupoid.mk a ≅ FundamentalGroupoid.mk b :=
    (Groupoid.isoEquivHom ..).symm ⟦v⟧
  let q := V.symm ≪≫ U
  change A (U.conj g) = A (V.conj g)
  have he : q.conj (V.conj g) = U.conj g := by simp [q]
  rw [← he]
  let q₁ : FundamentalGroup X b := q.hom
  let q₂ : FundamentalGroup X b := q.inv
  let g₀ : FundamentalGroup X b := V.conj g
  change A (q.inv ≫ (V.conj g) ≫ q.hom) = A g₀
  have hmul : (q.inv ≫ (V.conj g) ≫ q.hom : FundamentalGroup X b) =
      q₁ * (g₀ * q₂) := by
    change q.inv ≫ (V.conj g) ≫ q.hom = (q.inv ≫ V.conj g) ≫ q.hom
    rw [Category.assoc]
  have hident : q₁ * q₂ = (1 : FundamentalGroup X b) := q.inv_hom_id
  rw [hmul, map_mul, map_mul, mul_comm (A g₀) (A q₂), ← mul_assoc,
    ← map_mul, hident, map_one, one_mul]

private theorem original_access_class (m : ℕ) (Q : C(Circle,SpatialComplement m))
    (u : Path (coverBasePoint m) (Q 1)) :
    let f := positiveChartComplementMap m
    let ℓ := positiveLoop.map Q.continuous
    let γ := u.trans (ℓ.trans u.symm)
    let P := f.comp Q
    let b := KnotExterior.exteriorInclusion (K m) (KnotExterior.boundaryPoint (K m))
    ∀ (A : ComplementGroup (K m) →* Multiplicative ℤ) (w : Path b (P 1)),
      A (positiveBoundaryGroupEquiv m (FundamentalGroup.fromPath ⟦γ⟧)) =
        A ((tr w).symm (FundamentalGroup.map P 1 positiveClass)) := by
  intro f ℓ γ P b A w
  let v := u.map f.continuous
  let a0 := cutPeripheralWhisker m 0
  have hmap : FundamentalGroup.map f (coverBasePoint m) (FundamentalGroup.fromPath ⟦γ⟧) =
      (tr v).symm (FundamentalGroup.map P 1 positiveClass) := by
    change FundamentalGroup.fromPath ⟦γ.map f.continuous⟧ =
      (tr v).symm (FundamentalGroup.fromPath ⟦positiveLoop.map P.continuous⟧)
    rw [transport_pull]
    unfold γ
    rw [Path.map_trans, Path.map_trans, Path.map_symm]
    rfl
  have hleft : positiveBoundaryGroupEquiv m (FundamentalGroup.fromPath ⟦γ⟧) =
      tr (v.symm.trans a0) (FundamentalGroup.map P 1 positiveClass) := by
    change tr a0 (positiveInfinityGroupEquiv m (FundamentalGroup.fromPath ⟦γ⟧)) = _
    rw [positiveInfinityGroupEquiv_apply, hmap, basedTransport_trans, transport_reverse]
  rw [hleft, ← transport_reverse]
  exact character_ignores_access (v.symm.trans a0) w.symm A (FundamentalGroup.map P 1 positiveClass)

/-- The north comparison retains the physical push-off, the two positive clocks,
the induced O(3) determinant sign, the antipodal order change and the actual
based-complement access. No sign is inferred from an unoriented homeomorphism. -/
theorem the_north_push_off_reads_the_original_based_spatial_gauss :
  ∀    (m : ℕ) (P : C(Circle,Complement (OrientedDoubleTwistEmbedding.actualRepresentative m)))
    (_hNorth : ∀ z, (P z : S3) ≠ SphereChart.northPole) (Γ : C(Circle × Circle,Sphere2))
    (_hΓ : ∀ q : Circle × Circle, (Γ q : Ec) =
      ‖SphereChart.euclideanCoordinates
        (rotatedChartInverse SphereChart.northPole (OrientedDoubleTwistEmbedding.actualRepresentative m q.1) -
          rotatedChartInverse SphereChart.northPole (P q.2 : S3))‖⁻¹ •
      SphereChart.euclideanCoordinates
        (rotatedChartInverse SphereChart.northPole (OrientedDoubleTwistEmbedding.actualRepresentative m q.1) -
          rotatedChartInverse SphereChart.northPole (P q.2 : S3))),
    let K := OrientedDoubleTwistEmbedding.actualRepresentative m
    let b := KnotExterior.exteriorInclusion K (KnotExterior.boundaryPoint K)
    let h := AddCircle.homeomorphCircle (T := 1) one_ne_zero
    let c : C(Torus,Circle × Circle) := ⟨h.prodCongr h,(h.prodCongr h).continuous⟩
    let sig : ℤ := SignType.sign (LinearMap.det
      OrientedSphereChart.euclideanCoordinateCorrection.toContinuousLinearEquiv.toLinearMap)
    ∃ (γ : Path (coverBasePoint m) (coverBasePoint m)) (F : C(Torus,Sphere2)),
      (∀ q : Torus, (F q : Ec) =
        ‖versionCoordinates .positive ((closedLoopMap γ q.2).1 -
          circleCurve m (closedLoopMap positiveLoop q.1))‖⁻¹ •
        versionCoordinates .positive ((closedLoopMap γ q.2).1 -
          circleCurve m (closedLoopMap positiveLoop q.1))) ∧
      gaussCoordinate F = -sig * sphere2EquatorCoordinatesZ
        (integralSingularHomologyMap 2 Γ (integralSingularHomologyMap 2 c torus2ClassZ)) ∧
      ∀ (A : ComplementGroup K →* Multiplicative ℤ) (w : Path b (P 1)),
        A (positiveBoundaryGroupEquiv m (FundamentalGroup.fromPath ⟦γ⟧)) =
          A ((FundamentalGroup.fundamentalGroupMulEquivOfPath w).symm (FundamentalGroup.map P 1 positiveClass)) := by
  intro m P _hNorth Γ _hΓ K b h c sig
  let Q := spatialLift m P _hNorth
  let : PathConnectedSpace (SpatialComplement m) := spatialComplement_pathConnected m
  let u := PathConnectedSpace.somePath (coverBasePoint m) (Q 1)
  let ℓ := positiveLoop.map Q.continuous
  let γ := u.trans (ℓ.trans u.symm)
  let F := gaussThrough m (closedLoopMap γ)
  refine ⟨γ,F,?_,?_,?_⟩
  · intro q
    have e := congrFun clock_reads_positive q.1
    rw [e]
    rfl
  · have H := gaussThroughHomotopy m (conjugateClosedLoopHomotopy u ℓ)
    change gaussCoordinate (gaussThrough m (closedLoopMap γ)) = _
    rw [gaussCoordinate_homotopy H, north_postcomp_value m P _hNorth Γ _hΓ]
    exact original_clock_degree Γ
  · have hP : (positiveChartComplementMap m).comp Q = P := by
      apply ContinuousMap.ext
      exact spatialLift_chart m P _hNorth
    have hA := original_access_class m Q u
    dsimp only at hA
    rw [hP] at hA
    exact hA

end KnotHolonomy.ProofExecution20261113.OriginalNorthGaussReadsItsActualSpatialClock
