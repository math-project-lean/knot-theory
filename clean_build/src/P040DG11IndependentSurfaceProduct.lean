import P040DG11LocalChartCube

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option maxRecDepth 6000
open Set Function Filter CategoryTheory CategoryTheory.Limits
open scoped Topology TensorProduct
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG11
open DG01 DG01.RationalCap PD04 P040SigmaModel TE03.PureAW P040ProductSquare
variable {X Y : TopCat.{0}} [T2Space X] [T2Space Y]
variable (e : OpenPartialHomeomorph X (V 2)) (p : X) (hp : p ∈ e.source)
variable (f : OpenPartialHomeomorph Y (V 2)) (q : Y) (hq : q ∈ f.source)

def localSurfaceProductChart : OpenPartialHomeomorph (X × Y) (V 4) :=
  PD05.convertChartModel positiveProductCoordinates (e.prod f)

include hp hq in
theorem localSurfaceProductChart_mem : (p,q) ∈ (localSurfaceProductChart e f).source :=
  ⟨⟨hp,hq⟩,trivial⟩

def localSurfaceProductParam : C(V 4,X × Y) :=
  ((localPlaneParam e p hp).comp (blockProj false)).prodMk
    ((localPlaneParam f q hq).comp (blockProj true))

theorem localSurfaceProductParam_inside (v : V 4) :
    localSurfaceProductParam e p hp f q hq v ∈ (localSurfaceProductChart e f).source :=
  ⟨⟨localPlaneParam_inside e p hp _,localPlaneParam_inside f q hq _⟩,trivial⟩

theorem localSurfaceProductParam_avoids :
    MapsTo (localSurfaceProductParam e p hp f q hq) ({(0:V 4)}ᶜ) ({(p,q)}ᶜ) := by
  intro v hv heq
  have hl : blockProj false v = 0 := by
    by_contra hn
    exact localPlaneParam_avoids e p hp hn (congrArg Prod.fst heq)
  have hr : blockProj true v = 0 := by
    by_contra hn
    exact localPlaneParam_avoids f q hq hn (congrArg Prod.snd heq)
  have h : positiveProductCoordinates.symm v = 0 := Prod.ext hl hr
  exact hv (positiveProductCoordinates.symm.injective (h.trans (map_zero _).symm))

theorem localSurfaceProductParam_coordinates (v : V 4)
    (hl : clamped2 (blockProj false v) = blockProj false v)
    (hr : clamped2 (blockProj true v) = blockProj true v) :
    localSurfaceProductChart e f (localSurfaceProductParam e p hp f q hq v) -
      localSurfaceProductChart e f (p,q) =
      baseProductFourLinear (localPlaneRadius e p hp) (localPlaneRadius f q hq)
        (localPlaneRadius_pos e p hp) (localPlaneRadius_pos f q hq) v := by
  change positiveProductCoordinates
    (e (localPlaneParam e p hp (blockProj false v)), f (localPlaneParam f q hq (blockProj true v))) -
    positiveProductCoordinates (e p,f q) = _
  rw [localPlaneParam_coordinates,localPlaneParam_coordinates,baseProductFourLinear_read,←map_sub]
  congr 1
  apply Prod.ext <;> dsimp
  · rw [hl]; abel
  · rw [hr]; abel

theorem localSurfaceProductParam_positive :
    Coefficient.supportMap coeff 4 ({(0:V 4)} : Set (V 4)) ({(p,q)} : Set (X × Y))
      (localSurfaceProductParam e p hp f q hq) (localSurfaceProductParam_avoids e p hp f q hq)
      ((integerToRationalRelativeH ({(0:V 4)}ᶜ) 4).hom literalFourClass) =
      chartPointClass 4 (localSurfaceProductChart e f) (p,q)
        (localSurfaceProductChart_mem e p hp f q hq) literalFourClass := by
  obtain ⟨U,ho,h0,hu⟩ := normalBox_coordinate_window
  apply positive_parametrization_rational_at 4 (by simp [V])
    (localSurfaceProductChart e f) (p,q) (localSurfaceProductChart_mem e p hp f q hq)
    (localSurfaceProductParam e p hp f q hq) (localSurfaceProductParam_avoids e p hp f q hq)
    U ho h0 (fun v _ => localSurfaceProductParam_inside e p hp f q hq v)
    (baseProductFourLinear (localPlaneRadius e p hp) (localPlaneRadius f q hq)
      (localPlaneRadius_pos e p hp) (localPlaneRadius_pos f q hq)) _
    (fun v hv => localSurfaceProductParam_coordinates e p hp f q hq v (hu v hv).1 (hu v hv).2)
  exact baseProductFourLinear_det_pos _ _ (localPlaneRadius_pos e p hp) (localPlaneRadius_pos f q hq)

theorem localSurfaceProductParam_join22 :
    TopCat.ofHom join22 ≫ TopCat.ofHom (localSurfaceProductParam e p hp f q hq) =
      actualProductMap (TopCat.ofHom (localPlaneParam e p hp)) (TopCat.ofHom (localPlaneParam f q hq)) := by
  apply TopCat.hom_ext
  apply ContinuousMap.ext
  intro z
  apply Prod.ext
  · exact congrArg (localPlaneParam e p hp) (ConcreteCategory.congr_hom join22_fst z)
  · exact congrArg (localPlaneParam f q hq) (ConcreteCategory.congr_hom join22_snd z)

theorem localSurfaceProduct_shuffle_chain22 :
    actualShuffleBidegree X Y 2 2 (localPlaneCube e p hp ⊗ₜ[ℚ] localPlaneCube f q hq) =
      ((originalChainPush (TopCat.ofHom (localSurfaceProductParam e p hp f q hq))).f 4).hom
        joinedShuffleCube22 := by
  have hn := shuffle_map_pure (TopCat.ofHom (localPlaneParam e p hp))
    (TopCat.ofHom (localPlaneParam f q hq)) 2 2 (P040DG05.cubeQ 2) (P040DG05.cubeQ 2)
  have hc := ConcreteCategory.congr_hom
    (P040ProductCube.qPush_comp_degree (TopCat.ofHom join22)
      (TopCat.ofHom (localSurfaceProductParam e p hp f q hq)) 4)
    (actualShuffleBidegree (TopCat.of (V 2)) (TopCat.of (V 2)) 2 2
      (P040DG05.cubeQ 2 ⊗ₜ[ℚ] P040DG05.cubeQ 2))
  rw [localSurfaceProductParam_join22] at hc
  exact hn.symm.trans hc.symm

theorem localSurfaceProduct_pointShuffle22 :
    pointShuffleClass22 X Y p q (localPlaneCube e p hp) (localPlaneCube f q hq)
      (localPlaneCube_closed e p hp) (localPlaneCube_closed f q hq) =
      chartPointClass 4 (localSurfaceProductChart e f) (p,q)
        (localSurfaceProductChart_mem e p hp f q hq) literalFourClass := by
  have h := quotientCycleClass_push _ _ (TopCat.ofHom (localSurfaceProductParam e p hp f q hq))
    (localSurfaceProductParam_avoids e p hp f q hq) 3 joinedShuffleCube22 joinedShuffleCube22_puncture_closed
  have hc : pointShuffleClass22 X Y p q (localPlaneCube e p hp) (localPlaneCube f q hq)
      (localPlaneCube_closed e p hp) (localPlaneCube_closed f q hq) =
    quotientCycleClass (actualProduct X Y) ({(p,q)}ᶜ) 3
      (((originalChainPush (TopCat.ofHom (localSurfaceProductParam e p hp f q hq))).f 4).hom joinedShuffleCube22)
      (relative_push_closed _ _ (TopCat.ofHom (localSurfaceProductParam e p hp f q hq))
        (localSurfaceProductParam_avoids e p hp f q hq) 3 joinedShuffleCube22 joinedShuffleCube22_puncture_closed) := by
    unfold pointShuffleClass22
    congr 1
    exact localSurfaceProduct_shuffle_chain22 e p hp f q hq
  rw [joinedShuffleCube22_quotient_class] at h
  exact hc.trans (h.symm.trans (localSurfaceProductParam_positive e p hp f q hq))

/-- Local product positivity for two independent proper surfaces.
Only the actual interior charts at the selected points are used. -/
theorem pointShuffle_positive22_at
    (c : (awQChains X).X 2) (d : (awQChains Y).X 2)
    (hc : (((qSubsetPair ({p}ᶜ : Set X)).chainComplex coeff).d 2 1).hom (((qSubsetπ ({p}ᶜ : Set X)).f 2).hom c) = 0)
    (hd : (((qSubsetPair ({q}ᶜ : Set Y)).chainComplex coeff).d 2 1).hom (((qSubsetπ ({q}ᶜ : Set Y)).f 2).hom d) = 0)
    (positiveL : quotientCycleClass X ({p}ᶜ) 1 c hc = chartPointClass 2 e p hp literalPlaneTwo)
    (positiveR : quotientCycleClass Y ({q}ᶜ) 1 d hd = chartPointClass 2 f q hq literalPlaneTwo) :
    pointShuffleClass22 X Y p q c d hc hd =
      chartPointClass 4 (localSurfaceProductChart e f) (p,q)
        (localSurfaceProductChart_mem e p hp f q hq) literalFourClass := by
  have h := pointShuffleClass22_congr X Y p q c (localPlaneCube e p hp)
    d (localPlaneCube f q hq) hc (localPlaneCube_closed e p hp) hd (localPlaneCube_closed f q hq)
    (positiveL.trans (localPlaneCube_positive e p hp).symm)
    (positiveR.trans (localPlaneCube_positive f q hq).symm)
  exact h.trans (localSurfaceProduct_pointShuffle22 e p hp f q hq)

#print axioms pointShuffle_positive22_at
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG11
