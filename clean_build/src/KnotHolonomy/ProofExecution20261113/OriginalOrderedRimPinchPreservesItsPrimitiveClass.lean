import KnotHolonomy.ProofExecution20261113.OriginalOrderedRimHasItsActualSuspensionBoundary
import KnotHolonomy.ProofExecution20261113.OriginalGaussFillingHasItsActualGlobalIntersectionDegree
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.RadialHomotopy

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1800000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits Set Function ContinuousMap Topology
open scoped unitInterval
open DifferentialGeometry.Topology
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofExecution20261113.OriginalGaussFillingHasItsActualGlobalIntersectionDegree
open KnotHolonomy.ProofExecution20261113.OriginalOrderedRimHasItsActualSuspensionBoundary

open KnotHolonomy.Family
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Handoff20261011
open KnotHolonomy.Family.KnotBoundaryTorus
open KnotHolonomy.Dots.Interface (ParameterInterval spectralParameters)

namespace KnotHolonomy.ProofExecution20261113.OriginalOrderedRimPinchPreservesItsPrimitiveClass

private abbrev Rim := ProductDiskRim
private abbrev P := ProductDiskSpace
private def front : Set Rim := {x | x.val.1 ≠ 0}
private def back : Set Rim := {x | x.val.2 ≠ 0}

private theorem sphere_eq_rim : Metric.sphere (0 : P) 1 = Rim := by
  ext x
  simp only [Metric.mem_sphere,dist_zero_right]
  rfl

private def radialSource : C(({0}ᶜ : Set P),Rim) :=
  (toContinuousMap (Homeomorph.setCongr sphere_eq_rim)).comp
    (puncturedSpaceSphereHomotopyEquiv P).toFun

private theorem radialSource_apply (x : ({0}ᶜ : Set P)) :
    (radialSource x : P) = ‖x.val‖⁻¹ • x.val := puncturedSpaceSphereHomotopyEquiv_apply P x

private theorem sphere_norm (x : Metric.sphere (0 : E2) 1) : ‖x.val‖ = 1 := by
  simpa only [Metric.mem_sphere,dist_zero_right] using x.property

private def frontProjection : C(front, Metric.sphere (0 : E2) 1) :=
  (puncturedSpaceSphereHomotopyEquiv E2).toFun.comp
    ⟨fun x => ⟨x.val.val.1,x.property⟩, (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _⟩

private def frontSection : C(Metric.sphere (0 : E2) 1,front) := by
  refine ⟨fun x => ⟨⟨(x.val,0),?_⟩,?_⟩,?_⟩
  · have hx := sphere_norm x
    change max ‖x.val‖ ‖(0 : E2)‖ = 1
    rw [norm_zero,max_eq_left (norm_nonneg _),hx]
  · intro h
    have hh := norm_eq_zero.mpr h
    linarith [sphere_norm x]
  · exact ((continuous_subtype_val.prodMk continuous_const).subtype_mk _).subtype_mk _

private def frontScaling (q : unitInterval × front) : P :=
  (q.2.val.val.1,(q.1 : ℝ) • q.2.val.val.2)

private def frontScaledPuncture : C(unitInterval × front,({0}ᶜ : Set P)) := by
  let hc : Continuous frontScaling := by unfold frontScaling; fun_prop
  exact ⟨fun q => ⟨frontScaling q, fun h => q.2.property (congrArg Prod.fst h)⟩,
    hc.subtype_mk _⟩

private theorem front_radial_nonzero (q : unitInterval × front) :
    (radialSource (frontScaledPuncture q)).val.1 ≠ 0 := by
  rw [radialSource_apply]
  exact smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr (frontScaledPuncture q).property))
    q.2.property

private def frontEquiv : front ≃ₕ Metric.sphere (0 : E2) 1 where
  toFun := frontProjection
  invFun := frontSection
  left_inv := by
    let C := radialSource.comp frontScaledPuncture
    refine ⟨⟨⟨fun q => ⟨C q,front_radial_nonzero q⟩,C.continuous.subtype_mk _⟩,?_,?_⟩⟩
    · intro x
      apply Subtype.ext
      apply Subtype.ext
      change (radialSource (frontScaledPuncture (0,x)) : P) = ((frontSection (frontProjection x)).val : P)
      rw [radialSource_apply]
      have hp : (frontScaledPuncture (0,x) : P) = (x.val.val.1,0) := by simp [frontScaledPuncture,frontScaling]
      rw [hp,Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _)]
      change (‖x.val.val.1‖⁻¹ • x.val.val.1,‖x.val.val.1‖⁻¹ • (0 : E2)) = _
      rw [smul_zero]
      congr 1
      exact (puncturedSpaceSphereHomotopyEquiv_apply E2 ⟨x.val.val.1,x.property⟩).symm
    · intro x
      apply Subtype.ext
      apply Subtype.ext
      change (radialSource (frontScaledPuncture (1,x)) : P) = x.val.val
      rw [radialSource_apply]
      have hp : (frontScaledPuncture (1,x) : P) = x.val.val := by simp [frontScaledPuncture,frontScaling]
      rw [hp,x.val.property,inv_one,one_smul]
  right_inv := by
    have h : frontProjection.comp frontSection = ContinuousMap.id _ := by
      apply ContinuousMap.ext
      intro x
      apply Subtype.ext
      change ((puncturedSpaceSphereHomotopyEquiv E2).toFun
          (⟨x.val,_⟩ : ({0}ᶜ : Set E2)) : E2) = x.val
      rw [puncturedSpaceSphereHomotopyEquiv_apply,sphere_norm x,inv_one,one_smul]
    rw [h]

private def swapRim : Rim ≃ₜ Rim where
  toFun x := ⟨x.val.swap,by
    change max ‖x.val.2‖ ‖x.val.1‖ = 1
    rw [max_comm]
    exact x.property⟩
  invFun x := ⟨x.val.swap,by
    change max ‖x.val.2‖ ‖x.val.1‖ = 1
    rw [max_comm]
    exact x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_swap.comp continuous_subtype_val).subtype_mk (fun x => by
    change max ‖x.val.2‖ ‖x.val.1‖ = 1
    rw [max_comm]
    exact x.property)
  continuous_invFun := (continuous_swap.comp continuous_subtype_val).subtype_mk (fun x => by
    change max ‖x.val.2‖ ‖x.val.1‖ = 1
    rw [max_comm]
    exact x.property)

private def backEquiv : back ≃ₕ Metric.sphere (0 : E2) 1 :=
  (swapRim.subtype (p := back) (q := front) (fun _ => Iff.rfl)).toHomotopyEquiv.trans frontEquiv

private theorem rimHalfVanishing (k : ℕ) (h0 : k ≠ 0) (h1 : k ≠ 1) :
    Subsingleton (integralSingularHomology k front) ∧
      Subsingleton (integralSingularHomology k back) := by
  let := integralSphereHomology_subsingleton 1 k E2 (by simp [E2]) h0 h1
  exact ⟨⟨fun x y => (integralSingularHomologyHomotopyEquiv k frontEquiv).injective
    (Subsingleton.elim _ _)⟩,⟨fun x y => (integralSingularHomologyHomotopyEquiv k backEquiv).injective
    (Subsingleton.elim _ _)⟩⟩


private theorem low_open' : IsOpen low :=
  isOpen_lt (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))
    continuous_const

private theorem high_open' : IsOpen high :=
  isOpen_lt continuous_const
    (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))

private theorem target_cover : low ∪ high = univ := by
  ext y
  simp only [mem_union,mem_univ,iff_true]
  change (y.val.1 : ℝ) < 1 ∨ 0 < (y.val.1 : ℝ)
  exact (lt_or_ge (y.val.1 : ℝ) 1).imp id (fun h => zero_lt_one.trans_le h)

private def coverBoundary {X : Type} [TopologicalSpace X] (A B : Set X)
    (hA : IsOpen A) (hB : IsOpen B) (hc : A ∪ B = univ)
    (c : integralSingularHomology 3 X) :
    integralSingularHomology 2 (subspaceIntersection A B) :=
  integralRelativeConnecting 2 _
    ((integralRelativeOpenExcisionIso 3 A B hA hB hc).inv.hom
      (integralAbsoluteToRelative 3 A c))

private theorem source_cover_bijective {X : Type} [TopologicalSpace X] (A B : Set X)
    (hA : IsOpen A) (hB : IsOpen B) (hc : A ∪ B = univ)
    [Subsingleton (integralSingularHomology 3 A)] [Subsingleton (integralSingularHomology 2 A)]
    [Subsingleton (integralSingularHomology 3 B)] [Subsingleton (integralSingularHomology 2 B)] :
    Bijective (coverBoundary A B hA hB hc) := by
  have hzA₃ := ModuleCat.isZero_of_subsingleton (integralSingularHomology 3 A)
  have hzA₂ := ModuleCat.isZero_of_subsingleton (integralSingularHomology 2 A)
  let : IsIso (HomologicalComplex.homologyMap (integralRelativeChainSequence A).g 3) := by
    have hm := ((integralRelativeChainSequence_shortExact A).homology_exact₂ 3).mono_g
      (hzA₃.eq_of_src _ _)
    have he := ((integralRelativeChainSequence_shortExact A).homology_exact₃ 3 2 (by simp)).epi_f
      (hzA₂.eq_of_tgt _ _)
    exact isIso_of_mono_of_epi _
  let eA := (asIso (HomologicalComplex.homologyMap (integralRelativeChainSequence A).g 3)).toLinearEquiv
  let eB := ((integralRelativeChainSequence_shortExact (subspaceIntersection A B)).δIso
      3 2 (by simp) (ModuleCat.isZero_of_subsingleton (integralSingularHomology 3 B))
      (ModuleCat.isZero_of_subsingleton (integralSingularHomology 2 B))).toLinearEquiv
  exact eB.bijective.comp
    ((integralRelativeOpenExcisionIso 3 A B hA hB hc).toLinearEquiv.symm.bijective.comp eA.bijective)

private theorem firstEquiv_bijective
    (e : integralSingularHomology 3 ActualSusp ≃ₗ[ℤ] integralSingularHomology 2 ExactTorus)
    (l : integralSingularHomology 3 ActualSusp ≃ₗ[ℤ] integralSingularHomology 2 ActualMiddle)
    (r : integralSingularHomology 2 ActualMiddle ≃ₗ[ℤ] integralSingularHomology 2 ExactTorus)
    (_h : e = l.trans r) : Bijective l := l.bijective

private theorem target_cover_bijective :
    Bijective (coverBoundary low high low_open' high_open' target_cover) := by
  have h := firstEquiv_bijective lowerFirstTorusBoundary _ _ (by
    unfold lowerFirstTorusBoundary
    rfl)
  exact h

private def overlapMap {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X,Y)) {A B : Set X} {A' B' : Set Y}
    (hfA : MapsTo f A A') (hfB : MapsTo f B B') :
    C(subspaceIntersection A B,subspaceIntersection A' B') :=
  singularPairRestriction (singularPairRestriction f hfB) (fun _ hx => hfA hx)

private theorem coverBoundary_natural {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X,Y)) {A B : Set X} {A' B' : Set Y}
    (hA : IsOpen A) (hB : IsOpen B) (hc : A ∪ B = univ)
    (hA' : IsOpen A') (hB' : IsOpen B') (hc' : A' ∪ B' = univ)
    (hfA : MapsTo f A A') (hfB : MapsTo f B B') (a : integralSingularHomology 3 X) :
    coverBoundary A' B' hA' hB' hc' (integralSingularHomologyMap 3 f a) =
      integralSingularHomologyMap 2 (overlapMap f hfA hfB) (coverBoundary A B hA hB hc a) := by
  let fB := singularPairRestriction f hfB
  let hfI : MapsTo fB (subspaceIntersection A B) (subspaceIntersection A' B') :=
    fun _ hx => hfA hx
  let e := (integralRelativeOpenExcisionIso 3 A B hA hB hc).toLinearEquiv
  let e' := (integralRelativeOpenExcisionIso 3 A' B' hA' hB' hc').toLinearEquiv
  have hcomp : (integralRelativeHomologyMap 3 f hfA).comp e.toLinearMap =
      e'.toLinearMap.comp (integralRelativeHomologyMap 3 fB hfI) := by
    change (integralRelativeHomologyMap 3 f hfA).comp
        (integralRelativeHomologyMap 3 (singularSubspaceInclusion B)
          (subspaceIntersection_mapsTo A B)) =
      (integralRelativeHomologyMap 3 (singularSubspaceInclusion B')
          (subspaceIntersection_mapsTo A' B')).comp (integralRelativeHomologyMap 3 fB hfI)
    rw [← integralRelativeHomologyMap_comp, ← integralRelativeHomologyMap_comp]
    rfl
  have habs : integralAbsoluteToRelative 3 A' (integralSingularHomologyMap 3 f a) =
      integralRelativeHomologyMap 3 f hfA (integralAbsoluteToRelative 3 A a) :=
    LinearMap.congr_fun (integralAbsoluteToRelative_natural 3 f hfA) a
  have hexc : e'.symm (integralRelativeHomologyMap 3 f hfA (integralAbsoluteToRelative 3 A a)) =
      integralRelativeHomologyMap 3 fB hfI (e.symm (integralAbsoluteToRelative 3 A a)) := by
    apply e'.injective
    simpa only [LinearEquiv.apply_symm_apply,LinearMap.comp_apply,LinearEquiv.coe_coe] using
      LinearMap.congr_fun hcomp (e.symm (integralAbsoluteToRelative 3 A a))
  change integralRelativeConnecting 2 _
        (e'.symm (integralAbsoluteToRelative 3 A' (integralSingularHomologyMap 3 f a))) = _
  rw [habs,hexc]
  exact (LinearMap.congr_fun (integralRelativeConnecting_natural 2 fB hfI)
    (e.symm (integralAbsoluteToRelative 3 A a))).symm

private theorem on_front_iff (J : C(JoinClock,ProductDiskRim)) (pin : C(ProductDiskRim,ActualSusp))
    (hpin : ∀ q, pin (J q) = suspend q)
    (hClock : ∀ q, ‖(J q).val.2‖ - ‖(J q).val.1‖ = 2 * (q.1 : ℝ) - 1)
    (q : JoinClock) : J q ∈ pin ⁻¹' low ↔ J q ∈ front := by
  change (pin (J q) ∈ low ↔ (J q).val.1 ≠ 0)
  rw [hpin]
  change (q.1 : ℝ) < 1 ↔ (J q).val.1 ≠ 0
  have hm : max ‖(J q).val.1‖ ‖(J q).val.2‖ = 1 := (J q).property
  have hn := (max_le_iff.mp hm.le).2
  constructor
  · intro h hz
    have hh : ‖(J q).val.2‖ = 1 := by simpa [hz,max_eq_right (norm_nonneg _)] using hm
    have hc := hClock q
    rw [hz,norm_zero,hh] at hc
    linarith
  · intro h
    have hc := hClock q
    have hp : 0 < ‖(J q).val.1‖ := norm_pos_iff.mpr h
    linarith

private theorem on_back_iff (J : C(JoinClock,ProductDiskRim)) (pin : C(ProductDiskRim,ActualSusp))
    (hpin : ∀ q, pin (J q) = suspend q)
    (hClock : ∀ q, ‖(J q).val.2‖ - ‖(J q).val.1‖ = 2 * (q.1 : ℝ) - 1)
    (q : JoinClock) : J q ∈ pin ⁻¹' high ↔ J q ∈ back := by
  change (pin (J q) ∈ high ↔ (J q).val.2 ≠ 0)
  rw [hpin]
  change 0 < (q.1 : ℝ) ↔ (J q).val.2 ≠ 0
  have hm : max ‖(J q).val.1‖ ‖(J q).val.2‖ = 1 := (J q).property
  have hn := (max_le_iff.mp hm.le).1
  constructor
  · intro h hz
    have hh : ‖(J q).val.1‖ = 1 := by simpa [hz,max_eq_left (norm_nonneg _)] using hm
    have hc := hClock q
    rw [hz,norm_zero,hh] at hc
    linarith
  · intro h
    have hc := hClock q
    have hp : 0 < ‖(J q).val.2‖ := norm_pos_iff.mpr h
    linarith

private def unnest {X : Type} [TopologicalSpace X] (A B : Set X) :
    subspaceIntersection A B ≃ₜ (A ∩ B : Set X) where
  toFun x := ⟨x.val.val,x.property,x.val.property⟩
  invFun x := ⟨⟨x.val,x.property.2⟩,x.property.1⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

private theorem on_interior_injective (J : C(JoinClock,ProductDiskRim)) (pin : C(ProductDiskRim,ActualSusp))
    (hJ : Surjective J) (hpin : ∀ q, pin (J q) = suspend q) :
    Injective ((low ∩ high : Set ActualSusp).restrictPreimage pin) := by
  rintro ⟨x,hx⟩ ⟨y,hy⟩ hxy
  obtain ⟨q,rfl⟩ := hJ x
  obtain ⟨r,rfl⟩ := hJ y
  have hσ : suspCoords q = suspCoords r := by
    have hh : pin (J q) = pin (J r) := congrArg Subtype.val hxy
    rw [hpin,hpin] at hh
    exact congrArg Subtype.val hh
  have ht : q.1 = r.1 := congrArg (fun (z : unitInterval × E2 × E2) => z.1) hσ
  have hq : (suspend q) ∈ low ∩ high := by
    rw [← hpin]
    exact hx
  have hs : pinch q.1 ≠ 0 := (mul_pos hq.2 (sub_pos.mpr hq.1)).ne'
  have hFirst := congrArg (fun s => s.2.1) hσ
  have hSecond := congrArg (fun s => s.2.2) hσ
  change pinch q.1 • circlePoint q.2.1 = pinch r.1 • circlePoint r.2.1 at hFirst
  change pinch q.1 • circlePoint q.2.2 = pinch r.1 • circlePoint r.2.2 at hSecond
  rw [← ht] at hFirst hSecond
  have hz := KnotHolonomy.Family.KnotBoundaryTorus.circleCoordinates_injective
    (smul_right_injective E2 hs hFirst)
  have hw := KnotHolonomy.Family.KnotBoundaryTorus.circleCoordinates_injective
    (smul_right_injective E2 hs hSecond)
  exact Subtype.ext (congrArg J (Prod.ext ht (Prod.ext hz hw)))

private def overlapHomeo (J : C(JoinClock,ProductDiskRim)) (pin : C(ProductDiskRim,ActualSusp))
    (hJ : Surjective J) (hQ : IsQuotientMap pin) (hpin : ∀ q, pin (J q) = suspend q) :
    subspaceIntersection (pin ⁻¹' low) (pin ⁻¹' high) ≃ₜ ActualMiddle := by
  let f := (low ∩ high : Set ActualSusp).restrictPreimage pin
  have hf := hQ.restrictPreimage_isOpen (low_open'.inter high_open')
  have hj := on_interior_injective J pin hJ hpin
  let e := (⟨hf.continuous,hf.isCoinducing.isOpenMap_of_injective hj, hj,hf.surjective⟩ :
    IsHomeomorph f).homeomorph f
  have he : (pin ⁻¹' low) ∩ (pin ⁻¹' high) = pin ⁻¹' (low ∩ high) := rfl
  exact (unnest _ _).trans ((Homeomorph.setCongr he).trans (e.trans (unnest low high).symm))

/-- On the specified rim quotient the degree-three map is bijective. The two
source halves retract to the two (not collapsed) circle axes; the open overlap
is carried homeomorphically to the target overlap, with the same clock and angles. -/
private theorem actual_pinch_homology_three_bijective (J : C(JoinClock,ProductDiskRim)) (pin : C(ProductDiskRim,ActualSusp))
    (hJ : IsQuotientMap J) (hQ : IsQuotientMap pin)
    (hpin : ∀ q, pin (J q) = suspend q)
    (hClock : ∀ q, ‖(J q).val.2‖ - ‖(J q).val.1‖ = 2 * (q.1 : ℝ) - 1) :
    Bijective (integralSingularHomologyMap 3 pin) := by
  let A := pin ⁻¹' low
  let B := pin ⁻¹' high
  have hA : IsOpen A := low_open'.preimage pin.continuous
  have hB : IsOpen B := high_open'.preimage pin.continuous
  have hc : A ∪ B = univ := by change pin ⁻¹' (low ∪ high) = univ; rw [target_cover,preimage_univ]
  have hfront : A = front := by
    ext x
    obtain ⟨q,rfl⟩ := hJ.surjective x
    exact on_front_iff J pin hpin hClock q
  have hback : B = back := by
    ext x
    obtain ⟨q,rfl⟩ := hJ.surjective x
    exact on_back_iff J pin hpin hClock q
  let : Subsingleton (integralSingularHomology 3 A) := hfront ▸ (rimHalfVanishing 3 (by decide) (by decide)).1
  let : Subsingleton (integralSingularHomology 2 A) := hfront ▸ (rimHalfVanishing 2 (by decide) (by decide)).1
  let : Subsingleton (integralSingularHomology 3 B) := hback ▸ (rimHalfVanishing 3 (by decide) (by decide)).2
  let : Subsingleton (integralSingularHomology 2 B) := hback ▸ (rimHalfVanishing 2 (by decide) (by decide)).2
  have hs := source_cover_bijective A B hA hB hc
  have ht := target_cover_bijective
  let e := integralSingularHomologyHomotopyEquiv 2 (overlapHomeo J pin hJ.surjective hQ hpin).toHomotopyEquiv
  have he : ∀ a, coverBoundary low high low_open' high_open' target_cover
        (integralSingularHomologyMap 3 pin a) = e (coverBoundary A B hA hB hc a) := by
    intro a
    have hn := coverBoundary_natural pin hA hB hc low_open' high_open' target_cover
      (show MapsTo pin A low from fun _ hx => hx) (show MapsTo pin B high from fun _ hx => hx) a
    exact hn
  exact ((ht.of_comp_iff' _).mp (show Bijective (coverBoundary low high low_open' high_open' target_cover ∘
    integralSingularHomologyMap 3 pin) from
      (show coverBoundary low high low_open' high_open' target_cover ∘ integralSingularHomologyMap 3 pin =
          e ∘ coverBoundary A B hA hB hc from funext he).symm ▸ e.bijective.comp hs))


private def originalChartIso :
    integralRelativeHomology 4 ({0}ᶜ : Set P) ≅ integralRelativeHomology 4 puncturedE4 := by
  let e : E4 ≃L[ℝ] P :=
    ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.equiv
      ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.prod
        (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis)
      (finSumFinEquiv (m := 2) (n := 2)).symm).toContinuousLinearEquiv
  exact integralRelativeHomologyHomeomorphIso 4 e.symm.toHomeomorph
    ({0}ᶜ : Set P) puncturedE4
    (by
      intro y hy he
      change e.symm y = 0 at he
      exact hy (mem_singleton_iff.mpr (e.symm.injective (he.trans (map_zero _).symm))))
    (by
      intro y hy he
      change e y = 0 at he
      exact hy (mem_singleton_iff.mpr (e.injective (he.trans (map_zero _).symm))))

private theorem exterior_into_puncture :
    MapsTo (ContinuousMap.id P) ProductDiskExterior ({0}ᶜ : Set P) :=
  fun _ hx hz => hx ((mem_singleton_iff.mp hz).symm ▸ Metric.mem_closedBall_self zero_le_one)

private theorem clamp_matches_radial :
    radialSource.comp (singularPairRestriction (ContinuousMap.id P) exterior_into_puncture) =
      outerRim := by
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  change (radialSource (singularPairRestriction (ContinuousMap.id P) exterior_into_puncture x) : P) = _
  rw [radialSource_apply]
  have hx : 1 < ‖x.val‖ :=
    lt_of_not_ge (fun hf => x.property (by simpa only [Metric.mem_closedBall,dist_zero_right] using hf))
  change ‖x.val‖⁻¹ • x.val = (max 1 ‖x.val‖)⁻¹ • x.val
  rw [max_eq_right hx.le]

private theorem original_rim_is_basis :
    ∃ e : ℤ ≃ₗ[ℤ] integralSingularHomology 3 Rim, e 1 = orderedProductRimClass := by
  let localE := integralEuclideanLocalTopZeroEquiv E4 2 (by simp [E4])
  let d := integralRelativeConnectingEquivOfContractible 3 (by decide) ({0}ᶜ : Set P)
  let r := integralSingularHomologyHomotopyEquiv 3
    ((puncturedSpaceSphereHomotopyEquiv P).trans (Homeomorph.setCongr sphere_eq_rim).toHomotopyEquiv)
  let e := ((localE.symm.trans originalChartIso.toLinearEquiv.symm).trans d).trans r
  refine ⟨e,?_⟩
  let g := integralClosedBallLocalHomologyIso 4 (0 : P) 1 zero_le_one
  have hg : integralRelativeHomologyMap 4 (ContinuousMap.id P) exterior_into_puncture
      orderedProductClass = originalChartIso.inv.hom targetGenerator := by
    rw [← integralClosedBallLocalHomologyIso_hom 4 (0 : P) 1 zero_le_one]
    change g.toLinearEquiv (g.toLinearEquiv.symm (originalChartIso.inv.hom targetGenerator)) =
      originalChartIso.inv.hom targetGenerator
    exact g.toLinearEquiv.apply_symm_apply _
  change integralSingularHomologyMap 3 radialSource
      (integralRelativeConnecting 3 ({0}ᶜ : Set P) (originalChartIso.inv.hom targetGenerator)) = _
  rw [← hg]
  have hnat : integralSingularHomologyMap 3
        (singularPairRestriction (ContinuousMap.id P) exterior_into_puncture)
        (integralRelativeConnecting 3 ProductDiskExterior orderedProductClass) =
      integralRelativeConnecting 3 ({0}ᶜ : Set P)
        (integralRelativeHomologyMap 4 (ContinuousMap.id P) exterior_into_puncture orderedProductClass) :=
    LinearMap.congr_fun (integralRelativeConnecting_natural 3 (ContinuousMap.id P) exterior_into_puncture) _
  rw [← hnat,← LinearMap.comp_apply,← integralSingularHomologyMap_comp,clamp_matches_radial]
  rfl

/-- The actual lower-first torus class is the image of the given ordered
local class under a composite of isomorphisms, hence a generator over ℤ.
This fixes a basis from that very class, without claiming its comparison
sign against a different singular two-triangle representative. -/
private theorem actual_lower_first_torus_class_generates
    (J : C(JoinClock,ProductDiskRim)) (pin : C(ProductDiskRim,ActualSusp))
    (hJ : IsQuotientMap J) (hQ : IsQuotientMap pin)
    (hPin : ∀ q, pin (J q) = suspend q)
    (hClock : ∀ q, ‖(J q).val.2‖ - ‖(J q).val.1‖ = 2 * (q.1 : ℝ) - 1) :
    ∃ e : ℤ ≃ₗ[ℤ] integralSingularHomology 2 ExactTorus,
      e 1 = lowerFirstTorusBoundary (integralSingularHomologyMap 3 pin orderedProductRimClass) := by
  obtain ⟨er,hr⟩ := original_rim_is_basis
  let ep := LinearEquiv.ofBijective (integralSingularHomologyMap 3 pin)
    (actual_pinch_homology_three_bijective J pin hJ hQ hPin hClock)
  refine ⟨(er.trans ep).trans lowerFirstTorusBoundary,?_⟩
  change lowerFirstTorusBoundary (integralSingularHomologyMap 3 pin (er 1)) = _
  rw [hr]


/-- The original physical B4415M quotient of the specified immersed disk
carries its original ordered rim class to a primitive lower-first torus class.
The original same-coordinate independence belongs to this same class. -/
theorem the_same_physical_rim_quotient_has_its_primitive_torus_class
    (m : ℕ) (hm : 2 ≤ m) (x : ParameterInterval m) (_hx : x ∈ spectralParameters m)
      (ν ell : ℕ) (_hν : 0 < (ν : ℝ)) (_hνx : (ν : ℝ) * x.val = (ell : ℝ))
    (d : ImmersedDisk (OrientedDoubleTwistEmbedding.actualRepresentative m)) :
    let K := OrientedDoubleTwistEmbedding.actualRepresentative m
      ∃ (η : ℝ) (p : C(Circle,Circle)), 0 < η ∧
        ∀ t : ℝ, 0 < t → t < η →
          ∃ (P : C(Circle,Complement K)) (J : C(JoinClock,ProductDiskRim))
            (pin : C(ProductDiskRim,ActualSusp)),
            (∀ z, (P z : S3) = tubeMap K (z,t • circlePoint (p z))) ∧
            IsQuotientMap J ∧ IsQuotientMap pin ∧
            (∀ q : JoinClock, (J q : ProductDiskSpace) =
              ((min 1 (2 * (1 - (q.1 : ℝ)))) • circlePoint q.2.1,
                (min 1 (2 * (q.1 : ℝ))) • circlePoint q.2.2)) ∧
            (∀ q : JoinClock, pin (J q) = suspend q) ∧
            (∀ q : JoinClock, ‖(J q).val.2‖ - ‖(J q).val.1‖ = 2 * (q.1 : ℝ) - 1) ∧
            Bijective (integralSingularHomologyMap 3 pin) ∧
            let tau := lowerFirstTorusBoundary (integralSingularHomologyMap 3 pin orderedProductRimClass)
            (∀ (J' : C(JoinClock,ProductDiskRim)) (pin' : C(ProductDiskRim,ActualSusp)),
              (∀ q, (J' q : ProductDiskSpace) = (J q : ProductDiskSpace)) →
              (∀ q, (pin' (J' q)).val = (suspend q).val) →
              lowerFirstTorusBoundary (integralSingularHomologyMap 3 pin' orderedProductRimClass) = tau) ∧
            ∃ e : ℤ ≃ₗ[ℤ] integralSingularHomology 2 ExactTorus, e 1 = tau := by
  intro K
  obtain ⟨_,p,_,_,_,_,_,_,_,_,η,_,_,_,_,_,_,hη,_,_,hEvery⟩ :=
    the_same_original_rim_class_has_its_actual_torus_boundary m hm x _hx ν ell _hν _hνx d
  refine ⟨η,p,hη,?_⟩
  intro t ht htη
  obtain ⟨_,P,_,_,_,_,_,_,hTubeMap,_,_,_,
    _,_,_,_,_,_,_,_,_,_,_,_,_,_,
    J,hJ,hJread,_,hClock,_,_,_,_,_,_,_,_,_,_,_,
    pin,hPinQ,hPinRead,_,_,_,_,_,hUnique,_⟩ := hEvery t ht htη
  have hPin : ∀ q : JoinClock, pin (J q) = suspend q :=
    fun q => Subtype.ext (hPinRead q)
  exact ⟨P,J,pin,hTubeMap,hJ,hPinQ,hJread,hPin,hClock,
    actual_pinch_homology_three_bijective J pin hJ hPinQ hPin hClock, hUnique,
    actual_lower_first_torus_class_generates J pin hJ hPinQ hPin hClock⟩

end KnotHolonomy.ProofExecution20261113.OriginalOrderedRimPinchPreservesItsPrimitiveClass
