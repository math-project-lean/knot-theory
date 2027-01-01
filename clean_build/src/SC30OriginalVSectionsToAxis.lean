import SC30LabelSeparatedBandCycles
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set Function Topology CategoryTheory
open scoped unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.Geometry KnotHolonomy.ContractRevision20261109
open KnotHolonomy.Geometry.SurfaceHomology
open KnotHolonomy.Topology.SingularLoopClass KnotHolonomy.Topology.SingularLoopNaturality
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapSlitContraction SourceActualCapCyclicCover SourceCapBranchedCarrier
open SourceActualCapIntrinsicCollar
open CurrentSphereGeometry CurrentSphereCycle CurrentFreeMembrane CurrentLoopCircle


open SourceActualCapInteriorModel SourceCapFilledChartedSpace GC01 CurrentCoefficients
open scoped ContDiff Manifold
open SourceActualCapRadialCurtain SourceCapBranchedTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) 
open SourceCurtainSlitBaseRetraction SourceCurtainPolarNeighborhood SourceCurtainShiftedRibbon
open SeifertRadialPushIn (unitDirection unitDirection_smul_sphere norm_smul_sphere smul_sphere_ne_zero)
variable (n : ℕ) (hn : 0<n) (j : Fin n)
private abbrev rr (a : CapSurface x) := capRadialScale x d a
private def frac (a : CapSurface x) : ℝ := (1/3) / rr x d a
private theorem frac_pos (a : CapSurface x) : 0 < frac x d a := div_pos (by norm_num) (capRadialScale_pos x d a)
private theorem frac_lt (a : CapSurface x) : frac x d a < 1 := by
  apply (div_lt_one (capRadialScale_pos x d a)).mpr
  linarith [(capRadialScale_bounds x d a).1]
private theorem frac_scale (a : CapSurface x) : frac x d a * rr x d a = 1/3 := div_mul_cancel₀ _ (capRadialScale_pos x d a).ne'
private theorem frac_cont : Continuous (frac x d) := by
  apply continuous_const.div _ (fun a => (capRadialScale_pos x d a).ne')
  have h : (fun a : CapSurface x => ‖(sourceCap x d).map a‖) = rr x d := funext (capMap_norm_eq_radialScale x d)
  change Continuous (rr x d)
  rw [←h]
  exact (sourceCap x d).map.contMDiff.continuous.norm
private def tau (t : unitInterval) (a : CapSurface x) : unitInterval :=
  ⟨frac x d a + (1-frac x d a)*t.val, by
    constructor
    · exact add_nonneg (frac_pos x d a).le (mul_nonneg (sub_nonneg.mpr (frac_lt x d a).le) t.property.1)
    · nlinarith [mul_nonneg (sub_nonneg.mpr (frac_lt x d a).le) (sub_nonneg.mpr t.property.2)]⟩
private theorem tau_cont : Continuous (fun q : unitInterval × CapSurface x => tau x d q.1 q.2) := by
  exact ((frac_cont x d |>.comp continuous_snd).add ((continuous_const.sub ((frac_cont x d).comp continuous_snd)).mul (continuous_subtype_val.comp continuous_fst))).subtype_mk _
private def cylinder := fun q : unitInterval × CapSurface x => currentRadialFilledMap x d n hn
  (currentNumberedRadialSheet x d n hn j) (q.2,tau x d q.1 q.2)
private theorem cylinder_in_V (t : unitInterval) (a : CapSurface x) :
    cylinder x d n hn j (t,a) ∈ originalWholeV x d n := by
  change capBranchedProjection x d n (currentRadialFilledMap x d n hn _ _) ∈ curtainBallNeighborhood x d
  rw [currentRadialFilledMap_projection]
  change (tau x d t a).val • (sourceCap x d).map a ∈ curtainAmbientNeighborhood x d
  rw [(sourceCap x d).formula]
  change (tau x d t a).val • (rr x d a • (sourceCapSphereEmbedding x d a:E4)) ∈ _
  rw [smul_smul]
  let r := (tau x d t a).val * rr x d a
  have h0 : frac x d a ≤ (tau x d t a).val := le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr (frac_lt x d a).le) t.property.1)
  have h : 1/3 ≤ r := (frac_scale x d a) ▸ mul_le_mul_of_nonneg_right h0 (capRadialScale_pos x d a).le
  have hr : 0 < r := by linarith
  change r • (sourceCapSphereEmbedding x d a:E4) ∈ curtainAmbientNeighborhood x d
  refine ⟨⟨smul_sphere_ne_zero _ hr _,?_⟩,?_⟩
  · rw [unitDirection_smul_sphere _ hr]
    exact shiftedRibbonHomeomorph_contains_original_surface x d (mem_range_self a)
  · change 1/4 < ‖r • (sourceCapSphereEmbedding x d a:E4)‖
    rw [norm_smul_sphere _ hr]
    linarith
private def cylinderV : C(unitInterval × CapSurface x,originalWholeV x d n) :=
  ⟨fun q => ⟨cylinder x d n hn j q,cylinder_in_V x d n hn j q.1 q.2⟩,
    ((currentRadialFilledMap x d n hn _).continuous.comp (continuous_snd.prodMk (tau_cont x d))).subtype_mk _⟩
def physicalAxisInV : C(CapSurface x,originalWholeV x d n) := ⟨fun a => ⟨_,originalWholeV_contains_axis x d n a⟩,
  (actualBranchMouth_continuous x d n).subtype_mk _⟩
private theorem cylinderV_one (a : CapSurface x) : cylinderV x d n hn j (1,a) = physicalAxisInV x d n a := by
  apply Subtype.ext
  have h : tau x d 1 a = 1 := by apply Subtype.ext;change _ + _ * 1 = 1;ring
  change currentRadialFilledMap x d n hn _ (a,tau x d 1 a) = _
  rw [h,currentRadialFilledMap_axis]
  rfl
private theorem cylinderV_zero (a : CapSurface x) : cylinderV x d n hn j (0,a) = sectionInV x d n hn j a := by
  apply Subtype.ext
  have h : (tau x d 0 a).val = frac x d a := by change _ + _ * 0 = _;ring
  change currentRadialFilled x d n _ (a,tau x d 0 a) = _
  rw [currentRadialFilled_interior x d n _ _ (h.trans_lt (frac_lt x d a)),originalRadial_is_exact_whole_sheet]
  apply congrArg (capCoverInclusion x d n)
  apply congrArg (wholeSlitSheet x d n _)
  apply Subtype.ext
  change (tau x d 0 a).val • (sourceCap x d).map a = (1/3:ℝ) • _
  rw [h,(sourceCap x d).formula]
  change frac x d a • (rr x d a • (sourceCapSphereEmbedding x d a:E4)) = _
  rw [smul_smul,frac_scale]
def physicalSectionToAxis (j : Fin n) : (sectionInV x d n hn j).Homotopy (physicalAxisInV x d n) :=
  ⟨cylinderV x d n hn j, cylinderV_zero x d n hn j, cylinderV_one x d n hn j⟩
theorem physicalSectionH1EqualsAxis : H1Functor.map (TopCat.ofHom (sectionInV x d n hn j)) =
    H1Functor.map (TopCat.ofHom (physicalAxisInV x d n)) :=
  TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor
    (C := ModuleCat ℚ) (X := TopCat.of (CapSurface x)) (Y := TopCat.of (originalWholeV x d n))
    (f := TopCat.ofHom (sectionInV x d n hn j)) (g := TopCat.ofHom (physicalAxisInV x d n))
    (physicalSectionToAxis x d n hn j) rationalCoefficient 1
open CategoryTheory.Limits CurrentMVShortExact
open scoped BigOperators
variable (p : ℕ)
private abbrev N := p+1
private abbrev num := currentNumberedRadialSheet x d (N p) (Nat.zero_lt_succ p)
private abbrev cf := CurrentRadialOriginFiber x d (N p) → Fin 2 → ℚ
private abbrev V := originalWholeV x d (N p)
private abbrev U := slitOpenPart x d (N p)
private abbrev seq := originalMVSeq x d (N p)
private abbrev H := HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.down ℕ) 1
theorem signedVArm_unprojected (a : cf x d p) :
    originalSignedVArm x d p a =
    -((H1Functor.map (TopCat.ofHom (physicalAxisInV x d (N p)))).hom
      ((currentOriginalOrderedSurfaceBasis x).equivFun.symm (physicalSheetTotal x d p (Fin 2 → ℚ) a))) := by
  unfold originalSignedVArm
  simp_rw [physicalSectionH1EqualsAxis]
  change -(∑ j : Fin (N p), (H1Functor.map (TopCat.ofHom (physicalAxisInV x d (N p)))).hom
    ((currentOriginalOrderedSurfaceBasis x).equivFun.symm (a (num x d p j)))) = -_
  change _ = -((H1Functor.map (TopCat.ofHom (physicalAxisInV x d (N p)))).hom
    ((currentOriginalOrderedSurfaceBasis x).equivFun.symm (∑ j : Fin (N p), a (num x d p j))))
  rw [map_sum,map_sum]
theorem actualBalancedBandCycleBounds (a : cf x d p)
    (ha : a ∈ LinearMap.ker (physicalSheetTotal x d p (Fin 2 → ℚ))) :
    ∃ z : (chainComplexQ (CapFilledCarrier x d (N p))).homology 2,
      (originalWholeCoverδ x d (N p)).hom z = physicalOverlapBandCycle x d p a := by
  let l : (seq x d p).X₂ ⟶ chainComplexQ (U x d p) := biprod.fst
  let r : (seq x d p).X₂ ⟶ chainComplexQ (V x d p) := biprod.snd
  let il : chainComplexQ (U x d p) ⟶ (seq x d p).X₂ := biprod.inl
  let ir : chainComplexQ (V x d p) ⟶ (seq x d p).X₂ := biprod.inr
  let w := physicalOverlapBandCycle x d p a
  let v := (H.map (seq x d p).f).hom w
  have hzU : IsZero (H.obj (chainComplexQ (U x d p))) := trueSlitOpenHigherZero x d (N p) rationalCoefficient 1 (by decide)
  have zl : (H.map l).hom v = 0 := by rw [hzU.eq_of_tgt (H.map l) 0]; rfl
  have zr : (H.map r).hom v = 0 := by
    change (nativeSignedVProjection x d p).hom (physicalOverlapBandCycle x d p a) = 0
    rw [nativeSignedVProjection_eq]
    change -((H1Functor.map _).hom (physicalOverlapBandCycle x d p a)) = 0
    rw [physicalOverlap_signed_V,signedVArm_unprojected,LinearMap.mem_ker.mp ha,map_zero,map_zero,neg_zero]
  have total : l ≫ il + r ≫ ir = 𝟙 _ := biprod.total
  have ht : H.map l ≫ H.map il + H.map r ≫ H.map ir = 𝟙 _ := by
    rw [←H.map_comp,←H.map_comp,←Functor.map_add,total,H.map_id]
  have hv : v = 0 := by
    have q : (H.map il).hom ((H.map l).hom v) + (H.map ir).hom ((H.map r).hom v) = v :=
      ConcreteCategory.congr_hom ht v
    rw [zl,zr,map_zero,map_zero,add_zero] at q
    exact q.symm
  let E := currentSmallCoverChainShortExact (X := TopCat.of (CapFilledCarrier x d (N p))) (U x d p) (V x d p)
  obtain ⟨u,hu⟩ := (ShortComplex.moduleCat_exact_iff _).mp (E.homology_exact₁ 2 1 rfl) w hv
  refine ⟨(originalSmallH2Iso x d (N p)).hom.hom u,?_⟩
  have h := ConcreteCategory.congr_hom (originalSmall_inclusion_delta x d (N p)) u
  exact h.trans hu
private abbrev balanced := LinearMap.ker (physicalSheetTotal x d p (Fin 2 → ℚ))
private abbrev capH := (chainComplexQ (CapFilledCarrier x d (N p))).homology 2
private abbrev overlapH := H1Object ↥(U x d p ∩ V x d p)
def balancedOverlapBandLinear : balanced x d p →ₗ[ℚ] overlapH x d p where
  toFun a := physicalOverlapBandCycle x d p a.val
  map_add' a b := by
    unfold physicalOverlapBandCycle
    change (∑ j : Fin (N p), (H1Functor.map (TopCat.ofHom (physicalOverlapSection x d p j))).hom
      ((currentOriginalOrderedSurfaceBasis x).equivFun.symm (a.val (num x d p j) + b.val (num x d p j)))) = _
    simp only [map_add,Finset.sum_add_distrib]
  map_smul' c a := by
    unfold physicalOverlapBandCycle
    change (∑ j : Fin (N p), (H1Functor.map (TopCat.ofHom (physicalOverlapSection x d p j))).hom
      ((currentOriginalOrderedSurfaceBasis x).equivFun.symm (c • a.val (num x d p j)))) = _
    simp only [map_smul,←Finset.smul_sum]
    rfl
def balancedBandLift : balanced x d p →ₗ[ℚ] capH x d p :=
  (Module.Basis.ofVectorSpace ℚ (balanced x d p)).constr ℚ (fun i =>
    let a := Module.Basis.ofVectorSpace ℚ (balanced x d p) i
    (actualBalancedBandCycleBounds x d p a.val a.property).choose)
theorem balancedBandLift_boundary : (originalWholeCoverδ x d (N p)).hom.comp (balancedBandLift x d p) =
    balancedOverlapBandLinear x d p := by
  apply (Module.Basis.ofVectorSpace ℚ (balanced x d p)).ext
  intro i
  simp only [LinearMap.comp_apply,balancedBandLift,Module.Basis.constr_basis]
  exact (actualBalancedBandCycleBounds x d p _ ((Module.Basis.ofVectorSpace ℚ (balanced x d p)) i).property).choose_spec
theorem balancedBandLift_injective : Function.Injective (balancedBandLift x d p) := by
  intro a b h
  apply Subtype.ext
  apply physicalOverlapBandCycle_injective x d p
  change balancedOverlapBandLinear x d p a = balancedOverlapBandLinear x d p b
  rw [←balancedBandLift_boundary]
  exact congrArg ((originalWholeCoverδ x d (N p)).hom) h
theorem actualFilledBandSubspaceDimension : Module.finrank ℚ (LinearMap.range (balancedBandLift x d p)) = p*2 := by
  rw [←(LinearEquiv.ofInjective (balancedBandLift x d p) (balancedBandLift_injective x d p)).finrank_eq]
  exact physicalTwoBandSheetNullity x d p
#print axioms actualFilledBandSubspaceDimension
#print axioms balancedBandLift_boundary
#print axioms actualBalancedBandCycleBounds
#print axioms physicalSectionH1EqualsAxis
#print axioms physicalSectionToAxis
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08
