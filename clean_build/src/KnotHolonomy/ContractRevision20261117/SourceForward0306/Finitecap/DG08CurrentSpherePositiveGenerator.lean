import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG08CurrentSphereMVBoundary
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory Limits AlgebraicTopology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08
open KnotHolonomy.Geometry.SurfaceHomology KnotHolonomy.Topology.SingularLoopClass
open KnotHolonomy.Topology.SingularLoopNaturality
open CurrentSphereGeometry CurrentSphereCoverChains CurrentSphereCycle CurrentSphereSmallCycle
open CurrentMVShortExact CurrentSphereMVBoundary

private abbrev Mid := chainComplexQ sphereNorthOpen ⊞ chainComplexQ sphereSouthOpen
private abbrev nu := (biprod.inl : chainComplexQ sphereNorthOpen ⟶ Mid)
private abbrev su := (biprod.inr : chainComplexQ sphereSouthOpen ⟶ Mid)
private abbrev ol := chainMap (ContinuousMap.inclusion
  (Set.inter_subset_left (s:=sphereNorthOpen) (t:=sphereSouthOpen)))
private abbrev oright := chainMap (ContinuousMap.inclusion
  (Set.inter_subset_right (s:=sphereNorthOpen) (t:=sphereSouthOpen)))

private def spherePairLift : rationalCoefficient ⟶ Mid.X 2 :=
  northOpenMembrane ≫ nu.f 2 + negativeSouthOpenMembrane ≫ su.f 2

private theorem spherePairLift_image :
    spherePairLift ≫ currentSphereMVComplex.g.f 2 =
      currentSmallSphereCycle ≫ currentSphereSmallComplex.iCycles 2 := by
  rw [currentSmallSphereCycle_i]
  unfold spherePairLift sphereSmallSignedChain
  change _ ≫ (biprod.desc northSmallChain southSmallChain).f 2 = _
  rw [Preadditive.add_comp,Category.assoc,Category.assoc,←HomologicalComplex.comp_f,
    ←HomologicalComplex.comp_f,biprod.inl_desc,biprod.inr_desc]

private theorem sphereLoopNorthChain :
    loopCycle positiveOverlapLoop ≫ (chainComplexQ SphereOverlap).iCycles 1 ≫ ol.f 1 =
      loopCycle currentPositiveEquatorLoop ≫ (chainComplexQ currentDoublePuncturedSphere).iCycles 1 ≫
        (chainMap sphereEquatorNorthInclusion).f 1 := by
  let a : C(currentDoublePuncturedSphere,SphereOverlap) :=
    ⟨overlapHomeomorph,overlapHomeomorph.continuous⟩
  have h : pathChain currentPositiveEquatorLoop ≫ (chainMap a).f 1 =
      pathChain positiveOverlapLoop := by
    rw [pathChain_map]
    rfl
  rw [←Category.assoc,←Category.assoc,loopCycle_iCycles,loopCycle_iCycles,←h,Category.assoc,
    ←HomologicalComplex.comp_f]
  have hu : chainMap a ≫ ol = chainMap sphereEquatorNorthInclusion := by
    let F := (SSet.chainComplexFunctor (ModuleCat ℚ)).obj rationalCoefficient
    change F.map (TopCat.toSSet.map (TopCat.ofHom a)) ≫
      F.map (TopCat.toSSet.map (TopCat.ofHom _)) =
        F.map (TopCat.toSSet.map (TopCat.ofHom sphereEquatorNorthInclusion))
    rw [←Functor.map_comp,←Functor.map_comp]
    rfl
  rw [hu]

private theorem sphereLoopSouthChain :
    loopCycle positiveOverlapLoop ≫ (chainComplexQ SphereOverlap).iCycles 1 ≫ oright.f 1 =
      loopCycle currentPositiveEquatorLoop ≫ (chainComplexQ currentDoublePuncturedSphere).iCycles 1 ≫
        (chainMap sphereEquatorSouthInclusion).f 1 := by
  let a : C(currentDoublePuncturedSphere,SphereOverlap) :=
    ⟨overlapHomeomorph,overlapHomeomorph.continuous⟩
  have h : pathChain currentPositiveEquatorLoop ≫ (chainMap a).f 1 =
      pathChain positiveOverlapLoop := by
    rw [pathChain_map]
    rfl
  rw [←Category.assoc,←Category.assoc,loopCycle_iCycles,loopCycle_iCycles,←h,Category.assoc,
    ←HomologicalComplex.comp_f]
  have hu : chainMap a ≫ oright = chainMap sphereEquatorSouthInclusion := by
    let F := (SSet.chainComplexFunctor (ModuleCat ℚ)).obj rationalCoefficient
    change F.map (TopCat.toSSet.map (TopCat.ofHom a)) ≫
      F.map (TopCat.toSSet.map (TopCat.ofHom _)) =
        F.map (TopCat.toSSet.map (TopCat.ofHom sphereEquatorSouthInclusion))
    rw [←Functor.map_comp,←Functor.map_comp]
    rfl
  rw [hu]

private theorem spherePairLift_boundary :
    spherePairLift ≫ Mid.d 2 1 =
      loopCycle positiveOverlapLoop ≫ (chainComplexQ SphereOverlap).iCycles 1 ≫
        currentSphereMVComplex.f.f 1 := by
  have h : currentSphereMVComplex.f = ol ≫ nu - oright ≫ su := by
    change biprod.lift ol (-oright) = _
    apply biprod.hom_ext <;> simp
  unfold spherePairLift
  rw [Preadditive.add_comp,Category.assoc,Category.assoc,nu.comm 2 1,su.comm 2 1,
    ←Category.assoc,←Category.assoc,northOpenMembrane_boundary,negativeSouthOpenMembrane_boundary,
    ←sphereLoopNorthChain,←sphereLoopSouthChain,h]
  simp only [Preadditive.neg_comp,Preadditive.comp_sub,Category.assoc,sub_eq_add_neg]
  rfl

theorem currentSphereMembraneClass_actual_boundary :
    sphereMembraneClass ≫ currentSphereMVδ = loopClassMap positiveOverlapLoop := by
  rw [←currentSmallSphereClass_ambient,Category.assoc,Category.assoc,currentSphereSmallInclusion_delta]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  apply currentSphereMVShortExact.moduleCat_δ_homologyπ 2 1 rfl
    (currentSmallSphereCycle.hom z) (spherePairLift.hom z) ?_
    ((loopCycle positiveOverlapLoop).hom z) ?_
  · exact congrArg (fun f => f.hom z) spherePairLift_image
  · exact (congrArg (fun f => f.hom z) spherePairLift_boundary).symm

/-- The actual sphere source chain is the positive rational H₂ generator:
the actual Mayer–Vietoris connecting isomorphism takes it to the literal
positive equator, whose class is the normalized +1 generator. -/
theorem currentSphereMembraneClass_isIso : IsIso sphereMembraneClass := by
  letI := currentSphereMVδ_isIso
  letI := positiveOverlapLoopClass_isIso
  have he : sphereMembraneClass = loopClassMap positiveOverlapLoop ≫ inv currentSphereMVδ := by
    rw [←currentSphereMembraneClass_actual_boundary,Category.assoc]
    simp
  rw [he]
  infer_instance

def currentSpherePositiveRationalIso : rationalCoefficient ≅
    (chainComplexQ Sphere2).homology 2 :=
  @asIso _ _ _ _ sphereMembraneClass currentSphereMembraneClass_isIso

#print axioms currentSphereMembraneClass_actual_boundary
#print axioms currentSpherePositiveRationalIso
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08
