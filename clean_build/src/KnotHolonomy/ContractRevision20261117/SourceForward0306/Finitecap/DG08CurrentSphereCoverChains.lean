import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG08CurrentPuncturedSphere
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory Limits AlgebraicTopology Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08.CurrentSphereCoverChains
open KnotHolonomy.Geometry.SurfaceHomology KnotHolonomy.Topology.SingularLoopClass
open KnotHolonomy.Topology.SingularLoopNaturality
open CurrentSphereCycle CurrentSphereGeometry CurrentFreeMembrane CurrentFreeMembraneMap
def sphereNorthOpen : Set CurrentSphereGeometry.Sphere2 := {CurrentSphereGeometry.Sphere2.south}ᶜ
def sphereSouthOpen : Set CurrentSphereGeometry.Sphere2 := {CurrentSphereGeometry.Sphere2.north}ᶜ
def sphereEquatorOpen : Set CurrentSphereGeometry.Sphere2 := sphereNorthOpen ∩ sphereSouthOpen

theorem sphereNorthOpen_isOpen : IsOpen sphereNorthOpen := isOpen_compl_singleton
theorem sphereSouthOpen_isOpen : IsOpen sphereSouthOpen := isOpen_compl_singleton
theorem sphereHemisphere_cover : sphereNorthOpen ∪ sphereSouthOpen=univ := by
  apply Set.eq_univ_of_forall
  intro p
  by_cases hp:p=CurrentSphereGeometry.Sphere2.south
  · right
    change p≠CurrentSphereGeometry.Sphere2.north
    exact hp ▸ CurrentSphereGeometry.Sphere2.north_ne_south.symm
  · exact Or.inl hp

theorem sphereNorthOpen_contractible : ContractibleSpace sphereNorthOpen :=
  CurrentPuncturedSphere.contractibleSpace_sphere_compl_singleton _
theorem sphereSouthOpen_contractible : ContractibleSpace sphereSouthOpen :=
  CurrentPuncturedSphere.contractibleSpace_sphere_compl_singleton _

theorem northHalfTime_ne_one (a:unitInterval) : northHalfTime a≠1 := by
  intro h
  have he:=congrArg Subtype.val h
  change (a:ℝ)/2=1 at he
  linarith [a.2.2]
theorem southHalfTime_ne_zero (a:unitInterval) : southHalfTime a≠0 := by
  intro h
  have he:=congrArg Subtype.val h
  change 1-(a:ℝ)/2=0 at he
  linarith [a.2.2]

theorem sphereNorthSquare_mem (q:unitInterval×unitInterval) :
    sphereNorthSquare q∈sphereNorthOpen := by
  intro h
  exact northHalfTime_ne_one q.1
    ((CurrentSphereGeometry.suspensionToSphere_eq_south_iff _).mp h)
theorem sphereSouthSquare_mem (q:unitInterval×unitInterval) :
    sphereSouthSquare q∈sphereSouthOpen := by
  intro h
  exact southHalfTime_ne_zero q.1
    ((CurrentSphereGeometry.suspensionToSphere_eq_north_iff _).mp h)

def sphereNorthOpenSquare : C(unitInterval×unitInterval,sphereNorthOpen) :=
  ⟨fun q=>⟨sphereNorthSquare q,sphereNorthSquare_mem q⟩,
    sphereNorthSquare.continuous.subtype_mk _⟩
def sphereSouthOpenSquare : C(unitInterval×unitInterval,sphereSouthOpen) :=
  ⟨fun q=>⟨sphereSouthSquare q,sphereSouthSquare_mem q⟩,
    sphereSouthSquare.continuous.subtype_mk _⟩
def sphereNorthOpenPole : sphereNorthOpen :=
  ⟨CurrentSphereGeometry.Sphere2.north,CurrentSphereGeometry.Sphere2.north_ne_south⟩
def sphereSouthOpenPole : sphereSouthOpen :=
  ⟨CurrentSphereGeometry.Sphere2.south,CurrentSphereGeometry.Sphere2.north_ne_south.symm⟩

def sphereEquatorNorthInclusion : C(currentDoublePuncturedSphere,sphereNorthOpen) :=
  ContinuousMap.inclusion (fun _ h => h.2)

def sphereEquatorSouthInclusion : C(currentDoublePuncturedSphere,sphereSouthOpen) :=
  ContinuousMap.inclusion (fun _ h => h.1)

theorem sphereNorthOpenSquare_zero (t:unitInterval) :
    sphereNorthOpenSquare (0,t)=sphereNorthOpenPole :=
  Subtype.ext (sphereNorthSquare_zero t)
theorem sphereSouthOpenSquare_zero (t:unitInterval) :
    sphereSouthOpenSquare (0,t)=sphereSouthOpenPole :=
  Subtype.ext (sphereSouthSquare_zero t)
theorem sphereNorthOpenSquare_one (t:unitInterval) :
    sphereNorthOpenSquare (1,t)=
      (currentPositiveEquatorLoop.map sphereEquatorNorthInclusion.continuous) t :=
  Subtype.ext ((sphereNorthSquare_one t).trans (currentPositiveEquatorLoop_value t).symm)
theorem sphereSouthOpenSquare_one (t:unitInterval) :
    sphereSouthOpenSquare (1,t)=
      (currentPositiveEquatorLoop.map sphereEquatorSouthInclusion.continuous) t :=
  Subtype.ext ((sphereSouthSquare_one t).trans (currentPositiveEquatorLoop_value t).symm)
theorem sphereNorthOpenSquare_side (a:unitInterval) :
    sphereNorthOpenSquare (a,0)=sphereNorthOpenSquare (a,1) :=
  Subtype.ext (sphereNorthSquare_side a)
theorem sphereSouthOpenSquare_side (a:unitInterval) :
    sphereSouthOpenSquare (a,0)=sphereSouthOpenSquare (a,1) :=
  Subtype.ext (sphereSouthSquare_side a)

def northOpenMembrane : rationalCoefficient ⟶ (chainComplexQ sphereNorthOpen).X 2 :=
  freeLoopMembrane sphereNorthOpenSquare sphereNorthOpenPole
def negativeSouthOpenMembrane : rationalCoefficient ⟶ (chainComplexQ sphereSouthOpen).X 2 :=
  -freeLoopMembrane sphereSouthOpenSquare sphereSouthOpenPole

theorem northOpenMembrane_boundary :
    northOpenMembrane ≫ (chainComplexQ sphereNorthOpen).d 2 1=
      loopCycle currentPositiveEquatorLoop ≫ (chainComplexQ currentDoublePuncturedSphere).iCycles 1 ≫
        (chainMap sphereEquatorNorthInclusion).f 1 := by
  rw [northOpenMembrane,freeLoopMembrane_boundary sphereNorthOpenSquare sphereNorthOpenPole
    (currentPositiveEquatorLoop.map sphereEquatorNorthInclusion.continuous)
    sphereNorthOpenSquare_zero sphereNorthOpenSquare_one sphereNorthOpenSquare_side,
    ←pathChain_map,←Category.assoc,loopCycle_iCycles]

theorem negativeSouthOpenMembrane_boundary :
    negativeSouthOpenMembrane ≫ (chainComplexQ sphereSouthOpen).d 2 1=
      -(loopCycle currentPositiveEquatorLoop ≫ (chainComplexQ currentDoublePuncturedSphere).iCycles 1 ≫
        (chainMap sphereEquatorSouthInclusion).f 1) := by
  rw [negativeSouthOpenMembrane,Preadditive.neg_comp,
    freeLoopMembrane_boundary sphereSouthOpenSquare sphereSouthOpenPole
      (currentPositiveEquatorLoop.map sphereEquatorSouthInclusion.continuous)
      sphereSouthOpenSquare_zero sphereSouthOpenSquare_one sphereSouthOpenSquare_side,
    ←pathChain_map,←Category.assoc,loopCycle_iCycles]

theorem northOpenMembrane_to_ambient :
    northOpenMembrane ≫ (chainMap (ContinuousMap.subtypeVal sphereNorthOpen)).f 2=
      freeLoopMembrane sphereNorthSquare CurrentSphereGeometry.Sphere2.north := by
  rw [northOpenMembrane,freeLoopMembrane_map]
  rfl
theorem negativeSouthOpenMembrane_to_ambient :
    negativeSouthOpenMembrane ≫ (chainMap (ContinuousMap.subtypeVal sphereSouthOpen)).f 2=
      -freeLoopMembrane sphereSouthSquare CurrentSphereGeometry.Sphere2.south := by
  rw [negativeSouthOpenMembrane,Preadditive.neg_comp,freeLoopMembrane_map]
  rfl


theorem sphereNorthOpen_H2_isZero : IsZero ((chainComplexQ sphereNorthOpen).homology 2) := by
  letI := sphereNorthOpen_contractible
  exact TauCeti.isZero_singularHomologyFunctor_of_contractibleSpace rationalCoefficient
    (TopCat.of sphereNorthOpen) (by decide)
theorem sphereSouthOpen_H2_isZero : IsZero ((chainComplexQ sphereSouthOpen).homology 2) := by
  letI := sphereSouthOpen_contractible
  exact TauCeti.isZero_singularHomologyFunctor_of_contractibleSpace rationalCoefficient
    (TopCat.of sphereSouthOpen) (by decide)
theorem sphereNorthOpen_H1_isZero : IsZero (H1Object sphereNorthOpen) := by
  letI := sphereNorthOpen_contractible
  exact TauCeti.isZero_singularHomologyFunctor_of_contractibleSpace rationalCoefficient
    (TopCat.of sphereNorthOpen) (by decide)
theorem sphereSouthOpen_H1_isZero : IsZero (H1Object sphereSouthOpen) := by
  letI := sphereSouthOpen_contractible
  exact TauCeti.isZero_singularHomologyFunctor_of_contractibleSpace rationalCoefficient
    (TopCat.of sphereSouthOpen) (by decide)

#print axioms sphereNorthOpen_H2_isZero
#print axioms sphereSouthOpen_H1_isZero
#print axioms northOpenMembrane_boundary
#print axioms negativeSouthOpenMembrane_boundary
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08.CurrentSphereCoverChains
