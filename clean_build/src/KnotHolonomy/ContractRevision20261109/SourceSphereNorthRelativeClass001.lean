import KnotHolonomy.ContractRevision20261109.SourceRationalRelativeMembrane001
import KnotHolonomy.ContractRevision20261109.SourceSphereMembraneBoundary001

/-! The original north-minus-south cycle in actual north-pole local
homology is precisely the excision image of the literal north membrane.
The south chain is killed by the actual quotient, not by a chosen basis.
The actual relative boundary remains the positive equatorial loop. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory Limits AlgebraicTopology
namespace KnotHolonomy.ContractRevision20261109.SourceSphereNorthRelativeClass001
open KnotHolonomy.Geometry.SurfaceHomology KnotHolonomy.Topology.SingularLoopClass
open KnotHolonomy.Topology.SingularLoopNaturality
open SourceFreeLoopMembrane SourceFreeLoopMembraneMap SourceSphereMembraneCycle001
open SourceSphereLocalRestriction001 SourceSphereHemisphereCover001 SourceSphereMembraneBoundary001
open SourceRationalRelativeMembrane001

abbrev sphereNorthRelativePair : TopPair.{0} :=
  TopPair.interPair (X:=TopCat.of TauCeti.Sphere2) sphereNorthOpen sphereSouthOpen

def equatorToNorthPuncture : C(sphereEquatorOpen,sphereNorthRelativePair.snd) where
  toFun p:=⟨⟨p.val,p.property.1⟩,p.property.2⟩
  continuous_toFun:=by
    apply Continuous.subtype_mk
    exact continuous_subtype_val.subtype_mk _

def sphereNorthRelativeLoop := sphereEquatorOpenLoop.map equatorToNorthPuncture.continuous

theorem northOpenMembrane_relative_boundary :
    northOpenMembrane ≫ (chainComplexQ sphereNorthRelativePair.fst).d 2 1 =
      loopCycle sphereNorthRelativeLoop ≫ (chainComplexQ sphereNorthRelativePair.snd).iCycles 1 ≫
        (pairSubspaceChainMap sphereNorthRelativePair).f 1 := by
  rw [northOpenMembrane]
  have hz:=sphereNorthOpenSquare_zero
  have ho (t:unitInterval) : sphereNorthOpenSquare (1,t)=
      (sphereNorthRelativeLoop.map sphereNorthRelativePair.map.hom.continuous) t :=
    Subtype.ext (sphereNorthSquare_one t)
  change freeLoopMembrane sphereNorthOpenSquare sphereNorthOpenPole ≫
    (chainComplexQ sphereNorthOpen).d 2 1 = _
  rw [freeLoopMembrane_boundary sphereNorthOpenSquare sphereNorthOpenPole
    (sphereNorthRelativeLoop.map sphereNorthRelativePair.map.hom.continuous)
    hz ho sphereNorthOpenSquare_side,←pathChain_map,←Category.assoc,loopCycle_iCycles]
  rfl

def northRelativeMembraneCycle : rationalCoefficient ⟶
    (sphereNorthRelativePair.singularChainComplex rationalCoefficient).cycles 2 :=
  relativeMembraneCycle sphereNorthRelativePair northOpenMembrane
    (loopCycle sphereNorthRelativeLoop) northOpenMembrane_relative_boundary

def northRelativeMembraneClass : rationalCoefficient ⟶
    sphereNorthRelativePair.singularHomology rationalCoefficient 2 :=
  relativeMembraneClass sphereNorthRelativePair northOpenMembrane
    (loopCycle sphereNorthRelativeLoop) northOpenMembrane_relative_boundary

theorem northRelativeMembraneClass_boundary :
    northRelativeMembraneClass ≫ sphereNorthRelativePair.singularHomologyδ rationalCoefficient 2 1 rfl =
      loopClassMap sphereNorthRelativeLoop :=
  relativeMembraneClass_boundary sphereNorthRelativePair northOpenMembrane
    (loopCycle sphereNorthRelativeLoop) northOpenMembrane_relative_boundary

def northExcisionPairMap : sphereNorthRelativePair ⟶ spherePuncturedPair TauCeti.Sphere2.north :=
  TopPair.excisionMap (X:=TopCat.of TauCeti.Sphere2) sphereNorthOpen sphereSouthOpen

def northExcisionHomology : sphereNorthRelativePair.singularHomology rationalCoefficient 2 ⟶
    (spherePuncturedPair TauCeti.Sphere2.north).singularHomology rationalCoefficient 2 :=
  TopPair.singularHomologyMap northExcisionPairMap rationalCoefficient 2

theorem northExcisionHomology_isIso : IsIso northExcisionHomology := by
  apply TopPair.isIso_singularHomologyMap_excisionMap_of_isClosed_subset rationalCoefficient
    sphereNorthOpen_isOpen isClosed_singleton
  rintro p (hp : p=TauCeti.Sphere2.north)
  exact hp ▸ TauCeti.Sphere2.north_ne_south

def northExcisionHomologyIso : sphereNorthRelativePair.singularHomology rationalCoefficient 2 ≅
    (spherePuncturedPair TauCeti.Sphere2.north).singularHomology rationalCoefficient 2 :=
  @asIso _ _ _ _ northExcisionHomology northExcisionHomology_isIso

theorem southMembrane_local_quotient_zero :
    freeLoopMembrane sphereSouthSquare TauCeti.Sphere2.south ≫
      ((spherePuncturedPair TauCeti.Sphere2.north).singularChainComplexπ rationalCoefficient).f 2 = 0 := by
  have hs : freeLoopMembrane sphereSouthOpenSquare sphereSouthOpenPole ≫
      (chainMap (ContinuousMap.subtypeVal sphereSouthOpen)).f 2 =
        freeLoopMembrane sphereSouthSquare TauCeti.Sphere2.south := by
    rw [freeLoopMembrane_map]
    rfl
  rw [←hs,Category.assoc]
  have hz : (chainMap (ContinuousMap.subtypeVal sphereSouthOpen)).f 2 ≫
      ((spherePuncturedPair TauCeti.Sphere2.north).singularChainComplexπ rationalCoefficient).f 2 = 0 := by
    rw [←HomologicalComplex.comp_f]
    change (SSet.chainComplexMap
      (TopCat.toSSet.map (spherePuncturedPair TauCeti.Sphere2.north).map) rationalCoefficient ≫
      (spherePuncturedPair TauCeti.Sphere2.north).singularChainComplexπ rationalCoefficient).f 2 = 0
    rw [TopPair.chainComplexMap_comp_singularChainComplexπ]
    rfl
  rw [hz,comp_zero]

theorem northRelativeMembraneCycle_actual_local :
    northRelativeMembraneCycle ≫ HomologicalComplex.cyclesMap
      (TopPair.singularChainComplexMap northExcisionPairMap rationalCoefficient) 2 =
    sphereMembraneCycle ≫ HomologicalComplex.cyclesMap
      ((spherePuncturedPair TauCeti.Sphere2.north).singularChainComplexπ rationalCoefficient) 2 := by
  apply (cancel_mono (((spherePuncturedPair TauCeti.Sphere2.north).singularChainComplex rationalCoefficient).iCycles 2)).mp
  let f:=TopPair.singularChainComplexMap northExcisionPairMap rationalCoefficient
  let q:chainComplexQ TauCeti.Sphere2 ⟶
      (spherePuncturedPair TauCeti.Sphere2.north).singularChainComplex rationalCoefficient :=
    (spherePuncturedPair TauCeti.Sphere2.north).singularChainComplexπ rationalCoefficient
  let j:chainComplexQ sphereNorthOpen ⟶ sphereNorthRelativePair.singularChainComplex rationalCoefficient :=
    sphereNorthRelativePair.singularChainComplexπ rationalCoefficient
  let inc:=chainMap (ContinuousMap.subtypeVal sphereNorthOpen)
  have hn : (sphereNorthRelativePair.singularChainComplexπ rationalCoefficient).f 2 ≫
      (TopPair.singularChainComplexMap northExcisionPairMap rationalCoefficient).f 2 =
    (chainMap (ContinuousMap.subtypeVal sphereNorthOpen)).f 2 ≫
      ((spherePuncturedPair TauCeti.Sphere2.north).singularChainComplexπ rationalCoefficient).f 2 := by
    exact (congrArg (fun f => f.f 2)
      (TopPair.singularChainComplexπ_pair_naturality northExcisionPairMap rationalCoefficient)).symm
  have hz : (sphereMembraneCycle ≫ (chainComplexQ TauCeti.Sphere2).iCycles 2) ≫ q.f 2 =
      freeLoopMembrane sphereNorthSquare TauCeti.Sphere2.north ≫ q.f 2 := by
    rw [sphereMembraneCycle_iCycles,Preadditive.sub_comp]
    change _ - (freeLoopMembrane sphereSouthSquare TauCeti.Sphere2.south ≫
      ((spherePuncturedPair TauCeti.Sphere2.north).singularChainComplexπ rationalCoefficient).f 2) = _
    rw [southMembrane_local_quotient_zero,sub_zero]
  calc
    _ = northRelativeMembraneCycle ≫ (HomologicalComplex.cyclesMap f 2 ≫
        ((spherePuncturedPair TauCeti.Sphere2.north).singularChainComplex rationalCoefficient).iCycles 2) :=
      Category.assoc _ _ _
    _ = northRelativeMembraneCycle ≫
        ((sphereNorthRelativePair.singularChainComplex rationalCoefficient).iCycles 2 ≫ f.f 2) :=
      congrArg (fun h => northRelativeMembraneCycle ≫ h) (HomologicalComplex.cyclesMap_i f 2)
    _ = (northRelativeMembraneCycle ≫
        (sphereNorthRelativePair.singularChainComplex rationalCoefficient).iCycles 2) ≫ f.f 2 :=
      (Category.assoc _ _ _).symm
    _ = (northOpenMembrane ≫ j.f 2) ≫ f.f 2 :=
      congrArg (fun h => h ≫ f.f 2)
        (relativeMembraneCycle_iCycles sphereNorthRelativePair northOpenMembrane
          (loopCycle sphereNorthRelativeLoop) northOpenMembrane_relative_boundary)
    _ = northOpenMembrane ≫ (j.f 2 ≫ f.f 2) := Category.assoc _ _ _
    _ = northOpenMembrane ≫ (inc.f 2 ≫ q.f 2) := congrArg (fun h => northOpenMembrane ≫ h) hn
    _ = (northOpenMembrane ≫ inc.f 2) ≫ q.f 2 := (Category.assoc _ _ _).symm
    _ = freeLoopMembrane sphereNorthSquare TauCeti.Sphere2.north ≫ q.f 2 :=
      congrArg (fun h => h ≫ q.f 2) northOpenMembrane_to_ambient
    _ = (sphereMembraneCycle ≫ (chainComplexQ TauCeti.Sphere2).iCycles 2) ≫ q.f 2 := hz.symm
    _ = sphereMembraneCycle ≫ ((chainComplexQ TauCeti.Sphere2).iCycles 2 ≫ q.f 2) := Category.assoc _ _ _
    _ = sphereMembraneCycle ≫ (HomologicalComplex.cyclesMap q 2 ≫
        ((spherePuncturedPair TauCeti.Sphere2.north).singularChainComplex rationalCoefficient).iCycles 2) :=
      congrArg (fun h => sphereMembraneCycle ≫ h) (HomologicalComplex.cyclesMap_i q 2).symm
    _ = _ := (Category.assoc _ _ _).symm

theorem northRelativeMembraneClass_actual_local :
    northRelativeMembraneClass ≫ northExcisionHomology =
      sphereMembraneLocalClass TauCeti.Sphere2.north := by
  change (northRelativeMembraneCycle ≫ _ ) ≫
    HomologicalComplex.homologyMap
      (TopPair.singularChainComplexMap northExcisionPairMap rationalCoefficient) 2 =
    (sphereMembraneCycle ≫ _ ) ≫ HomologicalComplex.homologyMap
      ((spherePuncturedPair TauCeti.Sphere2.north).singularChainComplexπ rationalCoefficient) 2
  rw [Category.assoc,HomologicalComplex.homologyπ_naturality,←Category.assoc,
    northRelativeMembraneCycle_actual_local,Category.assoc]
  exact (congrArg (fun f => sphereMembraneCycle ≫ f)
    (HomologicalComplex.homologyπ_naturality
      ((spherePuncturedPair TauCeti.Sphere2.north).singularChainComplexπ rationalCoefficient) 2)).symm

theorem sphereMembraneLocalClass_to_north_relative :
    sphereMembraneLocalClass TauCeti.Sphere2.north ≫ northExcisionHomologyIso.inv =
      northRelativeMembraneClass := by
  rw [←northRelativeMembraneClass_actual_local]
  change (northRelativeMembraneClass ≫ northExcisionHomologyIso.hom) ≫ northExcisionHomologyIso.inv = _
  simp

#print axioms northRelativeMembraneClass_actual_local
#print axioms northRelativeMembraneClass_boundary
end KnotHolonomy.ContractRevision20261109.SourceSphereNorthRelativeClass001
