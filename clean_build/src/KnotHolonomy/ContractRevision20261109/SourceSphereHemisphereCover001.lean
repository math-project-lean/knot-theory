import KnotHolonomy.ContractRevision20261109.SourceSphereLocalRestriction001
import KnotHolonomy.ContractRevision20261109.SourceRationalMayerVietorisKernel

/-! The actual two-puncture open cover of the same standard S2. Both
literal north/south squares and their common equator lift into this
cover. Its actual degree-two Mayer--Vietoris boundary is an isomorphism.
No sphere generator or orientation is assumed. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory Limits AlgebraicTopology Topology
namespace KnotHolonomy.ContractRevision20261109.SourceSphereHemisphereCover001
open KnotHolonomy.Geometry.SurfaceHomology KnotHolonomy.Topology.SingularLoopClass
open SourceSphereMembraneCycle001 SourceRationalMayerVietoris SourceRationalMayerVietorisKernel

def sphereNorthOpen : Set TauCeti.Sphere2 := {TauCeti.Sphere2.south}ᶜ
def sphereSouthOpen : Set TauCeti.Sphere2 := {TauCeti.Sphere2.north}ᶜ
def sphereEquatorOpen : Set TauCeti.Sphere2 := sphereNorthOpen ∩ sphereSouthOpen

theorem sphereNorthOpen_isOpen : IsOpen sphereNorthOpen := isOpen_compl_singleton
theorem sphereSouthOpen_isOpen : IsOpen sphereSouthOpen := isOpen_compl_singleton
theorem sphereHemisphere_cover : sphereNorthOpen ∪ sphereSouthOpen=univ := by
  apply Set.eq_univ_of_forall
  intro p
  by_cases hp:p=TauCeti.Sphere2.south
  · right
    change p≠TauCeti.Sphere2.north
    exact hp ▸ TauCeti.Sphere2.north_ne_south.symm
  · exact Or.inl hp

theorem sphereNorthOpen_contractible : ContractibleSpace sphereNorthOpen :=
  TauCeti.contractibleSpace_sphere_compl_singleton _
theorem sphereSouthOpen_contractible : ContractibleSpace sphereSouthOpen :=
  TauCeti.contractibleSpace_sphere_compl_singleton _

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
    ((TauCeti.suspensionToSphere_eq_south_iff _).mp h)
theorem sphereSouthSquare_mem (q:unitInterval×unitInterval) :
    sphereSouthSquare q∈sphereSouthOpen := by
  intro h
  exact southHalfTime_ne_zero q.1
    ((TauCeti.suspensionToSphere_eq_north_iff _).mp h)

def sphereNorthOpenSquare : C(unitInterval×unitInterval,sphereNorthOpen) :=
  ⟨fun q=>⟨sphereNorthSquare q,sphereNorthSquare_mem q⟩,
    sphereNorthSquare.continuous.subtype_mk _⟩
def sphereSouthOpenSquare : C(unitInterval×unitInterval,sphereSouthOpen) :=
  ⟨fun q=>⟨sphereSouthSquare q,sphereSouthSquare_mem q⟩,
    sphereSouthSquare.continuous.subtype_mk _⟩
def sphereNorthOpenPole : sphereNorthOpen :=
  ⟨TauCeti.Sphere2.north,TauCeti.Sphere2.north_ne_south⟩
def sphereSouthOpenPole : sphereSouthOpen :=
  ⟨TauCeti.Sphere2.south,TauCeti.Sphere2.north_ne_south.symm⟩

theorem sphereEquatorLoop_mem (t:unitInterval) : sphereEquatorLoop t∈sphereEquatorOpen := by
  constructor
  · rw [←sphereNorthSquare_one]
    exact sphereNorthSquare_mem (1,t)
  · rw [←sphereSouthSquare_one]
    exact sphereSouthSquare_mem (1,t)
def sphereEquatorOpenBase : sphereEquatorOpen :=
  ⟨sphereEquatorBase,by rw [←sphereEquatorLoop.source];exact sphereEquatorLoop_mem 0⟩
def sphereEquatorOpenLoop : Path sphereEquatorOpenBase sphereEquatorOpenBase where
  toFun t:=⟨sphereEquatorLoop t,sphereEquatorLoop_mem t⟩
  continuous_toFun:=sphereEquatorLoop.continuous.subtype_mk _
  source':=Subtype.ext sphereEquatorLoop.source
  target':=Subtype.ext sphereEquatorLoop.target

def sphereEquatorNorthInclusion : C(sphereEquatorOpen,sphereNorthOpen) :=
  ContinuousMap.inclusion inter_subset_left
def sphereEquatorSouthInclusion : C(sphereEquatorOpen,sphereSouthOpen) :=
  ContinuousMap.inclusion inter_subset_right

theorem sphereNorthOpenSquare_zero (t:unitInterval) :
    sphereNorthOpenSquare (0,t)=sphereNorthOpenPole :=
  Subtype.ext (sphereNorthSquare_zero t)
theorem sphereSouthOpenSquare_zero (t:unitInterval) :
    sphereSouthOpenSquare (0,t)=sphereSouthOpenPole :=
  Subtype.ext (sphereSouthSquare_zero t)
theorem sphereNorthOpenSquare_one (t:unitInterval) :
    sphereNorthOpenSquare (1,t)=
      (sphereEquatorOpenLoop.map sphereEquatorNorthInclusion.continuous) t :=
  Subtype.ext (sphereNorthSquare_one t)
theorem sphereSouthOpenSquare_one (t:unitInterval) :
    sphereSouthOpenSquare (1,t)=
      (sphereEquatorOpenLoop.map sphereEquatorSouthInclusion.continuous) t :=
  Subtype.ext (sphereSouthSquare_one t)
theorem sphereNorthOpenSquare_side (a:unitInterval) :
    sphereNorthOpenSquare (a,0)=sphereNorthOpenSquare (a,1) :=
  Subtype.ext (sphereNorthSquare_side a)
theorem sphereSouthOpenSquare_side (a:unitInterval) :
    sphereSouthOpenSquare (a,0)=sphereSouthOpenSquare (a,1) :=
  Subtype.ext (sphereSouthSquare_side a)

def sphereMVBoundary : H2Object TauCeti.Sphere2 ⟶ H1Object sphereEquatorOpen :=
  rationalBoundary (X:=TopCat.of TauCeti.Sphere2)
    sphereNorthOpen_isOpen sphereSouthOpen_isOpen sphereHemisphere_cover

theorem sphereMVBoundary_isIso : IsIso sphereMVBoundary := by
  letI:ContractibleSpace sphereNorthOpen:=sphereNorthOpen_contractible
  letI:ContractibleSpace sphereSouthOpen:=sphereSouthOpen_contractible
  have hN2:IsZero (H2Object sphereNorthOpen):=
    TauCeti.isZero_singularHomologyFunctor_of_contractibleSpace rationalCoefficient
      (TopCat.of sphereNorthOpen) (by decide)
  have hS2:IsZero (H2Object sphereSouthOpen):=
    TauCeti.isZero_singularHomologyFunctor_of_contractibleSpace rationalCoefficient
      (TopCat.of sphereSouthOpen) (by decide)
  have hN1:IsZero (H1Object sphereNorthOpen):=
    TauCeti.isZero_singularHomologyFunctor_of_contractibleSpace rationalCoefficient
      (TopCat.of sphereNorthOpen) (by decide)
  have hS1:IsZero (H1Object sphereSouthOpen):=
    TauCeti.isZero_singularHomologyFunctor_of_contractibleSpace rationalCoefficient
      (TopCat.of sphereSouthOpen) (by decide)
  letI:Mono sphereMVBoundary:=rationalBoundary_mono
    sphereNorthOpen_isOpen sphereSouthOpen_isOpen sphereHemisphere_cover hN2 hS2
  have hz:rationalIntersectionMap (X:=TopCat.of TauCeti.Sphere2)
      sphereNorthOpen sphereSouthOpen=0 := by
    apply biprod.hom_ext
    · exact hN1.eq_of_tgt _ _
    · exact hS1.eq_of_tgt _ _
  letI:Epi sphereMVBoundary:=(rationalBoundary_exact_H1
    sphereNorthOpen_isOpen sphereSouthOpen_isOpen sphereHemisphere_cover).epi_f hz
  exact isIso_of_mono_of_epi _

def sphereMVBoundaryIso : H2Object TauCeti.Sphere2 ≅ H1Object sphereEquatorOpen :=
  @asIso _ _ _ _ sphereMVBoundary sphereMVBoundary_isIso

#print axioms sphereMVBoundary_isIso
end KnotHolonomy.ContractRevision20261109.SourceSphereHemisphereCover001
