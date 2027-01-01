import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG08CurrentMVShortExact
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG08CurrentSphereSmallCycle
import TauCeti.Algebra.Homology.ModuleCat.Basic
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory Limits AlgebraicTopology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08.CurrentSphereMVBoundary
open KnotHolonomy.Geometry.SurfaceHomology KnotHolonomy.Topology.SingularLoopClass
open KnotHolonomy.Topology.SingularLoopNaturality
open CurrentSphereGeometry CurrentSphereCoverChains CurrentSphereCycle CurrentSphereSmallCycle
open CurrentMVShortExact CurrentEquatorGeometry

abbrev SphereOverlap := ↥(sphereNorthOpen ∩ sphereSouthOpen)

def overlapHomeomorph : currentDoublePuncturedSphere ≃ₜ SphereOverlap where
  toFun z := ⟨z.val,⟨z.property.2,z.property.1⟩⟩
  invFun z := ⟨z.val,⟨z.property.2,z.property.1⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_subtype_val.subtype_mk _
  continuous_invFun := continuous_subtype_val.subtype_mk _

def positiveOverlapLoop : Path (overlapHomeomorph (currentPositiveEquator 1))
    (overlapHomeomorph (currentPositiveEquator 1)) :=
  currentPositiveEquatorLoop.map overlapHomeomorph.continuous

theorem positiveOverlapLoopClass_isIso : IsIso (loopClassMap positiveOverlapLoop) := by
  letI := currentPositiveEquatorLoop_isIso
  let e : C(currentDoublePuncturedSphere,SphereOverlap) :=
    ⟨overlapHomeomorph,overlapHomeomorph.continuous⟩
  have he : loopClassMap currentPositiveEquatorLoop ≫ H1Functor.map (TopCat.ofHom e) =
      loopClassMap positiveOverlapLoop := by
    rw [loopClassMap_map]
    rfl
  rw [←he]
  letI : IsIso (TopCat.ofHom e) := by
    change IsIso (TopCat.isoOfHomeo (X := TopCat.of currentDoublePuncturedSphere)
      (Y := TopCat.of SphereOverlap) overlapHomeomorph).hom
    infer_instance
  infer_instance

abbrev currentSphereMVComplex :=
  signedPushoutComplex (currentSmallCoverChainPushout (X:=TopCat.of Sphere2)
    sphereNorthOpen sphereSouthOpen).toCommSq

theorem currentSphereMVShortExact : currentSphereMVComplex.ShortExact :=
  currentSmallCoverChainShortExact (X:=TopCat.of Sphere2) sphereNorthOpen sphereSouthOpen

private theorem openFamily : ∀ i, IsOpen (![sphereNorthOpen,sphereSouthOpen] i) := by
  intro i
  fin_cases i
  · exact sphereNorthOpen_isOpen
  · exact sphereSouthOpen_isOpen

private theorem coverFamily : ⋃ i, ![sphereNorthOpen,sphereSouthOpen] i = Set.univ := by
  rw [←sphereHemisphere_cover]
  ext q
  simp only [mem_iUnion,Fin.exists_fin_two,Matrix.cons_val_zero,Matrix.cons_val_one,mem_union]

def currentSphereSmallH2Iso : currentSphereSmallComplex.homology 2 ≅ (chainComplexQ Sphere2).homology 2 :=
  TauCeti.smallSingularHomologyIso (X:=TopCat.of Sphere2) rationalCoefficient ![sphereNorthOpen,sphereSouthOpen]
    openFamily coverFamily 2

/-- Connecting map of the actual current short exact singular small-chain
sequence, transported to the actual ambient S² by the small-chain iso. -/
def currentSphereMVδ : (chainComplexQ Sphere2).homology 2 ⟶ H1Object SphereOverlap :=
  currentSphereSmallH2Iso.inv ≫ currentSphereMVShortExact.δ 2 1 rfl

theorem currentSphereSmallInclusion_delta :
    HomologicalComplex.homologyMap currentSphereSmallInclusion 2 ≫ currentSphereMVδ =
      currentSphereMVShortExact.δ 2 1 rfl := by
  change currentSphereSmallH2Iso.hom ≫ currentSphereSmallH2Iso.inv ≫ _ = _
  rw [Iso.hom_inv_id_assoc]

attribute [local instance] preservesBinaryBiproduct_of_preservesBiproduct

private theorem middleHomology_isZero (k : ℕ)
    (hN : IsZero ((chainComplexQ sphereNorthOpen).homology k))
    (hS : IsZero ((chainComplexQ sphereSouthOpen).homology k)) :
    IsZero (currentSphereMVComplex.X₂.homology k) := by
  let F := HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.down ℕ) k
  refine IsZero.of_iso ?_ (F.mapBiprod (chainComplexQ sphereNorthOpen) (chainComplexQ sphereSouthOpen))
  apply (IsZero.iff_id_eq_zero _).mpr
  apply biprod.hom_ext
  · exact hN.eq_of_tgt _ _
  · exact hS.eq_of_tgt _ _

theorem currentSphereMVδ_isIso : IsIso currentSphereMVδ := by
  have hz1 := middleHomology_isZero 1 sphereNorthOpen_H1_isZero sphereSouthOpen_H1_isZero
  have hz2 := middleHomology_isZero 2 sphereNorthOpen_H2_isZero sphereSouthOpen_H2_isZero
  letI : Mono (currentSphereMVShortExact.δ 2 1 rfl) :=
    (currentSphereMVShortExact.homology_exact₃ 2 1 rfl).mono_g (hz2.eq_of_src _ _)
  letI : Epi (currentSphereMVShortExact.δ 2 1 rfl) :=
    (currentSphereMVShortExact.homology_exact₁ 2 1 rfl).epi_f (hz1.eq_of_tgt _ _)
  letI : IsIso (currentSphereMVShortExact.δ 2 1 rfl) := isIso_of_mono_of_epi _
  unfold currentSphereMVδ
  infer_instance

#print axioms currentSphereMVδ_isIso
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08.CurrentSphereMVBoundary
