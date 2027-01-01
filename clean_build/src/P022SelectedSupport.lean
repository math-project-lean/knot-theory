import P022SelectedCells
import P009RelativeApplications

universe uRaw36

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

open Set Function CategoryTheory CategoryTheory.Limits Opposite
open scoped Topology Simplicial BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P022SelectedSupport
open SC20Actual AD02Reentry1015 AD03Reentry1023 AD05H1051 AD05T1059
open P009Applications P009Relative

variable {Y : Type} [TopologicalSpace Y]

def supportLE {K L : (Singular (Y:=Y)).Subcomplex} (h : K ≤ L) (O : Set Y) :
    supported K O ≤ supported L O := by
  intro q s hs
  exact ⟨h q hs.1,hs.2⟩

/-- Original singular simplices of O with the original K predicate are
identified with the exact supported global species, by the original inclusion. -/
def supportIso (K : (Singular (Y:=Y)).Subcomplex) (O : Set Y) :
    (K.preimage (subsetSingularInclusion O)).toSSet ≅ (supported K O).toSSet :=
  asIso ((K.preimage (subsetSingularInclusion O)).toImage (subsetSingularInclusion O)) ≪≫
    SSet.Subcomplex.eqToIso (subset_boundary_species_eq O K)

def ordinarySupportIso (O : Set Y) : Singular (Y:=O) ≅
    (supported (⊤ : (Singular (Y:=Y)).Subcomplex) O).toSSet :=
  (SSet.Subcomplex.topIso (Singular (Y:=O))).symm ≪≫
    SSet.Subcomplex.eqToIso (by rfl : (⊤ : (Singular (Y:=O)).Subcomplex) =
      (⊤ : (Singular (Y:=Y)).Subcomplex).preimage (subsetSingularInclusion O)) ≪≫
    supportIso ⊤ O

theorem support_square (K : (Singular (Y:=Y)).Subcomplex) (O : Set Y) :
    (K.preimage (subsetSingularInclusion O)).ι ≫ (ordinarySupportIso O).hom =
      (supportIso K O).hom ≫ SSet.Subcomplex.homOfLE (supportLE le_top O) := by
  ext q s
  rfl

theorem supported_quasiIso (K : (Singular (Y:=Y)).Subcomplex) (O : Set Y)
    (h : QuasiIso
      (SSet.chainComplexMap (K.preimage (subsetSingularInclusion O)).ι rationalCoeff)) :
    QuasiIso
      (SSet.chainComplexMap (SSet.Subcomplex.homOfLE (supportLE (K:=K) le_top O)) rationalCoeff) := by
  let F := (SSet.chainComplexFunctor (ModuleCat ℚ)).obj rationalCoeff
  letI := h
  have he : F.map (K.preimage (subsetSingularInclusion O)).ι ≫ F.map (ordinarySupportIso O).hom =
      F.map (supportIso K O).hom ≫ F.map (SSet.Subcomplex.homOfLE (supportLE le_top O)) := by
    rw [← Functor.map_comp, ← Functor.map_comp, support_square]
  haveI : QuasiIso
      (F.map (supportIso K O).hom ≫ F.map (SSet.Subcomplex.homOfLE (supportLE le_top O))) := by
    rw [← he]
    infer_instance
  exact quasiIso_of_comp_left (F.map (supportIso K O).hom)
    (F.map (SSet.Subcomplex.homOfLE (supportLE le_top O)))

/-- The literal composite inclusion of the boundary face inside O into Y. -/
def boundaryInclusion (B O : Set Y) :
    Singular (Y:=(Subtype.val ⁻¹' B : Set O)) ⟶ Singular (Y:=Y) :=
  subsetSingularInclusion (Subtype.val ⁻¹' B : Set O) ≫ subsetSingularInclusion O

instance boundaryInclusion_mono (B O : Set Y) : Mono (boundaryInclusion B O) := by
  unfold boundaryInclusion
  infer_instance

theorem boundaryInclusion_apply (B O : Set Y) (q : SimplexCategoryᵒᵖ)
    (s : (Singular (Y:=(Subtype.val ⁻¹' B : Set O))).obj q)
    (z : Convexity.StdSimplex ℝ (Fin (q.unop.len+1))) :
    (TopCat.of Y).toSSetObjEquiv q ((boundaryInclusion B O).app q s) z =
      (((TopCat.of (Subtype.val ⁻¹' B : Set O)).toSSetObjEquiv q s) z).val.val := rfl

/-- The image retains both original support conditions, with no alternate
boundary carrier and no quotient substituted. -/
theorem boundary_image_eq (K : (Singular (Y:=Y)).Subcomplex) (B O : Set Y) :
    (K.preimage (boundaryInclusion B O)).image (boundaryInclusion B O) =
      supported (supported K B) O := by
  ext q s
  rw [SSet.Subcomplex.image_obj, SSet.Subcomplex.preimage_obj]
  constructor
  · rintro ⟨t,ht,rfl⟩
    refine ⟨⟨ht,?_⟩,?_⟩
    · intro z
      rw [boundaryInclusion_apply]
      exact (((TopCat.of (Subtype.val ⁻¹' B : Set O)).toSSetObjEquiv q t) z).property
    · intro z
      rw [boundaryInclusion_apply]
      exact (((TopCat.of (Subtype.val ⁻¹' B : Set O)).toSSetObjEquiv q t) z).val.property
  · intro hs
    let g := (TopCat.of Y).toSSetObjEquiv q s
    let gb : C(Convexity.StdSimplex ℝ (Fin (q.unop.len+1)), (Subtype.val ⁻¹' B : Set O)) :=
      ⟨fun z => ⟨⟨g z,hs.2 z⟩,hs.1.2 z⟩,
        (g.continuous.subtype_mk (fun z => hs.2 z)).subtype_mk (fun z => hs.1.2 z)⟩
    let t := ((TopCat.of (Subtype.val ⁻¹' B : Set O)).toSSetObjEquiv q).symm gb
    have ht : (boundaryInclusion B O).app q t = s := by
      apply ((TopCat.of Y).toSSetObjEquiv q).injective
      ext z
      rw [boundaryInclusion_apply]
      change (((((TopCat.of (Subtype.val ⁻¹' B : Set O)).toSSetObjEquiv q)
        (((TopCat.of (Subtype.val ⁻¹' B : Set O)).toSSetObjEquiv q).symm gb)) z).val.val) = _
      rw [Equiv.apply_symm_apply]
      rfl
    refine ⟨t,?_,ht⟩
    change (boundaryInclusion B O).app q t ∈ K.obj q
    rw [ht]
    exact hs.1.1

def boundarySupportIso (K : (Singular (Y:=Y)).Subcomplex) (B O : Set Y) :
    (K.preimage (boundaryInclusion B O)).toSSet ≅ (supported (supported K B) O).toSSet :=
  asIso ((K.preimage (boundaryInclusion B O)).toImage (boundaryInclusion B O)) ≪≫
    SSet.Subcomplex.eqToIso (boundary_image_eq K B O)

def ordinaryBoundarySupportIso (B O : Set Y) :
    Singular (Y:=(Subtype.val ⁻¹' B : Set O)) ≅
      (supported (supported (⊤ : (Singular (Y:=Y)).Subcomplex) B) O).toSSet :=
  (SSet.Subcomplex.topIso (Singular (Y:=(Subtype.val ⁻¹' B : Set O)))).symm ≪≫
    SSet.Subcomplex.eqToIso (by rfl :
      (⊤ : (Singular (Y:=(Subtype.val ⁻¹' B : Set O))).Subcomplex) =
        (⊤ : (Singular (Y:=Y)).Subcomplex).preimage (boundaryInclusion B O)) ≪≫
    boundarySupportIso ⊤ B O

theorem boundary_support_square (K : (Singular (Y:=Y)).Subcomplex) (B O : Set Y) :
    (K.preimage (boundaryInclusion B O)).ι ≫ (ordinaryBoundarySupportIso B O).hom =
      (boundarySupportIso K B O).hom ≫
        SSet.Subcomplex.homOfLE (supportLE (supportLE le_top B) O) := by
  ext q s
  rfl

theorem supported_boundary_quasiIso (K : (Singular (Y:=Y)).Subcomplex) (B O : Set Y)
    (h : QuasiIso
      (SSet.chainComplexMap (K.preimage (boundaryInclusion B O)).ι rationalCoeff)) :
    QuasiIso
      (SSet.chainComplexMap
        (SSet.Subcomplex.homOfLE (supportLE (supportLE (K:=K) le_top B) O)) rationalCoeff) := by
  let F := (SSet.chainComplexFunctor (ModuleCat ℚ)).obj rationalCoeff
  letI := h
  have he : F.map (K.preimage (boundaryInclusion B O)).ι ≫ F.map (ordinaryBoundarySupportIso B O).hom =
      F.map (boundarySupportIso K B O).hom ≫
        F.map (SSet.Subcomplex.homOfLE (supportLE (supportLE le_top B) O)) := by
    rw [← Functor.map_comp, ← Functor.map_comp, boundary_support_square]
  haveI : QuasiIso
      (F.map (boundarySupportIso K B O).hom ≫
        F.map (SSet.Subcomplex.homOfLE (supportLE (supportLE le_top B) O))) := by
    rw [← he]
    infer_instance
  exact quasiIso_of_comp_left (F.map (boundarySupportIso K B O).hom)
    (F.map (SSet.Subcomplex.homOfLE (supportLE (supportLE le_top B) O)))

open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open DR02RelativeWeightedOpenExtension

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
  (raw : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{uRaw36} d.disk n x.omega)
  (s : Finset (P023DR04Labels.Label x d n hn raw)) (hs : s.Nonempty)

include hs in
theorem actual_supported_quasiIso : QuasiIso
    (SSet.chainComplexMap
      (SSet.Subcomplex.homOfLE
        (supportLE (K:=filledSmoothSingular x d n hn) le_top (W x d n hn raw s))) rationalCoeff) :=
  supported_quasiIso (filledSmoothSingular x d n hn) (W x d n hn raw s)
    (P022SelectedCells.absolute_quasiIso x d n hn raw s hs)

include hs in
theorem actual_supported_boundary_quasiIso : QuasiIso
    (SSet.chainComplexMap
      (SSet.Subcomplex.homOfLE
        (supportLE (supportLE (K:=filledSmoothSingular x d n hn) le_top
          (filledBoundary x d n hn)) (W x d n hn raw s))) rationalCoeff) :=
  supported_boundary_quasiIso (filledSmoothSingular x d n hn)
    (filledBoundary x d n hn) (W x d n hn raw s)
    (P022SelectedCells.boundary_quasiIso x d n hn raw s hs)

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P022SelectedSupport
