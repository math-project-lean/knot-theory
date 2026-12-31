import ClassificationOfSurfaces.FiniteCyclicCanonicalRealization
import ClassificationOfSurfaces.FiniteCyclicCancellation
import KnotHolonomy.Geometry.StandardDiskManifold
import KnotHolonomy.Geometry.SurfaceClassificationGenus

/-!
The literal orientable zero-handle single-boundary quotient is the underlying
closed disk. All maps concern the whole original carriers and their topologies.
This does not assert a native smooth disk diffeomorphism.
-/
noncomputable section
open Set Function Topology
open LeanEval.Topology.ClassificationOfSurfaces
open LeanEval.Topology.ClassificationOfSurfaces.SurfaceCellComplex
open LeanEval.Topology.ClassificationOfSurfaces.FiniteCyclicPresentation
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
universe u
namespace KnotHolonomy.Geometry.SurfaceClassificationUnderlyingDisk

/-- The actual free monogon remaining after the connector pair is cancelled. -/
@[reducible] def diskPresentation : FiniteCyclicPresentation :=
  Dyck.oneFace [.pos (0 : Fin 1)]

/-- Its original ordinary-validity witness, without any gluing supplier input. -/
theorem diskPresentation_valid : diskPresentation.IsSurfaceValid := by
  refine ⟨⟨0⟩, ?_, ?_, ?_⟩
  · intro f
    have hf : f = (0 : Fin 1) := Fin.eq_zero f
    subst f
    decide
  · intro f g _
    exact (Fin.eq_zero f).trans (Fin.eq_zero g).symm
  · intro e
    have he : e = (0 : Fin 1) := Fin.eq_zero e
    subst e
    left
    norm_num [diskPresentation, Dyck.oneFace, edgeMultiplicity,
      faceEdgeMultiplicity, FiniteCyclicPresentation.boundary, edgeOfDart]

/-- The unique original boundary occurrence of the free monogon. -/
theorem diskPresentation_occurrence_unique (o : diskPresentation.BoundaryOccurrence) :
    o = ⟨(0 : Fin 1), (0 : Fin 1)⟩ := by
  rcases o with ⟨f, i⟩
  have hf : f = (0 : Fin 1) := Fin.eq_zero f
  subst f
  have hi : i = (0 : Fin 1) := Fin.eq_zero i
  subst i
  rfl

/-- There is no internal pairing, including at the monogon's corner. -/
theorem diskPresentation_identifications_empty :
    diskPresentation.polygonalIdentifications diskPresentation_valid = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro i hi
  rcases hi with ⟨pairing, rfl⟩
  exact pairing.source_ne_target
    ((diskPresentation_occurrence_unique pairing.source).trans
      (diskPresentation_occurrence_unique pairing.target).symm)

/-- The complete free face carrier is the actual complex closed unit disk. -/
def diskPreHomeomorph : diskPresentation.PolygonalPreRealization ≃ₜ Complex.ClosedUnitDisc where
  toFun p := ⟨p.2.val, p.2.property⟩
  invFun z := ⟨0, ⟨z.val, z.property⟩⟩
  left_inv := by
    rintro ⟨f, z⟩
    have hf : f = (0 : Fin 1) := Fin.eq_zero f
    subst f
    rfl
  right_inv _ := rfl
  continuous_toFun := by
    apply continuous_sigma
    intro f
    exact continuous_induced_rng.2 PolygonCell.continuous_val
  continuous_invFun :=
    continuous_sigmaMk.comp (continuous_induced_rng.2 continuous_subtype_val)

/-- Every generated free-monogon identification is literal equality. -/
theorem diskPresentation_related_eq
    {x y : diskPresentation.PolygonalPreRealization}
    (h : diskPresentation.PolygonalGluingRel diskPresentation_valid x y) : x = y := by
  change PolygonGluing.setoid (diskPresentation.polygonalIdentifications diskPresentation_valid) x y at h
  rw [diskPresentation_identifications_empty, PolygonGluing.setoid_empty] at h
  exact h

/-- Both actual quotient maps and their continuous inverses, on the entire carrier. -/
def diskRealizationHomeomorph :
    diskPresentation.PolygonalRealization diskPresentation_valid ≃ₜ Complex.ClosedUnitDisc where
  toFun := Quotient.lift diskPreHomeomorph
    (fun _ _ h => congrArg diskPreHomeomorph (diskPresentation_related_eq h))
  invFun := fun z => diskPresentation.polygonalMk diskPresentation_valid (diskPreHomeomorph.symm z)
  left_inv := by
    intro q
    induction q using Quotient.inductionOn with
    | h x =>
        change diskPresentation.polygonalMk diskPresentation_valid
          (diskPreHomeomorph.symm (diskPreHomeomorph x)) =
            diskPresentation.polygonalMk diskPresentation_valid x
        exact congrArg (diskPresentation.polygonalMk diskPresentation_valid)
          (diskPreHomeomorph.symm_apply_apply x)
  right_inv := fun z => diskPreHomeomorph.apply_symm_apply z
  continuous_toFun := Continuous.quotient_lift diskPreHomeomorph.continuous
    (fun _ _ h => congrArg diskPreHomeomorph (diskPresentation_related_eq h))
  continuous_invFun := (FiniteCyclicPresentation.continuous_polygonalMk _ _).comp diskPreHomeomorph.symm.continuous

/-- Actual canonical connector and boundary edge names, preserving orientation. -/
def zeroBoundaryEdgeEquiv : NormalForm.OrientableEdge 0 1 ≃ Fin 2 where
  toFun
    | .a i => Fin.elim0 i
    | .b i => Fin.elim0 i
    | .c _ => 1
    | .h _ => 0
  invFun i := if i = 0 then .h 0 else .c 0
  left_inv := by
    intro e
    cases e with
    | a i => exact Fin.elim0 i
    | b i => exact Fin.elim0 i
    | c i => have hi : i = (0 : Fin 1) := Fin.eq_zero i; subst i; simp
    | h i => have hi : i = (0 : Fin 1) := Fin.eq_zero i; subst i; simp
  right_inv := by
    intro i
    fin_cases i <;> simp

abbrev zeroBoundaryPresentation := NormalForm.canonicalPresentation (.orientable 0 1)

theorem zeroBoundaryPresentation_valid : zeroBoundaryPresentation.IsSurfaceValid :=
  NormalForm.canonicalPresentation_isSurfaceValid (.orientable 0 1) (Or.inr (by decide))

/-- Reorient only the connector edge, then rotate its inverse pair together. -/
def zeroBoundaryCancellationIso :
    SignedPresentationIso zeroBoundaryPresentation
      (Cancellation.source [.pos (0 : Fin 1)]) := by
  let e : zeroBoundaryPresentation.Edge ≃ Fin 2 :=
    (Fintype.equivFin (NormalForm.OrientableEdge 0 1)).symm.trans zeroBoundaryEdgeEquiv
  have heC : e (Fintype.equivFin (NormalForm.OrientableEdge 0 1) (.c 0)) = 1 := by
    exact congrArg zeroBoundaryEdgeEquiv
      ((Fintype.equivFin (NormalForm.OrientableEdge 0 1)).symm_apply_apply (.c 0))
  have heH : e (Fintype.equivFin (NormalForm.OrientableEdge 0 1) (.h 0)) = 0 := by
    exact congrArg zeroBoundaryEdgeEquiv
      ((Fintype.equivFin (NormalForm.OrientableEdge 0 1)).symm_apply_apply (.h 0))
  refine {
    edgeRelabeling := { edgeEquiv := e, reverse := fun a => e a == 1 }
    faceEquiv := Equiv.refl _
    boundary_rotated := ?_
  }
  intro f
  have hf : f = (0 : Fin 1) := Fin.eq_zero f
  subst f
  change (((ofOneFaceWord (NormalForm.orientableBoundaryWord 0 1)).boundary 0).map
    ({ edgeEquiv := e, reverse := fun a => e a == 1 } :
      EdgeRelabeling zeroBoundaryPresentation.Edge (Fin 2)).mapDart).IsRotated _
  rw [ofOneFaceWord_boundary]
  simp only [NormalForm.orientableBoundaryWord, NormalForm.orientableBoundaryBlock,
    List.ofFn_zero, List.ofFn_succ, List.flatten_cons, List.flatten_nil,
    List.nil_append, List.append_nil, List.map_cons, List.map_nil,
    EdgeRelabeling.mapDart, SignedDart.mapEquiv_pos, SignedDart.mapEquiv_neg, heC, heH]
  change ([SignedDart.neg (1 : Fin 2), SignedDart.pos (0 : Fin 2), SignedDart.pos (1 : Fin 2)]).IsRotated
    [SignedDart.pos 1, SignedDart.neg 1, SignedDart.pos 0]
  exact ⟨2, rfl⟩

/-- Whole canonical realization to free monogon, by the proved connector cancellation. -/
def zeroBoundaryRealizationHomeomorph :
    zeroBoundaryPresentation.PolygonalRealization zeroBoundaryPresentation_valid ≃ₜ
      diskPresentation.PolygonalRealization diskPresentation_valid := by
  have result := Cancellation.polygonallyEquivalentOfSignedIsos
    [.pos (0 : Fin 1)] (by decide) zeroBoundaryCancellationIso
    (SignedPresentationIso.refl diskPresentation)
    zeroBoundaryPresentation_valid diskPresentation_valid
  exact Classical.choice result
/-- Restrict the actual complex Euclidean isometry to the two unchanged closed disks. -/
def complexClosedDiskHomeomorph : Complex.ClosedUnitDisc ≃ₜ StandardDiskManifold.Disk where
  toFun z := ⟨Complex.orthonormalBasisOneI.repr z.val, by
    simpa only [KnotHolonomy.Dots.SharedGeometry.closedD2, Metric.mem_closedBall,
      dist_zero_right, LinearIsometryEquiv.norm_map] using z.property⟩
  invFun z := ⟨Complex.orthonormalBasisOneI.repr.symm z.val, by
    simpa only [KnotHolonomy.Dots.SharedGeometry.closedD2, Metric.mem_closedBall,
      dist_zero_right, LinearIsometryEquiv.norm_map] using z.property⟩
  left_inv z := Subtype.ext (Complex.orthonormalBasisOneI.repr.symm_apply_apply z.val)
  right_inv z := Subtype.ext (Complex.orthonormalBasisOneI.repr.apply_symm_apply z.val)
  continuous_toFun := continuous_induced_rng.2
    (Complex.orthonormalBasisOneI.repr.continuous.comp continuous_subtype_val)
  continuous_invFun := continuous_induced_rng.2
    (Complex.orthonormalBasisOneI.repr.symm.continuous.comp continuous_subtype_val)

/-- The original literal raw relation quotient, including all boundary points and corners. -/
def orientableZeroSingleBoundaryHomeomorph :
    Quot (OrientableRel 0 1) ≃ₜ StandardDiskManifold.Disk :=
  (NormalForm.canonicalOrientableRealizationHomeomorph (Or.inr (by decide))).symm.trans
    (zeroBoundaryRealizationHomeomorph.trans
      (diskRealizationHomeomorph.trans complexClosedDiskHomeomorph))

theorem orientable_zero_singleBoundary_homeomorphic_disk :
    Nonempty (Quot (LeanEval.Topology.ClassificationOfSurfaces.OrientableRel 0 1)
      ≃ₜ KnotHolonomy.Geometry.StandardDiskManifold.Disk) :=
  ⟨orientableZeroSingleBoundaryHomeomorph⟩

/-- Conditional classifier branch only: actual H1 rank 2p and genuine genus zero force p=0. -/
theorem actualCoreOrientableSingleBoundary_parameter_zero
    (S : SurfaceGenus.CompactSurfaceCore.{u}) (p : ℕ)
    (e : S.carrier ≃ₜ Quot (OrientableRel p 1))
    (hzero : SurfaceHomology.HasHomologicalGenus S.carrier 0) : p = 0 := by
  have hp := SurfaceClassificationGenus.actualCoreOrientableOneBoundary_H1_finrank S p e
  have hz := SurfaceHomology.finrank_of_hasHomologicalGenus hzero
  omega

/-- The SAME original Core, in the given orientable single-boundary branch, to the literal Disk.
Boundary count and orientation branch production are separate pending obligations. -/
def actualCoreUnderlyingDiskOfOrientableSingleBoundary
    (S : SurfaceGenus.CompactSurfaceCore.{u}) (p : ℕ)
    (e : S.carrier ≃ₜ Quot (OrientableRel p 1))
    (hzero : SurfaceHomology.HasHomologicalGenus S.carrier 0) :
    S.carrier ≃ₜ StandardDiskManifold.Disk := by
  have hp := actualCoreOrientableSingleBoundary_parameter_zero S p e hzero
  subst p
  exact e.trans orientableZeroSingleBoundaryHomeomorph

/-- Bounded conditional Core output; no desired Disk-homeomorphism or smoothing input. -/
theorem actualCore_genusZero_underlying_disk_of_orientable_singleBoundary
    (S : SurfaceGenus.CompactSurfaceCore.{u}) (p : ℕ)
    (e : S.carrier ≃ₜ Quot (OrientableRel p 1))
    (hzero : SurfaceHomology.HasHomologicalGenus S.carrier 0) :
    Nonempty (S.carrier ≃ₜ StandardDiskManifold.Disk) :=
  ⟨actualCoreUnderlyingDiskOfOrientableSingleBoundary S p e hzero⟩
end KnotHolonomy.Geometry.SurfaceClassificationUnderlyingDisk

/-! Actual SAME Core recognition after the actual orientable single-boundary classifier.
The connected native boundary and genuine genus-zero inputs are the original inputs;
no classifier branch, homeomorphism, or Disk supplier is added as an external premise. -/
namespace KnotHolonomy.Geometry.SurfaceClassificationUnderlyingDisk
open SurfaceLocalGeometry SurfaceGenus

/-- The actual classifier produces p,e; the proved whole Disk model discharges the branch. -/
theorem actualCore_genusZero_underlying_disk
    (S : CompactSurfaceCore.{u})
    (hb : IsConnected (boundaryModel.boundary S.carrier))
    (hzero : SurfaceHomology.HasHomologicalGenus S.carrier 0) :
    Nonempty (S.carrier ≃ₜ StandardDiskManifold.Disk) := by
  rcases SurfaceClassificationGenus.actualCore_orientable_singleBoundary_classification S hb with
    ⟨p, ⟨e⟩⟩
  exact actualCore_genusZero_underlying_disk_of_orientable_singleBoundary S p e hzero

/-- A choice of the same actual whole-carrier output, with the same original inputs only. -/
noncomputable def actualCoreGenusZeroUnderlyingDisk
    (S : CompactSurfaceCore.{u})
    (hb : IsConnected (boundaryModel.boundary S.carrier))
    (hzero : SurfaceHomology.HasHomologicalGenus S.carrier 0) :
    S.carrier ≃ₜ StandardDiskManifold.Disk :=
  Classical.choice (actualCore_genusZero_underlying_disk S hb hzero)

end KnotHolonomy.Geometry.SurfaceClassificationUnderlyingDisk
