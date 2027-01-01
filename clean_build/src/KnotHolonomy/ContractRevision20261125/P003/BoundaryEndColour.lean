import KnotHolonomy.ContractRevision20261125.P003.BoundaryConnectionRestriction
import KnotHolonomy.ContractRevision20261125.P003.BoundaryAdjointModel
import KnotHolonomy.ContractRevision20261125.P003.BoundaryAdjointConjugation
import KnotHolonomy.ContractRevision20261125.P003.BoundaryAtlasColourIsotropy

/-!
The actual original end framing as a unitary coordinate equivalence, followed
by its adjoint colour comparison with the given four-dimensional atlas.
No alignment of the normal reduction with the fixed end first coordinate is
assumed. This file records colour on actual matching physical fibres.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
open Set Function Bundle Manifold
open scoped Topology Manifold ContDiff InnerProductSpace

namespace KnotHolonomy.ContractRevision20261125.P003.BoundaryEndColour
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Family.KnotComplement
open ASDSectors ASDAdjoint BoundaryConnectionRestriction
open KnotHolonomy.Dots.Development.SingularAnalysis SU2HilbertTrace
open CompatibleCover

universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}

/-- Literal outer/inner end coefficient, promoted using the original Hermitian
compatibility to a unitary equivalence on the same physical fibre. -/
def endFrame (E : FramedSU2Bundle.{u} d G) (side : Bool)
    (t : Completion.PositiveTime) (q : Complement (ASDGeometry.endKnot (K := K) side)) :
    E.Fiber (endSlice G side t q) ≃ₗᵢ[ℂ] SU2Model := by
  letI := G.ambientCharts
  cases side with
  | false =>
    let p : UnitS3 × Completion.EndTime := (q.val, Completion.positiveTimeToEndTime t)
    have hp : Completion.innerEndMap d p ∈ E.inner.baseSet := E.inner_end (mem_range_self p)
    let e := E.inner.continuousLinearEquivAt ℂ (Completion.innerEndMap d p) hp
    change E.bundle.Fiber (Completion.innerEndMap d p) ≃ₗᵢ[ℂ] SU2Model
    apply LinearIsometryEquiv.symm
    apply e.symm.toLinearEquiv.isometryOfInner
    intro v w
    change inner ℂ (e.symm v) (e.symm w) = inner ℂ v w
    rw [show e.symm v = E.inner.symmL ℂ (Completion.innerEndMap d p) v from
      congrFun (E.inner.symm_continuousLinearEquivAt_eq (R := ℂ) hp) v,
      show e.symm w = E.inner.symmL ℂ (Completion.innerEndMap d p) w from
      congrFun (E.inner.symm_continuousLinearEquivAt_eq (R := ℂ) hp) w]
    exact E.inner_unitary p v w
  | true =>
    let p : UnitS3 × Completion.EndTime := (q.val, Completion.positiveTimeToEndTime t)
    have hp : Completion.outerEnd d p ∈ E.outer.baseSet := E.outer_end (mem_range_self p)
    let e := E.outer.continuousLinearEquivAt ℂ (Completion.outerEnd d p) hp
    change E.bundle.Fiber (Completion.outerEnd d p) ≃ₗᵢ[ℂ] SU2Model
    apply LinearIsometryEquiv.symm
    apply e.symm.toLinearEquiv.isometryOfInner
    intro v w
    change inner ℂ (e.symm v) (e.symm w) = inner ℂ v w
    rw [show e.symm v = E.outer.symmL ℂ (Completion.outerEnd d p) v from
      congrFun (E.outer.symm_continuousLinearEquivAt_eq (R := ℂ) hp) v,
      show e.symm w = E.outer.symmL ℂ (Completion.outerEnd d p) w from
      congrFun (E.outer.symm_continuousLinearEquivAt_eq (R := ℂ) hp) w]
    exact E.outer_unitary p v w

theorem endFrame_apply (E : FramedSU2Bundle.{u} d G) (side : Bool)
    (t : Completion.PositiveTime) (q : Complement (ASDGeometry.endKnot (K := K) side))
    (v : E.Fiber (endSlice G side t q)) :
    endFrame E side t q v = ASDReference.endCoefficient E side (endSlice G side t q) v := by
  cases side <;> rfl

theorem endFrame_inner (E : FramedSU2Bundle.{u} d G) (side : Bool)
    (t : Completion.PositiveTime) (q : Complement (ASDGeometry.endKnot (K := K) side))
    (v w : E.Fiber (endSlice G side t q)) :
    inner ℂ (ASDReference.endCoefficient E side (endSlice G side t q) v)
      (ASDReference.endCoefficient E side (endSlice G side t q) w) = inner ℂ v w := by
  rw [← endFrame_apply E side t q v, ← endFrame_apply E side t q w]
  exact (endFrame E side t q).inner_map_map v w

/-- Equality transport only; it never changes the physical adjoint fibre. -/
def adjointFiberCast (E : FramedSU2Bundle.{u} d G) {q r : ASDGeometry.Complement G}
    (h : q = r) : Fiber E q ≃ₗᵢ[ℝ] Fiber E r := by
  subst r
  exact LinearIsometryEquiv.refl ℝ (Fiber E q)

theorem adjointFiberCast_apply (E : FramedSU2Bundle.{u} d G)
    {q r : ASDGeometry.Complement G} (h : q = r) (T : Fiber E q) :
    adjointFiberCast E h T = h ▸ T := by
  subst r
  rfl

theorem adjointFiberCast_trans (E : FramedSU2Bundle.{u} d G)
    {q r s : ASDGeometry.Complement G} (h : q = r) (h' : r = s) (T : Fiber E q) :
    adjointFiberCast E h' (adjointFiberCast E h T) = adjointFiberCast E (h.trans h') T := by
  subst r
  subst s
  rfl

/-- Original end coefficients of the actual adjoint fibre, in the unchanged
normalized-trace Hilbert su(2) model. -/
def endColour (E : FramedSU2Bundle.{u} d G) (side : Bool)
    (t : Completion.PositiveTime) (q : Complement (ASDGeometry.endKnot (K := K) side)) :
    Fiber E (endSlice G side t q) ≃ₗᵢ[ℝ] HilbertSU2 :=
  (BoundaryAdjointConjugation.conjugation (endFrame E side t q)).trans
    BoundaryAdjointModel.modelIdentification.val

theorem endColour_matrix (E : FramedSU2Bundle.{u} d G) (side : Bool)
    (t : Completion.PositiveTime) (q : Complement (ASDGeometry.endKnot (K := K) side))
    (T : Fiber E (endSlice G side t q)) (i j : Fin 2) :
    toMatrix (endColour E side t q T) i j =
      ASDReference.endCoefficient E side (endSlice G side t q)
        (AdjointFiber.toEnd _ T ((endFrame E side t q).symm
          (EuclideanSpace.basisFun (Fin 2) ℂ j))) i := by
  change toMatrix (BoundaryAdjointModel.modelIdentification.val
    (BoundaryAdjointConjugation.conjugation (endFrame E side t q) T)) i j = _
  rw [BoundaryAdjointModel.modelIdentification.property]
  change AdjointFiber.toEnd SU2Model
    (BoundaryAdjointConjugation.conjugation (endFrame E side t q) T)
      (EuclideanSpace.basisFun (Fin 2) ℂ j) i = _
  rw [BoundaryAdjointConjugation.toEnd_conjugation]
  exact congrArg (fun v : SU2Model => v i) (endFrame_apply E side t q _)

theorem endColour_norm (E : FramedSU2Bundle.{u} d G) (side : Bool)
    (t : Completion.PositiveTime) (q : Complement (ASDGeometry.endKnot (K := K) side))
    (T : Fiber E (endSlice G side t q)) : ‖endColour E side t q T‖ = ‖T‖ :=
  (endColour E side t q).norm_map T

/-- The given atlas fibre isometry, in exactly the same Hilbert model. -/
def atlasColour (E : FramedSU2Bundle.{u} d G) {n : ℕ} {omega : ℝ}
    (C : OrbifoldChart E n omega) (z : OffAxisSource (G := G) n C.chart) :
    Fiber E (coverPoint n C.chart z) ≃ₗᵢ[ℝ] HilbertSU2 :=
  (C.fiberIsometry z).trans BoundaryAdjointModel.modelIdentification.val

theorem atlasColour_conjugation (E : FramedSU2Bundle.{u} d G) {n : ℕ} {omega : ℝ}
    (C : OrbifoldChart E n omega) (z : OffAxisSource (G := G) n C.chart)
    (T : Fiber E (coverPoint n C.chart z)) :
    atlasColour E C z T = BoundaryAdjointModel.modelIdentification.val
      (BoundaryAdjointConjugation.conjugation (C.unitaryFrame z) T) := by
  change BoundaryAdjointModel.modelIdentification.val (C.fiberIsometry z T) = _
  apply congrArg BoundaryAdjointModel.modelIdentification.val
  apply Subtype.ext
  change AdjointFiber.toEnd SU2Model (C.fiberIsometry z T) =
    AdjointFiber.toEnd SU2Model (BoundaryAdjointConjugation.conjugation (C.unitaryFrame z) T)
  rw [C.frame_conjugation, BoundaryAdjointConjugation.toEnd_conjugation]
  rfl

theorem atlasColour_matrix (E : FramedSU2Bundle.{u} d G) {n : ℕ} {omega : ℝ}
    (C : OrbifoldChart E n omega) (z : OffAxisSource (G := G) n C.chart)
    (T : Fiber E (coverPoint n C.chart z)) (i j : Fin 2) :
    toMatrix (atlasColour E C z T) i j =
      C.unitaryFrame z (AdjointFiber.toEnd _ T
        ((C.unitaryFrame z).symm (EuclideanSpace.basisFun (Fin 2) ℂ j))) i := by
  change toMatrix (BoundaryAdjointModel.modelIdentification.val (C.fiberIsometry z T)) i j = _
  rw [BoundaryAdjointModel.modelIdentification.property]
  change AdjointFiber.toEnd SU2Model (C.fiberIsometry z T)
      (EuclideanSpace.basisFun (Fin 2) ℂ j) i = _
  rw [C.frame_conjugation]
  rfl

/-- The actual S-dependent colour change at a matching end/cover point.
The only equality parameter identifies the same physical base point. -/
def actualColourChange (E : FramedSU2Bundle.{u} d G) {n : ℕ} {omega : ℝ}
    (C : OrbifoldChart E n omega) (z : OffAxisSource (G := G) n C.chart)
    (side : Bool) (t : Completion.PositiveTime)
    (q : Complement (ASDGeometry.endKnot (K := K) side))
    (h : coverPoint n C.chart z = endSlice G side t q) : HilbertSU2 ≃ₗᵢ[ℝ] HilbertSU2 :=
  (endColour E side t q).symm.trans
    ((adjointFiberCast E h.symm).trans (atlasColour E C z))

theorem actualColourChange_apply (E : FramedSU2Bundle.{u} d G) {n : ℕ} {omega : ℝ}
    (C : OrbifoldChart E n omega) (z : OffAxisSource (G := G) n C.chart)
    (side : Bool) (t : Completion.PositiveTime)
    (q : Complement (ASDGeometry.endKnot (K := K) side))
    (h : coverPoint n C.chart z = endSlice G side t q)
    (T : Fiber E (endSlice G side t q)) :
    actualColourChange E C z side t q h (endColour E side t q T) =
      atlasColour E C z (adjointFiberCast E h.symm T) := by
  change atlasColour E C z (adjointFiberCast E h.symm
    ((endColour E side t q).symm (endColour E side t q T))) = _
  rw [LinearIsometryEquiv.symm_apply_apply]

theorem actualColourChange_norm (E : FramedSU2Bundle.{u} d G) {n : ℕ} {omega : ℝ}
    (C : OrbifoldChart E n omega) (z : OffAxisSource (G := G) n C.chart)
    (side : Bool) (t : Completion.PositiveTime)
    (q : Complement (ASDGeometry.endKnot (K := K) side))
    (h : coverPoint n C.chart z = endSlice G side t q) (v : HilbertSU2) :
    ‖actualColourChange E C z side t q h v‖ = ‖v‖ :=
  (actualColourChange E C z side t q h).norm_map v

theorem actualColourChange_matrix (E : FramedSU2Bundle.{u} d G) {n : ℕ} {omega : ℝ}
    (C : OrbifoldChart E n omega) (z : OffAxisSource (G := G) n C.chart)
    (side : Bool) (t : Completion.PositiveTime)
    (q : Complement (ASDGeometry.endKnot (K := K) side))
    (h : coverPoint n C.chart z = endSlice G side t q)
    (T : Fiber E (endSlice G side t q)) (i j : Fin 2) :
    toMatrix (actualColourChange E C z side t q h (endColour E side t q T)) i j =
      C.unitaryFrame z (AdjointFiber.toEnd _ (adjointFiberCast E h.symm T)
        ((C.unitaryFrame z).symm (EuclideanSpace.basisFun (Fin 2) ℂ j))) i := by
  rw [actualColourChange_apply]
  exact atlasColour_matrix E C z _ i j

/-- The atlas isotropy is exactly the original Hilbert deck character. -/
theorem atlasColour_deck (E : FramedSU2Bundle.{u} d G) {n : ℕ} {omega : ℝ}
    (C : OrbifoldChart E n omega) (k : ℤ)
    (z w : OffAxisSource (G := G) n C.chart)
    (hw : w.val = deckCoordinates n k z.val)
    (hbase : coverPoint n C.chart w = coverPoint n C.chart z)
    (T : Fiber E (coverPoint n C.chart z)) :
    atlasColour E C w (adjointFiberCast E hbase.symm T) =
      gaugeLinear (deckGauge C.ell (deckCircle n k)) (atlasColour E C z T) := by
  change BoundaryAdjointModel.modelIdentification.val
    (C.fiberIsometry w (adjointFiberCast E hbase.symm T)) = _
  rw [adjointFiberCast_apply, C.deck_fibers k z w hw hbase T]
  exact BoundaryAtlasColourIsotropy.hilbert_isotropy E C k (C.fiberIsometry z T)

theorem actualColourChange_deck (E : FramedSU2Bundle.{u} d G) {n : ℕ} {omega : ℝ}
    (C : OrbifoldChart E n omega) (k : ℤ)
    (z w : OffAxisSource (G := G) n C.chart)
    (hw : w.val = deckCoordinates n k z.val)
    (hbase : coverPoint n C.chart w = coverPoint n C.chart z)
    (side : Bool) (t : Completion.PositiveTime)
    (q : Complement (ASDGeometry.endKnot (K := K) side))
    (hpoint : coverPoint n C.chart z = endSlice G side t q) (v : HilbertSU2) :
    actualColourChange E C w side t q (hbase.trans hpoint) v =
      gaugeLinear (deckGauge C.ell (deckCircle n k))
        (actualColourChange E C z side t q hpoint v) := by
  let T := (endColour E side t q).symm v
  have hc : adjointFiberCast E (hbase.trans hpoint).symm T =
      adjointFiberCast E hbase.symm (adjointFiberCast E hpoint.symm T) := by
    rw [adjointFiberCast_trans]
  change atlasColour E C w (adjointFiberCast E (hbase.trans hpoint).symm T) = _
  rw [hc]
  exact atlasColour_deck E C k z w hw hbase (adjointFiberCast E hpoint.symm T)

/-- Concrete specialization to the unchanged Raw atlas and end framing. -/
def actualSColourChange {n : ℕ} {omega : ℝ} (S : ASDSetup.Raw.{u} d n omega)
    (p : Completion.Surface d)
    (z : OffAxisSource (G := S.completion) n (S.atlas.charts p).chart)
    (side : Bool) (t : Completion.PositiveTime)
    (q : Complement (ASDGeometry.endKnot (K := K) side))
    (hpoint : coverPoint n (S.atlas.charts p).chart z = endSlice S.completion side t q) :
    HilbertSU2 ≃ₗᵢ[ℝ] HilbertSU2 :=
  actualColourChange S.bundle (S.atlas.charts p) z side t q hpoint

/-- hS aligns the actual reduction residue with the literal diagonal matrix
in the atlas frame; no end-frame alignment or normal-form hypothesis is added. -/
theorem actualReduction_residue_frame {n : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (p : Completion.Surface d)
    (z : OffAxisSource (G := S.completion) n (S.atlas.charts p).chart)
    (hq : (coverPoint n (S.atlas.charts p).chart z).val ∈ S.normalReduction.neighborhood)
    (v : S.bundle.Fiber (coverPoint n (S.atlas.charts p).chart z)) :
    (S.atlas.charts p).unitaryFrame z
      (ASDReference.residueAction S.bundle S.normalReduction
        ⟨(coverPoint n (S.atlas.charts p).chart z).val,hq⟩ v) =
      WithLp.toLp 2 (fun i => ∑ j : Fin 2,
        KnotHolonomy.Analysis.SU2AngularConnection.H i j *
          ((S.atlas.charts p).unitaryFrame z v) j) := by
  have hp := hS.atlasReduction.2 p z hq v
  unfold ASDReference.residueAction
  rw [map_smul, map_sub, map_smul, hp]
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [KnotHolonomy.Analysis.SU2AngularConnection.H, Fin.sum_univ_two] <;> ring

end KnotHolonomy.ContractRevision20261125.P003.BoundaryEndColour
