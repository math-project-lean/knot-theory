import KnotHolonomy.Family.KnotExterior
import Mathlib.Topology.Homotopy.Equiv
import Mathlib.Topology.ContinuousOn

/-!
# Actual strong deformation retraction onto the compact knot exterior

The normal vector in the actual punctured closed tube is pushed radially to
its boundary, and the exterior is fixed. Continuity is proved using the two
actual closed subsets of the actual complement. No retraction or continuity
property is supplied as a hypothesis.
-/

noncomputable section
open Set Function Topology
open scoped unitInterval
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

namespace KnotHolonomy.Family.KnotExteriorRetraction

open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family.KnotNormalTwoFrame
open KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotExterior

/-- The actual closed tube, restricted to the actual knot complement. -/
def tubePart (K : Representative) : Set (Complement K) :=
  {p | (p : S3) ∈ closedTube K}

/-- The actual exterior, viewed as a closed subset of the actual complement. -/
def exteriorPart (K : Representative) : Set (Complement K) :=
  {p | (p : S3) ∈ exteriorSet K}

theorem tubePart_isClosed (K : Representative) : IsClosed (tubePart K) :=
  (closedTube_isClosed K).preimage continuous_subtype_val

theorem exteriorPart_isClosed (K : Representative) : IsClosed (exteriorPart K) :=
  (exteriorSet_isClosed K).preimage continuous_subtype_val

theorem tubePart_union_exteriorPart (K : Representative) :
    tubePart K ∪ exteriorPart K = univ := by
  apply Set.eq_univ_iff_forall.mpr
  intro p
  have h : (p : S3) ∈ closedTube K ∪ exteriorSet K := by
    rw [closedTube_union_exterior]
    trivial
  exact h

/-- Actual inverse closed-tube coordinates of a point in the punctured closed tube. -/
def tubeCoordinates (K : Representative) (p : ↥(tubePart K)) : ClosedTubeSource K :=
  (closedTubeHomeomorph K).symm ⟨(p.1 : S3), p.2⟩

theorem tubeCoordinates_continuous (K : Representative) : Continuous (tubeCoordinates K) :=
  (closedTubeHomeomorph K).symm.continuous.comp
    ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)

@[simp] theorem tubeCoordinates_map (K : Representative) (p : ↥(tubePart K)) :
    closedTubeMap K (tubeCoordinates K p) = (p.1 : S3) := by
  exact congrArg (fun q : ↥(closedTube K) => (q : S3))
    ((closedTubeHomeomorph K).apply_symm_apply ⟨(p.1 : S3), p.2⟩)

theorem tubeCoordinates_nonzero (K : Representative) (p : ↥(tubePart K)) :
    (tubeCoordinates K p : Source).2 ≠ 0 := by
  intro h
  have hm := (closedTubeMap_mem_knotImage_iff K (tubeCoordinates K p)).mpr h
  rw [tubeCoordinates_map] at hm
  exact p.1.2 hm

theorem tubeCoordinates_boundary (K : Representative) (p : ↥(tubePart K))
    (hp : p.1 ∈ exteriorPart K) :
    ‖(tubeCoordinates K p : Source).2‖ = tubeRadius K := by
  apply (closedTubeMap_mem_exterior_iff K (tubeCoordinates K p)).mp
  rw [tubeCoordinates_map]
  exact hp

/-- The actual normal length at time `t`. -/
def radialLength (r : ℝ) (t : unitInterval) (v : E2) : ℝ :=
  (1 - (t : ℝ)) * ‖v‖ + (t : ℝ) * r

/-- The explicit radial deformation in the actual real normal plane. -/
def radialVector (r : ℝ) (t : unitInterval) (v : E2) : E2 :=
  (radialLength r t v / ‖v‖) • v

theorem radialLength_pos {r : ℝ} (hr : 0 < r) (t : unitInterval) {v : E2}
    (hv : v ≠ 0) : 0 < radialLength r t v := by
  have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have ht0 := t.2.1
  have ht1 := t.2.2
  dsimp [radialLength]
  by_cases ht : (t : ℝ) = 1
  · simpa [ht] using hr
  · exact add_pos_of_pos_of_nonneg
      (mul_pos (sub_pos.mpr (lt_of_le_of_ne ht1 ht)) hn) (mul_nonneg ht0 hr.le)

theorem radialLength_le {r : ℝ} (t : unitInterval) {v : E2}
    (hv : ‖v‖ ≤ r) : radialLength r t v ≤ r := by
  have ht0 := t.2.1
  have ht1 := t.2.2
  dsimp [radialLength]
  nlinarith

theorem radialVector_norm {r : ℝ} (hr : 0 < r) (t : unitInterval) {v : E2}
    (hv : v ≠ 0) : ‖radialVector r t v‖ = radialLength r t v := by
  have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hl := radialLength_pos hr t hv
  rw [radialVector, norm_smul, Real.norm_eq_abs,
    abs_of_pos (div_pos hl hn), div_mul_cancel₀ _ hn.ne']

theorem radialVector_nonzero {r : ℝ} (hr : 0 < r) (t : unitInterval) {v : E2}
    (hv : v ≠ 0) : radialVector r t v ≠ 0 := by
  apply norm_pos_iff.mp
  rw [radialVector_norm hr t hv]
  exact radialLength_pos hr t hv

@[simp] theorem radialVector_zero {r : ℝ} {v : E2} (hv : v ≠ 0) :
    radialVector r 0 v = v := by
  simp [radialVector, radialLength, (norm_pos_iff.mpr hv).ne']

@[simp] theorem radialVector_one_norm {r : ℝ} (hr : 0 < r) {v : E2}
    (hv : v ≠ 0) : ‖radialVector r 1 v‖ = r := by
  rw [radialVector_norm hr 1 hv]
  simp [radialLength]

theorem radialVector_boundary {r : ℝ} {v : E2} (hr : 0 < r)
    (hv : ‖v‖ = r) (t : unitInterval) : radialVector r t v = v := by
  have hn : ‖v‖ ≠ 0 := hv.trans_ne hr.ne'
  have hl : radialLength r t v = ‖v‖ := by
    dsimp [radialLength]
    rw [hv]
    ring
  simp [radialVector, hl, hn]

/-- Actual closed radial coordinates along the deformation. -/
def radialSource (K : Representative) (t : unitInterval) (p : ↥(tubePart K)) :
    ClosedTubeSource K :=
  ⟨((tubeCoordinates K p : Source).1,
      radialVector (tubeRadius K) t (tubeCoordinates K p : Source).2), by
    change ‖radialVector (tubeRadius K) t (tubeCoordinates K p : Source).2‖ ≤ tubeRadius K
    rw [radialVector_norm (tubeRadius_pos K) t (tubeCoordinates_nonzero K p)]
    exact radialLength_le t (tubeCoordinates K p).2⟩

theorem radialSource_continuous (K : Representative) :
    Continuous (fun q : unitInterval × ↥(tubePart K) => radialSource K q.1 q.2) := by
  have hc : Continuous (fun q : unitInterval × ↥(tubePart K) =>
      (tubeCoordinates K q.2 : Source)) :=
    continuous_subtype_val.comp ((tubeCoordinates_continuous K).comp continuous_snd)
  have ht : Continuous (fun q : unitInterval × ↥(tubePart K) => (q.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have hn := hc.snd.norm
  have hl : Continuous (fun q : unitInterval × ↥(tubePart K) =>
      radialLength (tubeRadius K) q.1 (tubeCoordinates K q.2 : Source).2) :=
    ((continuous_const.sub ht).mul hn).add (ht.mul continuous_const)
  exact (hc.fst.prodMk ((hl.div hn (fun q =>
    (norm_pos_iff.mpr (tubeCoordinates_nonzero K q.2)).ne')).smul hc.snd)).subtype_mk _

/-- Actual deformation on the punctured closed tube, remaining inside the actual complement. -/
def tubeDeformation (K : Representative) (t : unitInterval) (p : ↥(tubePart K)) : Complement K :=
  ⟨closedTubeMap K (radialSource K t p), by
    intro hm
    exact radialVector_nonzero (tubeRadius_pos K) t (tubeCoordinates_nonzero K p)
      ((closedTubeMap_mem_knotImage_iff K (radialSource K t p)).mp hm)⟩

theorem tubeDeformation_continuous (K : Representative) :
    Continuous (fun q : unitInterval × ↥(tubePart K) => tubeDeformation K q.1 q.2) :=
  ((closedTubeMap_continuous K).comp (radialSource_continuous K)).subtype_mk _

@[simp] theorem tubeDeformation_zero (K : Representative) (p : ↥(tubePart K)) :
    tubeDeformation K 0 p = p.1 := by
  apply Subtype.ext
  change closedTubeMap K (radialSource K 0 p) = _
  have he : radialSource K 0 p = tubeCoordinates K p := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · exact radialVector_zero (tubeCoordinates_nonzero K p)
  rw [he, tubeCoordinates_map]

theorem tubeDeformation_boundary (K : Representative) (t : unitInterval)
    (p : ↥(tubePart K)) (hp : p.1 ∈ exteriorPart K) :
    tubeDeformation K t p = p.1 := by
  apply Subtype.ext
  change closedTubeMap K (radialSource K t p) = _
  have he : radialSource K t p = tubeCoordinates K p := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · exact radialVector_boundary (tubeRadius_pos K) (tubeCoordinates_boundary K p hp) t
  rw [he, tubeCoordinates_map]

theorem tubeDeformation_one_mem_exterior (K : Representative) (p : ↥(tubePart K)) :
    tubeDeformation K 1 p ∈ exteriorPart K := by
  apply (closedTubeMap_mem_exterior_iff K (radialSource K 1 p)).mpr
  exact radialVector_one_norm (tubeRadius_pos K) (tubeCoordinates_nonzero K p)

/-- The actual radial deformation, glued to the identity outside the closed tube. -/
def deformation (K : Representative) (q : unitInterval × Complement K) : Complement K := by
  classical
  exact if h : q.2 ∈ tubePart K then tubeDeformation K q.1 ⟨q.2, h⟩ else q.2

theorem deformation_continuous (K : Representative) : Continuous (deformation K) := by
  let A : Set (unitInterval × Complement K) := {q | q.2 ∈ tubePart K}
  let B : Set (unitInterval × Complement K) := {q | q.2 ∈ exteriorPart K}
  have hA : IsClosed A := (tubePart_isClosed K).preimage continuous_snd
  have hB : IsClosed B := (exteriorPart_isClosed K).preimage continuous_snd
  have hcov : A ∪ B = univ := by
    apply Set.eq_univ_iff_forall.mpr
    intro q
    have h : q.2 ∈ tubePart K ∪ exteriorPart K := by
      rw [tubePart_union_exteriorPart]
      trivial
    exact h
  have hcA : ContinuousOn (deformation K) A := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hm : Continuous (fun q : A =>
        (q.1.1, (⟨q.1.2, q.2⟩ : ↥(tubePart K)))) :=
      (continuous_fst.comp continuous_subtype_val).prodMk
        ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
    apply ((tubeDeformation_continuous K).comp hm).congr
    intro q
    simp [deformation, Set.domRestrict, show q.1.2 ∈ tubePart K from q.2]
  have hcB : ContinuousOn (deformation K) B := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hm : Continuous (fun q : B => q.1.2) :=
      continuous_snd.comp continuous_subtype_val
    apply hm.congr
    intro q
    dsimp [Set.domRestrict, deformation]
    split
    · exact (tubeDeformation_boundary K q.1.1 ⟨q.1.2, ‹_›⟩ q.2).symm
    · rfl
  rw [← continuousOn_univ, ← hcov]
  exact hcA.union_of_isClosed hcB hA hB

@[simp] theorem deformation_zero (K : Representative) (p : Complement K) :
    deformation K (0, p) = p := by
  dsimp [deformation]
  split
  · exact tubeDeformation_zero K _
  · rfl

theorem deformation_fixed (K : Representative) (t : unitInterval) (p : Exterior K) :
    deformation K (t, exteriorInclusion K p) = exteriorInclusion K p := by
  dsimp [deformation]
  split
  · apply tubeDeformation_boundary
    exact p.2
  · rfl

theorem deformation_one_mem_exterior (K : Representative) (p : Complement K) :
    deformation K (1, p) ∈ exteriorPart K := by
  dsimp [deformation]
  split
  · exact tubeDeformation_one_mem_exterior K _
  · have h : p ∈ tubePart K ∪ exteriorPart K := by
      rw [tubePart_union_exteriorPart]
      trivial
    exact h.resolve_left ‹_›

/-- The actual continuous retraction from the knot complement to its compact exterior. -/
def retraction (K : Representative) (p : Complement K) : Exterior K :=
  ⟨(deformation K (1, p) : S3), deformation_one_mem_exterior K p⟩

theorem retraction_continuous (K : Representative) : Continuous (retraction K) :=
  (continuous_subtype_val.comp ((deformation_continuous K).comp
    (continuous_const.prodMk continuous_id))).subtype_mk _

@[simp] theorem retraction_inclusion (K : Representative) (p : Exterior K) :
    retraction K (exteriorInclusion K p) = p := by
  apply Subtype.ext
  exact congrArg (fun q : Complement K => (q : S3)) (deformation_fixed K 1 p)

@[simp] theorem inclusion_retraction (K : Representative) (p : Complement K) :
    exteriorInclusion K (retraction K p) = deformation K (1, p) := rfl

/-- The actual exterior inclusion as a bundled continuous map. -/
def inclusionMap (K : Representative) : C(Exterior K, Complement K) :=
  ⟨exteriorInclusion K, exteriorInclusion_continuous K⟩

/-- The actual radial retraction as a bundled continuous map. -/
def retractionMap (K : Representative) : C(Complement K, Exterior K) :=
  ⟨retraction K, retraction_continuous K⟩

/-- The actual continuous deformation from identity to inclusion after radial retraction. -/
def deformationHomotopy (K : Representative) :
    (ContinuousMap.id (Complement K)).Homotopy ((inclusionMap K).comp (retractionMap K)) where
  toFun := deformation K
  continuous_toFun := deformation_continuous K
  map_zero_left := deformation_zero K
  map_one_left := fun _ => rfl

/-- Every exterior point is fixed at every time: the actual deformation is strong. -/
theorem deformationHomotopy_fixed (K : Representative) (t : unitInterval) (p : Exterior K) :
    deformationHomotopy K (t, exteriorInclusion K p) = exteriorInclusion K p :=
  deformation_fixed K t p

/-- The actual deformation is relative to the entire actual exterior subset.
Together with `retraction_inclusion`, this is the strong deformation retraction. -/
def deformationHomotopyRel (K : Representative) :
    (ContinuousMap.id (Complement K)).HomotopyRel
      ((inclusionMap K).comp (retractionMap K)) (exteriorPart K) where
  toHomotopy := deformationHomotopy K
  prop' t p hp := deformation_fixed K t ⟨(p : S3), hp⟩

/-- Actual inclusion and actual radial retraction are genuine homotopy inverses. -/
def exteriorHomotopyEquiv (K : Representative) :
    ContinuousMap.HomotopyEquiv (Exterior K) (Complement K) where
  toFun := inclusionMap K
  invFun := retractionMap K
  left_inv := by
    have he : (retractionMap K).comp (inclusionMap K) = ContinuousMap.id (Exterior K) := by
      apply ContinuousMap.ext
      intro p
      exact retraction_inclusion K p
    rw [he]
  right_inv := ⟨(deformationHomotopy K).symm⟩

/-- The actual based exterior fundamental group maps isomorphically into the actual complement. -/
def exteriorGroupEquiv (K : Representative) (p : Exterior K) :
    FundamentalGroup (Exterior K) p ≃* FundamentalGroup (Complement K) (exteriorInclusion K p) :=
  (FundamentalGroupoidFunctor.equivOfHomotopyEquiv (exteriorHomotopyEquiv K)).fullyFaithfulFunctor.mulEquivEnd
    (FundamentalGroupoid.mk p)

/-- Its forward map is exactly the standard map induced by the actual exterior inclusion. -/
theorem exteriorGroupEquiv_apply (K : Representative) (p : Exterior K)
    (γ : FundamentalGroup (Exterior K) p) :
    exteriorGroupEquiv K p γ = FundamentalGroup.map (inclusionMap K) p γ := rfl

/-- Based fundamental-group identification at the actual boundary point `(1,1)`. -/
def boundaryGroupEquiv (K : Representative) :
    FundamentalGroup (Exterior K) (boundaryPoint K) ≃*
      FundamentalGroup (Complement K) (exteriorInclusion K (boundaryPoint K)) :=
  exteriorGroupEquiv K (boundaryPoint K)

end KnotHolonomy.Family.KnotExteriorRetraction


