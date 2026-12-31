import KnotHolonomy.ProofExecution20261018.Task0302ActualBandParallelStrip
import KnotHolonomy.ProofExecution20261018.Task0302PlanarBowlConnectors
import KnotHolonomy.ProofExecution20261018.Task0302CoreReturnReplacement

/-!
# Actual closed parallel curves in the original positive carrier

The actual physical-y band strip is closed by the reversed actual five-cell
Bowl connector at the SAME physical y.  Every supplier is constructed from
the original carrier.  The complete curves at distinct y have disjoint
ranges, and the original circle is freely homotopic to the zero-width curve.
This supplies actual data for the original normal-to-surface-parallel
comparison; it makes no framing or numerical Gauss-class assertion.
-/

noncomputable section
set_option autoImplicit false
open Set Function Topology

namespace KnotHolonomy.ProofExecution20261018.Task0302.ActualParallelLoops

open KnotHolonomy.Geometry KnotHolonomy.Family
open KnotHolonomy.Handoff20261011
open TargetLinkingGaussMap TargetSeifertPairing
open IntegralSingularLoopClass IntegralTorusGaussCycle IntegralHurewiczGaussParameter
open SeifertPositiveSurfaceSpine
open DoubleTwistSeifertPositiveBandSurface DoubleTwistSeifertNegativeBowl
open DoubleTwistSeifertOuterPlanarCarrier
open DoubleTwistSeifertGlobalPortSources (portGraph)
open BowlSlitBinding ActualFoldStraightening ActualBandParallelStrip
open PlanarBowlConnectors CoreReturnReplacement StemRemoval

local notation "E3" => Fin 3 → ℝ

variable (m : ℕ) (hm : 0 < m)

private theorem physicalWidth_abs (y : PhysicalWidth m hm) :
    |(y : ℝ)| ≤ collarHalfWidth m hm := abs_le.mpr y.property

private theorem physicalWidth_slit (y : PhysicalWidth m hm) :
    |(y : ℝ)| ≤ slitHalfWidth m hm :=
  (physicalWidth_abs m hm y).trans (collarHalfWidth_le_slit m hm)

/-- The explicit actual Bowl connector family, included in the original
positive carrier by its actual whole-Bowl membership. -/
def actualBowlStrip : C(unitInterval × PhysicalWidth m hm, PositiveCarrier m hm) where
  toFun q := ⟨bowlConnector m hm ((q.1 : ℝ), (q.2 : ℝ)),
    Or.inl (bowlConnector_mem m hm q.1 q.2 q.1.property (physicalWidth_slit m hm q.2))⟩
  continuous_toFun := ((bowlConnector_continuous m hm).comp
    ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))).subtype_mk _

theorem actualBowlStrip_continuous : Continuous (actualBowlStrip m hm) :=
  (actualBowlStrip m hm).continuous

theorem actualBowlStrip_mem_bowl (t : unitInterval) (y : PhysicalWidth m hm) :
    (actualBowlStrip m hm (t, y) : E3) ∈ negativeBowlSet m hm :=
  bowlConnector_mem m hm t y t.property (physicalWidth_slit m hm y)

/-- The two actual pieces use exactly the same endpoints at the same y. -/
theorem actualBowlStrip_first_last (y : PhysicalWidth m hm) :
    actualBowlStrip m hm (0, y) = actualBandStrip m hm (0, y) ∧
      actualBowlStrip m hm (1, y) = actualBandStrip m hm (1, y) := by
  constructor <;> apply Subtype.ext
  · exact (bowlConnector_port_endpoints m hm y (physicalWidth_slit m hm y)).1.trans
      (actualBandStrip_first_last m hm y).1.symm
  · exact (bowlConnector_port_endpoints m hm y (physicalWidth_slit m hm y)).2.trans
      (actualBandStrip_first_last m hm y).2.symm

def actualBandPath (y : PhysicalWidth m hm) :
    Path (actualBandStrip m hm (0, y)) (actualBandStrip m hm (1, y)) where
  toFun t := actualBandStrip m hm (t, y)
  continuous_toFun := (actualBandStrip_continuous m hm).comp
    (continuous_id.prodMk continuous_const)
  source' := rfl
  target' := rfl

def actualBowlPath (y : PhysicalWidth m hm) :
    Path (actualBandStrip m hm (0, y)) (actualBandStrip m hm (1, y)) where
  toFun t := actualBowlStrip m hm (t, y)
  continuous_toFun := (actualBowlStrip_continuous m hm).comp
    (continuous_id.prodMk continuous_const)
  source' := (actualBowlStrip_first_last m hm y).1
  target' := (actualBowlStrip_first_last m hm y).2

/-- Original band FIRST-to-LAST, followed by the actual Bowl connector in
reverse. The common basepoint moves with y. -/
def actualClosedLoop (y : PhysicalWidth m hm) :
    Path (actualBandStrip m hm (0, y)) (actualBandStrip m hm (0, y)) :=
  (actualBandPath m hm y).trans (actualBowlPath m hm y).symm

theorem actualClosedLoop_joint_continuous :
    Continuous (fun q : PhysicalWidth m hm × unitInterval => actualClosedLoop m hm q.1 q.2) := by
  have hband : Continuous (fun q : PhysicalWidth m hm × unitInterval =>
      actualBandPath m hm q.1 q.2) :=
    (actualBandStrip_continuous m hm).comp continuous_swap
  have hbowl : Continuous (fun q : PhysicalWidth m hm × unitInterval =>
      actualBowlPath m hm q.1 q.2) :=
    (actualBowlStrip_continuous m hm).comp continuous_swap
  exact Path.trans_continuous_family (actualBandPath m hm) hband
    (fun y => (actualBowlPath m hm y).symm)
      (Path.symm_continuous_family (actualBowlPath m hm) hbowl)

theorem actualClosedLoop_range (y : PhysicalWidth m hm) :
    range (actualClosedLoop m hm y) =
      range (fun t : unitInterval => actualBandStrip m hm (t, y)) ∪
        range (fun t : unitInterval => actualBowlStrip m hm (t, y)) := by
  rw [actualClosedLoop, Path.trans_range, Path.symm_range]
  rfl

private theorem bowl_parameter_eq_of_eq (t s : unitInterval) (y z : PhysicalWidth m hm)
    (he : actualBowlStrip m hm (t, y) = actualBowlStrip m hm (s, z)) : y = z := by
  apply Subtype.ext
  exact bowlConnector_parameter_eq_of_eq m hm t s y z t.property s.property
    (physicalWidth_slit m hm y) (physicalWidth_slit m hm z) (congrArg Subtype.val he)

private theorem band_bowl_parameter_eq_of_eq (t s : unitInterval) (y z : PhysicalWidth m hm)
    (he : actualBandStrip m hm (t, y) = actualBowlStrip m hm (s, z)) : y = z := by
  have hb : (actualBandStrip m hm (t, y) : E3) ∈ negativeBowlSet m hm := by
    rw [he]
    exact actualBowlStrip_mem_bowl m hm s z
  rcases (actualBandStrip_mem_bowl_iff m hm t y).mp hb with ht | ht
  · subst t
    exact bowl_parameter_eq_of_eq m hm 0 s y z
      ((actualBowlStrip_first_last m hm y).1.trans he)
  · subst t
    exact bowl_parameter_eq_of_eq m hm 1 s y z
      ((actualBowlStrip_first_last m hm y).2.trans he)

/-- A collision anywhere on two complete closed curves forces equal physical
width. Mixed collisions use the actual whole-Bowl intersection theorem. -/
theorem actualClosedLoop_parameter_eq_of_eq (t s : unitInterval) (y z : PhysicalWidth m hm)
    (he : actualClosedLoop m hm y t = actualClosedLoop m hm z s) : y = z := by
  have hyt : actualClosedLoop m hm y t ∈ range (actualClosedLoop m hm y) := ⟨t, rfl⟩
  have hzs : actualClosedLoop m hm z s ∈ range (actualClosedLoop m hm z) := ⟨s, rfl⟩
  rw [actualClosedLoop_range] at hyt hzs
  rcases hyt with ⟨a, ha⟩ | ⟨a, ha⟩ <;> rcases hzs with ⟨b, hb⟩ | ⟨b, hb⟩
  · exact congrArg Prod.snd (actualBandStrip_injective m hm (ha.trans (he.trans hb.symm)))
  · exact band_bowl_parameter_eq_of_eq m hm a b y z (ha.trans (he.trans hb.symm))
  · exact (band_bowl_parameter_eq_of_eq m hm b a z y (hb.trans (he.symm.trans ha.symm))).symm
  · exact bowl_parameter_eq_of_eq m hm a b y z (ha.trans (he.trans hb.symm))

def actualCircle (y : PhysicalWidth m hm) : C(LoopCircle, PositiveCarrier m hm) :=
  closedLoopMap (actualClosedLoop m hm y)

theorem actualCircle_parameter_eq_of_eq (s t : LoopCircle) (y z : PhysicalWidth m hm)
    (he : actualCircle m hm y s = actualCircle m hm z t) : y = z := by
  obtain ⟨u, rfl⟩ := unitInterval_coe_surjective s
  obtain ⟨v, rfl⟩ := unitInterval_coe_surjective t
  change closedLoopMap (actualClosedLoop m hm y) ((u : ℝ) : LoopCircle) =
    closedLoopMap (actualClosedLoop m hm z) ((v : ℝ) : LoopCircle) at he
  rw [closedLoopMap_apply, closedLoopMap_apply] at he
  exact actualClosedLoop_parameter_eq_of_eq m hm u v y z he

theorem actualCircle_ambient_ranges_disjoint (y z : PhysicalWidth m hm) (hyz : y ≠ z) :
    Disjoint (range (fun s : LoopCircle => (actualCircle m hm y s : E3)))
      (range (fun t : LoopCircle => (actualCircle m hm z t : E3))) := by
  apply Set.disjoint_left.mpr
  rintro p ⟨s, hs⟩ ⟨t, ht⟩
  exact hyz (actualCircle_parameter_eq_of_eq m hm s t y z (Subtype.ext (hs.trans ht.symm)))

/-- An explicit positive physical width from the already verified radius. -/
def positivePhysicalWidth : PhysicalWidth m hm :=
  ⟨collarHalfWidth m hm / 2, by
    constructor <;> linarith [collarHalfWidth_pos m hm]⟩

theorem positivePhysicalWidth_pos : 0 < (positivePhysicalWidth m hm : ℝ) :=
  half_pos (collarHalfWidth_pos m hm)

theorem positivePhysicalWidth_ne_zero : positivePhysicalWidth m hm ≠ zeroPhysicalWidth m hm := by
  intro he
  have hv := congrArg Subtype.val he
  exact (ne_of_gt (positivePhysicalWidth_pos m hm)) hv

def actualZeroCircle : C(LoopCircle, PositiveCarrier m hm) :=
  actualCircle m hm (zeroPhysicalWidth m hm)

def positiveParallelCircle : C(LoopCircle, PositiveCarrier m hm) :=
  actualCircle m hm (positivePhysicalWidth m hm)

theorem positiveParallelCircle_ne_actualZeroCircle (s t : LoopCircle) :
    positiveParallelCircle m hm s ≠ actualZeroCircle m hm t := by
  intro he
  exact positivePhysicalWidth_ne_zero m hm
    (actualCircle_parameter_eq_of_eq m hm s t _ _ he)

theorem positiveParallelCircle_ambient_ranges_disjoint :
    Disjoint (range (fun s : LoopCircle => (positiveParallelCircle m hm s : E3)))
      (range (fun t : LoopCircle => (actualZeroCircle m hm t : E3))) :=
  actualCircle_ambient_ranges_disjoint m hm _ _ (positivePhysicalWidth_ne_zero m hm)

private theorem scaledPhysicalWidth_mem (q : unitInterval × PhysicalWidth m hm) :
    (q.1 : ℝ) * (q.2 : ℝ) ∈ Icc (-collarHalfWidth m hm) (collarHalfWidth m hm) := by
  have ht := q.1.property
  have hy := q.2.property
  have hδ := collarHalfWidth_pos m hm
  have hl := mul_le_mul_of_nonneg_left hy.1 ht.1
  have hu := mul_le_mul_of_nonneg_left hy.2 ht.1
  constructor <;> nlinarith [ht.2]

/-- Scaling stays in the actual chosen closed physical width for every time. -/
def scaledPhysicalWidth : C(unitInterval × PhysicalWidth m hm, PhysicalWidth m hm) where
  toFun q := ⟨(q.1 : ℝ) * (q.2 : ℝ), scaledPhysicalWidth_mem m hm q⟩
  continuous_toFun := by
    have ht : Continuous (fun q : unitInterval × PhysicalWidth m hm => (q.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    have hy : Continuous (fun q : unitInterval × PhysicalWidth m hm => (q.2 : ℝ)) :=
      continuous_subtype_val.comp continuous_snd
    exact (ht.mul hy).subtype_mk _

theorem scaledPhysicalWidth_zero (y : PhysicalWidth m hm) :
    scaledPhysicalWidth m hm (0, y) = zeroPhysicalWidth m hm := by
  apply Subtype.ext
  simp [scaledPhysicalWidth, zeroPhysicalWidth]

theorem scaledPhysicalWidth_one (y : PhysicalWidth m hm) :
    scaledPhysicalWidth m hm (1, y) = y := by
  apply Subtype.ext
  simp [scaledPhysicalWidth]

def scaledClosedLoopFamily (y : PhysicalWidth m hm) :
    C(unitInterval × unitInterval, PositiveCarrier m hm) where
  toFun q := actualClosedLoop m hm (scaledPhysicalWidth m hm (q.1, y)) q.2
  continuous_toFun := by
    have hparam : Continuous (fun q : unitInterval × unitInterval =>
        (scaledPhysicalWidth m hm (q.1, y), q.2)) :=
      (((scaledPhysicalWidth m hm).continuous.comp
        (continuous_fst.prodMk continuous_const)).prodMk continuous_snd)
    exact Continuous.comp
      (g := fun q : PhysicalWidth m hm × unitInterval => actualClosedLoop m hm q.1 q.2)
      (f := fun q : unitInterval × unitInterval => (scaledPhysicalWidth m hm (q.1, y), q.2))
      (actualClosedLoop_joint_continuous m hm) hparam

/-- A free circle homotopy through the actual original carrier. Its basepoint
is allowed to move so that the endpoint can be disjoint from the core. -/
def actualZeroCircle_actualCircleHomotopy (y : PhysicalWidth m hm) :
    (actualZeroCircle m hm).Homotopy (actualCircle m hm y) := by
  apply closedLoopFamilyHomotopy (actualClosedLoop m hm (zeroPhysicalWidth m hm))
    (actualClosedLoop m hm y) (scaledClosedLoopFamily m hm y)
  · intro s
    change actualClosedLoop m hm (scaledPhysicalWidth m hm (0, y)) s = _
    rw [scaledPhysicalWidth_zero]
  · intro s
    change actualClosedLoop m hm (scaledPhysicalWidth m hm (1, y)) s = _
    rw [scaledPhysicalWidth_one]
  · intro t
    change actualClosedLoop m hm (scaledPhysicalWidth m hm (t, y)) 0 =
      actualClosedLoop m hm (scaledPhysicalWidth m hm (t, y)) 1
    simp only [Path.source, Path.target]

def actualZeroCircle_positiveParallelHomotopy :
    (actualZeroCircle m hm).Homotopy (positiveParallelCircle m hm) :=
  actualZeroCircle_actualCircleHomotopy m hm (positivePhysicalWidth m hm)

private theorem zero_mem_slit : |(0 : ℝ)| ≤ slitHalfWidth m hm := by
  simpa using (slitHalfWidth_pos m hm).le

/-- The literal zero-width actual Bowl path with the original attachment
endpoint types, so the original return-replacement theorem consumes it. -/
private def zeroBowlForward :
    Path (bowlAttachment m hm (Fin.rev (0 : Fin 2)) 0 zeroWidth)
      (bowlAttachment m hm (Fin.rev (0 : Fin 2)) 1 zeroWidth) where
  toFun t := ⟨bowlConnector m hm ((t : ℝ), 0),
    bowlConnector_mem m hm t 0 t.property (zero_mem_slit m hm)⟩
  continuous_toFun := ((bowlConnector_continuous m hm).comp
    (continuous_subtype_val.prodMk continuous_const)).subtype_mk _
  source' := by
    apply Subtype.ext
    change bowlConnector m hm (0, 0) = portGraph m hm
      (firstCapIndex (Fin.rev (0 : Fin 2))) (endY m hm (Fin.rev (0 : Fin 2)) 0 zeroWidth)
    simp only [zeroWidth, endY_zero]
    exact (bowlConnector_port_endpoints m hm 0 (zero_mem_slit m hm)).1
  target' := by
    apply Subtype.ext
    change bowlConnector m hm (1, 0) = portGraph m hm
      (lastCapIndex (Fin.rev (0 : Fin 2))) (endY m hm (Fin.rev (0 : Fin 2)) 1 zeroWidth)
    simp only [zeroWidth, endY_zero]
    exact (bowlConnector_port_endpoints m hm 0 (zero_mem_slit m hm)).2

def actualZeroBowlReturn : ActualZeroBowlReturn m hm := (zeroBowlForward m hm).symm

/-- Equality of the actual circle maps avoids introducing an artificial
identification of the two proof-dependent path basepoint types. -/
theorem closedCoreWithActualReturn_eq_actualZeroCircle :
    closedLoopMap (closedCoreWithBowlReturn m hm (actualZeroBowlReturn m hm)) =
      actualZeroCircle m hm := by
  apply ContinuousMap.ext
  intro s
  obtain ⟨t, rfl⟩ := unitInterval_coe_surjective s
  change closedLoopMap (closedCoreWithBowlReturn m hm (actualZeroBowlReturn m hm))
      ((t : ℝ) : LoopCircle) =
    closedLoopMap (actualClosedLoop m hm (zeroPhysicalWidth m hm)) ((t : ℝ) : LoopCircle)
  rw [closedLoopMap_apply, closedLoopMap_apply]
  change ((physicalCorePath m hm (Fin.rev (0 : Fin 2))).trans
    ((actualZeroBowlReturn m hm).map (bowlInclusion m hm).continuous)) t =
      ((actualBandPath m hm (zeroPhysicalWidth m hm)).trans
        (actualBowlPath m hm (zeroPhysicalWidth m hm)).symm) t
  rw [Path.trans_apply, Path.trans_apply]
  split_ifs
  · exact (actualBandStrip_center m hm _).symm
  · apply Subtype.ext
    rfl

/-- The original diagonal-zero carrier circle is freely homotopic to this
literal actual core and the internally constructed actual Bowl return. -/
def originalCircle_actualZeroCircleHomotopy :
    (carrierCircle m hm 0).Homotopy (actualZeroCircle m hm) := by
  rw [← closedCoreWithActualReturn_eq_actualZeroCircle]
  exact originalCircle_closedCoreWithReturnHomotopy m hm (actualZeroBowlReturn m hm)

/-- The unchanged original normal offset and B-minus-A torus class consume
the actual original-circle homotopy, with no supplied return path. -/
theorem actualGauss00_class_eq_actualZeroCircle (ε : ℝ)
    (hε : ε ∈ Ioo 0 (TargetPushOffSeparation.separationWidth m hm)) :
    actualGauss2ClassZ m hm 0 0 =
      mappedTorus2ClassZ (carrierLoopGaussMap m hm ε hε
        (actualZeroCircle m hm) (actualZeroCircle m hm)) := by
  rw [← closedCoreWithActualReturn_eq_actualZeroCircle]
  exact actualGauss00_class_eq_closedCoreWithReturn m hm (actualZeroBowlReturn m hm) ε hε

end KnotHolonomy.ProofExecution20261018.Task0302.ActualParallelLoops
