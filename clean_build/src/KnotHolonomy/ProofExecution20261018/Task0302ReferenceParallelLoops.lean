import KnotHolonomy.ProofExecution20261018.Task0302ActualParallelLoops
import KnotHolonomy.ProofExecution20261018.Task0302ReferenceCarrierGaussZero

/-!
# Actual closed reference curves and their zero B-minus-A Gauss class

The reference band is the literal original horizontal slit, with the same
physical-width parameter and the same actual Bowl connector as the original
closed parallel curves.  Complete distinct-width separation is proved on
the original Bowl-and-slit carrier before using its verified reference
embedding and configuration-space H2-zero theorem.

Only the zero-width reference circle is identified with the actual original
circle under the supported port inverse.  No off-center original band is
identified with the reference graph ribbon.
-/

noncomputable section
set_option autoImplicit false
open Set Function Topology

namespace KnotHolonomy.ProofExecution20261018.Task0302.ReferenceParallelLoops

open KnotHolonomy.Geometry KnotHolonomy.Family
open KnotHolonomy.Handoff20261011
open TargetLinkingGaussMap TargetSeifertPairing
open IntegralSingularLoopClass IntegralTorusGaussCycle
open DoubleTwistSeifertNegativeBowl DoubleTwistSeifertPositiveBandSurface
open DoubleTwistSeifertPositivePortMotion
open BowlSlitBinding ActualFoldStraightening ActualBandParallelStrip
open ActualParallelLoops PlanarBowlConnectors ReferenceGraphRibbon
open ReferenceCarrierDeformation ReferenceGraphCarrierDeformation ReferenceCarrierGaussZero
open DifferentialGeometry.Topology

local notation "R3" => Fin 3 → ℝ

variable (m : ℕ) (hm : 0 < m)

private theorem physicalWidth_abs (y : PhysicalWidth m hm) :
    |(y : ℝ)| ≤ collarHalfWidth m hm := abs_le.mpr y.property

private theorem physicalWidth_slit (y : PhysicalWidth m hm) :
    |(y : ℝ)| ≤ slitHalfWidth m hm :=
  (physicalWidth_abs m hm y).trans (collarHalfWidth_le_slit m hm)

private theorem slit_mem_image (t : unitInterval) (y : PhysicalWidth m hm) :
    originalZeroSlitStrip m hm ((t : ℝ), (y : ℝ)) ∈ slitImage m hm :=
  ⟨((t : ℝ), (y : ℝ)), ⟨t.property, physicalWidth_abs m hm y⟩, rfl⟩

/-- The literal slit, using exactly the original physical-width interval. -/
def referenceSlitStrip : C(unitInterval × PhysicalWidth m hm, ReferenceCarrier m hm) where
  toFun q := ⟨originalZeroSlitStrip m hm ((q.1 : ℝ), (q.2 : ℝ)),
    Or.inr (slit_mem_image m hm q.1 q.2)⟩
  continuous_toFun := ((originalZeroSlitStrip_smooth m hm).continuous.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))).subtype_mk _

/-- The SAME actual five-cell Bowl connector as in the original parallel
family, now with its actual reference-carrier subtype. -/
def referenceBowlStrip : C(unitInterval × PhysicalWidth m hm, ReferenceCarrier m hm) where
  toFun q := ⟨bowlConnector m hm ((q.1 : ℝ), (q.2 : ℝ)),
    Or.inl (bowlConnector_mem m hm q.1 q.2 q.1.property (physicalWidth_slit m hm q.2))⟩
  continuous_toFun := ((bowlConnector_continuous m hm).comp
    ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))).subtype_mk _

theorem referenceBowlStrip_first_last (y : PhysicalWidth m hm) :
    referenceBowlStrip m hm (0, y) = referenceSlitStrip m hm (0, y) ∧
      referenceBowlStrip m hm (1, y) = referenceSlitStrip m hm (1, y) := by
  constructor <;> apply Subtype.ext
  · exact (bowlConnector_endpoints m hm y (physicalWidth_slit m hm y)).1
  · exact (bowlConnector_endpoints m hm y (physicalWidth_slit m hm y)).2

theorem referenceBowlStrip_mem_bowl (t : unitInterval) (y : PhysicalWidth m hm) :
    (referenceBowlStrip m hm (t, y) : R3) ∈ negativeBowlSet m hm :=
  bowlConnector_mem m hm t y t.property (physicalWidth_slit m hm y)

def referenceBandPath (y : PhysicalWidth m hm) :
    Path (referenceSlitStrip m hm (0, y)) (referenceSlitStrip m hm (1, y)) where
  toFun t := referenceSlitStrip m hm (t, y)
  continuous_toFun := (referenceSlitStrip m hm).continuous.comp
    (continuous_id.prodMk continuous_const)
  source' := rfl
  target' := rfl

def referenceBowlPath (y : PhysicalWidth m hm) :
    Path (referenceSlitStrip m hm (0, y)) (referenceSlitStrip m hm (1, y)) where
  toFun t := referenceBowlStrip m hm (t, y)
  continuous_toFun := (referenceBowlStrip m hm).continuous.comp
    (continuous_id.prodMk continuous_const)
  source' := (referenceBowlStrip_first_last m hm y).1
  target' := (referenceBowlStrip_first_last m hm y).2

/-- The same band-then-reversed-Bowl closed-path clock as the actual family. -/
def referenceClosedLoop (y : PhysicalWidth m hm) :
    Path (referenceSlitStrip m hm (0, y)) (referenceSlitStrip m hm (0, y)) :=
  (referenceBandPath m hm y).trans (referenceBowlPath m hm y).symm

theorem referenceClosedLoop_joint_continuous :
    Continuous (fun q : PhysicalWidth m hm × unitInterval => referenceClosedLoop m hm q.1 q.2) := by
  have hband : Continuous (fun q : PhysicalWidth m hm × unitInterval =>
      referenceBandPath m hm q.1 q.2) :=
    (referenceSlitStrip m hm).continuous.comp continuous_swap
  have hbowl : Continuous (fun q : PhysicalWidth m hm × unitInterval =>
      referenceBowlPath m hm q.1 q.2) :=
    (referenceBowlStrip m hm).continuous.comp continuous_swap
  exact Path.trans_continuous_family (referenceBandPath m hm) hband
    (fun y => (referenceBowlPath m hm y).symm)
      (Path.symm_continuous_family (referenceBowlPath m hm) hbowl)

theorem referenceClosedLoop_range (y : PhysicalWidth m hm) :
    range (referenceClosedLoop m hm y) =
      range (fun t : unitInterval => referenceSlitStrip m hm (t, y)) ∪
        range (fun t : unitInterval => referenceBowlStrip m hm (t, y)) := by
  rw [referenceClosedLoop, Path.trans_range, Path.symm_range]
  rfl

private theorem slit_parameter_eq_of_eq (t s : unitInterval) (y z : PhysicalWidth m hm)
    (he : referenceSlitStrip m hm (t, y) = referenceSlitStrip m hm (s, z)) : y = z := by
  have hp := originalZeroSlitStrip_injOn m hm (physicalWidth_slit m hm y)
    (physicalWidth_slit m hm z) (congrArg Subtype.val he)
  exact Subtype.ext (congrArg Prod.snd hp)

private theorem bowl_parameter_eq_of_eq (t s : unitInterval) (y z : PhysicalWidth m hm)
    (he : referenceBowlStrip m hm (t, y) = referenceBowlStrip m hm (s, z)) : y = z := by
  apply Subtype.ext
  exact bowlConnector_parameter_eq_of_eq m hm t s y z t.property s.property
    (physicalWidth_slit m hm y) (physicalWidth_slit m hm z) (congrArg Subtype.val he)

private theorem slit_bowl_parameter_eq_of_eq (t s : unitInterval) (y z : PhysicalWidth m hm)
    (he : referenceSlitStrip m hm (t, y) = referenceBowlStrip m hm (s, z)) : y = z := by
  have hb : originalZeroSlitStrip m hm ((t : ℝ), (y : ℝ)) ∈ negativeBowlSet m hm := by
    change (referenceSlitStrip m hm (t, y) : R3) ∈ negativeBowlSet m hm
    rw [he]
    exact referenceBowlStrip_mem_bowl m hm s z
  rcases (originalZeroSlitStrip_mem_negativeBowl_iff m hm t y t.property
    (physicalWidth_slit m hm y)).mp hb with ht | ht
  · have ht' : t = 0 := Subtype.ext ht
    subst t
    exact bowl_parameter_eq_of_eq m hm 0 s y z
      ((referenceBowlStrip_first_last m hm y).1.trans he)
  · have ht' : t = 1 := Subtype.ext ht
    subst t
    exact bowl_parameter_eq_of_eq m hm 1 s y z
      ((referenceBowlStrip_first_last m hm y).2.trans he)

/-- Every collision on the complete closed reference curves forces equal y.
All four cases use actual slit/Bowl suppliers. -/
theorem referenceClosedLoop_parameter_eq_of_eq (t s : unitInterval) (y z : PhysicalWidth m hm)
    (he : referenceClosedLoop m hm y t = referenceClosedLoop m hm z s) : y = z := by
  have hyt : referenceClosedLoop m hm y t ∈ range (referenceClosedLoop m hm y) := ⟨t, rfl⟩
  have hzs : referenceClosedLoop m hm z s ∈ range (referenceClosedLoop m hm z) := ⟨s, rfl⟩
  rw [referenceClosedLoop_range] at hyt hzs
  rcases hyt with ⟨a, ha⟩ | ⟨a, ha⟩ <;> rcases hzs with ⟨b, hb⟩ | ⟨b, hb⟩
  · exact slit_parameter_eq_of_eq m hm a b y z (ha.trans (he.trans hb.symm))
  · exact slit_bowl_parameter_eq_of_eq m hm a b y z (ha.trans (he.trans hb.symm))
  · exact (slit_bowl_parameter_eq_of_eq m hm b a z y (hb.trans (he.symm.trans ha.symm))).symm
  · exact bowl_parameter_eq_of_eq m hm a b y z (ha.trans (he.trans hb.symm))

def referenceCircle (y : PhysicalWidth m hm) : C(LoopCircle, ReferenceCarrier m hm) :=
  closedLoopMap (referenceClosedLoop m hm y)

theorem referenceCircle_parameter_eq_of_eq (s t : LoopCircle) (y z : PhysicalWidth m hm)
    (he : referenceCircle m hm y s = referenceCircle m hm z t) : y = z := by
  obtain ⟨u, rfl⟩ := unitInterval_coe_surjective s
  obtain ⟨v, rfl⟩ := unitInterval_coe_surjective t
  change closedLoopMap (referenceClosedLoop m hm y) ((u : ℝ) : LoopCircle) =
    closedLoopMap (referenceClosedLoop m hm z) ((v : ℝ) : LoopCircle) at he
  rw [closedLoopMap_apply, closedLoopMap_apply] at he
  exact referenceClosedLoop_parameter_eq_of_eq m hm u v y z he

theorem referenceCircle_ambient_ranges_disjoint (y z : PhysicalWidth m hm) (hyz : y ≠ z) :
    Disjoint (range (fun s : LoopCircle => (referenceCircle m hm y s : R3)))
      (range (fun t : LoopCircle => (referenceCircle m hm z t : R3))) := by
  apply Set.disjoint_left.mpr
  rintro p ⟨s, hs⟩ ⟨t, ht⟩
  exact hyz (referenceCircle_parameter_eq_of_eq m hm s t y z (Subtype.ext (hs.trans ht.symm)))

def refZeroCircle : C(LoopCircle, ReferenceCarrier m hm) :=
  referenceCircle m hm (zeroPhysicalWidth m hm)

def refPositiveCircle : C(LoopCircle, ReferenceCarrier m hm) :=
  referenceCircle m hm (positivePhysicalWidth m hm)

theorem refPositiveCircle_ne_refZeroCircle (s t : LoopCircle) :
    refPositiveCircle m hm s ≠ refZeroCircle m hm t := by
  intro he
  exact positivePhysicalWidth_ne_zero m hm
    (referenceCircle_parameter_eq_of_eq m hm s t _ _ he)

/-- The actual ordered pair on the unchanged Torus: FIRST is the explicit
positive-width reference circle; SECOND is the zero-width reference core. -/
def referenceParallelPair : C(Torus, DistinctPair m hm) where
  toFun q := ⟨(refPositiveCircle m hm q.1, refZeroCircle m hm q.2),
    refPositiveCircle_ne_refZeroCircle m hm q.1 q.2⟩
  continuous_toFun := (((refPositiveCircle m hm).continuous.comp continuous_fst).prodMk
    ((refZeroCircle m hm).continuous.comp continuous_snd)).subtype_mk _

def referenceParallelGauss : C(Torus, Sphere2) :=
  (referenceGauss m hm).comp (referenceParallelPair m hm)

theorem referenceParallelGauss_apply (q : Torus) :
    (referenceParallelGauss m hm q : EuclideanSpace ℝ (Fin 3)) =
      let d := r3ToE3 (referenceEmbedding m hm (refZeroCircle m hm q.2) -
        referenceEmbedding m hm (refPositiveCircle m hm q.1))
      ‖d‖⁻¹ • d := rfl

/-- The internally constructed pair consumes the actual reference-carrier
H2-zero map. This is the original literal B-minus-A Torus class. -/
theorem referenceParallelGauss_class_eq_zero :
    mappedTorus2ClassZ (referenceParallelGauss m hm) = 0 := by
  rw [← torus2ClassZ_naturality]
  change integralSingularHomologyMap 2 (referenceParallelGauss m hm) torus2ClassZ = 0
  rw [referenceParallelGauss, integralSingularHomologyMap_comp, referenceGauss_h2_eq_zero]
  rfl

/-- The whole slit is sent to the already verified reference graph formula. -/
theorem referenceEmbedding_referenceSlitStrip (t : unitInterval) (y : PhysicalWidth m hm) :
    referenceEmbedding m hm (referenceSlitStrip m hm (t, y)) =
      graphRibbon m hm 1 ((t : ℝ), (y : ℝ)) := by
  change graphCarrierMove m hm 1 1 (originalZeroSlitStrip m hm ((t : ℝ), (y : ℝ))) = _
  rw [graphCarrierMove_on_slit m hm 1 1 _ (slit_mem_image m hm t y), ambientGraph_slit]

/-- The reference and actual Bowl pieces use the SAME point and clock, with
the original supported inverse applied to that point. -/
theorem referenceEmbedding_referenceBowlStrip (t : unitInterval) (y : PhysicalWidth m hm) :
    referenceEmbedding m hm (referenceBowlStrip m hm (t, y)) =
      positivePortInverse m hm (1, (actualBowlStrip m hm (t, y) : R3)) := by
  exact graphCarrierMove_on_bowl m hm 1 1 (bowlConnector m hm ((t : ℝ), (y : ℝ)))
    (bowlConnector_mem m hm t y t.property (physicalWidth_slit m hm y))

/-- Exact zero-core binding through both closed-path pieces and the original
period-one circle clock. This statement is deliberately limited to y=0. -/
theorem referenceEmbedding_refZeroCircle (s : LoopCircle) :
    referenceEmbedding m hm (refZeroCircle m hm s) =
      positivePortInverse m hm (1, (actualZeroCircle m hm s : R3)) := by
  obtain ⟨t, rfl⟩ := unitInterval_coe_surjective s
  change referenceEmbedding m hm
      (closedLoopMap (referenceClosedLoop m hm (zeroPhysicalWidth m hm)) ((t : ℝ) : LoopCircle)) =
    positivePortInverse m hm (1,
      (closedLoopMap (actualClosedLoop m hm (zeroPhysicalWidth m hm)) ((t : ℝ) : LoopCircle) : R3))
  rw [closedLoopMap_apply, closedLoopMap_apply]
  change referenceEmbedding m hm
      (((referenceBandPath m hm (zeroPhysicalWidth m hm)).trans
        (referenceBowlPath m hm (zeroPhysicalWidth m hm)).symm) t) =
    positivePortInverse m hm (1,
      (((actualBandPath m hm (zeroPhysicalWidth m hm)).trans
        (actualBowlPath m hm (zeroPhysicalWidth m hm)).symm) t : R3))
  rw [Path.trans_apply, Path.trans_apply]
  split_ifs
  · exact (referenceEmbedding_referenceSlitStrip m hm _ _).trans
      ((graphRibbon_one_center_eq_inverse_actualCore m hm _).trans
        (congrArg (fun p : PositiveCarrier m hm => positivePortInverse m hm (1, (p : R3)))
          (actualBandStrip_center m hm _).symm))
  · exact referenceEmbedding_referenceBowlStrip m hm _ _

end KnotHolonomy.ProofExecution20261018.Task0302.ReferenceParallelLoops
