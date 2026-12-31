import KnotHolonomy.ProofExecution20261018.Task0302CapShearRemoval

/-! Remove only the actual port-2 final shear from the second ambient loop.
The first loop and its original generated normal at raw time -epsilon stay fixed.
No global half-plane, north fibre, degree, or original Gauss integer is asserted. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Topology
namespace KnotHolonomy.ProofExecution20261018.Task0302.OffDiagonalTenShear
open KnotHolonomy.Handoff20261011
open TargetLinkingGaussMap TargetSeifertPairing IntegralTorusGaussCycle IntegralHurewiczSphere2
open IntegralSingularLoopClass
open KnotHolonomy.Geometry KnotHolonomy.Family
open SeifertPositiveSurfaceSpine DoubleTwistSeifertPositiveBandSurface DoubleTwistSeifertNegativeBowl
open DoubleTwistSeifertGlobalPortSources DoubleTwistSeifertPositivePortMotion
open SmoothTwistBox DoubleTwistCrossingIndex BowlConnector StemRemoval BoundaryGauss
open DoubleTwistSeifertCarrierEndTrimming DoubleTwistSeifertBandLocalGeometry
open DoubleTwistSeifertPositiveBandPreparation
variable (m : ℕ) (hm : 0 < m)

/-- The inverse of the selected actual shear, in its original nonlinear world frame. -/
def portTwoShearRemoval (t : ℝ) (w : DoubleTwistSeifertPositiveBandSurface.Space) :
    DoubleTwistSeifertPositiveBandSurface.Space :=
  frame m hm 2 (attachingSides 2) (rawShearInverse m hm 2 ((t + 1) / 2)
    (frameInverse m hm 2 (attachingSides 2) w))

private theorem removal_continuous : Continuous
    (fun q : ℝ × DoubleTwistSeifertPositiveBandSurface.Space => portTwoShearRemoval m hm q.1 q.2) := by
  have ht : Continuous (fun q : ℝ × DoubleTwistSeifertPositiveBandSurface.Space =>
      (q.1 + 1) / 2) := by fun_prop
  exact (frame_smooth m hm 2 (attachingSides 2)).continuous.comp
    ((rawShearInverse_joint_smooth m hm 2).continuous.comp (ht.prodMk
      ((frameInverse_smooth m hm 2 (attachingSides 2)).continuous.comp continuous_snd)))

private theorem removal_injective (t : ℝ) : Injective (portTwoShearRemoval m hm t) := by
  have hl : LeftInverse
      (fun w => frame m hm 2 (attachingSides 2) (rawShear m hm 2 ((t + 1) / 2)
        (frameInverse m hm 2 (attachingSides 2) w))) (portTwoShearRemoval m hm t) := by
    intro w
    simp only [portTwoShearRemoval, frameInverse_frame, rawShear_inverse_right, frame_frameInverse]
  exact hl.injective

private theorem removal_zero (w : DoubleTwistSeifertPositiveBandSurface.Space) :
    portTwoShearRemoval m hm 0 w = w := by
  have hi := (portShearData m hm 2).inverse_left 0
    (swapNormals (frameInverse m hm 2 (attachingSides 2) w))
  rw [SupportedGraphShear.shear_zero] at hi
  have ht : 2 * (((0 : ℝ) + 1) / 2) - 1 = 0 := by norm_num
  change frame m hm 2 (attachingSides 2) (swapNormals
    (SupportedGraphShear.inverse (portShearData m hm 2).H (portShearData m hm 2).ηw
      (2 * (((0 : ℝ) + 1) / 2) - 1)
      (swapNormals (frameInverse m hm 2 (attachingSides 2) w)))) = w
  rw [ht, hi, swapNormals_twice, frame_frameInverse]

private theorem removal_coordinate_one (t : ℝ) (w : DoubleTwistSeifertPositiveBandSurface.Space) :
    portTwoShearRemoval m hm t w 1 = w 1 := by
  simp [portTwoShearRemoval, frame, frameInverse, rawShearInverse, swapNormals_apply] <;> ring

private theorem removal_height (t : ℝ) (w : DoubleTwistSeifertPositiveBandSurface.Space) :
    portTwoShearRemoval m hm t w 2 = w 2 := by
  simp [portTwoShearRemoval, frame, frameInverse, rawShearInverse, swapNormals_apply]

private theorem removal_plane_fixed (t : ℝ) (w : DoubleTwistSeifertPositiveBandSurface.Space)
    (hw : w 2 = 0) : portTwoShearRemoval m hm t w = w := by
  let v := frameInverse m hm 2 (attachingSides 2) w
  have hv : v 2 = 0 := hw
  have hs : swapNormals v = ![v 0, 0, v 1] := by
    ext i
    fin_cases i <;> simp [swapNormals_apply, hv]
  have hr : rawShearInverse m hm 2 ((t + 1) / 2) v = v := by
    rw [rawShearInverse, hs, (portShearData m hm 2).inverse_axis_fixed, ← hs, swapNormals_twice]
  change frame m hm 2 (attachingSides 2) (rawShearInverse m hm 2 ((t + 1) / 2) v) = w
  rw [hr]
  exact frame_frameInverse m hm 2 (attachingSides 2) w

/-- All times are genuine continuous injective ambient maps; y and height are
preserved everywhere, and the original height-zero plane is fixed pointwise. -/
theorem removal_properties :
    Continuous (fun q : ℝ × DoubleTwistSeifertPositiveBandSurface.Space =>
      portTwoShearRemoval m hm q.1 q.2) ∧
    (∀ t : ℝ, Injective (portTwoShearRemoval m hm t)) ∧
    (∀ w, portTwoShearRemoval m hm 0 w = w) ∧
    (∀ t w, portTwoShearRemoval m hm t w 1 = w 1 ∧ portTwoShearRemoval m hm t w 2 = w 2) ∧
    (∀ t w, w 2 = 0 → portTwoShearRemoval m hm t w = w) := by
  exact ⟨removal_continuous m hm, removal_injective m hm, removal_zero m hm,
    fun t w => ⟨removal_coordinate_one m hm t w, removal_height m hm t w⟩,
    removal_plane_fixed m hm⟩

/-- Only an actual seed in reserve 2 is reduced to its own rotation. No whole-core
reserve membership is assumed or claimed. -/
theorem final_on_reserved2 (v : DoubleTwistSeifertPositiveBandSurface.Space)
    (hv : v ∈ DoubleTwistSeifertGlobalPortSeparation.reservedTube m hm 2 (rootRadius m hm)) :
    portTwoShearRemoval m hm 1 (positivePortMap m hm (1, v)) =
      frame m hm 2 (attachingSides 2) (rawRotation m hm 2 1
        (frameInverse m hm 2 (attachingSides 2) v)) := by
  change portTwoShearRemoval m hm 1 (independentPortMap m hm ((fun _ => 1), v)) = _
  rw [independent_on_reserved m hm (fun _ => 1) 2 v hv]
  simp only [portTwoShearRemoval, portMap, rawPort, frameInverse_frame]
  rw [show (((1 : ℝ) + 1) / 2) = 1 by norm_num, rawShear_inverse_left]

/-- Actual second ambient base minus first raw(-epsilon) point. The second
curve is not packaged as a new point of PositiveCarrier. -/
def offDiagonalTenDifference (ε : ℝ) : C(unitInterval × Torus, TargetLinkingGaussMap.E3) where
  toFun q := r3ToE3 (portTwoShearRemoval m hm (q.1 : ℝ)
      (closedLoopMap (boundaryCoreLoop m hm (Fin.rev (0 : Fin 2))) q.2.2 :
        DoubleTwistSeifertPositiveBandSurface.Space)) -
    r3ToE3 (rawNormalOffset m hm (-ε)
      (closedLoopMap (boundaryCoreLoop m hm (Fin.rev (1 : Fin 2))) q.2.1))
  continuous_toFun := by
    have ha : Continuous (fun q : unitInterval × Torus =>
        closedLoopMap (boundaryCoreLoop m hm (Fin.rev (1 : Fin 2))) q.2.1) :=
      (closedLoopMap (boundaryCoreLoop m hm (Fin.rev (1 : Fin 2)))).continuous.comp continuous_snd.fst
    have hb : Continuous (fun q : unitInterval × Torus =>
        (closedLoopMap (boundaryCoreLoop m hm (Fin.rev (0 : Fin 2))) q.2.2 :
          DoubleTwistSeifertPositiveBandSurface.Space)) :=
      continuous_subtype_val.comp ((closedLoopMap
        (boundaryCoreLoop m hm (Fin.rev (0 : Fin 2)))).continuous.comp continuous_snd.snd)
    have hsecond := (removal_continuous m hm).comp
      ((continuous_subtype_val.comp continuous_fst).prodMk hb)
    have hfirst : Continuous (fun q : unitInterval × Torus => rawNormalOffset m hm (-ε)
        (closedLoopMap (boundaryCoreLoop m hm (Fin.rev (1 : Fin 2))) q.2.1)) :=
      (continuous_subtype_val.comp ha).add
        ((continuous_const : Continuous (fun _ : unitInterval × Torus => (-ε : ℝ))).smul ((positiveUnitNormal_continuous m hm).comp ha))
    exact (r3ToE3.continuous.comp hsecond).sub (r3ToE3.continuous.comp hfirst)

private theorem actual_raw_ne (ε : ℝ)
    (hε : ε ∈ Ioo 0 (TargetPushOffSeparation.separationWidth m hm))
    (a b : PositiveCarrier m hm) : (b : DoubleTwistSeifertPositiveBandSurface.Space) ≠
      rawNormalOffset m hm (-ε) a := by
  intro he
  apply carrierPairDifference_ne_zero m hm ε hε (a, b)
  change r3ToE3 (b : DoubleTwistSeifertPositiveBandSurface.Space) -
    r3ToE3 (rawNormalOffset m hm (-ε) a) = 0
  rw [he, sub_self]

private theorem open_core_clock (s : unitInterval) (hs : ¬ boundaryClock s) :
    (s : ℝ) ∈ Ioo (1 / 2) (3 / 4) := by
  change ¬ ((s : ℝ) ≤ 1 / 2 ∨ 3 / 4 ≤ (s : ℝ)) at hs
  exact ⟨lt_of_not_ge (not_or.mp hs).1, lt_of_not_ge (not_or.mp hs).2⟩

/-- Every actual ambient difference is nonzero throughout the homotopy, for
all original admissible epsilon <= 1, with the first original normal fixed. -/
theorem difference_ne_zero (ε : ℝ)
    (hε : ε ∈ Ioo 0 (TargetPushOffSeparation.separationWidth m hm)) (hεle : ε ≤ 1)
    (q : unitInterval × Torus) : offDiagonalTenDifference m hm ε q ≠ 0 := by
  rcases q with ⟨τ, x, y⟩
  obtain ⟨s, rfl⟩ := unitInterval_coe_surjective x
  obtain ⟨t, rfl⟩ := unitInterval_coe_surjective y
  intro hzero
  change r3ToE3 (portTwoShearRemoval m hm (τ : ℝ)
      (closedLoopMap (boundaryCoreLoop m hm 1) ((t : ℝ) : LoopCircle) :
        DoubleTwistSeifertPositiveBandSurface.Space)) -
    r3ToE3 (rawNormalOffset m hm (-ε)
      (closedLoopMap (boundaryCoreLoop m hm 0) ((s : ℝ) : LoopCircle))) = 0 at hzero
  rw [closedLoopMap_apply, closedLoopMap_apply] at hzero
  have he : portTwoShearRemoval m hm (τ : ℝ)
      (boundaryCoreLoop m hm 1 t : DoubleTwistSeifertPositiveBandSurface.Space) =
      rawNormalOffset m hm (-ε) (boundaryCoreLoop m hm 0 s) :=
    r3ToE3_injective (sub_eq_zero.mp hzero)
  have horig := actual_raw_ne m hm ε hε (boundaryCoreLoop m hm 0 s) (boundaryCoreLoop m hm 1 t)
  by_cases hs : boundaryClock s
  · obtain ⟨z, hz⟩ := boundaryCoreLoop_boundaryClock m hm 0 s hs
    have hf : portTwoShearRemoval m hm (τ : ℝ)
        (rawNormalOffset m hm (-ε) (boundaryCoreLoop m hm 0 s)) =
        rawNormalOffset m hm (-ε) (boundaryCoreLoop m hm 0 s) := by
      apply removal_plane_fixed m hm
      rw [hz]
      exact BoundaryPlane.bowlBoundaryCircle_rawNormalOffset_height_zero m hm (-ε) z
    exact horig ((removal_injective m hm (τ : ℝ)) (he.trans hf.symm))
  · have hsc := open_core_clock s hs
    by_cases ht : boundaryClock t
    · obtain ⟨z, hz⟩ := boundaryCoreLoop_boundaryClock m hm 1 t ht
      have hf : portTwoShearRemoval m hm (τ : ℝ)
          (boundaryCoreLoop m hm 1 t : DoubleTwistSeifertPositiveBandSurface.Space) =
          (boundaryCoreLoop m hm 1 t : DoubleTwistSeifertPositiveBandSurface.Space) := by
        apply removal_plane_fixed m hm
        rw [hz]
        exact BoundaryPlane.bowlBoundaryCircle_height_zero m hm z
      exact horig (hf.symm.trans he)
    · have htc := open_core_clock t ht
      rw [boundaryCoreLoop_coreClock m hm 0 s hsc, boundaryCoreLoop_coreClock m hm 1 t htc] at he
      let u : unitInterval := ⟨4 * (s : ℝ) - 2, by constructor <;> linarith [hsc.1, hsc.2]⟩
      let v : unitInterval := ⟨4 * (t : ℝ) - 2, by constructor <;> linarith [htc.1, htc.2]⟩
      have hy := congrArg (fun w : DoubleTwistSeifertPositiveBandSurface.Space => w 1) he
      rw [removal_coordinate_one] at hy
      change (physicalCorePath m hm 1 v : DoubleTwistSeifertPositiveBandSurface.Space) 1 =
        rawNormalOffset m hm (-ε) (physicalCorePath m hm 0 u) 1 at hy
      have hsmall : |ε| < 2 := by
        rw [abs_of_pos hε.1]
        linarith
      apply PortCoordinate.carrierPairDifference_opposite_physicalCore_coordinate_one_ne_zero
        m hm ε hsmall 0 1 (by decide) u v
      change (physicalCorePath m hm 1 v : DoubleTwistSeifertPositiveBandSurface.Space) 1 -
        rawNormalOffset m hm (-ε) (physicalCorePath m hm 0 u) 1 = 0
      exact sub_eq_zero.mpr hy

private def offDiagonalTenGaussFamily (ε : ℝ)
    (hε : ε ∈ Ioo 0 (TargetPushOffSeparation.separationWidth m hm)) (hεle : ε ≤ 1) :
    C(unitInterval × Torus, Sphere2) :=
  normalizeMap (offDiagonalTenDifference m hm ε) (difference_ne_zero m hm ε hε hεle)

/-- Normalization of the actual ambient family, at its original unit time. -/
def offDiagonalTenGaussMap (ε : ℝ)
    (hε : ε ∈ Ioo 0 (TargetPushOffSeparation.separationWidth m hm)) (hεle : ε ≤ 1)
    (τ : unitInterval) : C(Torus, Sphere2) := (offDiagonalTenGaussFamily m hm ε hε hεle).curry τ

/-- Actual sphere-valued homotopy; no ambient point is forged as a carrier point. -/
def offDiagonalTenGaussHomotopy (ε : ℝ)
    (hε : ε ∈ Ioo 0 (TargetPushOffSeparation.separationWidth m hm)) (hεle : ε ≤ 1) :
    (carrierLoopGaussMap m hm ε hε
      (closedLoopMap (boundaryCoreLoop m hm (Fin.rev (1 : Fin 2))))
      (closedLoopMap (boundaryCoreLoop m hm (Fin.rev (0 : Fin 2))))).Homotopy
      (offDiagonalTenGaussMap m hm ε hε hεle 1) where
  toContinuousMap := offDiagonalTenGaussFamily m hm ε hε hεle
  map_zero_left q := by
    apply Subtype.ext
    have hd : offDiagonalTenDifference m hm ε (0, q) = carrierPairDifference m hm ε
        (closedLoopMap (boundaryCoreLoop m hm (Fin.rev (1 : Fin 2))) q.1,
         closedLoopMap (boundaryCoreLoop m hm (Fin.rev (0 : Fin 2))) q.2) := by
      change r3ToE3 (portTwoShearRemoval m hm 0
        (closedLoopMap (boundaryCoreLoop m hm (Fin.rev (0 : Fin 2))) q.2 :
          DoubleTwistSeifertPositiveBandSurface.Space)) - _ = _
      rw [removal_zero]
      rfl
    change ‖offDiagonalTenDifference m hm ε (0, q)‖⁻¹ • offDiagonalTenDifference m hm ε (0, q) =
      ‖carrierPairDifference m hm ε
        (closedLoopMap (boundaryCoreLoop m hm (Fin.rev (1 : Fin 2))) q.1,
         closedLoopMap (boundaryCoreLoop m hm (Fin.rev (0 : Fin 2))) q.2)‖⁻¹ •
      carrierPairDifference m hm ε
        (closedLoopMap (boundaryCoreLoop m hm (Fin.rev (1 : Fin 2))) q.1,
         closedLoopMap (boundaryCoreLoop m hm (Fin.rev (0 : Fin 2))) q.2)
    rw [hd]
  map_one_left q := by rfl

/-- The original integral class, with its ordered B-minus-A cycle and coefficient1,
is the class of the actual shear-removed final ambient Gauss map. -/
theorem actualGaussClass_eq_portTwoShearRemoved (ε : ℝ)
    (hε : ε ∈ Ioo 0 (TargetPushOffSeparation.separationWidth m hm)) (hεle : ε ≤ 1) :
    actualGauss2ClassZ m hm 1 0 = mappedTorus2ClassZ (offDiagonalTenGaussMap m hm ε hε hεle 1) := by
  calc
    _ = mappedTorus2ClassZ (carrierLoopGaussMap m hm ε hε
        (closedLoopMap (boundaryCoreLoop m hm (Fin.rev (1 : Fin 2))))
        (closedLoopMap (boundaryCoreLoop m hm (Fin.rev (0 : Fin 2))))) :=
      StemRemoval.actualGaussClass_eq_boundaryCoreLoops m hm ε hε 1 0
    _ = _ := by
      rw [← torus2ClassZ_naturality, ← torus2ClassZ_naturality,
        Hn_map_eq_of_homotopy 2 (offDiagonalTenGaussHomotopy m hm ε hε hεle)]

#check portTwoShearRemoval
#check removal_properties
#check final_on_reserved2
#check offDiagonalTenDifference
#check difference_ne_zero
#check offDiagonalTenGaussMap
#check offDiagonalTenGaussHomotopy
#check actualGaussClass_eq_portTwoShearRemoved
#print axioms portTwoShearRemoval
#print axioms removal_properties
#print axioms final_on_reserved2
#print axioms offDiagonalTenDifference
#print axioms difference_ne_zero
#print axioms offDiagonalTenGaussMap
#print axioms offDiagonalTenGaussHomotopy
#print axioms actualGaussClass_eq_portTwoShearRemoved
#print difference_ne_zero
#print actualGaussClass_eq_portTwoShearRemoved
end KnotHolonomy.ProofExecution20261018.Task0302.OffDiagonalTenShear
