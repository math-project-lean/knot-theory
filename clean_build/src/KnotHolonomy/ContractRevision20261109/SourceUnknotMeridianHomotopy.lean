import KnotHolonomy.ContractRevision20261109.SourceUnknotRetraction

/-!
An explicit actual homotopy from the identity on the literal incoming
unknot complement to the SAME native meridian followed by its retraction.
The normal component stays a strictly positive multiple of the original
nonzero normal component. No peripheral presentation is an input.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Function Topology Manifold
open scoped Topology Manifold ContDiff InnerProductSpace unitInterval

namespace KnotHolonomy.ContractRevision20261109.SourceUnknotMeridianHomotopy
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotNormalFrame KnotHolonomy.Family.KnotNormalTwoFrame
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotBoundaryTorus
open KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.ContractRevision20261031.NativeActualMeridianCircle
open SourceUnknotNormalCoordinates SourceUnknotRetraction

def incomingMeridianNumerator (r : TubeRadial unknotRepresentative)
    (tp : I × IncomingComplement) : E4 :=
  (1 - (tp.1 : ℝ)) • (tp.2.val : E4) + (tp.1 : ℝ) •
    (ambientPosition unknotRepresentative 1 + normalDirections unknotRepresentative 1
      ((r : ℝ) • circleCoordinates (incomingNormalDirection tp.2)))

def incomingMeridianNormalFactor (r : TubeRadial unknotRepresentative)
    (tp : I × IncomingComplement) : ℝ :=
  (1 - (tp.1 : ℝ)) + (tp.1 : ℝ) * (r : ℝ) * ‖incomingNormalValue tp.2‖⁻¹

theorem incomingMeridianNormalFactor_pos (r : TubeRadial unknotRepresentative)
    (tp : I × IncomingComplement) : 0 < incomingMeridianNormalFactor r tp := by
  have ht0 : 0 ≤ (tp.1 : ℝ) := tp.1.property.1
  have ht1 : (tp.1 : ℝ) ≤ 1 := tp.1.property.2
  by_cases hz : (tp.1 : ℝ) = 0
  · simp [incomingMeridianNormalFactor, hz]
  · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr ht1)
      (mul_pos (mul_pos (lt_of_le_of_ne ht0 (Ne.symm hz)) r.property.1)
        (inv_pos.mpr (norm_pos_iff.mpr (incomingNormalValue_ne_zero tp.2))))

theorem incomingMeridianNumerator_readout (r : TubeRadial unknotRepresentative)
    (tp : I × IncomingComplement) :
    unknotNormalReadout (incomingMeridianNumerator r tp) =
      incomingMeridianNormalFactor r tp • incomingNormalValue tp.2 := by
  rw [incomingMeridianNumerator, map_add, map_smul, map_smul, map_add,
    unknotNormalReadout_position, unknotNormalReadout_normal, zero_add,
    incomingNormalDirection_coordinates]
  change (1 - (tp.1 : ℝ)) • incomingNormalValue tp.2 +
    (tp.1 : ℝ) • ((r : ℝ) • (‖incomingNormalValue tp.2‖⁻¹ • incomingNormalValue tp.2)) = _
  rw [smul_smul, smul_smul, ← add_smul]
  rfl

theorem incomingMeridianNumerator_readout_ne_zero (r : TubeRadial unknotRepresentative)
    (tp : I × IncomingComplement) :
    unknotNormalReadout (incomingMeridianNumerator r tp) ≠ 0 := by
  rw [incomingMeridianNumerator_readout]
  exact smul_ne_zero (incomingMeridianNormalFactor_pos r tp).ne'
    (incomingNormalValue_ne_zero tp.2)

theorem incomingMeridianNumerator_ne_zero (r : TubeRadial unknotRepresentative)
    (tp : I × IncomingComplement) : incomingMeridianNumerator r tp ≠ 0 := by
  intro h
  exact incomingMeridianNumerator_readout_ne_zero r tp (by rw [h, map_zero])

theorem incomingMeridianNumerator_continuous (r : TubeRadial unknotRepresentative) :
    Continuous (incomingMeridianNumerator r) := by
  have ht : Continuous (fun tp : I × IncomingComplement => (tp.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have hp : Continuous (fun tp : I × IncomingComplement => (tp.2.val : E4)) :=
    continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)
  have hc : Continuous (fun tp : I × IncomingComplement =>
      circleCoordinates (incomingNormalDirection tp.2)) :=
    circleCoordinates_contMDiff.continuous.comp
      (incomingNormalDirection_continuous.comp continuous_snd)
  exact ((continuous_const.sub ht).smul hp).add
    (ht.smul (continuous_const.add
      ((normalDirections unknotRepresentative 1).continuous.comp (hc.const_smul (r : ℝ)))))

/-- The actual normalization lies on the same sphere and outside the same knot. -/
def incomingMeridianHomotopyPoint (r : TubeRadial unknotRepresentative)
    (tp : I × IncomingComplement) : IncomingComplement :=
  ⟨⟨‖incomingMeridianNumerator r tp‖⁻¹ • incomingMeridianNumerator r tp, by
    apply mem_sphere_zero_iff_norm.mpr
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (norm_nonneg _)]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (incomingMeridianNumerator_ne_zero r tp))⟩, by
    intro hk
    have hz := (unknotNormalReadout_eq_zero_iff _).mpr
      ((sphere_unknot_image_iff _).mp hk)
    change unknotNormalReadout
      (‖incomingMeridianNumerator r tp‖⁻¹ • incomingMeridianNumerator r tp) = 0 at hz
    rw [map_smul] at hz
    exact smul_ne_zero
      (inv_ne_zero (norm_ne_zero_iff.mpr (incomingMeridianNumerator_ne_zero r tp)))
      (incomingMeridianNumerator_readout_ne_zero r tp) hz⟩

theorem incomingMeridianHomotopyPoint_continuous
    (r : TubeRadial unknotRepresentative) : Continuous (incomingMeridianHomotopyPoint r) := by
  have hv := incomingMeridianNumerator_continuous r
  have hn := hv.norm.inv₀ (fun tp => norm_ne_zero_iff.mpr (incomingMeridianNumerator_ne_zero r tp))
  exact ((hn.smul hv).subtype_mk _).subtype_mk _

theorem incomingMeridianHomotopyPoint_zero
    (r : TubeRadial unknotRepresentative) (p : IncomingComplement) :
    incomingMeridianHomotopyPoint r (0, p) = p := by
  apply Subtype.ext
  apply Subtype.ext
  change ‖incomingMeridianNumerator r (0, p)‖⁻¹ • incomingMeridianNumerator r (0, p) = (p.val : E4)
  have hz : incomingMeridianNumerator r (0, p) = (p.val : E4) := by
    simp [incomingMeridianNumerator]
  rw [hz, (mem_sphere_zero_iff_norm.mp p.val.property), inv_one, one_smul]

theorem normalize_original_tube_numerator (K : Representative) (s : Circle) (v : E2) :
    ‖ambientPosition K s + normalDirections K s v‖⁻¹ •
      (ambientPosition K s + normalDirections K s v) = ambientTube K (s, v) := by
  have hnorm : ‖ambientPosition K s + normalDirections K s v‖ = denominator v := by
    have hs : (denominator v)^2 = 1 + ‖v‖^2 := Real.sq_sqrt (by positivity)
    nlinarith [numerator_norm_sq K s v, norm_nonneg (ambientPosition K s + normalDirections K s v),
      denominator_pos v]
  rw [hnorm]
  rfl

theorem incomingMeridianHomotopyPoint_one
    (r : TubeRadial unknotRepresentative) (p : IncomingComplement) :
    incomingMeridianHomotopyPoint r (1, p) =
      nativeActualMeridianCircle unknotRepresentative 1 r (incomingMeridianRetraction p) := by
  apply Subtype.ext
  apply Subtype.ext
  change ‖incomingMeridianNumerator r (1, p)‖⁻¹ • incomingMeridianNumerator r (1, p) =
    ambientTube unknotRepresentative (1, (r : ℝ) • circleCoordinates (incomingNormalDirection p))
  have ho : incomingMeridianNumerator r (1, p) =
      ambientPosition unknotRepresentative 1 + normalDirections unknotRepresentative 1
        ((r : ℝ) • circleCoordinates (incomingNormalDirection p)) := by
    simp [incomingMeridianNumerator]
  rw [ho]
  exact normalize_original_tube_numerator _ _ _

def incomingNativeMeridianHomotopy (r : TubeRadial unknotRepresentative) :
    (ContinuousMap.id IncomingComplement).Homotopy
      ((nativeActualMeridianCircle unknotRepresentative 1 r).comp incomingMeridianRetraction) where
  toFun := incomingMeridianHomotopyPoint r
  continuous_toFun := incomingMeridianHomotopyPoint_continuous r
  map_zero_left := incomingMeridianHomotopyPoint_zero r
  map_one_left := incomingMeridianHomotopyPoint_one r

/-- A genuine homotopy equivalence whose forward map is the ORIGINAL native circle. -/
def incomingNativeMeridianHomotopyEquiv (r : TubeRadial unknotRepresentative) :
    ContinuousMap.HomotopyEquiv Circle IncomingComplement where
  toFun := nativeActualMeridianCircle unknotRepresentative 1 r
  invFun := incomingMeridianRetraction
  left_inv := by
    have h : incomingMeridianRetraction.comp (nativeActualMeridianCircle unknotRepresentative 1 r) =
        ContinuousMap.id Circle := by
      apply ContinuousMap.ext
      intro z
      exact incomingMeridianRetraction_meridian r z
    rw [h]
  right_inv := ⟨(incomingNativeMeridianHomotopy r).symm⟩

#print axioms incomingMeridianNormalFactor_pos
#print axioms incomingMeridianNumerator_readout
#print axioms incomingMeridianHomotopyPoint_continuous
#print axioms incomingMeridianHomotopyPoint_zero
#print axioms incomingMeridianHomotopyPoint_one
#print axioms incomingNativeMeridianHomotopyEquiv
end KnotHolonomy.ContractRevision20261109.SourceUnknotMeridianHomotopy
