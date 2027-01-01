import CT01OriginalCT08SelectedClockReceiver
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 270000
set_option maxRecDepth 1024
open Set Function CategoryTheory DifferentialGeometry.Topology Manifold
open scoped ContDiff Manifold unitInterval BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01OriginalCT08ExactRationalUnit
open CT01LiteralIntegralRationalAbsolute CT01LiteralRationalOriginalPointMark CT01LiteralRationalLocalization
open CT01ActualSmoothChartSign CT01ActualSmoothChartOverlap CT01ActualSmoothOrientationSection
open CT01ActualPlaneCubeMark CT01IntegralPhysicalChartCompatibility
open CT01ActualOriginalSurfaceRay CT01ActualOutgoingPointExcision
open CT01OriginalCT08SelectedClockReceiver
open Geometry.GP03.OriginalEulerRanks
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects Completion ExceptionalPairing EndpointIndexContracts
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open KnotHolonomy.ContractRevision20261026 NativeActualSourceAnnulus NativeActualSourceAnnulusPrism NativeActualOriginalSourceEuler
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open SourceEndpointContracts SourceActualCapAttachment SourceActualTwoCapGluing001 SourceOpenCollarGluing
open SourceActualCapIntrinsicCollar
open GP031044Record GP031045V2 GP031050
attribute [local instance] quotientTopology
local notation "E" => EuclideanSpace ℝ (Fin 2)

section Generic
variable {X : Type} [TopologicalSpace X]

/-- Literal relative ℤ→ℚ does not kill an integral class with integer coordinate 1. -/
theorem literal_coefficient_point_nonzero (p : X) (u : integralLocalHomology 2 p)
    (f : integralLocalHomology 2 p →ₗ[ℤ] ℤ) (h : f u = 1) :
    (integerToRationalRelativeH ({p}ᶜ) 2).hom u ≠ 0 := by
  intro hz
  obtain ⟨m,hm,hu⟩ := (actual_relative_integer_to_rational ({p}ᶜ) 2).2 u hz
  have eq : f (m • u) = 0 := (congrArg f hu).trans (map_zero f)
  have e : (m : ℤ) = 0 := by
    simpa only [map_nsmul,h,nsmul_eq_mul,mul_one] using eq
  exact (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)) e

variable [T2Space X]

/-- The exact archived inverse-chart, literal ordered cube point mark is nonzero
in the same native rational relative complex. No abstract sign choice. -/
theorem literal_actual_cube_mark_rational_nonzero (e : OpenPartialHomeomorph X E)
    (p : X) (hp : p ∈ e.source) :
    originalPrimitivePointOrientation 2 literalPlaneTwo e p hp ≠ 0 := by
  let j := physicalChartToZeroEquiv 2 e p hp
  let c := j.trans orientedPlaneClock
  rw [originalPrimitivePointOrientation_eq_current]
  apply literal_coefficient_point_nonzero p _ c.toLinearMap
  change orientedPlaneClock (j (j.symm literalPlaneTwo)) = 1
  rw [j.apply_symm_apply]
  exact literal_plane_cube_positive

end Generic

section Scalar
variable {V : Type} [AddCommGroup V] [Module ℚ V]

/-- Normalize an actual one-dimensional embedding at its given nonzero vector. -/
theorem rational_equiv_normalized_at_given (f : V →ₗ[ℚ] ℚ) (hf : Injective f)
    (w : V) (hw : w ≠ 0) :
    ∃ e : V ≃ₗ[ℚ] ℚ, e w = 1 := by
  let a := f w
  have ha : a ≠ 0 := fun h => hw (hf (h.trans (map_zero f).symm))
  let g : V →ₗ[ℚ] ℚ := a⁻¹ • f
  have gw : g w = 1 := by
    change a⁻¹ * a = 1
    exact inv_mul_cancel₀ ha
  have gi : Injective g := by
    intro u v h
    apply hf
    change a⁻¹ * f u = a⁻¹ * f v at h
    exact mul_left_cancel₀ (inv_ne_zero ha) h
  have gs : Surjective g := by
    intro q
    refine ⟨q • w,?_⟩
    rw [map_smul,gw,smul_eq_mul,mul_one]
  exact ⟨LinearEquiv.ofBijective g ⟨gi,gs⟩,gw⟩

end Scalar

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Geometry d.disk)
local notation "T" => capAttachmentTimeOpen x d
local notation "Y" => OriginalSigma x d G
local notation "M" => PuncturedSource d.disk

/-- Any supplied physically positive absolute class has the required archived
normalization, on the literal rational carrier and at the SAME supplied w. -/
theorem original_CT08_literal_rational_equiv_at_same_w (P : GP01Data x d G)
    (p : Y) (w : AbsoluteH Y 2) :
    letI := originalSigmaChartedSpace x d G
    letI := GP031052.originalSigmaIsManifold x d G P
    letI := GP031054.originalSigmaHausdorff x d G
    ∀ (C : E ≃L[ℝ] E),
      (absoluteRestriction 2 {p}).hom w = rationalOriginalPhysicalPointMark p C →
      ∃ e : AbsoluteH Y 2 ≃ₗ[ℚ] ℚ, e w = 1 := by
  let := originalSigmaChartedSpace x d G
  let := GP031052.originalSigmaIsManifold x d G P
  let := GP031054.originalSigmaHausdorff x d G
  intro C h
  have nz : rationalOriginalPhysicalPointMark p C ≠ 0 :=
    literal_actual_cube_mark_rational_nonzero (correctedSurfaceChart p C) p
      (correctedSurfaceChart_source p p C (mem_chart_source _ _))
  have hw : w ≠ 0 := fun h0 => nz (h.symm.trans (h0 ▸ map_zero (absoluteRestriction 2 {p}).hom))
  let j : AbsoluteH Y 2 →ₗ[ℚ] ℚ := originalSigmaH2IntoQ x d G
  have ji : Injective j := originalSigmaH2IntoQ_injective x d G
  exact rational_equiv_normalized_at_given j ji w hw

/-- The exact selected-clock historical receiver with normalization attached
to its existing w. Does not pick another orientation, chain, or class. -/
theorem original_CT08_literal_selected_clock_normalized_receiver (P : GP01Data x d G)
    (t : T) (ht : t.val < capCollarWidth x d) :
    letI := originalSigmaChartedSpace x d G
    letI := GP031052.originalSigmaIsManifold x d G P
    letI := GP031054.originalSigmaHausdorff x d G
    (Nonempty (M ≃ₜ Circle × unitInterval) ∧ TopologyData.surfaceEuler (d:=d.disk) = 0) ∧
    (∃ orient : SmoothOrientation (n:=2) Y,
      (∀ p w, 0 < orient.topForm p w ↔ actualSigmaRay x d G P p w) ∧
      ∃ (w : AbsoluteH Y 2) (e : AbsoluteH Y 2 ≃ₗ[ℚ] ℚ),
        e w = 1 ∧
        (∀ (p : Y) (C : E ≃L[ℝ] E),
          0 < C.toContinuousLinearMap.det * physicalSurfaceChartCoefficient orient p p →
          (absoluteRestriction 2 {p}).hom w = rationalOriginalPhysicalPointMark p C) ∧
        LiteralCT08SelectedClockCappingFamily x d G t w) ∧
    (∀ N ≥ 3, literalCT08SigmaEulerCutoff x d G N =
      TopologyData.surfaceEuler (d:=d.disk) + 1 + originalRetainedBandEuler) := by
  let := originalSigmaChartedSpace x d G
  let := GP031052.originalSigmaIsManifold x d G P
  let := GP031054.originalSigmaHausdorff x d G
  obtain ⟨ann,⟨orient,ray,w,marks,caps⟩,euler⟩ :=
    original_CT08_literal_selected_clock_direct_receiver x d G P t ht
  let η := t.val/2
  have hp : 0 < t.val := t.property.1
  have hη : 0 < η := by dsimp [η]; linarith
  have hlt : η < t.val := by dsimp [η]; linarith
  let q := sameOutgoingPoint x d G t η hη hlt
  obtain ⟨e,he⟩ := original_CT08_literal_rational_equiv_at_same_w x d G P q w
    (surfacePointCorrection orient q)
    (marks q (surfacePointCorrection orient q) (surfacePointCorrection_pos orient q))
  exact ⟨ann,⟨orient,ray,w,e,he,marks,caps⟩,euler⟩

#print axioms literal_coefficient_point_nonzero
#print axioms literal_actual_cube_mark_rational_nonzero
#print axioms original_CT08_literal_rational_equiv_at_same_w
#print axioms original_CT08_literal_selected_clock_normalized_receiver
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01OriginalCT08ExactRationalUnit
