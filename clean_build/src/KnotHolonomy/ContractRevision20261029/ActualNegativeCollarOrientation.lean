import KnotHolonomy.ContractRevision20261029.ActualAmbientC2CoreOrientation
import KnotHolonomy.ContractRevision20261029.ActualNegativeCollarDerivative

/-! The actual original compact-side collars determine the two four-dimensional
orientation signs. The angular frame is the same native patched-cone frame;
the time vector is the original increasing seam time. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Bundle Manifold
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261029.ActualNegativeCollarOrientation
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion
open KnotHolonomy.ContractRevision20261027.NativeActualSignedSheetCoreOrientation
open KnotHolonomy.ContractRevision20261029.ActualNegativeCoreCollar
open KnotHolonomy.ContractRevision20261029.ActualNegativeCollarDerivative
open KnotHolonomy.ContractRevision20261029.ActualCollarFrameVolume
open KnotHolonomy.ContractRevision20261029.ActualAmbientC2CoreOrientation
local notation "V4" => KnotHolonomy.Dots.SharedGeometry.E4

def actualBoundaryProductFrame (L : Representative) (nu : ℝ) (z₀ : Circle)
    (x : KnotHolonomy.Family.KnotComplement.Complement L) : Fin 4 → (Model 3 × ℝ) :=
  Fin.cons (0,1) (fun i =>
    (mfderiv (𝓡 3) (𝓡 3) (KnotHolonomy.Family.KnotComplement.inclusion L) x
      (patchedConeFrame L nu z₀ x i),0))

variable {K : Representative} (d : ImmersedDisk K)

theorem actualNegativeOuter_radius_pos (t : negativeSeamTimeOpen d) : 0 < 1+t.val := by
  have hg := (globalCollarWidth_properties d).2.1
  have hu := (uniformCollarWidth_properties d).2.1
  linarith [t.property.1]

theorem actualNegativeInner_radius_pos (t : negativeSeamTimeOpen d) :
    0 < (punctureGeometry d).radius-t.val := by
  linarith [(punctureGeometry d).radius_pos,t.property.2]

theorem actualNegativeInner_radial_mem_chart (θ : UnitS3) (t : negativeSeamTimeOpen d) :
    ((punctureGeometry d).radius-t.val) • (θ : V4) ∈ (punctureGeometry d).chart.source := by
  apply innerRadialBand_subset_chart d
  have hθ : ‖(θ : V4)‖ = 1 := by
    simpa only [Metric.mem_sphere,dist_zero_right] using θ.property
  have hr := actualNegativeInner_radius_pos d t
  change (punctureGeometry d).radius ≤ dist _ 0 ∧ dist _ 0 < _
  rw [dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos hr,hθ,mul_one]
  constructor
  · linarith [t.property.2]
  · linarith [t.property.1,(globalCollarWidth_properties d).2.1]

theorem actualNegativeOuter_frame_derivative (L : Representative) (nu : ℝ) (z₀ : Circle)
    (x : KnotHolonomy.Family.KnotComplement.Complement L) (t : negativeSeamTimeOpen d) :
    (fun i => mvfderiv ambientEndModel
      (globalBlowdown d ∘ actualNegativeCoreCollar d true) ((x : UnitS3),t)
        (actualBoundaryProductFrame L nu z₀ x i)) =
      Fin.cons (complementAmbientMap L x)
        (fun i => (1+t.val) • complementAmbientTangent L x (patchedConeFrame L nu z₀ x i)) := by
  funext i
  rw [actualNegativeOuter_blowdown_mvfderiv]
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [actualBoundaryProductFrame,Fin.cons_zero,Prod.fst,Prod.snd,map_zero,
      smul_zero,one_smul,zero_add]
    rfl
  · simp only [actualBoundaryProductFrame,Fin.cons_succ,Prod.fst,Prod.snd,
      zero_smul,add_zero,complementAmbientTangent_eq,ContinuousLinearMap.comp_apply]
    rfl

theorem actualNegativeInner_frame_derivative (L : Representative) (nu : ℝ) (z₀ : Circle)
    (x : KnotHolonomy.Family.KnotComplement.Complement L) (t : negativeSeamTimeOpen d) :
    (fun i => mvfderiv ambientEndModel
      (globalBlowdown d ∘ actualNegativeCoreCollar d false) ((x : UnitS3),t)
        (actualBoundaryProductFrame L nu z₀ x i)) =
      fderiv ℝ (punctureGeometry d).chart (((punctureGeometry d).radius-t.val) • (x.val : V4)) ∘
        Fin.cons (-complementAmbientMap L x)
          (fun i => ((punctureGeometry d).radius-t.val) •
            complementAmbientTangent L x (patchedConeFrame L nu z₀ x i)) := by
  funext i
  rw [actualNegativeInner_blowdown_mvfderiv]
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [actualBoundaryProductFrame,Fin.cons_zero,Prod.fst,Prod.snd,map_zero,
      smul_zero,one_smul,zero_sub,Function.comp_apply]
    rfl
  · simp only [actualBoundaryProductFrame,Fin.cons_succ,Prod.fst,Prod.snd,
      zero_smul,sub_zero,Function.comp_apply,complementAmbientTangent_eq,
      ContinuousLinearMap.comp_apply]
    rfl

theorem actualNegativeOuter_reference_pos (L : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ : Circle) (x : KnotHolonomy.Family.KnotComplement.Complement L)
    (t : negativeSeamTimeOpen d) :
    0 < globalReferenceFourVolume d (actualNegativeCoreCollar d true ((x : UnitS3),t))
      (fun i => mfderiv ambientEndModel (𝓡∂ 4) (actualNegativeCoreCollar d true)
        ((x : UnitS3),t) (actualBoundaryProductFrame L nu z₀ x i)) := by
  rw [actualNegativeCoreCollar_reference_pullback,actualNegativeOuter_frame_derivative]
  exact actualPatchedOuterRadialFrame_volume L hnu z₀ x (actualNegativeOuter_radius_pos d t)

theorem actualNegativeInner_reference_neg (L : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ : Circle) (x : KnotHolonomy.Family.KnotComplement.Complement L)
    (t : negativeSeamTimeOpen d) :
    globalReferenceFourVolume d (actualNegativeCoreCollar d false ((x : UnitS3),t))
      (fun i => mfderiv ambientEndModel (𝓡∂ 4) (actualNegativeCoreCollar d false)
        ((x : UnitS3),t) (actualBoundaryProductFrame L nu z₀ x i)) < 0 := by
  rw [actualNegativeCoreCollar_reference_pullback,actualNegativeInner_frame_derivative]
  exact actualPatchedInnerRadialFrame_volume L hnu z₀ x (actualNegativeInner_radius_pos d t) _
    ((punctureGeometry d).positive _ (actualNegativeInner_radial_mem_chart d x.val t))

variable (G : Geometry d)

def actualNegativeCollarOrientationCoefficient (L : Representative) (nu : ℝ) (z₀ : Circle)
    (side : Bool) (x : KnotHolonomy.Family.KnotComplement.Complement L)
    (t : negativeSeamTimeOpen d) : ℝ := by
  letI := G.ambientCharts; letI := G.ambientManifold
  exact G.ambientOrientation.topForm (ambientCore d (actualNegativeCoreCollar d side (x.val,t)))
    (fun i => mfderiv ambientEndModel (𝓡 4) (ambientCore d ∘ actualNegativeCoreCollar d side)
      (x.val,t) (actualBoundaryProductFrame L nu z₀ x i))

theorem actualNegativeOuter_orientation_pos (L : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ : Circle) (x : KnotHolonomy.Family.KnotComplement.Complement L)
    (t : negativeSeamTimeOpen d) :
    0 < actualNegativeCollarOrientationCoefficient d G L nu z₀ true x t := by
  letI := G.ambientCharts; letI := G.ambientManifold
  unfold actualNegativeCollarOrientationCoefficient
  rw [mfderiv_comp (x.val,t) ((G.ambientCore_smooth _).mdifferentiableAt (by simp))
    ((actualNegativeCoreCollar_contMDiff d true _).mdifferentiableAt (by simp))]
  exact G.ambientOrientation_core _ _ (originalPositiveAmbientFrame_of_reference d _ _
    (actualNegativeOuter_reference_pos d L hnu z₀ x t))

theorem actualNegativeInner_orientation_neg (L : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ : Circle) (x : KnotHolonomy.Family.KnotComplement.Complement L)
    (t : negativeSeamTimeOpen d) :
    actualNegativeCollarOrientationCoefficient d G L nu z₀ false x t < 0 := by
  letI := G.ambientCharts; letI := G.ambientManifold
  let q := actualNegativeCoreCollar d false (x.val,t)
  let v := fun i => mfderiv ambientEndModel (𝓡∂ 4) (actualNegativeCoreCollar d false)
    (x.val,t) (actualBoundaryProductFrame L nu z₀ x i)
  let A := (G.ambientOrientation.topForm (ambientCore d q)).compContinuousLinearMap
    (mfderiv (𝓡∂ 4) (𝓡 4) (ambientCore d) q)
  have hA : ∀ w : Fin 4 → TangentSpace (𝓡∂ 4) q,
      0 < globalReferenceFourVolume d q w → 0 < A w := by
    intro w hw
    exact G.ambientOrientation_core q w (originalPositiveAmbientFrame_of_reference d q w hw)
  have hn : globalReferenceFourVolume d q v < 0 := actualNegativeInner_reference_neg d L hnu z₀ x t
  have hp := fourForm_ratio_pos_of_positive A (globalReferenceFourVolume d q) hA v hn.ne
  have hneg : A v < 0 := by
    rcases div_pos_iff.mp hp with h | h
    · linarith [h.2]
    · exact h.1
  unfold actualNegativeCollarOrientationCoefficient
  rw [mfderiv_comp (x.val,t) ((G.ambientCore_smooth _).mdifferentiableAt (by simp))
    ((actualNegativeCoreCollar_contMDiff d false _).mdifferentiableAt (by simp))]
  exact hneg

#print axioms actualNegativeOuter_reference_pos
#print axioms actualNegativeInner_reference_neg
#print axioms actualNegativeOuter_orientation_pos
#print axioms actualNegativeInner_orientation_neg
end KnotHolonomy.ContractRevision20261029.ActualNegativeCollarOrientation
end
