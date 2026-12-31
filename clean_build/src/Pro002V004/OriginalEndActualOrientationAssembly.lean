import Pro002Resume.OriginalEndJointNativeDirections
import KnotHolonomy.Dots.Development.ImmersedCobordism.GlobalVolumeRegularity
import KnotHolonomy.Dots.Development.SphereIntegration.PatchedConeOrientation
import KnotHolonomy.Dots.Development.ImmersedCobordism.GlobalBlowdownVolume
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualSeamDirections
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002OrientationAlongSmoothMaps
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002CorePhysicalOrientation
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002SeamOrientationPropagation
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeEndMetricFrame
import Pro002Resume.OriginalEndMapDerivative

/- Actual end orientation proof units, with unchanged original public statements. -/

/- Original namespace unit: OriginalASDMeasuredPRO002NegativeSeamCore -/
noncomputable section
open Set Function Filter Bundle Manifold
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open scoped Topology ContDiff Manifold
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002NegativeSeamCore

variable {K : Representative} {disk : ImmersedDisk K}

def negativeSeamOpen (disk : ImmersedDisk K) : TopologicalSpace.Opens ℝ :=
  ⟨Ioo (-globalCollarWidth disk) 0,isOpen_Ioo⟩

def negativeSeamToOriginalTime (t : negativeSeamOpen disk) : ↥(Completion.SeamTime disk) :=
  ⟨t.val,t.property.1⟩

def negativeSeamToCollar (t : negativeSeamOpen disk) : CollarTime (globalCollarWidth disk) :=
  ⟨-t.val,by linarith [t.property.2],by linarith [t.property.1]⟩

/-- The actual reversed seam time is smooth in the original half-space
collar structure, detected by its original scalar-time immersion. -/
theorem negative_seam_to_original_collar_is_smooth :
    ContMDiff 𝓘(ℝ,ℝ) (𝓡∂ 1) ∞ (negativeSeamToCollar (disk := disk)) := by
  rw [ContMDiff.iff_comp_isImmersionOfComplement
    (collarTime_value_isImmersionOfComplement (globalCollarWidth disk))]
  constructor
  · exact continuous_subtype_val.neg.subtype_mk _
  · exact contMDiff_subtype_val.neg

/-- The negative part of the original seam in the unchanged global core. -/
def actualNegativeSeamCore (side : Bool)
    (p : KnotHolonomy.Family.KnotComplement.Complement
      (ASDGeometry.endKnot (K := K) side) × negativeSeamOpen disk) : GlobalBlowup disk :=
  if side = true then globalOuterCollar disk (p.1.val,negativeSeamToCollar p.2)
  else globalInnerCollar disk (p.1.val,negativeSeamToCollar p.2)

theorem same_negative_seam_core_is_smooth (side : Bool) :
    ContMDiff Completion.ambientEndModel (𝓡∂ 4) ∞
      (actualNegativeSeamCore (disk := disk) side) := by
  have hSub : ContMDiff (𝓡 3) (𝓡 3) ∞
      (Subtype.val : KnotHolonomy.Family.KnotComplement.Complement
        (ASDGeometry.endKnot (K := K) side) → UnitS3) :=
    contMDiff_subtype_val (I := 𝓡 3) (n := ∞)
      (U := KnotHolonomy.Family.KnotComplement.complementOpen
        (ASDGeometry.endKnot (K := K) side))
  have hp : ContMDiff Completion.ambientEndModel sphereCollarModel ∞
      (fun p : KnotHolonomy.Family.KnotComplement.Complement
        (ASDGeometry.endKnot (K := K) side) × negativeSeamOpen disk =>
        (p.1.val,negativeSeamToCollar p.2)) :=
    hSub.prodMap (negative_seam_to_original_collar_is_smooth (disk := disk))
  by_cases hside : side = true
  · have h := (globalOuterCollar_smooth disk).comp hp
    apply h.congr
    intro p
    simp only [Function.comp_def,actualNegativeSeamCore,hside,ite_true]
  · have h := (globalInnerCollar_smooth disk).comp hp
    apply h.congr
    intro p
    simp only [Function.comp_def,actualNegativeSeamCore,hside,Bool.false_eq_true,ite_false]

/-- This is the literal original seam value, not another completion or
another collar chosen from a product normal form. -/
theorem same_negative_seam_is_the_original_ambient_core (side : Bool)
    (p : KnotHolonomy.Family.KnotComplement.Complement
      (ASDGeometry.endKnot (K := K) side) × negativeSeamOpen disk) :
    (if side = true then
        Completion.outerSeam disk (p.1.val,negativeSeamToOriginalTime p.2)
      else Completion.innerSeam disk (p.1.val,negativeSeamToOriginalTime p.2)) =
      Completion.ambientCore disk (actualNegativeSeamCore side p) := by
  have ht : p.2.val ≤ 0 := le_of_lt p.2.property.2
  cases side <;>
    simp only [actualNegativeSeamCore,Completion.outerSeam,Completion.innerSeam,
      Bool.false_eq_true,ite_false,ite_true,
      Completion.compactSeamTime,negativeSeamToCollar,negativeSeamToOriginalTime,
      dite_eq_left ht]

/-- The original negative seam blows down to its unchanged radial formula.
The incoming side retains the actual puncture chart. -/
theorem same_negative_seam_has_the_original_radial_blowdown (side : Bool)
    (p : KnotHolonomy.Family.KnotComplement.Complement
      (ASDGeometry.endKnot (K := K) side) × negativeSeamOpen disk) :
    globalBlowdown disk (actualNegativeSeamCore side p) =
      if side = true then
        (1 + p.2.val) • SphereIntegration.complementAmbientMap
          (ASDGeometry.endKnot (K := K) side) p.1
      else (punctureGeometry disk).chart
        (((punctureGeometry disk).radius - p.2.val) • SphereIntegration.complementAmbientMap
          (ASDGeometry.endKnot (K := K) side) p.1) := by
  cases side with
  | false =>
    change (globalBlowdownToShell disk
      (globalInnerCollar disk (p.1.val,negativeSeamToCollar p.2)) : E4) = _
    rw [globalInnerCollar_blowdown,innerShellCollar_val]
    rfl
  | true =>
    change (globalBlowdownToShell disk
      (globalOuterCollar disk (p.1.val,negativeSeamToCollar p.2)) : E4) = _
    rw [globalOuterCollar_blowdown,outerShellCollar_val]
    simp only [globalSphereCollarInclusion,Prod.map_apply,id_eq,
      globalCollarTimeInclusion,collarTimeInclusion,negativeSeamToCollar,
      neg_neg,sub_neg_eq_add,SphereIntegration.complementAmbientMap,ite_true]

/-- The whole actual collar lies in the original unmodified exterior, so
its reference volume is exactly the physical blowdown volume. -/
theorem same_negative_seam_reference_volume_is_the_physical_blowdown_volume
    (side : Bool)
    (p : KnotHolonomy.Family.KnotComplement.Complement
      (ASDGeometry.endKnot (K := K) side) × negativeSeamOpen disk) :
    globalReferenceFourVolume disk (actualNegativeSeamCore side p) =
      globalBlowdownVolume disk (actualNegativeSeamCore side p) := by
  cases side with
  | false =>
    exact globalReferenceFourVolume_exterior disk
      (globalInnerCollarExterior disk (p.1.val,negativeSeamToCollar p.2))
  | true =>
    exact globalReferenceFourVolume_exterior disk
      (globalOuterCollarExterior disk (p.1.val,negativeSeamToCollar p.2))

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002NegativeSeamCore

end -- enclosing noncomputable section for OriginalASDMeasuredPRO002NegativeSeamCore

/- Original namespace unit: OriginalASDMeasuredPRO002RadialFrameOrientation -/
noncomputable section
open Set Function Filter Bundle Manifold Matrix
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002ActualComplementInclusionDerivative
open scoped Topology ContDiff Manifold BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002RadialFrameOrientation

def originalRadialMap (K : Representative) (U : TopologicalSpace.Opens ℝ)
    (c sigma : ℝ) (p : KnotHolonomy.Family.KnotComplement.Complement K × U) : E4 :=
  (c + sigma * p.2.val) • SphereIntegration.complementAmbientMap K p.1

/-- The actual radial map has its literal native product derivative. The
sphere vectors are read by the original ambient tangent inclusion. -/
theorem same_original_radial_map_has_its_native_derivative
    (K : Representative) (U : TopologicalSpace.Opens ℝ) (c sigma : ℝ)
    (p : KnotHolonomy.Family.KnotComplement.Complement K × U)
    (v : Model 3 × ℝ) :
    mvfderiv Completion.ambientEndModel (originalRadialMap K U c sigma) p v =
      (c + sigma * p.2.val) • SphereIntegration.complementAmbientTangent K p.1 v.1 +
      (sigma * v.2) • SphereIntegration.complementAmbientMap K p.1 := by
  let X := KnotHolonomy.Family.KnotComplement.Complement K × U
  have ht : MDifferentiableAt Completion.ambientEndModel 𝓘(ℝ,ℝ)
      (fun z : X => z.2.val) p :=
    (contMDiff_subtype_val.comp contMDiff_snd (n := ∞)).mdifferentiableAt (by simp)
  have htD : mvfderiv Completion.ambientEndModel (fun z : X => z.2.val) p =
      ContinuousLinearMap.snd ℝ (Model 3) ℝ := by
    have hU : MDifferentiableAt 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) (Subtype.val : U → ℝ) p.2 :=
      (contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp)
    change mvfderiv Completion.ambientEndModel ((Subtype.val : U → ℝ) ∘ Prod.snd) p = _
    rw [mvfderiv_comp p hU mdifferentiableAt_snd,mfderiv_snd]
    have huD : mvfderiv 𝓘(ℝ,ℝ) (Subtype.val : U → ℝ) p.2 =
        ContinuousLinearMap.id ℝ ℝ := by
      rw [mvfderiv,actual_open_subtype_inclusion_derivative U p.2]
      rfl
    rw [huD]
    ext w
    rfl
  have ha : MDifferentiableAt Completion.ambientEndModel 𝓘(ℝ,ℝ)
      (fun z : X => c + sigma * z.2.val) p :=
    mdifferentiableAt_const.add (mdifferentiableAt_const.mul ht)
  have haD : mvfderiv Completion.ambientEndModel (fun z : X => c + sigma * z.2.val) p =
      sigma • ContinuousLinearMap.snd ℝ (Model 3) ℝ := by
    change mvfderiv Completion.ambientEndModel
      ((fun _ : X => c) + (fun _ : X => sigma) • (fun z : X => z.2.val)) p = _
    rw [mvfderiv_add mdifferentiableAt_const (mdifferentiableAt_const.smul ht),
      mvfderiv_const,zero_add,mvfderiv_smul mdifferentiableAt_const ht,
      mvfderiv_const,htD]
    simp
  have hb : MDifferentiableAt Completion.ambientEndModel 𝓘(ℝ,E4)
      (fun z : X => SphereIntegration.complementAmbientMap K z.1) p :=
    ((SphereIntegration.complementAmbientMap_contMDiff K).comp contMDiff_fst).mdifferentiableAt
      (by simp)
  have hbD : mvfderiv Completion.ambientEndModel
      (fun z : X => SphereIntegration.complementAmbientMap K z.1) p =
      (SphereIntegration.complementAmbientTangent K p.1).comp
        (ContinuousLinearMap.fst ℝ (Model 3) ℝ) := by
    change mvfderiv Completion.ambientEndModel
      (SphereIntegration.complementAmbientMap K ∘ Prod.fst) p = _
    rw [mvfderiv_comp p ((SphereIntegration.complementAmbientMap_contMDiff K).mdifferentiableAt
      (by simp)) mdifferentiableAt_fst,mfderiv_fst]
    rfl
  change mvfderiv Completion.ambientEndModel
    ((fun z : X => c + sigma * z.2.val) •
      (fun z : X => SphereIntegration.complementAmbientMap K z.1)) p v = _
  rw [mvfderiv_smul ha hb,haD,hbD]
  rfl

/-- The unchanged outward sphere frame gives the exact physical volume of
the radial-time-first cone frame, including its incoming sign. -/
theorem same_time_first_radial_cone_frame_has_its_physical_volume
    (K : Representative) (nu : ℝ) (z₀ : Circle)
    (p : KnotHolonomy.Family.KnotComplement.Complement K) (r sigma : ℝ) :
    physicalFourVolume
      (Fin.cons (sigma • SphereIntegration.complementAmbientMap K p)
        (fun i : Fin 3 => r • SphereIntegration.complementAmbientTangent K p
          (SphereIntegration.patchedConeFrame K nu z₀ p i))) =
      (sigma * r ^ 3) *
        (SphereIntegration.nativeOutwardFirstRows K p (SphereIntegration.patchedConeFrame K nu z₀ p)).det := by
  let v : Fin 4 → E4 := Fin.cons (SphereIntegration.complementAmbientMap K p)
    (fun i => SphereIntegration.complementAmbientTangent K p
      (SphereIntegration.patchedConeFrame K nu z₀ p i))
  have he : Fin.cons (sigma • SphereIntegration.complementAmbientMap K p)
      (fun i : Fin 3 => r • SphereIntegration.complementAmbientTangent K p
        (SphereIntegration.patchedConeFrame K nu z₀ p i)) =
      fun i : Fin 4 => (Fin.cons sigma (fun _ : Fin 3 => r) : Fin 4 → ℝ) i • v i := by
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
  rw [he,physicalFourVolume.map_smul_univ]
  have hprod : (∏ i : Fin 4, Fin.cons sigma (fun _ : Fin 3 => r) i) = sigma * r ^ 3 := by
    simp [Fin.prod_univ_succ]
  rw [hprod,smul_eq_mul]
  congr 1
  rw [physicalFourVolume_apply]
  have hm : (fun i j : Fin 4 => v j i) =
      (SphereIntegration.nativeOutwardFirstRows K p (SphereIntegration.patchedConeFrame K nu z₀ p)).transpose := by
    funext i j
    exact Fin.cases rfl (fun _ => rfl) j
  rw [hm,Matrix.det_transpose]

/-- The physical frame has exactly the radial time sign; the original
cone frame already carries the proved outward sphere orientation. -/
theorem same_positive_radius_cone_frame_has_the_actual_time_sign
    (K : Representative) {nu : ℝ} (hnu : nu ≠ 0) (z₀ : Circle)
    (p : KnotHolonomy.Family.KnotComplement.Complement K) {r sigma : ℝ}
    (hr : 0 < r) (hSigma : sigma = 1 ∨ sigma = -1) :
    0 < sigma * physicalFourVolume
      (Fin.cons (sigma • SphereIntegration.complementAmbientMap K p)
        (fun i : Fin 3 => r • SphereIntegration.complementAmbientTangent K p
          (SphereIntegration.patchedConeFrame K nu z₀ p i))) := by
  rw [same_time_first_radial_cone_frame_has_its_physical_volume]
  have hp := mul_pos (pow_pos hr 3)
    (SphereIntegration.patchedConeFrame_outward_det_pos K hnu z₀ p)
  rcases hSigma with rfl | rfl <;> simpa using hp

/-- A positive original ambient chart preserves this literal radial sign. -/
theorem same_positive_ambient_derivative_preserves_the_original_radial_sign
    (K : Representative) {nu : ℝ} (hnu : nu ≠ 0) (z₀ : Circle)
    (p : KnotHolonomy.Family.KnotComplement.Complement K) {r sigma : ℝ}
    (hr : 0 < r) (hSigma : sigma = 1 ∨ sigma = -1)
    (L : E4 →L[ℝ] E4) (hL : 0 < LinearMap.det L.toLinearMap) :
    0 < sigma * physicalFourVolume
      (L ∘ Fin.cons (sigma • SphereIntegration.complementAmbientMap K p)
        (fun i : Fin 3 => r • SphereIntegration.complementAmbientTangent K p
          (SphereIntegration.patchedConeFrame K nu z₀ p i))) := by
  rw [physicalFourVolume_map]
  have hp := mul_pos hL
    (same_positive_radius_cone_frame_has_the_actual_time_sign K hnu z₀ p hr hSigma)
  simpa only [mul_assoc,mul_left_comm] using hp

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002RadialFrameOrientation

end -- enclosing noncomputable section for OriginalASDMeasuredPRO002RadialFrameOrientation

/- Original namespace unit: OriginalASDMeasuredPRO002ActualSeamOrientation -/
noncomputable section
open Set Function Bundle Manifold
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open Pro002Resume.OriginalEndMapDerivative
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002ActualComplementInclusionDerivative
open scoped Topology Manifold ContDiff BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualSeamOrientation

open OriginalASDMeasuredPRO002ActualSeamDirections
open OriginalASDMeasuredPRO002OrientationAlongSmoothMaps
variable {K : Representative} {disk : ImmersedDisk K}

/-- The actual seam derivative is injective, including on its core part.
The boundary-complement inclusion has the original identity differential. -/
theorem same_actual_seam_derivative_is_injective
    (G : Completion.Geometry disk) (side : Bool) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ p : KnotHolonomy.Family.KnotComplement.Complement
      (ASDGeometry.endKnot (K := K) side) × ↥(Completion.SeamTime disk),
      Function.Injective
        (mfderiv Completion.ambientEndModel (𝓡 4) (actualSeamMap G side) p) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro p
  let B := KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) side)
  let F : ImmersedCobordism.UnitS3 × ↥(Completion.SeamTime disk) →
      Completion.Ambient disk :=
    fun z => if side = true then Completion.outerSeam disk z else Completion.innerSeam disk z
  let inc : B × ↥(Completion.SeamTime disk) →
      ImmersedCobordism.UnitS3 × ↥(Completion.SeamTime disk) := fun z => (z.1.val,z.2)
  have hF : IsImmersion Completion.ambientEndModel (𝓡 4) ∞ F := by
    by_cases hside : side = true
    · simpa only [F,hside,ite_true] using G.outerSeam_immersion
    · simpa only [F,hside,Bool.false_eq_true,ite_false] using G.innerSeam_immersion
  have hSub : MDifferentiableAt (𝓡 3) (𝓡 3)
      (Subtype.val : B → ImmersedCobordism.UnitS3) p.1 :=
    (contMDiff_subtype_val (I := 𝓡 3) (n := ∞)
      (U := KnotHolonomy.Family.KnotComplement.complementOpen
        (ASDGeometry.endKnot (K := K) side))).mdifferentiableAt (by simp)
  have hId : MDifferentiableAt 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ)
      (id : ↥(Completion.SeamTime disk) → ↥(Completion.SeamTime disk)) p.2 :=
    mdifferentiableAt_id
  have hinc : MDifferentiableAt Completion.ambientEndModel Completion.ambientEndModel inc p :=
    hSub.prodMap hId
  have hdinc : mfderiv Completion.ambientEndModel Completion.ambientEndModel inc p =
      ContinuousLinearMap.id ℝ (Model 3 × ℝ) := by
    change mfderiv Completion.ambientEndModel Completion.ambientEndModel
      (Prod.map (Subtype.val : B → ImmersedCobordism.UnitS3)
        (id : ↥(Completion.SeamTime disk) → ↥(Completion.SeamTime disk))) p = _
    rw [mfderiv_prodMap hSub hId]
    rw [actual_open_subtype_inclusion_derivative
      (KnotHolonomy.Family.KnotComplement.complementOpen (ASDGeometry.endKnot (K := K) side)) p.1,
      mfderiv_id]
    rfl
  have hD : mfderiv Completion.ambientEndModel (𝓡 4) (actualSeamMap G side) p =
      mfderiv Completion.ambientEndModel (𝓡 4) F (inc p) := by
    change mfderiv Completion.ambientEndModel (𝓡 4) (F ∘ inc) p = _
    rw [mfderiv_comp p (hF.contMDiff.mdifferentiableAt (by simp)) hinc,hdinc]
    ext w
    rfl
  rw [hD]
  exact hF.mfderiv_injective (by simp) (inc p)

/-- The original time-first cone directions form a basis on every open
time interval, by the original cone frame map and its proved surjectivity. -/
theorem same_original_open_time_directions_form_a_basis
    (side : Bool) {nu : ℝ} (hnu : nu ≠ 0) (z₀ : Circle)
    (U : TopologicalSpace.Opens ℝ)
    (p : KnotHolonomy.Family.KnotComplement.Complement
      (ASDGeometry.endKnot (K := K) side) × U) :
    ∃ b : Module.Basis (Fin 4) ℝ (Model 3 × ℝ),
      ∀ i, b i = originalOpenTimeDirection side nu z₀ U p i := by
  classical
  let L : (Fin 4 → ℝ) →ₗ[ℝ] (Model 3 × ℝ) :=
    { toFun := fun c =>
        (SphereIntegration.patchedConeFrameMap
          (ASDGeometry.endKnot (K := K) side) nu z₀ p.1
          (WithLp.toLp 2 (fun i : Fin 3 => c i.succ)),c 0)
      map_add' := by
        intro c d
        apply Prod.ext
        · change SphereIntegration.patchedConeFrameMap
            (ASDGeometry.endKnot (K := K) side) nu z₀ p.1
            ((WithLp.toLp 2 (fun i : Fin 3 => c i.succ) : SphereIntegration.R3) +
              WithLp.toLp 2 (fun i : Fin 3 => d i.succ)) = _
          exact map_add _ _ _
        · rfl
      map_smul' := by
        intro c d
        apply Prod.ext
        · change SphereIntegration.patchedConeFrameMap
            (ASDGeometry.endKnot (K := K) side) nu z₀ p.1
            (c • (WithLp.toLp 2 (fun i : Fin 3 => d i.succ) : SphereIntegration.R3)) = _
          exact map_smul _ _ _
        · rfl }
  have hsur : Function.Surjective L := by
    rintro ⟨v,t⟩
    obtain ⟨c,hc⟩ := SphereIntegration.patchedConeFrameMap_surjective
      (ASDGeometry.endKnot (K := K) side) hnu z₀ p.1 v
    refine ⟨(Fin.cons t (fun i : Fin 3 => c i) : Fin 4 → ℝ),?_⟩
    change (SphereIntegration.patchedConeFrameMap
      (ASDGeometry.endKnot (K := K) side) nu z₀ p.1 c,t) = (v,t)
    exact Prod.ext hc rfl
  have hdim : Module.finrank ℝ (Fin 4 → ℝ) = Module.finrank ℝ (Model 3 × ℝ) := by
    simp [Model,Module.finrank_prod]
  let e := LinearEquiv.ofBijective L
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mpr hsur,hsur⟩
  refine ⟨(Pi.basisFun ℝ (Fin 4)).map e,?_⟩
  intro i
  rw [Module.Basis.map_apply]
  change L ((Pi.basisFun ℝ (Fin 4)) i) = originalOpenTimeDirection side nu z₀ U p i
  rw [Pi.basisFun_apply]
  refine Fin.cases ?_ (fun j => ?_) i
  · have htail : (WithLp.toLp 2 (fun j : Fin 3 =>
        (Pi.single (0 : Fin 4) (1 : ℝ) : Fin 4 → ℝ) j.succ) : SphereIntegration.R3) = 0 := by
      funext j
      change (Pi.single (0 : Fin 4) (1 : ℝ) : Fin 4 → ℝ) j.succ = 0
      simp only [Pi.single_apply,Fin.succ_ne_zero,ite_false]
    change (SphereIntegration.patchedConeFrameMap
      (ASDGeometry.endKnot (K := K) side) nu z₀ p.1
      (WithLp.toLp 2 (fun j : Fin 3 => (Pi.single (0 : Fin 4) (1 : ℝ) : Fin 4 → ℝ) j.succ)),
      (Pi.single (0 : Fin 4) (1 : ℝ) : Fin 4 → ℝ) 0) = _
    rw [htail,map_zero,Pi.single_eq_same]
    rfl
  · have htail : (WithLp.toLp 2 (fun k : Fin 3 =>
        (Pi.single j.succ (1 : ℝ) : Fin 4 → ℝ) k.succ) : SphereIntegration.R3) =
        WithLp.toLp 2 (Pi.single j (1 : ℝ) : Fin 3 → ℝ) := by
      funext k
      simp only [Pi.single_apply,Fin.succ_inj]
    change (SphereIntegration.patchedConeFrameMap
      (ASDGeometry.endKnot (K := K) side) nu z₀ p.1
      (WithLp.toLp 2 (fun k : Fin 3 => (Pi.single j.succ (1 : ℝ) : Fin 4 → ℝ) k.succ)),
      (Pi.single j.succ (1 : ℝ) : Fin 4 → ℝ) 0) = _
    rw [htail,Pi.single_eq_of_ne (Ne.symm (Fin.succ_ne_zero j))]
    simp [originalOpenTimeDirection, SphereIntegration.patchedConeFrameMap_apply,
      Pi.single_apply]

/-- The actual ambient orientation never vanishes on the actual four seam
directions. This statement uses no assumed end orientation sign. -/
theorem same_actual_seam_orientation_evaluation_ne_zero
    (G : Completion.Geometry disk) (side : Bool) {nu : ℝ}
    (hnu : nu ≠ 0) (z₀ : Circle) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ p : KnotHolonomy.Family.KnotComplement.Complement
      (ASDGeometry.endKnot (K := K) side) × ↥(Completion.SeamTime disk),
      G.ambientOrientation.topForm (actualSeamMap G side p)
        (actualSeamDirection G side nu z₀ p) ≠ 0 := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro p
  obtain ⟨b,hb⟩ := same_original_open_time_directions_form_a_basis
    (K := K) side hnu z₀ (Completion.seamTimeOpen disk) p
  let D := mfderiv Completion.ambientEndModel (𝓡 4) (actualSeamMap G side) p
  have hdim : Module.finrank ℝ (Model 3 × ℝ) =
      Module.finrank ℝ (TangentSpace (𝓡 4) (actualSeamMap G side p)) := by
    change Module.finrank ℝ (Model 3 × ℝ) = Module.finrank ℝ (Model 4)
    simp [Model,Module.finrank_prod]
  let e := D.toLinearMap.linearEquivOfInjective
    (same_actual_seam_derivative_is_injective G side p) hdim
  have he (i : Fin 4) : b.map e i = actualSeamDirection G side nu z₀ p i := by
    simp only [Module.Basis.map_apply]
    change D (b i) = D (originalOpenTimeDirection side nu z₀ (Completion.seamTimeOpen disk) p i)
    rw [hb]
  have hn : (G.ambientOrientation.topForm (actualSeamMap G side p)) (b.map e) ≠ 0 := by
    apply (AlternatingMap.map_basis_ne_zero_iff (b.map e)
      (G.ambientOrientation.topForm (actualSeamMap G side p)).toAlternatingMap).mpr
    intro hz
    exact G.ambientOrientation.nonvanishing _ (ContinuousAlternatingMap.toAlternatingMap_injective hz)
  simpa only [funext he] using hn

/-- The same literal ambient orientation evaluation is smooth jointly in
the original boundary variable and the entire original seam time. -/
theorem same_actual_seam_orientation_evaluation_is_smooth
    (G : Completion.Geometry disk) (side : Bool) {nu : ℝ}
    (hnu : nu ≠ 0) (z₀ : Circle) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ContMDiff Completion.ambientEndModel 𝓘(ℝ,ℝ) ∞
      (fun p : KnotHolonomy.Family.KnotComplement.Complement
        (ASDGeometry.endKnot (K := K) side) × ↥(Completion.SeamTime disk) =>
        G.ambientOrientation.topForm (actualSeamMap G side p)
          (actualSeamDirection G side nu z₀ p)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro p
  exact same_physical_orientation_is_smooth_along_the_given_native_vectors
    Completion.ambientEndModel G.ambientOrientation (actualSeamMap G side) p
    (actualSeamDirection G side nu z₀)
    (same_actual_seam_map_is_native_smooth G side p)
    (fun i => same_actual_seam_directions_are_native_smooth G side hnu z₀ i p)

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualSeamOrientation

end -- enclosing noncomputable section for OriginalASDMeasuredPRO002ActualSeamOrientation

/- Original namespace unit: OriginalASDMeasuredPRO002NegativeSeamPhysicalOrientation -/
noncomputable section
open Set Function Filter Bundle Manifold
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open scoped Topology ContDiff Manifold BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002NegativeSeamPhysicalOrientation
open OriginalASDMeasuredPRO002NegativeSeamCore
open OriginalASDMeasuredPRO002RadialFrameOrientation
open OriginalASDMeasuredPRO002ActualSeamDirections
open OriginalASDMeasuredPRO002CorePhysicalOrientation

variable {K : Representative} {disk : ImmersedDisk K}

/-- These are the same time-first and cone directions pushed into the
unchanged negative-time core, before the original ambientCore map. -/
def actualNegativeCoreDirection (side : Bool) (nu : ℝ) (z₀ : Circle)
    (p : KnotHolonomy.Family.KnotComplement.Complement
      (ASDGeometry.endKnot (K := K) side) × negativeSeamOpen disk) :
    Fin 4 → TangentSpace (𝓡∂ 4) (actualNegativeSeamCore side p) :=
  fun i => mfderiv Completion.ambientEndModel (𝓡∂ 4)
    (actualNegativeSeamCore side) p
    (originalOpenTimeDirection side nu z₀ (negativeSeamOpen disk) p i)

/-- The actual reference form on the core frame is the physical volume of
the derivative of its original blowdown. -/
theorem same_negative_core_frame_has_its_original_physical_volume
    (side : Bool) (nu : ℝ) (z₀ : Circle)
    (p : KnotHolonomy.Family.KnotComplement.Complement
      (ASDGeometry.endKnot (K := K) side) × negativeSeamOpen disk) :
    globalReferenceFourVolume disk (actualNegativeSeamCore side p)
      (actualNegativeCoreDirection side nu z₀ p) =
    physicalFourVolume (fun i =>
      mvfderiv Completion.ambientEndModel
        (globalBlowdown disk ∘ actualNegativeSeamCore side) p
        (originalOpenTimeDirection side nu z₀ (negativeSeamOpen disk) p i)) := by
  rw [same_negative_seam_reference_volume_is_the_physical_blowdown_volume]
  unfold globalBlowdownVolume
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
  congr 1
  funext i
  exact (mvfderiv_comp_apply p
    ((globalBlowdown_smooth disk (actualNegativeSeamCore side p)).mdifferentiableAt (by simp))
    ((same_negative_seam_core_is_smooth side).mdifferentiableAt (by simp))
    (originalOpenTimeDirection side nu z₀ (negativeSeamOpen disk) p i)).symm

private theorem radial_map_smooth (side : Bool) (U : TopologicalSpace.Opens ℝ)
    (c sigma : ℝ) :
    ContMDiff Completion.ambientEndModel 𝓘(ℝ,E4) ∞
      (originalRadialMap (ASDGeometry.endKnot (K := K) side) U c sigma) := by
  exact (contMDiff_const.add
      (contMDiff_const.mul (contMDiff_subtype_val.comp contMDiff_snd))).smul
    ((SphereIntegration.complementAmbientMap_contMDiff _).comp contMDiff_fst)

/-- The actual open-time direction is the radial derivative, with the
unchanged outgoing/incoming time factor in the first slot. -/
theorem same_radial_derivative_reads_the_original_open_time_frame
    (side : Bool) (nu : ℝ) (z₀ : Circle) (U : TopologicalSpace.Opens ℝ)
    (c sigma : ℝ)
    (p : KnotHolonomy.Family.KnotComplement.Complement
      (ASDGeometry.endKnot (K := K) side) × U) :
    (fun i => mvfderiv Completion.ambientEndModel
      (originalRadialMap (ASDGeometry.endKnot (K := K) side) U c sigma) p
      (originalOpenTimeDirection side nu z₀ U p i)) =
    Fin.cons (sigma • SphereIntegration.complementAmbientMap (ASDGeometry.endKnot (K := K) side) p.1)
      (fun j => (c + sigma * p.2.val) •
        SphereIntegration.complementAmbientTangent (ASDGeometry.endKnot (K := K) side) p.1
          (SphereIntegration.patchedConeFrame
            (ASDGeometry.endKnot (K := K) side) nu z₀ p.1 j)) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [same_original_radial_map_has_its_native_derivative]
    simp [originalOpenTimeDirection]
  · rw [same_original_radial_map_has_its_native_derivative]
    simp [originalOpenTimeDirection]

private theorem original_puncture_chart_radial_derivative
    (side : Bool) (U : TopologicalSpace.Opens ℝ) (c sigma : ℝ)
    (p : KnotHolonomy.Family.KnotComplement.Complement
      (ASDGeometry.endKnot (K := K) side) × U) :
    mvfderiv Completion.ambientEndModel
      ((punctureGeometry disk).chart ∘
        originalRadialMap (ASDGeometry.endKnot (K := K) side) U c sigma) p =
    (fderiv ℝ (punctureGeometry disk).chart
      (originalRadialMap (ASDGeometry.endKnot (K := K) side) U c sigma p)).comp
      (mvfderiv Completion.ambientEndModel
        (originalRadialMap (ASDGeometry.endKnot (K := K) side) U c sigma) p) := by
  rw [mvfderiv_comp p
    ((punctureGeometry disk).smooth.contDiffAt.contMDiffAt.mdifferentiableAt (by simp))
    ((radial_map_smooth side U c sigma).mdifferentiableAt (by simp)),
    mvfderiv_eq_fderiv]
  rfl

/-- The sign is derived from the original physical radial blowdown and the
positive original puncture chart; it is not an extra orientation premise. -/
theorem same_negative_core_frame_has_the_actual_end_time_sign
    (side : Bool) {nu : ℝ} (hnu : nu ≠ 0) (z₀ : Circle)
    (p : KnotHolonomy.Family.KnotComplement.Complement
      (ASDGeometry.endKnot (K := K) side) × negativeSeamOpen disk) :
    0 < ASDGeometry.endTimeSign side *
      globalReferenceFourVolume disk (actualNegativeSeamCore side p)
        (actualNegativeCoreDirection side nu z₀ p) := by
  rw [same_negative_core_frame_has_its_original_physical_volume]
  cases side with
  | true =>
    have he : globalBlowdown disk ∘ actualNegativeSeamCore true =
        originalRadialMap (ASDGeometry.endKnot (K := K) true)
          (negativeSeamOpen disk) 1 1 := by
      funext q
      simpa only [Function.comp_apply,originalRadialMap,one_mul,ite_true] using
        same_negative_seam_has_the_original_radial_blowdown true q
    rw [he,same_radial_derivative_reads_the_original_open_time_frame]
    have hr : 0 < 1 + (1 : ℝ) * p.2.val := by
      have hg := (globalCollarWidth_properties disk).2.1
      have hu := (uniformCollarWidth_properties disk).2.1
      have ht := p.2.property.1
      linarith
    exact same_positive_radius_cone_frame_has_the_actual_time_sign _ hnu z₀ p.1 hr (Or.inl rfl)
  | false =>
    have he : globalBlowdown disk ∘ actualNegativeSeamCore false =
        (punctureGeometry disk).chart ∘
          originalRadialMap (ASDGeometry.endKnot (K := K) false)
            (negativeSeamOpen disk) (punctureGeometry disk).radius (-1) := by
      funext q
      simpa only [Function.comp_apply,originalRadialMap,neg_one_mul,sub_eq_add_neg,Bool.false_eq_true,ite_false]
        using same_negative_seam_has_the_original_radial_blowdown false q
    rw [he,original_puncture_chart_radial_derivative]
    simp only [ContinuousLinearMap.comp_apply]
    have hRad := same_radial_derivative_reads_the_original_open_time_frame
      (K := K) false nu z₀ (negativeSeamOpen disk) (punctureGeometry disk).radius (-1) p
    have hEq := congrArg
      (fun v : Fin 4 → E4 =>
        physicalFourVolume (fun i : Fin 4 => (fderiv ℝ (punctureGeometry disk).chart
          (originalRadialMap (ASDGeometry.endKnot (K := K) false)
            (negativeSeamOpen disk) (punctureGeometry disk).radius (-1) p)) (v i))) hRad
    rw [hEq]
    have hr : 0 < (punctureGeometry disk).radius + (-1 : ℝ) * p.2.val := by
      have hp := (punctureGeometry disk).radius_pos
      have ht := p.2.property.2
      linarith
    have hsource : originalRadialMap (ASDGeometry.endKnot (K := K) false)
        (negativeSeamOpen disk) (punctureGeometry disk).radius (-1) p ∈
        (punctureGeometry disk).chart.source := by
      apply (uniformCollarWidth_properties disk).2.2.2.2.1
      rw [Metric.mem_closedBall,dist_zero_right]
      change ‖((punctureGeometry disk).radius + (-1 : ℝ) * p.2.val) •
        (p.1.val.val : E4)‖ ≤ _
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr,mem_sphere_zero_iff_norm.mp p.1.val.property,mul_one]
      have hg := (globalCollarWidth_properties disk).2.1
      have ht := p.2.property.1
      linarith
    exact same_positive_ambient_derivative_preserves_the_original_radial_sign _ hnu z₀ p.1 hr
      (Or.inr rfl) _ ((punctureGeometry disk).positive _ hsource)

/-- The original completion orientation preserves the sign of every
physical core frame. Both forms evaluate the same vectors. -/
theorem same_completion_orientation_preserves_the_physical_core_sign
    (G : Completion.Geometry disk) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (p : GlobalBlowup disk) (v : Fin 4 → TangentSpace (𝓡∂ 4) p) (sigma : ℝ),
      0 < sigma * globalReferenceFourVolume disk p v →
      0 < sigma * G.ambientOrientation.topForm (Completion.ambientCore disk p)
        (fun i => mfderiv (𝓡∂ 4) (𝓡 4) (Completion.ambientCore disk) p (v i)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro p v sigma h
  let w := Function.update v 0 (sigma • v 0)
  have hw : 0 < globalReferenceFourVolume disk p w := by
    simpa only [w,ContinuousAlternatingMap.map_update_smul,
      Function.update_eq_self,smul_eq_mul] using h
  have hPos := same_completion_orientation_is_positive_on_the_physical_core_frame G p w hw
  have hVec : (fun i => mfderiv (𝓡∂ 4) (𝓡 4) (Completion.ambientCore disk) p (w i)) =
      Function.update (fun i => mfderiv (𝓡∂ 4) (𝓡 4) (Completion.ambientCore disk) p (v i))
        0 (sigma • mfderiv (𝓡∂ 4) (𝓡 4) (Completion.ambientCore disk) p (v 0)) := by
    funext i
    by_cases hi : i = 0
    · subst i
      simp [w]
    · simp [w,hi]
  rw [hVec,ContinuousAlternatingMap.map_update_smul,Function.update_eq_self,smul_eq_mul] at hPos
  exact hPos

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002NegativeSeamPhysicalOrientation

end -- enclosing noncomputable section for OriginalASDMeasuredPRO002NegativeSeamPhysicalOrientation

/- Original namespace unit: OriginalASDMeasuredPRO002ActualEndOrientationSign -/
noncomputable section
open Set Function Filter Bundle Manifold
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open Pro002Resume.OriginalEndMapDerivative Pro002Resume.OriginalEndSmoothMap
open scoped Topology ContDiff Manifold BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualEndOrientationSign
open OriginalASDMeasuredPRO002ActualSeamDirections
open OriginalASDMeasuredPRO002ActualSeamOrientation
open OriginalASDMeasuredPRO002NegativeSeamCore
open OriginalASDMeasuredPRO002NegativeSeamPhysicalOrientation
open OriginalASDMeasuredPRO002SeamOrientationPropagation
open OriginalASDRegularSourcePRO002ActualComplementInclusionDerivative
open OriginalASDRegularSourcePRO002NativeEndMetricFrame

variable {K : Representative} {disk : ImmersedDisk K}

private def openTimeInclusion (U V : TopologicalSpace.Opens ℝ) (h : (U : Set ℝ) ⊆ V)
    (t : U) : V := ⟨t.val,h t.property⟩

private theorem open_time_inclusion_is_smooth
    (U V : TopologicalSpace.Opens ℝ) (h : (U : Set ℝ) ⊆ V) :
    ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ∞ (openTimeInclusion U V h) := by
  intro t
  exact (ContMDiffAt.subtypeVal_comp_iff V (openTimeInclusion U V h) t).mp
    (contMDiff_subtype_val t)

private theorem open_time_inclusion_derivative_is_identity
    (U V : TopologicalSpace.Opens ℝ) (h : (U : Set ℝ) ⊆ V) (t : U) :
    mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) (openTimeInclusion U V h) t =
      ContinuousLinearMap.id ℝ ℝ := by
  have hc := mfderiv_comp t
    ((contMDiff_subtype_val (I := 𝓘(ℝ,ℝ)) (U := V) (n := ∞)).mdifferentiableAt (by simp))
    ((open_time_inclusion_is_smooth U V h).mdifferentiableAt (by simp))
  change mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) (Subtype.val : U → ℝ) t = _ at hc
  rw [actual_open_subtype_inclusion_derivative U t,
    actual_open_subtype_inclusion_derivative V (openTimeInclusion U V h t)] at hc
  apply ContinuousLinearMap.ext
  intro v
  exact (congrArg (fun L : ℝ →L[ℝ] ℝ => L v) hc).symm

private def sameBoundaryTimeInclusion (side : Bool) (U V : TopologicalSpace.Opens ℝ)
    (h : (U : Set ℝ) ⊆ V)
    (p : KnotHolonomy.Family.KnotComplement.Complement
      (ASDGeometry.endKnot (K := K) side) × U) :
    KnotHolonomy.Family.KnotComplement.Complement
      (ASDGeometry.endKnot (K := K) side) × V :=
  (p.1,openTimeInclusion U V h p.2)

private theorem same_boundary_time_inclusion_is_smooth
    (side : Bool) (U V : TopologicalSpace.Opens ℝ) (h : (U : Set ℝ) ⊆ V) :
    ContMDiff Completion.ambientEndModel Completion.ambientEndModel ∞
      (sameBoundaryTimeInclusion (K := K) side U V h) :=
  contMDiff_id.prodMap (open_time_inclusion_is_smooth U V h)

private theorem same_boundary_time_inclusion_derivative_is_identity
    (side : Bool) (U V : TopologicalSpace.Opens ℝ) (h : (U : Set ℝ) ⊆ V)
    (p : KnotHolonomy.Family.KnotComplement.Complement
      (ASDGeometry.endKnot (K := K) side) × U) :
    mfderiv Completion.ambientEndModel Completion.ambientEndModel
      (sameBoundaryTimeInclusion side U V h) p =
      ContinuousLinearMap.id ℝ (Model 3 × ℝ) := by
  change mfderiv Completion.ambientEndModel Completion.ambientEndModel
    (Prod.map id (openTimeInclusion U V h)) p = _
  rw [mfderiv_prodMap mdifferentiableAt_id
    ((open_time_inclusion_is_smooth U V h).mdifferentiableAt (by simp)),
    mfderiv_id,open_time_inclusion_derivative_is_identity]
  rfl

private theorem negative_time_mem_original_seam :
    (negativeSeamOpen disk : Set ℝ) ⊆ Completion.seamTimeOpen disk :=
  fun _ ht => ht.1

private def negativeInclusion (side : Bool) :=
  sameBoundaryTimeInclusion (K := K) side (negativeSeamOpen disk)
    (Completion.seamTimeOpen disk) negative_time_mem_original_seam

/-- The physical negative core sign is evaluated on precisely the same
native seam directions, via two actual chain rules and identity time inclusion. -/
theorem same_actual_negative_seam_evaluates_the_same_physical_core_frame
    (G : Completion.Geometry disk) (side : Bool) (nu : ℝ) (z₀ : Circle) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ p : KnotHolonomy.Family.KnotComplement.Complement
      (ASDGeometry.endKnot (K := K) side) × negativeSeamOpen disk,
    G.ambientOrientation.topForm (actualSeamMap G side (negativeInclusion side p))
      (actualSeamDirection G side nu z₀ (negativeInclusion side p)) =
    G.ambientOrientation.topForm (Completion.ambientCore disk (actualNegativeSeamCore side p))
      (fun i => mfderiv (𝓡∂ 4) (𝓡 4) (Completion.ambientCore disk)
        (actualNegativeSeamCore side p) (actualNegativeCoreDirection side nu z₀ p i)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro p
  have he : actualSeamMap G side ∘ negativeInclusion side =
      Completion.ambientCore disk ∘ actualNegativeSeamCore side := by
    funext q
    exact same_negative_seam_is_the_original_ambient_core side q
  have hleft := mfderiv_comp p
    ((same_actual_seam_map_is_native_smooth G side).mdifferentiableAt (by simp))
    ((same_boundary_time_inclusion_is_smooth side (negativeSeamOpen disk)
      (Completion.seamTimeOpen disk) negative_time_mem_original_seam).mdifferentiableAt (by simp))
  rw [same_boundary_time_inclusion_derivative_is_identity] at hleft
  have hleft' : mfderiv Completion.ambientEndModel (𝓡 4)
      (actualSeamMap G side ∘ negativeInclusion side) p =
      mfderiv Completion.ambientEndModel (𝓡 4) (actualSeamMap G side)
        (negativeInclusion side p) := by
    ext v
    exact congrArg (fun L : (Model 3 × ℝ) →L[ℝ] Model 4 => L v) hleft
  have hright := mfderiv_comp p
    (G.ambientCore_smooth.mdifferentiableAt (by simp))
    ((same_negative_seam_core_is_smooth side).mdifferentiableAt (by simp))
  have hSameDerivative :
      (mfderiv Completion.ambientEndModel (𝓡 4)
        (actualSeamMap G side ∘ negativeInclusion side) p : (Model 3 × ℝ) →L[ℝ] Model 4) =
      mfderiv Completion.ambientEndModel (𝓡 4)
        (Completion.ambientCore disk ∘ actualNegativeSeamCore side) p := by
    rw [he]
  have hD := hleft'.symm.trans (hSameDerivative.trans hright)
  have hv := congrFun he p
  change actualSeamMap G side (negativeInclusion side p) =
    Completion.ambientCore disk (actualNegativeSeamCore side p) at hv
  rw [hv]
  congr 1
  funext i
  exact congrArg (fun L : (Model 3 × ℝ) →L[ℝ] Model 4 =>
    L (originalOpenTimeDirection side nu z₀ (negativeSeamOpen disk) p i)) hD

/-- Nonvanishing and smoothness propagate the original core sign through
the actual connected seam to every positive end time. -/
theorem same_original_seam_has_the_actual_end_time_sign
    (G : Completion.Geometry disk) (side : Bool) {nu : ℝ} (hnu : nu ≠ 0) (z₀ : Circle) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (b : KnotHolonomy.Family.KnotComplement.Complement
      (ASDGeometry.endKnot (K := K) side)) (t : ↥(Completion.SeamTime disk)),
    (if 0 < G.ambientOrientation.topForm (actualSeamMap G side (b,t))
      (actualSeamDirection G side nu z₀ (b,t)) then (1 : ℝ) else -1) =
      ASDGeometry.endTimeSign side := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro b t
  let tneg : negativeSeamOpen disk :=
    ⟨-globalCollarWidth disk / 2,by
      constructor <;> linarith [(globalCollarWidth_properties disk).1]⟩
  let t₀ := negativeSeamToOriginalTime tneg
  let f : ↥(Completion.SeamTime disk) → ℝ := fun s =>
    G.ambientOrientation.topForm (actualSeamMap G side (b,s))
      (actualSeamDirection G side nu z₀ (b,s))
  have hf : Continuous f :=
    (same_actual_seam_orientation_evaluation_is_smooth G side hnu z₀).continuous.comp
      (continuous_const.prodMk continuous_id)
  have hn : ∀ s, f s ≠ 0 := fun s =>
    same_actual_seam_orientation_evaluation_ne_zero G side hnu z₀ (b,s)
  have hs : 0 < ASDGeometry.endTimeSign side * f t₀ := by
    change 0 < ASDGeometry.endTimeSign side *
      G.ambientOrientation.topForm (actualSeamMap G side (negativeInclusion side (b,tneg)))
        (actualSeamDirection G side nu z₀ (negativeInclusion side (b,tneg)))
    rw [same_actual_negative_seam_evaluates_the_same_physical_core_frame]
    exact same_completion_orientation_preserves_the_physical_core_sign G _ _ _
      (same_negative_core_frame_has_the_actual_end_time_sign side hnu z₀ (b,tneg))
  have hSigma : ASDGeometry.endTimeSign side = 1 ∨ ASDGeometry.endTimeSign side = -1 := by
    cases side <;> simp [ASDGeometry.endTimeSign]
  exact same_actual_seam_keeps_its_given_core_orientation_sign disk f hf hn t₀ _ hSigma hs t

private theorem positive_time_mem_original_seam :
    (Completion.PositiveTime : Set ℝ) ⊆ Completion.seamTimeOpen disk := by
  intro t ht
  change -globalCollarWidth disk < t
  change 0 < t at ht
  linarith [(globalCollarWidth_properties disk).1]

private def positiveInclusion (side : Bool) :=
  sameBoundaryTimeInclusion (K := K) side Completion.positiveTimeOpen
    (Completion.seamTimeOpen disk) positive_time_mem_original_seam

private theorem positive_seam_is_the_same_actual_end (G : Completion.Geometry disk) (side : Bool)
    (p : KnotHolonomy.Family.KnotComplement.Complement
      (ASDGeometry.endKnot (K := K) side) × ↥Completion.PositiveTime) :
    actualSeamMap G side (positiveInclusion side p) = (actualEndMap G side p).val := by
  have ht : ¬p.2.val ≤ 0 := not_le.mpr p.2.property
  cases side <;>
    simp only [actualSeamMap,positiveInclusion,sameBoundaryTimeInclusion,openTimeInclusion,
      Bool.false_eq_true,ite_false,ite_true,Completion.outerSeam,Completion.innerSeam,
      dif_neg ht,actualEndMap,ASDGeometry.endPoint,ASDGeometry.openEndMap,
      Completion.outerOpenEnd,Completion.innerOpenEnd,Completion.positiveTimeToEndTime]

/-- The final pointwise sign belongs to the original actual metric frame
of this exact Raw. No prior selected frame or SourceSet is identified. -/
theorem same_actual_end_metric_frame_has_the_original_end_time_orientation
    {nu : ℕ} {omega : ℝ} (S : ASDSetup.Raw disk nu omega) (hNu : 0 < (nu : ℝ))
    (side : Bool) (p : ImmersedCobordism.UnitS3 × ↥Completion.PositiveTime)
    (hp : ASDGeometry.openEndMap (K := K) (d := disk) side p ∉
      Set.range (Completion.surfaceMap disk)) (z₀ : Circle) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    (if 0 < ASDGeometry.orientationForm S.completion
      (ASDGeometry.endPoint S.completion side p hp) (actualEndMetricFrame S side p hp z₀)
      then (1 : ℝ) else -1) = ASDGeometry.endTimeSign side := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  let G := S.completion
  let b := ASDGeometry.endBoundaryPoint G side p hp
  let q := (b,p.2)
  have he : actualSeamMap G side ∘ positiveInclusion side =
      (Subtype.val : ASDGeometry.Complement G → Completion.Ambient disk) ∘ actualEndMap G side :=
    funext (positive_seam_is_the_same_actual_end G side)
  have hl := mfderiv_comp q
    ((same_actual_seam_map_is_native_smooth G side).mdifferentiableAt (by simp))
    ((same_boundary_time_inclusion_is_smooth side Completion.positiveTimeOpen
      (Completion.seamTimeOpen disk) positive_time_mem_original_seam).mdifferentiableAt (by simp))
  rw [same_boundary_time_inclusion_derivative_is_identity] at hl
  have hl' : mfderiv Completion.ambientEndModel (𝓡 4)
      (actualSeamMap G side ∘ positiveInclusion side) q =
      mfderiv Completion.ambientEndModel (𝓡 4) (actualSeamMap G side)
        (positiveInclusion side q) := by
    ext v
    exact congrArg (fun L : (Model 3 × ℝ) →L[ℝ] Model 4 => L v) hl
  have hr := mfderiv_comp q
    ((contMDiff_subtype_val (I := 𝓡 4) (U := G.complementOpen) (n := ∞)).mdifferentiableAt (by simp))
    ((actualEndMap_smooth G side).mdifferentiableAt (by simp))
  rw [original_complement_inclusion_derivative_is_identity] at hr
  have hr' : mfderiv Completion.ambientEndModel (𝓡 4)
      ((Subtype.val : ASDGeometry.Complement G → Completion.Ambient disk) ∘ actualEndMap G side) q =
      mfderiv Completion.ambientEndModel (𝓡 4) (actualEndMap G side) q := by
    ext v
    exact congrArg (fun L : (Model 3 × ℝ) →L[ℝ] Model 4 => L v) hr
  have hSameDerivative :
      (mfderiv Completion.ambientEndModel (𝓡 4)
        (actualSeamMap G side ∘ positiveInclusion side) q : (Model 3 × ℝ) →L[ℝ] Model 4) =
      mfderiv Completion.ambientEndModel (𝓡 4)
        ((Subtype.val : ASDGeometry.Complement G → Completion.Ambient disk) ∘ actualEndMap G side) q := by
    rw [he]
  have hD := hl'.symm.trans (hSameDerivative.trans hr')
  have hFrame : actualSeamDirection G side (nu : ℝ) z₀ (positiveInclusion side q) =
      actualEndMetricFrame S side p hp z₀ := by
    funext i
    have hd (j : Fin 4) := congrArg (fun L : (Model 3 × ℝ) →L[ℝ] Model 4 =>
      L (originalOpenTimeDirection side (nu : ℝ) z₀ Completion.positiveTimeOpen q j)) hD
    refine Fin.cases ?_ (fun j => ?_) i
    · exact (hd 0).trans (actualEndMap_derivative_is_original_endVector G side q
        (originalOpenTimeDirection side (nu : ℝ) z₀ Completion.positiveTimeOpen q 0))
    · exact (hd j.succ).trans (actualEndMap_derivative_is_original_endVector G side q
        (originalOpenTimeDirection side (nu : ℝ) z₀ Completion.positiveTimeOpen q j.succ))
  have hValue : actualSeamMap G side (positiveInclusion side q) =
      (ASDGeometry.endPoint G side p hp).val := positive_seam_is_the_same_actual_end G side q
  have hSign := same_original_seam_has_the_actual_end_time_sign G side hNu.ne' z₀
    b (openTimeInclusion Completion.positiveTimeOpen (Completion.seamTimeOpen disk)
      positive_time_mem_original_seam p.2)
  change (if 0 < G.ambientOrientation.topForm (actualSeamMap G side (positiveInclusion side q))
    (actualSeamDirection G side (nu : ℝ) z₀ (positiveInclusion side q)) then (1 : ℝ) else -1) =
    ASDGeometry.endTimeSign side at hSign
  rw [hFrame,hValue] at hSign
  have hOrientationValue : ASDGeometry.orientationForm S.completion
      (ASDGeometry.endPoint S.completion side p hp) (actualEndMetricFrame S side p hp z₀) =
      G.ambientOrientation.topForm (ASDGeometry.endPoint G side p hp).val
        (actualEndMetricFrame S side p hp z₀) := by
    rw [ASDGeometry.orientationForm,ContinuousAlternatingMap.compContinuousLinearMap_apply,
      original_complement_inclusion_derivative_is_identity]
    rfl
  rw [hOrientationValue]
  exact hSign

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualEndOrientationSign

end -- enclosing noncomputable section for OriginalASDMeasuredPRO002ActualEndOrientationSign
