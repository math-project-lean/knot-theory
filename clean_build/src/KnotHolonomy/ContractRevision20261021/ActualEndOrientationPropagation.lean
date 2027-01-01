import KnotHolonomy.ContractRevision20261020.NativeParameterTopForm
import KnotHolonomy.ContractRevision20261020.NativeProductEndTangentBasis
import Mathlib.Topology.Order.IntermediateValue

/-!
E21 SOURCE-ONLY orientation propagation units for the SAME actual ends.

The original Completion.Geometry already supplies a smooth nonvanishing
ambient orientation and both seam immersions. This file derives the actual
seam differential invertibility and pullback nonvanishing from those original
fields, cancels the actual complement-inclusion inverse in the end readout,
and proves scalar-sign propagation for a smooth actual parametrization.

The final outer +1 / inner -1 theorem is NOT declared here: its remaining
supplier is the original compact collar determinant together with the exact
fixed-coordinate seam parametrization. No field is appended to Raw/Input.
The separate mathematical report records the negative compactSeamTime and
both actual radial formulas. This file has not yet been compiled or audited.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261021.ActualEndOrientationPropagation
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeProductEndTangentBasis PositiveWeightSupply

/-- A nonzero continuous scalar cannot change sign on the same connected
parameter set. No chart selector or orientation convention is assumed. -/
theorem scalarOrientationSign_eq_on_preconnected
    {X : Type*} [TopologicalSpace X] {U : Set X}
    (hU : IsPreconnected U) {f : X → ℝ} (hf : ContinuousOn f U)
    (hn : ∀ x ∈ U, f x ≠ 0) {a b : X} (ha : a ∈ U) (hb : b ∈ U) :
    nativeScalarOrientationSign (f a) = nativeScalarOrientationSign (f b) := by
  have hp : ∀ {x y : X}, x ∈ U → y ∈ U → 0 < f x → 0 < f y := by
    intro x y hx hy hfx
    by_contra hfy
    have hz : (0 : ℝ) ∈ Icc (f y) (f x) :=
      ⟨le_of_not_gt hfy, hfx.le⟩
    obtain ⟨c, hc, he⟩ := hU.intermediate_value hy hx hf hz
    exact hn c hc he
  have hiff : (0 < f a) ↔ 0 < f b := ⟨hp ha hb, hp hb ha⟩
  simp only [nativeScalarOrientationSign, hiff]

section Parameter
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Model 4) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M]

/-- Propagate the sign of the pullback of the ORIGINAL orientation under one
actual smooth full-rank parameter map. The continuity and nonvanishing are
proved from the geometric inputs by the already verified native suppliers. -/
theorem orientationParameterSign_eq
    (O : SmoothOrientation (n := 4) M) (f : Model 4 → M)
    {U : Set (Model 4)} (hU : IsOpen U) (hConn : IsPreconnected U)
    (hf : ContMDiffOn 𝓘(ℝ,Model 4) (𝓡 4) ∞ f U)
    (hD : ∀ z ∈ U, Surjective
      (NativeParameterTopForm.nativeOrientationParameterTangent f z))
    {a b : Model 4} (ha : a ∈ U) (hb : b ∈ U) :
    nativeScalarOrientationSign
      (NativeParameterTopForm.nativeOrientationParameterCoefficient O f a) =
    nativeScalarOrientationSign
      (NativeParameterTopForm.nativeOrientationParameterCoefficient O f b) := by
  apply scalarOrientationSign_eq_on_preconnected hConn
    (NativeParameterTopForm.nativeOrientationParameterCoefficient_contDiffOn
      O f U hU hf).continuousOn
    (fun z hz => NativeParameterTopForm.nativeOrientationParameterCoefficient_ne_zero
      O f z (hD z hz)) ha hb

end Parameter

section ActualSeams
variable {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)

/-- The original seam, retaining its original negative collar time. -/
def actualSeamMap (side : Bool) : UnitS3 × Completion.SeamTime d → Completion.Ambient d :=
  if side then Completion.outerSeam d else Completion.innerSeam d

/-- This uses only the two immersion fields already present in Geometry. -/
theorem actualSeamMap_isImmersion (side : Bool) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    IsImmersion Completion.ambientEndModel (𝓡 4) ∞ (actualSeamMap (d := d) side) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  cases side with
  | false => exact G.innerSeam_immersion
  | true => exact G.outerSeam_immersion

theorem actualSeamMap_contMDiff (side : Bool) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ContMDiff Completion.ambientEndModel (𝓡 4) ∞ (actualSeamMap (d := d) side) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact (actualSeamMap_isImmersion G side).contMDiff

/-- The SAME differential is invertible because the actual immersion has
four-dimensional source and target, including at the seam t=0. -/
theorem actualSeamMap_mfderiv_isInvertible (side : Bool)
    (p : UnitS3 × Completion.SeamTime d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    (mfderiv Completion.ambientEndModel (𝓡 4)
      (actualSeamMap (d := d) side) p).IsInvertible := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  let L := mfderiv Completion.ambientEndModel (𝓡 4)
    (actualSeamMap (d := d) side) p
  have hi : Injective L :=
    (actualSeamMap_isImmersion G side).mfderiv_injective (by simp) p
  have hdim : Module.finrank ℝ (TangentSpace Completion.ambientEndModel p) =
      Module.finrank ℝ (TangentSpace (𝓡 4) (actualSeamMap (d := d) side p)) := by
    change Module.finrank ℝ ((Model 3) × ℝ) = Module.finrank ℝ (Model 4)
    simp [Model]
  let e := LinearMap.linearEquivOfInjective L.toLinearMap hi hdim
  exact ⟨e.toContinuousLinearEquiv, rfl⟩

/-- The pullback is the actual ambient form on the actual seam differential.
It is not an independently chosen volume or a scalar sign substitute. -/
def actualSeamOrientation (side : Bool) (p : UnitS3 × Completion.SeamTime d) :
    letI := G.ambientCharts
    TangentSpace Completion.ambientEndModel p [⋀^Fin 4]→L[ℝ] ℝ := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact (G.ambientOrientation.topForm (actualSeamMap (d := d) side p)).compContinuousLinearMap
    (mfderiv Completion.ambientEndModel (𝓡 4) (actualSeamMap (d := d) side) p)

/-- Nonvanishing follows from the SAME original form and SAME differential.
No positivity value or eventual sign is supplied as an input. -/
theorem actualSeamOrientation_ne_zero (side : Bool)
    (p : UnitS3 × Completion.SeamTime d) :
    actualSeamOrientation G side p ≠ 0 := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  obtain ⟨e, he⟩ := actualSeamMap_mfderiv_isInvertible G side p
  intro hz
  apply G.ambientOrientation.nonvanishing (actualSeamMap (d := d) side p)
  apply ContinuousAlternatingMap.ext
  intro v
  have hv := congrArg (fun A => A (fun i => e.symm (v i))) hz
  change G.ambientOrientation.topForm (actualSeamMap (d := d) side p)
    (fun i => mfderiv Completion.ambientEndModel (𝓡 4)
      (actualSeamMap (d := d) side) p (e.symm (v i))) = 0 at hv
  change G.ambientOrientation.topForm (actualSeamMap (d := d) side p) v = 0
  rw [← he] at hv
  simpa only [ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply] using hv

/-- Pointwise cancellation of the actual complement inclusion and its actual
inverse. The ambient expression is exactly what the seam propagation reads. -/
theorem actualProductEndOrientationSign_eq_ambient
    (nu : ℕ) (z₀ : Circle) (side : Bool)
    (p : UnitS3 × Completion.PositiveTime)
    (hp : ASDGeometry.openEndMap (d := d) side p ∉ range (Completion.surfaceMap d)) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    actualProductEndOrientationSign G nu z₀ side p hp =
      nativeScalarOrientationSign
        (G.ambientOrientation.topForm (ASDGeometry.openEndMap (d := d) side p)
          (fun i => mfderiv Completion.ambientEndModel (𝓡 4)
            (ASDGeometry.openEndMap (d := d) side) p
            (actualProductEndSourceFrame G nu z₀ side p hp i))) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  let q := ASDGeometry.endPoint G side p hp
  have hi := actualComplement_inclusion_isInvertible G q
  change nativeScalarOrientationSign
    (G.ambientOrientation.topForm q.val
      (fun i => mfderiv (𝓡 4) (𝓡 4)
        (Subtype.val : ASDGeometry.Complement G → Completion.Ambient d) q
          ((mfderiv (𝓡 4) (𝓡 4)
            (Subtype.val : ASDGeometry.Complement G → Completion.Ambient d) q).inverse
            (mfderiv Completion.ambientEndModel (𝓡 4)
              (ASDGeometry.openEndMap (d := d) side) p
              (actualProductEndSourceFrame G nu z₀ side p hp i))))) = _
  simp only [hi.self_apply_inverse]
  rfl

end ActualSeams

#print axioms scalarOrientationSign_eq_on_preconnected
#print axioms orientationParameterSign_eq
#print axioms actualSeamMap_isImmersion
#print axioms actualSeamMap_contMDiff
#print axioms actualSeamMap_mfderiv_isInvertible
#print axioms actualSeamOrientation_ne_zero
#print axioms actualProductEndOrientationSign_eq_ambient

end KnotHolonomy.ContractRevision20261021.ActualEndOrientationPropagation
