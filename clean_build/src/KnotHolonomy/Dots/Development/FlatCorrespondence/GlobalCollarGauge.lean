import KnotHolonomy.Dots.Development.FlatCorrespondence.AbelianNativeCollarRealization
import KnotHolonomy.Dots.Development.FlatCorrespondence.CollarScalarExtension

/-! A genuine global smooth based SU2 gauge extending the actual collar
normalizer up to its constant base normalization. No singular gauge membership
is asserted by this ordinary smooth construction. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Set Topology Filter Manifold
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap
namespace KnotHolonomy.Dots.Development.FlatCorrespondence
attribute [local instance] LieRing.ofAssociativeRing nativeSU2Module

variable (K : Representative) (b : Complement K)
  (p : (x : Complement K) → Path.Homotopic.Quotient b x)
  (B : complementOriginalClosedOneForms K (zeroComplementForm K) (zeroComplementForm_su2 K))

/-- The actual globally extended real collar normalizer. -/
def globalCollarPhase (q : ℝ) : Complement K → ℝ :=
  extendCollarScalar K (collarNormalizingFunction K B q)

include b p in
theorem globalCollarPhase_contMDiff (q : ℝ)
    (hperiod : collarCoverPrimitive K B q collarMeridianDeck = 0) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (globalCollarPhase K B q) :=
  extendCollarScalar_contMDiff K _ (collarNormalizingFunction_contMDiffOn K b p B q hperiod)

/-- Subtract the true base value, retaining an actual real function globally. -/
def globalBasedCollarPhase (q : ℝ) (x : Complement K) : ℝ :=
  globalCollarPhase K B q x - globalCollarPhase K B q b

include p in
theorem globalBasedCollarPhase_contMDiff (q : ℝ)
    (hperiod : collarCoverPrimitive K B q collarMeridianDeck = 0) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (globalBasedCollarPhase K b B q) :=
  (globalCollarPhase_contMDiff K b p B q hperiod).sub contMDiff_const

/-- The actual global full SU2 gauge has identity base value by construction. -/
def globalCollarGauge (q : ℝ) (x : Complement K) : SU2 :=
  Family.SU2Characters.meridian (globalBasedCollarPhase K b B q x)

@[simp] theorem globalCollarGauge_base (q : ℝ) : globalCollarGauge K b B q b = 1 := by
  simp [globalCollarGauge, globalBasedCollarPhase]

include p in
theorem globalCollarGauge_contMDiff (q : ℝ)
    (hperiod : collarCoverPrimitive K B q collarMeridianDeck = 0) :
    ContMDiff (𝓡 3) 𝓘(ℝ, Matrix2) ∞ (fun x => (globalCollarGauge K b B q x : Matrix2)) :=
  meridianMatrix_contDiff.contMDiff.comp (globalBasedCollarPhase_contMDiff K b p B q hperiod)

/-- On the smaller actual collar the global phase differs only by its genuine
constant base normalization, with equality on a whole source neighborhood. -/
theorem globalBasedCollarPhase_tube_germ (q : ℝ) {x : collarSourceOpen (innerRadius K)}
    (hx : ‖x.val.2‖ < collarExtensionInnerRadius K) :
    (globalBasedCollarPhase K b B q ∘ collarTubeMap K) =ᶠ[𝓝 x]
      (fun y => collarNativeNormalizingFunction K B q y - globalCollarPhase K B q b) := by
  have hc : Continuous (fun y : collarSourceOpen (innerRadius K) => ‖y.val.2‖) :=
    continuous_norm.comp (continuous_snd.comp continuous_subtype_val)
  filter_upwards [hc.continuousAt.eventually_lt continuousAt_const hx] with y hy
  change extendCollarScalar K (collarNormalizingFunction K B q) (collarTubeMap K y) - _ = _
  rw [extendCollarScalar_tube K _ y hy.le]
  rfl

include p in
/-- The constant based normalization contributes no derivative. This is a
literal native germ identity on the actual smaller collar. -/
theorem globalBasedCollarPhase_tube_mvfderiv (q : ℝ)
    (hperiod : collarCoverPrimitive K B q collarMeridianDeck = 0)
    {x : collarSourceOpen (innerRadius K)} (hx : ‖x.val.2‖ < collarExtensionInnerRadius K) :
    mvfderiv sourceModel (globalBasedCollarPhase K b B q ∘ collarTubeMap K) x =
      mvfderiv sourceModel (collarNativeNormalizingFunction K B q) x := by
  have he := globalBasedCollarPhase_tube_germ K b B q hx
  have hd := he.mfderiv_eq (I := sourceModel) (I' := 𝓘(ℝ, ℝ))
  have hv : mvfderiv sourceModel (globalBasedCollarPhase K b B q ∘ collarTubeMap K) x =
      mvfderiv sourceModel (fun y => collarNativeNormalizingFunction K B q y - globalCollarPhase K B q b) x := by
    exact congrArg (fun L => (NormedSpace.fromTangentSpace (𝕜 := ℝ) (globalBasedCollarPhase K b B q (collarTubeMap K x))).toContinuousLinearMap.comp L) hd
  rw [hv, mvfderiv_fun_sub
    ((collarNativeNormalizingFunction_contMDiff K b p B q hperiod x).mdifferentiableAt (by simp))
    mdifferentiableAt_const, mvfderiv_const, sub_zero]

end KnotHolonomy.Dots.Development.FlatCorrespondence
