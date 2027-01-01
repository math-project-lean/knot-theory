import KnotHolonomy.ContractRevision20261029.ActualOrientationFrameContinuity

/-! The SAME actual orientation sign is constant along each whole original
seam. Continuity comes from the genuine smooth seam differential, and
nonvanishing from the original immersion and a proved full tangent frame. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Bundle Manifold
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261029.ActualSeamOrientationConstancy
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261021.ActualEndOrientationPropagation
open KnotHolonomy.ContractRevision20261029.ActualNegativeCoreCollar
open KnotHolonomy.ContractRevision20261029.ActualNegativeCollarOrientation
open KnotHolonomy.ContractRevision20261029.ActualOrientationFrameContinuity

variable {K : Representative} (d : ImmersedDisk K)

def actualNegativeSeamSeed : negativeSeamTimeOpen d :=
  ⟨-(globalCollarWidth d)/2,by constructor <;> linarith [(globalCollarWidth_properties d).1]⟩

include d in
theorem actualBoundaryProductFrame_linearIndependent (L : Representative) {nu : ℝ}
    (hnu : nu ≠ 0) (z₀ : Circle) (x : KnotHolonomy.Family.KnotComplement.Complement L) :
    LinearIndependent ℝ (actualBoundaryProductFrame L nu z₀ x) := by
  let t := actualNegativeSeamSeed d
  let q := actualNegativeCoreCollar d true (x.val,t)
  let J := mfderiv ambientEndModel (𝓡∂ 4) (actualNegativeCoreCollar d true) (x.val,t)
  let A := (globalReferenceFourVolume d q).compContinuousLinearMap J
  have hp : 0 < A (actualBoundaryProductFrame L nu z₀ x) :=
    actualNegativeOuter_reference_pos d L hnu z₀ x t
  by_contra h
  exact hp.ne' (A.toAlternatingMap.map_linearDependent _ h)

def actualBoundaryProductBasis (L : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ : Circle) (x : KnotHolonomy.Family.KnotComplement.Complement L) :
    Module.Basis (Fin 4) ℝ (Model 3 × ℝ) :=
  basisOfLinearIndependentOfCardEqFinrank
    (actualBoundaryProductFrame_linearIndependent d L hnu z₀ x) (by simp [Model])

theorem actualBoundaryProductBasis_apply (L : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ : Circle) (x : KnotHolonomy.Family.KnotComplement.Complement L) :
    (actualBoundaryProductBasis d L hnu z₀ x : Fin 4 → Model 3 × ℝ) =
      actualBoundaryProductFrame L nu z₀ x := by
  simp only [actualBoundaryProductBasis,coe_basisOfLinearIndependentOfCardEqFinrank]

variable (G : Geometry d)

def actualSeamFrameOrientationCoefficient (L : Representative) (nu : ℝ) (z₀ : Circle)
    (side : Bool) (x : KnotHolonomy.Family.KnotComplement.Complement L)
    (t : SeamTime d) : ℝ :=
  actualSeamOrientation G side (x.val,t) (actualBoundaryProductFrame L nu z₀ x)

theorem actualSeamFrameOrientationCoefficient_ne_zero (L : Representative) {nu : ℝ}
    (hnu : nu ≠ 0) (z₀ : Circle) (side : Bool)
    (x : KnotHolonomy.Family.KnotComplement.Complement L) (t : SeamTime d) :
    actualSeamFrameOrientationCoefficient d G L nu z₀ side x t ≠ 0 := by
  have h := nativeTopForm_basis_ne_zero (actualBoundaryProductBasis d L hnu z₀ x)
    (actualSeamOrientation G side (x.val,t)) (actualSeamOrientation_ne_zero G side (x.val,t))
  rw [actualBoundaryProductBasis_apply] at h
  exact h

theorem actualSeamFrameOrientationCoefficient_continuous (L : Representative) (nu : ℝ)
    (z₀ : Circle) (side : Bool) (x : KnotHolonomy.Family.KnotComplement.Complement L) :
    Continuous (actualSeamFrameOrientationCoefficient d G L nu z₀ side x) := by
  letI := G.ambientCharts; letI := G.ambientManifold; letI := G.ambientT2
  let f := fun t : SeamTime d => actualSeamMap (d := d) side (x.val,t)
  let v := fun (t : SeamTime d) (i : Fin 4) =>
    mfderiv ambientEndModel (𝓡 4) (actualSeamMap (d := d) side) (x.val,t)
      (actualBoundaryProductFrame L nu z₀ x i)
  have hf : Continuous f :=
    (actualSeamMap_contMDiff G side).continuous.comp (continuous_const.prodMk continuous_id)
  have hv (i : Fin 4) : Continuous
      (fun t : SeamTime d => (⟨f t,v t i⟩ : TangentBundle (𝓡 4) (Ambient d))) :=
    ((actualSeamMap_contMDiff G side).continuous_tangentMap (by simp)).comp
      (actualSphereOpenTime_constant_tangent_continuous (seamTimeOpen d) x.val
        (actualBoundaryProductFrame L nu z₀ x i))
  rw [continuous_iff_continuousAt]
  intro t
  exact orientationFrame_continuousAt G.ambientOrientation f t hf.continuousAt v
    (fun i => (hv i).continuousAt)

theorem actualSeamFrameOrientationSign_eq (L : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ : Circle) (side : Bool) (x : KnotHolonomy.Family.KnotComplement.Complement L)
    (a b : SeamTime d) :
    nativeScalarOrientationSign (actualSeamFrameOrientationCoefficient d G L nu z₀ side x a) =
      nativeScalarOrientationSign (actualSeamFrameOrientationCoefficient d G L nu z₀ side x b) := by
  letI : PreconnectedSpace (SeamTime d) := Subtype.preconnectedSpace isPreconnected_Ioi
  exact scalarOrientationSign_eq_on_preconnected isPreconnected_univ
    (actualSeamFrameOrientationCoefficient_continuous d G L nu z₀ side x).continuousOn
    (fun t _ => actualSeamFrameOrientationCoefficient_ne_zero d G L hnu z₀ side x t)
    (mem_univ a) (mem_univ b)

#print axioms actualBoundaryProductFrame_linearIndependent
#print axioms actualSeamFrameOrientationCoefficient_continuous
#print axioms actualSeamFrameOrientationSign_eq
end KnotHolonomy.ContractRevision20261029.ActualSeamOrientationConstancy
end
