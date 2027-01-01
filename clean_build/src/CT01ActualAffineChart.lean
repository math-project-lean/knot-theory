import CT01ActualAffinePair
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology CategoryTheory DifferentialGeometry.Topology
open scoped unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01ActualAffineChart
open CT01ActualSquarePlaneAffine CT01ActualAffinePair CT01NativeSquareRadial
open CT01ActualOutgoingSquarePair CT01ActualOutgoingPointExcision CT01ActualOutgoingPointIso
open KnotHolonomy.FullContracts20261013 FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualTwoCapGluing001 SourceOpenCollarGluing GP031045V2 GP031050
open SourceActualCapAttachment KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
attribute [local instance] quotientTopology
local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "Q" => unitInterval × unitInterval
local notation "J" => Ioo (0:ℝ) 1

private def clockAngleStrip : (↑nativeSquareInterior) ≃ₜ J × J where
  toFun w := (⟨w.val.1.val,w.property.1⟩,⟨w.val.2.val,w.property.2⟩)
  invFun w := ⟨(⟨w.1.val,w.1.property.1.le,w.1.property.2.le⟩,
    ⟨w.2.val,w.2.property.1.le,w.2.property.2.le⟩),w.1.property,w.2.property⟩
  left_inv w := by apply Subtype.ext; exact Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)
  right_inv w := Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)
  continuous_toFun :=
    ((continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).subtype_mk _).prodMk
      ((continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).subtype_mk _)
  continuous_invFun :=
    (((continuous_subtype_val.comp continuous_fst).subtype_mk _).prodMk
      ((continuous_subtype_val.comp continuous_snd).subtype_mk _)).subtype_mk _

/-- Ordered literal affine clock-angle chart before restriction. -/
def planeAffineGlobal : (ℝ × ℝ) ≃ₜ E where
  toFun p := (2*p.1-1) • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
    (2*p.2-1) • EuclideanSpace.basisFun (Fin 2) ℝ 1
  invFun z := ((z 0+1)/2,(z 1+1)/2)
  left_inv p := by
    apply Prod.ext <;> simp
  right_inv z := by
    ext i
    fin_cases i <;> simp <;> ring
  continuous_toFun := by fun_prop
  continuous_invFun := (((PiLp.continuous_apply 2 _ (0:Fin 2)).add continuous_const).div_const _).prodMk
    (((PiLp.continuous_apply 2 _ (1:Fin 2)).add continuous_const).div_const _)

theorem planeSquareAffine_injective : Injective planeSquareAffine := by
  intro p q h
  have eq : (p.1.val,p.2.val) = (q.1.val,q.2.val) := planeAffineGlobal.injective h
  exact Prod.ext (Subtype.ext (congrArg Prod.fst eq)) (Subtype.ext (congrArg Prod.snd eq))

theorem planeSquareAffine_open_interior :
    IsOpenEmbedding (fun p : nativeSquareInterior => planeSquareAffine p.val) := by
  let F : J × J → ℝ × ℝ := fun q => (q.1.val,q.2.val)
  have hf : IsOpenEmbedding F :=
    (isOpen_Ioo.isOpenEmbedding_subtypeVal).prodMap (isOpen_Ioo.isOpenEmbedding_subtypeVal)
  exact (planeAffineGlobal.isOpenEmbedding.comp hf).comp clockAngleStrip.isOpenEmbedding

def affineOpenPartialChart : OpenPartialHomeomorph Q E :=
  OpenPartialHomeomorph.ofContinuousOpenRestrict
    (planeSquareAffine_injective.injOn.toPartialEquiv planeSquareAffine nativeSquareInterior)
    planeSquareAffine.continuous.continuousOn planeSquareAffine_open_interior.isOpenMap
    nativeSquareInterior_open

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Geometry d.disk)
local notation "Y" => OriginalSigma x d G
local notation "T" => capAttachmentTimeOpen x d

/-- Exact original outgoing normalized clock-angle chart: same posted square,
left inverse on its actual open interior, and positive affine order. -/
def originalOutgoingPointAffineChart (t : T) (η : ℝ) (hη : 0 < η) (hlt : η < t.val) :
    OpenPartialHomeomorph Y E :=
  (sameNativeSquareOpenPartialHomeomorph x d G t η hη hlt).symm.trans affineOpenPartialChart

theorem originalOutgoingPointAffineChart_at_q
    (t : T) (η : ℝ) (hη : 0 < η) (hlt : η < t.val) :
    let q := sameOutgoingPoint x d G t η hη hlt
    q ∈ (originalOutgoingPointAffineChart x d G t η hη hlt).source ∧
      originalOutgoingPointAffineChart x d G t η hη hlt q = 0 := by
  let P := sameNativeSquareOpenPartialHomeomorph x d G t η hη hlt
  have hr : P CT01NativeSquareRadial.center = sameOutgoingPoint x d G t η hη hlt :=
    exact_native_square_posts_center x d G t η hη hlt
  have hc : CT01NativeSquareRadial.center ∈ P.source := center_in_exact_real_square_interior
  have hq : P CT01NativeSquareRadial.center ∈ (P.symm.trans affineOpenPartialChart).source :=
    ⟨P.map_source hc,by
      change P.symm (P CT01NativeSquareRadial.center) ∈ affineOpenPartialChart.source
      rw [P.left_inv hc]
      exact center_in_exact_real_square_interior⟩
  refine ⟨hr ▸ hq,?_⟩
  change affineOpenPartialChart (P.symm (sameOutgoingPoint x d G t η hη hlt)) = 0
  rw [←hr,P.left_inv hc]
  exact (planeSquareAffine_zero_iff CT01NativeSquareRadial.center).2 rfl

#print axioms affineOpenPartialChart
#print axioms originalOutgoingPointAffineChart_at_q
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01ActualAffineChart
