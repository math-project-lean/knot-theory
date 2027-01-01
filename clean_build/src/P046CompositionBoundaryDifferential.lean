import P046CompositionBoundaryExterior
import P046CompositionReal

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 4096
open Set Function
open scoped ContDiff Topology BigOperators Matrix.Norms.Elementwise

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P046RD02
open Geometry Geometry.GG26CanonicalFibre Geometry.GG26 Geometry.GG17
open KnotHolonomy.FullContracts20261013.ASDGeometry
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry PositiveWeightSupply
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open Geometry.GG21AdjointConjugation Geometry.GG21PhysicalCoefficient
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261125.P003
open P038Geometry P037OriginalFlat P046.ExteriorSymbol
open P046.BoundaryExteriorCoordinates
open KnotHolonomy.ContractRevision20261020.NativeAdjointModelIdentification

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (anchor : Circle)
  (side : Bool)
local notation "A" => BoundaryActualAtlas.atlas S hS side
local notation "g" => BoundaryActualMetric.metric S hS side
local notation "F0" => InitialFibre x d S hS hAb anchor

local notation "e₀" => EuclideanSpace.basisFun (Fin 3) ℝ
local notation "U" => fullNormalization x d S hS hAb anchor side
local notation "Vinv" => fullNormalizationInverse x d S hS hAb anchor side
local notation "D" => fixedExteriorCoefficient x d S hS side

/-- The literal exterior principal matrices in the metric physical frame. -/
def normalizedExteriorLeading (i : (A).Chart) (j : Fin 3) (z : (A).Model) :
    EuclideanSpace ℝ (Fin 24) →L[ℝ] EuclideanSpace ℝ (Fin 24) :=
  wedgeEuclidean (fun k => actualTangentBasis g i z k j)

def normalizedExteriorZero (i : (A).Chart) (z : (A).Model) :
    EuclideanSpace ℝ (Fin 24) →L[ℝ] EuclideanSpace ℝ (Fin 24) :=
  (U i z).comp (∑ j : Fin 3, (D j).comp (fderiv ℝ (Vinv i) z (e₀ j)))

/-- Exact original d, conjugated by the actual original density and metric
normalization. This is defined from P037 localExterior, not its conclusion. -/
def normalizedExterior (i : (A).Chart) (u : (A).Model → EuclideanSpace ℝ (Fin 24))
    (z : (A).Model) : EuclideanSpace ℝ (Fin 24) :=
  U i z (fixedExterior x d S hS hAb anchor side (fun y => Vinv i y (u y)) z)

theorem fullFrame_wedge (i : (A).Chart) (z : (A).Model) (j : Fin 3)
    (a : EuclideanSpace ℝ (Fin 24)) :
    fullFrame x d S hS hAb anchor side i z (D j a) =
      normalizedExteriorLeading x d S hS side i j z (fullFrame x d S hS hAb anchor side i z a) := by
  obtain ⟨form,rfl⟩ := (fixedCoordinates x d S hS hAb anchor side).surjective a
  have hF (t : ActualGraded x d S hS hAb anchor side) :
      fullFrame x d S hS hAb anchor side i z (fixedCoordinates x d S hS hAb anchor side t) =
        physicalCoordinates x d S hS hAb anchor side i z t := by
    change physicalCoordinates x d S hS hAb anchor side i z
      ((fixedCoordinates x d S hS hAb anchor side).symm
        (fixedCoordinates x d S hS hAb anchor side t)) = _
    rw [LinearEquiv.symm_apply_apply]
  have hW := fixedCoordinates_wedge x d S hS hAb anchor side
    (fixedCovector x d S hS side j) form
  change fixedCoordinates x d S hS hAb anchor side
    (gradedWedge (fixedCovector x d S hS side j) form) =
      D j (fixedCoordinates x d S hS hAb anchor side form) at hW
  rw [← hW, hF, hF]
  simpa only [normalizedExteriorLeading, fixedCovector_apply] using physicalCoordinates_wedge x d S hS hAb anchor side
    i z (fixedCovector x d S hS side j) form

theorem fullNormalization_wedge (i : (A).Chart) (z : (A).Model) (j : Fin 3)
    (a : EuclideanSpace ℝ (Fin 24)) :
    U i z (D j a) = normalizedExteriorLeading x d S hS side i j z (U i z a) := by
  change P038.BoundaryPhysicalFrames.halfDensity S hS side i z •
    fullFrame x d S hS hAb anchor side i z (D j a) = _
  rw [fullFrame_wedge]
  exact (map_smul (normalizedExteriorLeading x d S hS side i j z) _ _).symm

theorem normalization_conjugate_wedge (i : (A).Chart) (z : (A).Model)
    (hz : z ∈ (A).domain i) (j : Fin 3) (a : EuclideanSpace ℝ (Fin 24)) :
    U i z (D j (Vinv i z a)) = normalizedExteriorLeading x d S hS side i j z a := by
  rw [fullNormalization_wedge, fullNormalization_inverse x d S hS hAb anchor side i z hz]

theorem normalizedExteriorLeading_smooth (i : (A).Chart) (j : Fin 3) :
    ContDiffOn ℝ ∞ (normalizedExteriorLeading x d S hS side i j) ((A).domain i) := by
  apply wedgeEuclideanCLM.contDiff.comp_contDiffOn
  apply contDiffOn_pi.mpr
  intro k
  exact (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) j).contDiff.comp_contDiffOn
    (boundaryTangentBasis_smooth x d S hS side i k)

theorem normalizedExteriorZero_smooth (i : (A).Chart) :
    ContDiffOn ℝ ∞ (normalizedExteriorZero x d S hS hAb anchor side i) ((A).domain i) := by
  apply (fullNormalization_smooth x d S hS hAb anchor side i).clm_comp
  apply ContDiffOn.sum
  intro j _
  apply contDiffOn_const.clm_comp
  exact ((fullNormalizationInverse_smooth x d S hS hAb anchor side i).fderiv_of_isOpen
    ((A).domain_open i) (by simp)).clm_apply contDiffOn_const

/-- The complete zero-order coefficient is derived from differentiating the
actual inverse normalization, retaining every density/frame derivative. -/
theorem normalizedExterior_coefficients (i : (A).Chart)
    (u : (A).Model → EuclideanSpace ℝ (Fin 24)) (z : (A).Model)
    (hz : z ∈ (A).domain i) (hu : DifferentiableAt ℝ u z) :
    normalizedExterior x d S hS hAb anchor side i u z =
      (∑ j : Fin 3, normalizedExteriorLeading x d S hS side i j z (fderiv ℝ u z (e₀ j))) +
        normalizedExteriorZero x d S hS hAb anchor side i z (u z) := by
  have hv := ((fullNormalizationInverse_smooth x d S hS hAb anchor side i).contDiffAt
    (((A).domain_open i).mem_nhds hz)).differentiableAt (by simp)
  have hd := fixedExterior_coefficients x d S hS hAb anchor side
    (fun y => Vinv i y (u y)) z (hv.clm_apply hu)
  have htr := I07FirstOrderTransport.differential_localization (U i)
    (fun j _ => D j) (fun _ => (0 : EuclideanSpace ℝ (Fin 24) →L[ℝ] EuclideanSpace ℝ (Fin 24)))
    (Vinv i) u z hv hu
  change U i z (fixedExterior x d S hS hAb anchor side (fun y => Vinv i y (u y)) z) = _
  have hfixed : fixedExterior x d S hS hAb anchor side (fun y => Vinv i y (u y)) z =
      I07FirstOrderTransport.differential (fun j _ => D j) (fun _ => 0)
        (fun y => Vinv i y (u y)) z := by
    rw [hd]
    simp only [I07FirstOrderTransport.differential, I07FirstOrderTransport.coordinateDerivative,
      zero_apply, add_zero, EuclideanSpace.basisFun_apply]
    rfl
  refine (congrArg (U i z) hfixed).trans (htr.trans ?_)
  unfold I07FirstOrderTransport.differential
  congr 1
  · apply Finset.sum_congr rfl
    intro j _
    change U i z (D j (Vinv i z (fderiv ℝ u z (EuclideanSpace.single j 1)))) = _
    simpa only [EuclideanSpace.basisFun_apply] using
      normalization_conjugate_wedge x d S hS hAb anchor side i z hz j
        (fderiv ℝ u z (e₀ j))
  · simp only [I07FirstOrderTransport.zeroOrder, normalizedExteriorZero,
      ContinuousLinearMap.zero_comp, zero_add, I07FirstOrderTransport.coordinateDerivative,
      EuclideanSpace.basisFun_apply]
    rfl

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P046RD02
