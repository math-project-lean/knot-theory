import P046CompositionBoundaryPhysical
import P046SymbolBounds

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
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
open P046.BoundaryExteriorCoordinates P046.SymbolFourier I07FourierCore
open KnotHolonomy.ContractRevision20261020.NativeAdjointModelIdentification

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (anchor : Circle)
  (side : Bool)
local notation "A" => BoundaryActualAtlas.atlas S hS side
local notation "g" => BoundaryActualMetric.metric S hS side
local notation "F0" => InitialFibre x d S hS hAb anchor

/-- Fourier covector with the original Euclidean chart pairing. -/
def boundaryFrequencyCovector (ξ : (A).Model) : (A).Model →L[ℝ] ℝ := innerSL ℝ ξ

theorem boundaryFrequencyCovector_basis (ξ : (A).Model) (j : Fin 3) :
    boundaryFrequencyCovector x d S hS side ξ (EuclideanSpace.basisFun (Fin 3) ℝ j) = ξ j :=
  EuclideanSpace.inner_basisFun_real (Fin 3) ξ j

theorem boundaryFrequencyCovector_ne_zero (ξ : (A).Model) (hξ : ξ ≠ 0) :
    boundaryFrequencyCovector x d S hS side ξ ≠ 0 := by
  intro h
  apply hξ
  ext j
  change ξ j = 0
  have he := congrArg (fun L : (A).Model →L[ℝ] ℝ => L (EuclideanSpace.basisFun (Fin 3) ℝ j)) h
  simpa only [boundaryFrequencyCovector_basis, zero_apply] using he

def boundaryRealSymbol (i : (A).Chart) (z ξ : (A).Model) :
    EuclideanSpace ℝ (Fin 24) →L[ℝ] EuclideanSpace ℝ (Fin 24) :=
  cliffordEuclidean (fun k => boundaryFrequencyCovector x d S hS side ξ
    (actualTangentBasis g i z k))

def boundaryRealLeading (i : (A).Chart) (j : Fin 3) (z : (A).Model) :
    Matrix (Fin 24) (Fin 24) ℝ :=
  clmMatrix (cliffordEuclidean (fun k => actualTangentBasis g i z k j))

def boundaryComplexLeading (i : (A).Chart) : Fin 3 → (A).Model → Mat 24 :=
  complexifyCoefficients (boundaryRealLeading x d S hS side i)

theorem boundaryTangentBasis_smooth (i : (A).Chart) (k : Fin 3) :
    ContDiffOn ℝ ∞ (fun z => actualTangentBasis g i z k) ((A).domain i) := by
  have h := coframeField_inverse_smooth ((A).domain i) ((g).tensor i)
    ((g).symmetric i) ((g).positive i) (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    ((g).smooth i)
  exact h.clm_apply contDiffOn_const

theorem boundaryRealLeading_smooth (i : (A).Chart) (j : Fin 3) :
    ContDiffOn ℝ ∞ (boundaryRealLeading x d S hS side i j) ((A).domain i) := by
  apply clmMatrixCLM.contDiff.comp_contDiffOn
  apply cliffordEuclideanCLM.contDiff.comp_contDiffOn
  apply contDiffOn_pi.mpr
  intro k
  exact (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) j).contDiff.comp_contDiffOn
    (boundaryTangentBasis_smooth x d S hS side i k)

theorem boundaryComplexLeading_smooth (i : (A).Chart) (j : Fin 3) :
    ContDiffOn ℝ ∞ (boundaryComplexLeading x d S hS side i j) ((A).domain i) :=
  complexifyCLM.contDiff.comp_contDiffOn (boundaryRealLeading_smooth x d S hS side i j)

theorem boundaryRealLeading_symbol (i : (A).Chart) (z ξ : (A).Model) :
    (∑ j, ξ j • boundaryRealLeading x d S hS side i j z) =
      clmMatrix (boundaryRealSymbol x d S hS side i z ξ) := by
  let b : Module.Basis (Fin 3) ℝ (A).Model := actualTangentBasis g i z
  have he : (fun k : Fin 3 => boundaryFrequencyCovector x d S hS side ξ (b k)) =
      ∑ j, ξ j • (fun k : Fin 3 => b k j) := by
    funext k
    change inner ℝ ξ (b k) = (∑ j, ξ j • (fun k : Fin 3 => b k j)) k
    simp [PiLp.inner_apply, Real.inner_apply, Finset.sum_apply, mul_comm]
  change (∑ j, ξ j • clmMatrixCLM (cliffordEuclideanCLM (fun k : Fin 3 => b k j))) =
    clmMatrixCLM (cliffordEuclideanCLM
      (fun k : Fin 3 => boundaryFrequencyCovector x d S hS side ξ (b k)))
  rw [he]
  simp only [map_sum, map_smul]

theorem boundary_p1dag_readback (i : (A).Chart) (z ξ : (A).Model) :
    p1dag (boundaryComplexLeading x d S hS side i) z ξ =
      fourierFactor • complexifyMatrix (clmMatrix (boundaryRealSymbol x d S hS side i z ξ)) := by
  rw [← boundaryRealLeading_symbol x d S hS side i z ξ]
  change fourierFactor • (∑ j, (ξ j : ℂ) • complexifyMatrix
    (boundaryRealLeading x d S hS side i j z)) = _
  congr 1
  change _ = complexifyCLM (∑ j, ξ j • boundaryRealLeading x d S hS side i j z)
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  exact (complexify_real_smul (ξ j) _).symm

theorem boundaryRealSymbol_square (i : (A).Chart) (z ξ : (A).Model)
    (a : EuclideanSpace ℝ (Fin 24)) :
    boundaryRealSymbol x d S hS side i z ξ (boundaryRealSymbol x d S hS side i z ξ a) =
      -covectorSquare x d S hS side i z (boundaryFrequencyCovector x d S hS side ξ) • a :=
  cliffordEuclidean_square _ a

/-- The principal matrices act on the literal all-degree physical tensors. -/
theorem boundaryRealSymbol_physical (i : (A).Chart) (z ξ : (A).Model)
    (form : ActualGraded x d S hS hAb anchor side) :
    boundaryRealSymbol x d S hS side i z ξ
      (physicalCoordinates x d S hS hAb anchor side i z form) =
      physicalCoordinates x d S hS hAb anchor side i z
        (actualSymbol x d S hS hAb anchor side i z
          (boundaryFrequencyCovector x d S hS side ξ) form) :=
  (physicalCoordinates_symbol x d S hS hAb anchor side i z
    (boundaryFrequencyCovector x d S hS side ξ) form).symm

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P046RD02
