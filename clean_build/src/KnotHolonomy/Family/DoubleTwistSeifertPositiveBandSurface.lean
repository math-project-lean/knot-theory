import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import KnotHolonomy.Geometry.PositiveSurfaceSphereBridge
import KnotHolonomy.Family.DoubleTwistSeifertPositivePortMotion
import TauCeti.Geometry.Manifold.SmoothEmbedding.Diffeomorph
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Geometry.Manifold.VectorBundle.Tangent

/-! The literal Bowl/two-positive-band carrier. This is the full Stage3 producer
under development. Its family inputs are m/hm only; no desired geometric
certificate is an input. Topology, native atlas, whole boundary and framing
are proved progressively in this one module. No genus/Seifert matrix is asserted. -/
noncomputable section
open Set Function Filter Topology Manifold
open scoped Manifold ContDiff InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 200000
namespace KnotHolonomy.Family.DoubleTwistSeifertPositiveBandSurface
open SmoothTwistBox DoubleTwistLayout DoubleTwistCurve DoubleTwistCrossingIndex
open DoubleTwistSeifertCarrierEndTrimming DoubleTwistSeifertBandLocalGeometry
open DoubleTwistSeifertPositiveBandPreparation DoubleTwistSeifertPermutation
open KnotHolonomy.Geometry OrientedCrossingSmoothing KnotHolonomy.Unknotting KnotHolonomy.Unknotting.DiagramEquivalence

abbrev Space := Fin 3 → ℝ
abbrev E2 := EuclideanSpace ℝ (Fin 2)
abbrev E3 := EuclideanSpace ℝ (Fin 3)
abbrev Pair := ℝ × ℝ
abbrev NativeHalfSpace := EuclideanHalfSpace 2

def preBand (m : ℕ) (hm : 0<m) (p : Fin 2) (x : E2) : Space :=
  familyRibbon m hm p (positiveHeight m hm) x

def finalBand (m : ℕ) (hm : 0<m) (p : Fin 2) (x : E2) : Space :=
  DoubleTwistSeifertPositivePortMotion.positivePortMap m hm (1,preBand m hm p x)

def bandImage (m : ℕ) (hm : 0<m) (p : Fin 2) : Set Space :=
  finalBand m hm p ''trimmedBandSource m hm

def positiveCarrierSet (m : ℕ) (hm : 0<m) : Set Space :=
  DoubleTwistSeifertNegativeBowl.negativeBowlSet m hm ∪ ⋃p : Fin 2,bandImage m hm p

abbrev PositiveCarrier (m : ℕ) (hm : 0<m) := ↥(positiveCarrierSet m hm)

def attachingAxis (m : ℕ) (hm : 0<m) (a : Fin 4) : Set Space :=
  DoubleTwistSeifertGlobalPortSources.portGraph m hm a ''Icc (-endRadius m hm a) (endRadius m hm a)

def attachingAxes (m : ℕ) (hm : 0<m) : Set Space := ⋃a : Fin 4,attachingAxis m hm a

def finalBoundary (m : ℕ) (hm : 0<m) (z : Circle) : Space :=
  DoubleTwistSeifertPositivePortMotion.stagedCurve m hm (1,z)

theorem preBand_contDiff (m : ℕ) (hm : 0<m) (p : Fin 2) : ContDiff ℝ ∞ (preBand m hm p) :=
  familyRibbon_smooth m hm p _ (positiveHeight_smooth m hm)

theorem preBand_isSmoothEmbedding (m : ℕ) (hm : 0<m) (p : Fin 2) :
  IsSmoothEmbedding 𝓘(ℝ,E2) 𝓘(ℝ,Space) ∞ (preBand m hm p) :=
  familyRibbon_isSmoothEmbedding m hm p _ (positiveHeight_smooth m hm)

theorem finalBand_contDiff (m : ℕ) (hm : 0<m) (p : Fin 2) : ContDiff ℝ ∞ (finalBand m hm p) :=
  ((DoubleTwistSeifertPositivePortMotion.positivePort_joint_smooth m hm).comp
    (contDiff_const.prodMk (preBand_contDiff m hm p)))

theorem finalBand_isSmoothEmbedding (m : ℕ) (hm : 0<m) (p : Fin 2) :
  IsSmoothEmbedding 𝓘(ℝ,E2) 𝓘(ℝ,Space) ∞ (finalBand m hm p) :=
  TauCeti.isSmoothEmbedding_diffeomorph_comp (preBand_isSmoothEmbedding m hm p)
    (DoubleTwistSeifertPositivePortMotion.positivePortSlice m hm 1)

theorem preBand_injective (m : ℕ) (hm : 0<m) (p : Fin 2) : Injective (preBand m hm p) :=
  (preBand_isSmoothEmbedding m hm p).isEmbedding.injective

theorem finalBand_injective (m : ℕ) (hm : 0<m) (p : Fin 2) : Injective (finalBand m hm p) :=
  (finalBand_isSmoothEmbedding m hm p).isEmbedding.injective

theorem bandImages_pairwise_disjoint (m : ℕ) (hm : 0<m) :
  Pairwise (fun p q : Fin 2=>Disjoint (bandImage m hm p) (bandImage m hm q)) := by
  intro p q hpq
  apply Set.disjoint_left.mpr
  intro w hw hv
  obtain ⟨x,hx,hxw⟩:=hw
  obtain ⟨y,hy,hyw⟩:=hv
  have he : finalBand m hm p x=finalBand m hm q y:=hxw.trans hyw.symm
  have hb : preBand m hm p x=preBand m hm q y :=
    (DoubleTwistSeifertPositivePortMotion.positivePortSlice m hm 1).injective he
  have h0:=congrArg (fun v : Space=>v 0) hb
  change familyRibbon m hm p (positiveHeight m hm) x 0=
    familyRibbon m hm q (positiveHeight m hm) y 0 at h0
  rw [familyRibbon_coordinate_zero,familyRibbon_coordinate_zero] at h0
  exact hpq (DoubleTwistSeifertPositivePortMotion.physicalBox_unique_on_strip m p q (x 0) (y 0)
    (trimmedBandSource_subset_boxBand m hm hx).1 (trimmedBandSource_subset_boxBand m hm hy).1 h0)

theorem bandImage_isCompact (m : ℕ) (hm : 0<m) (p : Fin 2) : IsCompact (bandImage m hm p) :=
  (trimmedBandSource_isCompact m hm).image (finalBand_contDiff m hm p).continuous

theorem positiveCarrierSet_isCompact (m : ℕ) (hm : 0<m) : IsCompact (positiveCarrierSet m hm) :=
  (DoubleTwistSeifertNegativeBowl.negativeBowlSet_isCompact m hm).union
    (isCompact_iUnion (fun p : Fin 2=>bandImage_isCompact m hm p))

theorem positiveCarrier_compactSpace (m : ℕ) (hm : 0<m) :
  CompactSpace (PositiveCarrier m hm) := isCompact_iff_compactSpace.mp (positiveCarrierSet_isCompact m hm)

theorem finalBand_nonnegative (m : ℕ) (hm : 0<m) (p : Fin 2) (x : E2)
  (hx : x∈trimmedBandSource m hm) : 0≤finalBand m hm p x 2 := by
  exact DoubleTwistSeifertPositivePortMotion.independent_positiveRibbon_nonneg m hm (fun _=>1) p x hx

def worldGraph (m : ℕ) (hm : 0<m) (a : Fin 4) (q : Pair) : Space :=
  DoubleTwistSeifertNegativeBowl.portFoldAmbient m hm a (q.1,-q.2)

def graphInverse (m : ℕ) (hm : 0<m) (a : Fin 4) (w : Space) : Pair :=
  (w 1-DoubleTwistSeifertGlobalPortSources.portY m hm a,w 2)

theorem worldGraph_contDiff (m : ℕ) (hm : 0<m) (a : Fin 4) : ContDiff ℝ ∞ (worldGraph m hm a) :=
  (DoubleTwistSeifertNegativeBowl.portFoldAmbient_smooth m hm a).comp
    (contDiff_fst.prodMk contDiff_snd.neg)

theorem graphInverse_contDiff (m : ℕ) (hm : 0<m) (a : Fin 4) : ContDiff ℝ ∞ (graphInverse m hm a) :=
  ((ContinuousLinearMap.proj (1 : Fin 3) : Space→L[ℝ]ℝ).contDiff.sub contDiff_const).prodMk
    (ContinuousLinearMap.proj (2 : Fin 3) : Space→L[ℝ]ℝ).contDiff

@[simp] theorem graphInverse_worldGraph (m : ℕ) (hm : 0<m) (a : Fin 4) (q : Pair) :
  graphInverse m hm a (worldGraph m hm a q)=q := by
  apply Prod.ext <;> simp [graphInverse,worldGraph,DoubleTwistSeifertNegativeBowl.portFoldAmbient,
    DoubleTwistSeifertGlobalPortSources.frame]

theorem worldGraph_injective (m : ℕ) (hm : 0<m) (a : Fin 4) : Injective (worldGraph m hm a) :=
  Function.LeftInverse.injective (graphInverse_worldGraph m hm a)

theorem worldGraph_fderiv_injective (m : ℕ) (hm : 0<m) (a : Fin 4) (q : Pair) :
  Injective (fderiv ℝ (worldGraph m hm a) q) := by
  have hf:=(worldGraph_contDiff m hm a).differentiable (by simp) q
  have hi:=(graphInverse_contDiff m hm a).differentiable (by simp) (worldGraph m hm a q)
  have hD:=hi.hasFDerivAt.comp q hf.hasFDerivAt
  have he : (fun v : Pair=>v)=ᶠ[𝓝 q] graphInverse m hm a ∘worldGraph m hm a :=
    Filter.Eventually.of_forall (fun v=>(graphInverse_worldGraph m hm a v).symm)
  have hL:=(hD.congr_of_eventuallyEq he).unique (hasFDerivAt_id q)
  intro v w hvw
  have hv:=congrArg (fun L : Pair→L[ℝ]Pair=>L v) hL
  have hw:=congrArg (fun L : Pair→L[ℝ]Pair=>L w) hL
  change fderiv ℝ (graphInverse m hm a) (worldGraph m hm a q) (fderiv ℝ (worldGraph m hm a) q v)=v at hv
  change fderiv ℝ (graphInverse m hm a) (worldGraph m hm a q) (fderiv ℝ (worldGraph m hm a) q w)=w at hw
  rw [hvw] at hv
  exact hv.symm.trans hw

theorem finalBand_full_signed_cap (m : ℕ) (hm : 0<m) (a : Fin 4) (y z : ℝ)
  (hy : |y|≤3*endRadius m hm a/2)
  (hz : |z|≤DoubleTwistSeifertPositivePortMotion.commonFoldWidth m hm) :
  finalBand m hm (endBox m hm a) (endCoordinates m hm a (y,-z))=worldGraph m hm a (y,z) := by
  exact DoubleTwistSeifertPositivePortMotion.independent_final_actualRibbon_cap m hm a y (-z) hy
    (by simpa only [abs_neg] using hz)

def dot3 (v w : Space) : ℝ := ∑i : Fin 3,v i*w i

def cross3 (v w : Space) : Space :=
  ![v 1*w 2-v 2*w 1,v 2*w 0-v 0*w 2,v 0*w 1-v 1*w 0]

def normalized3 (v : Space) : Space := (Real.sqrt (dot3 v v))⁻¹ •v

def bandOrientationSign (p : Fin 2) : ℝ := -strandSign p

theorem bandOrientationSign_endBox (m : ℕ) (hm : 0<m) (a : Fin 4) :
  bandOrientationSign (endBox m hm a)=DoubleTwistSeifertOuterPlanarCarrier.insideSign a := by
  change -strandSign ((DoubleTwistSeifertGlobalPortSources.portDart m hm a).1.1)=_
  rw [DoubleTwistSeifertGlobalPortSeparation.portDart_eq_vector]
  fin_cases a <;> norm_num [strandSign,DoubleTwistSeifertOuterPlanarCarrier.insideSign]

def pairRawLinear : Pair≃ₗ[ℝ](Fin 2→ℝ) where
  toFun q:=![q.1,q.2]
  invFun v:=(v 0,v 1)
  left_inv q:=rfl
  right_inv v:=by ext i;fin_cases i <;>rfl
  map_add' q v:=by ext i;fin_cases i <;>rfl
  map_smul' c q:=by ext i;fin_cases i <;>rfl

def pairEuclidean : Pair≃L[ℝ]E2 :=
  pairRawLinear.toContinuousLinearEquiv.trans (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2=>ℝ)).symm

def spaceEuclidean : Space≃L[ℝ]E3 :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3=>ℝ)).symm

@[simp] theorem pairEuclidean_apply (q : Pair) : pairEuclidean q=WithLp.toLp 2 ![q.1,q.2] := rfl
@[simp] theorem pairEuclidean_symm_apply (x : E2) : pairEuclidean.symm x=(x 0,x 1) := rfl
@[simp] theorem spaceEuclidean_apply (w : Space) : spaceEuclidean w=WithLp.toLp 2 w := rfl

def reflectSecondLinear : Pair≃ₗ[ℝ]Pair where
  toFun q:=(q.1,-q.2)
  invFun q:=(q.1,-q.2)
  left_inv q:=by apply Prod.ext <;>simp
  right_inv q:=by apply Prod.ext <;>simp
  map_add' q v:=by
    apply Prod.ext
    · rfl
    · change -(q.2+v.2)=-q.2+-v.2
      ring
  map_smul' c q:=by apply Prod.ext <;>simp

def reflectSecond : Pair≃L[ℝ]Pair := reflectSecondLinear.toContinuousLinearEquiv
@[simp] theorem reflectSecond_apply (q : Pair) : reflectSecond q=(q.1,-q.2) := rfl

def endpointF (m : ℕ) (hm : 0<m) (a : Fin 4) (eta : Fin 2) (q : Pair) : ℝ :=
  endFreeBoundaryFunction m hm a eta (reflectSecond q)

def endpointAnchor (m : ℕ) (hm : 0<m) (a : Fin 4) (eta : Fin 2) : Pair :=
  endTransitionAnchor m hm a eta

theorem endpointF_contDiff (m : ℕ) (hm : 0<m) (a : Fin 4) (eta : Fin 2) :
  ContDiff ℝ ∞ (endpointF m hm a eta) :=
  (endFreeBoundaryFunction_smooth m hm a eta).comp reflectSecond.contDiff

theorem endpointF_z_negative (m : ℕ) (hm : 0<m) (a : Fin 4) (eta : Fin 2) (q : Pair)
  (hq : (q.1,-q.2)∈closedEndRectangle m hm a) :
  fderiv ℝ (endpointF m hm a eta) q (0,1)<0 := by
  have hf:=(endFreeBoundaryFunction_smooth m hm a eta).differentiable (by simp) (reflectSecond q)
  have hD : fderiv ℝ (endpointF m hm a eta) q=
      (fderiv ℝ (endFreeBoundaryFunction m hm a eta) (reflectSecond q)).comp reflectSecond.toContinuousLinearMap :=
    by
      have hEqF : endpointF m hm a eta=endFreeBoundaryFunction m hm a eta ∘reflectSecond:=rfl
      rw [hEqF]
      exact (hf.hasFDerivAt.comp q reflectSecond.hasFDerivAt).fderiv
  rw [hD]
  change fderiv ℝ (endFreeBoundaryFunction m hm a eta) (q.1,-q.2) (0,-1)<0
  have he : ((0,-1) : Pair)=-((0,1) : Pair):=by apply Prod.ext <;>simp
  rw [he,map_neg]
  exact neg_neg_of_pos (endFreeBoundaryFunction_radial_fderiv_pos m hm a eta (q.1,-q.2) hq)


theorem fullCap_mem_portNeighborhood (m : ℕ) (hm : 0<m) (a : Fin 4) (y : ℝ)
  (hy : y∈Icc (-3*endRadius m hm a/2) (3*endRadius m hm a/2)) :
  y∈DoubleTwistSeifertGlobalPortSources.portNeighborhood m hm a := by
  apply DoubleTwistSeifertGlobalPortSources.portInterval_subset_neighborhood
  change -(3*endRadius m hm a/2)≤y ∧ y≤3*endRadius m hm a/2
  constructor <;>linarith [hy.1,hy.2]

theorem portGraph_fold_axis (m : ℕ) (hm : 0<m) (a : Fin 4) (y : ℝ) :
  DoubleTwistSeifertGlobalPortSources.portGraph m hm a y=
    DoubleTwistSeifertNegativeBowl.portFoldAmbient m hm a (y,0) := by
  ext i;fin_cases i <;>simp [DoubleTwistSeifertGlobalPortSources.portGraph,
    DoubleTwistSeifertNegativeBowl.portFoldAmbient,DoubleTwistSeifertGlobalPortSources.frame]

theorem bowlBoundaryCircle_port_axis (m : ℕ) (hm : 0<m) (a : Fin 4) (y : ℝ)
  (hy : y∈Icc (-3*endRadius m hm a/2) (3*endRadius m hm a/2)) :
  (DoubleTwistSeifertNegativeBowl.bowlBoundaryCircle m hm
    (DoubleTwistSeifertGlobalPortSources.portSource m hm a y) : Space)=
    DoubleTwistSeifertNegativeBowl.portFoldAmbient m hm a (y,0) := by
  rw [DoubleTwistSeifertNegativeBowl.bowlBoundaryCircle_ambient]
  change DoubleTwistSeifertGlobalBridgeCut.spatialCurve m hm
    (DoubleTwistSeifertGlobalPortSources.portSource m hm a y)=_
  rw [DoubleTwistSeifertGlobalPortSources.portSource_eq m hm a y (fullCap_mem_portNeighborhood m hm a y hy)]
  exact portGraph_fold_axis m hm a y

theorem port3_direction (m : ℕ) (hm : 0<m) :
  DoubleTwistSeifertGlobalPortSources.portDirection m hm (3:Fin 4)=2*Real.pi := by
  unfold DoubleTwistSeifertGlobalPortSources.portDirection
  rw [DoubleTwistSeifertGlobalPortSeparation.portDart_eq_vector]
  have hpar : (2*m-1)%2=1:=by omega
  norm_num [OrientedCrossingSmoothing.capSourceDirection,lastHalf,hpar]

theorem port3_angularSpeed_pos (m : ℕ) (hm : 0<m) (y : ℝ) :
  0<DoubleTwistSeifertGlobalPortSources.angularSpeed m hm (3:Fin 4) y := by
  have h:=DoubleTwistSeifertGlobalPortSources.portDirection_mul_angularSpeed_pos m hm (3:Fin 4) y
  rw [port3_direction m hm] at h
  nlinarith [Real.pi_pos]

theorem portSource_angularTangent (m : ℕ) (hm : 0<m) (a : Fin 4) (y : ℝ)
  (hy : y∈Icc (-3*endRadius m hm a/2) (3*endRadius m hm a/2)) :
  DoubleTwistSeifertGlobalPortSources.angularSpeed m hm a y •
    DoubleTwistSeifertNegativeBowl.bowlBoundaryAngularTangent m hm
      (DoubleTwistSeifertGlobalPortSources.portSource m hm a y)=
    ![deriv (endClock m hm a) y,1,0] := by
  let z:=DoubleTwistSeifertGlobalPortSources.portSource m hm a y
  let A : ℝ→ℝ:=fun t=>DoubleTwistSeifertGlobalPortSources.portAngle m hm a t-
    DoubleTwistSeifertGlobalPortSources.portAngle m hm a y
  have hA : HasDerivAt A (DoubleTwistSeifertGlobalPortSources.angularSpeed m hm a y) y :=
    (DoubleTwistSeifertGlobalPortSources.portAngle_hasDerivAt m hm a y).sub_const _
  have hT : HasDerivAt (DoubleTwistSeifertNegativeBowl.bowlAngularCurve m hm z)
    (DoubleTwistSeifertNegativeBowl.bowlBoundaryAngularTangent m hm z) (A y) := by
    simpa only [A,sub_self] using DoubleTwistSeifertNegativeBowl.bowlAngularCurve_hasDerivAt m hm z
  have hD:=hT.scomp y hA
  have hU:=DoubleTwistSeifertGlobalPortSources.portNeighborhood_isOpen m hm a
    |>.mem_nhds (fullCap_mem_portNeighborhood m hm a y hy)
  have he : DoubleTwistSeifertGlobalPortSources.portGraph m hm a=ᶠ[𝓝 y]
    DoubleTwistSeifertNegativeBowl.bowlAngularCurve m hm z ∘A := by
    filter_upwards [hU] with t ht
    change DoubleTwistSeifertGlobalPortSources.portGraph m hm a t=
      (DoubleTwistSeifertNegativeBowl.bowlBoundaryCircle m hm (z*Circle.exp (A t)) : Space)
    rw [DoubleTwistSeifertNegativeBowl.bowlBoundaryCircle_ambient]
    change DoubleTwistSeifertGlobalPortSources.portGraph m hm a t=
      DoubleTwistSeifertGlobalBridgeCut.spatialCurve m hm (z*Circle.exp (A t))
    have hexp : z*Circle.exp (A t)=DoubleTwistSeifertGlobalPortSources.portSource m hm a t := by
      dsimp [z,A,DoubleTwistSeifertGlobalPortSources.portSource]
      rw [←Circle.exp_add]
      congr 1;ring
    rw [hexp]
    exact (DoubleTwistSeifertGlobalPortSources.portSource_eq m hm a t ht).symm
  have hG : HasDerivAt (DoubleTwistSeifertGlobalPortSources.portGraph m hm a)
    ![deriv (endClock m hm a) y,1,0] y := by
    have heG : DoubleTwistSeifertGlobalPortSources.portGraph m hm a=
      (fun t : ℝ=>DoubleTwistSeifertNegativeBowl.portFoldAmbient m hm a (t,0)) :=
      funext (portGraph_fold_axis m hm a)
    rw [heG]
    exact DoubleTwistSeifertNegativeBowl.portFold_y_hasDerivAt m hm a y 0
  exact (hD.congr_of_eventuallyEq he).unique hG

theorem port3_boundaryDet (m : ℕ) (hm : 0<m) (y : ℝ)
  (hy : y∈Icc (-3*endRadius m hm (3:Fin 4)/2) (3*endRadius m hm (3:Fin 4)/2)) :
  DoubleTwistSeifertGlobalPortSources.angularSpeed m hm (3:Fin 4) y *
    DoubleTwistSeifertNegativeBowl.bowlBoundaryOrientationDet m hm
      (DoubleTwistSeifertGlobalPortSources.portSource m hm (3:Fin 4) y)=
    1+(deriv (endClock m hm (3:Fin 4)) y)^2 := by
  let A:=DoubleTwistSeifertGlobalPortSources.angularSpeed m hm (3:Fin 4) y
  let T:=DoubleTwistSeifertNegativeBowl.bowlBoundaryAngularTangent m hm
    (DoubleTwistSeifertGlobalPortSources.portSource m hm (3:Fin 4) y)
  let d:=deriv (endClock m hm (3:Fin 4)) y
  have hT:=portSource_angularTangent m hm (3:Fin 4) y hy
  have h0:=congrArg (fun v : Space=>v 0) hT
  have h1:=congrArg (fun v : Space=>v 1) hT
  change A*T 0=d at h0
  change A*T 1=1 at h1
  have hN : DoubleTwistSeifertNegativeBowl.bowlNormalAmbient m hm
      (DoubleTwistSeifertNegativeBowl.portFoldAmbient m hm (3:Fin 4) (y,0))= ![-1,d,0] := by
    simpa [DoubleTwistSeifertOuterPlanarCarrier.insideSign,attachingSides,strandSign,d] using
      DoubleTwistSeifertNegativeBowl.bowlNormalAmbient_port_axis m hm (3:Fin 4) y hy
  rw [DoubleTwistSeifertNegativeBowl.bowlBoundaryOrientationDet_formula,
    bowlBoundaryCircle_port_axis m hm (3:Fin 4) y hy,hN]
  change A*(d*T 0-(-1)*T 1)=1+d^2
  calc A*(d*T 0-(-1)*T 1)=d*(A*T 0)+A*T 1:=by ring
       _ = 1+d^2:=by rw [h0,h1];ring

theorem bowlGeneratedOrientationSign_eq_one (m : ℕ) (hm : 0<m) :
  DoubleTwistSeifertNegativeBowl.bowlGeneratedOrientationSign m hm=1 := by
  have hy : (0:ℝ)∈Icc (-3*endRadius m hm (3:Fin 4)/2) (3*endRadius m hm (3:Fin 4)/2) :=
    ⟨by linarith [endRadius_pos m hm (3:Fin 4)],by linarith [endRadius_pos m hm (3:Fin 4)]⟩
  have hEq:=port3_boundaryDet m hm 0 hy
  have hA:=port3_angularSpeed_pos m hm 0
  have hD : 0<DoubleTwistSeifertNegativeBowl.bowlBoundaryOrientationDet m hm
    (DoubleTwistSeifertGlobalPortSources.portSource m hm (3:Fin 4) 0) := by
    nlinarith [sq_nonneg (deriv (endClock m hm (3:Fin 4)) 0)]
  rcases DoubleTwistSeifertNegativeBowl.bowlGeneratedOrientationSign_unit m hm with h|h
  · exact h
  · have hp:=DoubleTwistSeifertNegativeBowl.bowlGeneratedOrientation_positive_boundary m hm
      (DoubleTwistSeifertGlobalPortSources.portSource m hm (3:Fin 4) 0)
    rw [h] at hp
    nlinarith

theorem band_bowl_height_zero (m : ℕ) (hm : 0<m) (p : Fin 2) (w : Space)
  (hb : w∈bandImage m hm p) (hd : w∈DoubleTwistSeifertNegativeBowl.negativeBowlSet m hm) : w 2=0 := by
  obtain ⟨x,hx,hxw⟩:=hb
  have hn:=finalBand_nonnegative m hm p x hx
  rw [hxw] at hn
  exact le_antisymm hd.1 hn

theorem band_bowl_intersection_subset_outer (m : ℕ) (hm : 0<m) (p : Fin 2) :
  bandImage m hm p ∩DoubleTwistSeifertNegativeBowl.negativeBowlSet m hm ⊆
    range (DoubleTwistSeifertGlobalBridgeCut.spatialCurve m hm) := by
  intro w hw
  let b : DoubleTwistSeifertNegativeBowl.Bowl m hm:=⟨w,hw.2⟩
  have hz : (b : Space) 2=0:=band_bowl_height_zero m hm p w hw.1 hw.2
  have hr : b∈range (DoubleTwistSeifertNegativeBowl.bowlBoundaryCircle m hm) := by
    rw [←DoubleTwistSeifertNegativeBowl.bowl_height_zero_eq_circle m hm]
    exact hz
  obtain ⟨z,hz⟩:=hr
  refine ⟨z,?_⟩
  have he:=congrArg (fun v : DoubleTwistSeifertNegativeBowl.Bowl m hm=>(v : Space)) hz
  rw [DoubleTwistSeifertNegativeBowl.bowlBoundaryCircle_ambient] at he
  exact he

theorem finalBand_outer_iff_preBand_outer (m : ℕ) (hm : 0<m) (p : Fin 2) (x : E2) :
  finalBand m hm p x∈range (DoubleTwistSeifertGlobalBridgeCut.spatialCurve m hm) ↔
    preBand m hm p x∈range (DoubleTwistSeifertGlobalBridgeCut.spatialCurve m hm) := by
  let e:=DoubleTwistSeifertPositivePortMotion.positivePortSlice m hm 1
  have hfix (z : Circle) : e (DoubleTwistSeifertGlobalBridgeCut.spatialCurve m hm z)=
    DoubleTwistSeifertGlobalBridgeCut.spatialCurve m hm z :=
    DoubleTwistSeifertPositivePortMotion.independent_whole_outer_fixed m hm (fun _=>1) z
  constructor
  · rintro ⟨z,hz⟩
    exact ⟨z,e.injective ((hfix z).trans hz)⟩
  · rintro ⟨z,hz⟩
    refine ⟨z,?_⟩
    change DoubleTwistSeifertGlobalBridgeCut.spatialCurve m hm z=e (preBand m hm p x)
    rw [←hz]
    exact (hfix z).symm

theorem trimmed_clock_quarter_bounds (m : ℕ) (hm : 0<m) (x : E2)
  (hx : x∈trimmedBandSource m hm) : (1:ℝ)/4<x 0 ∧ x 0<2*(m:ℝ)-1/4 := by
  have hs:=hx.1.1.2
  exact ⟨lt_of_lt_of_le (coarseLower_quarter m hm) hs.1,
    lt_of_le_of_lt hs.2 (coarseUpper_quarter m hm)⟩

theorem physicalY_abs_le_one (m : ℕ) (hm : 0<m) (x : E2)
  (hx : x∈trimmedBandSource m hm) : |physicalY m x|≤1 := by
  have hu:|x 1|≤1:=(trimmedBandSource_subset_boxBand m hm hx).2
  rw [physicalY,abs_mul]
  calc |x 1| * |cosineCoordinate m (x 0)|≤1 * |cosineCoordinate m (x 0)|:=
         mul_le_mul_of_nonneg_right hu (abs_nonneg _)
       _ ≤1:=by simpa only [one_mul,OrientedCrossingSmoothing.cosineCoordinate] using
         Real.abs_cos_le_one (fullPhase m (x 0))

theorem preBand_projection_eq (m : ℕ) (hm : 0<m) (p : Fin 2) (x : E2) :
  PlanarLift.projection (preBand m hm p x)=
    DoubleTwistSeifertOuterPlanarCarrier.physicalSheetPoint m p (x 0) (physicalY m x) := by
  ext i;fin_cases i
  · change familyRibbon m hm p (positiveHeight m hm) x 0=physicalTranslation m p 0+x 0
    exact familyRibbon_coordinate_zero m hm p (positiveHeight m hm) x
  · change familyRibbon m hm p (positiveHeight m hm) x 1=physicalTranslation m p 1+physicalY m x
    rw [familyRibbon_coordinate_one]
    rfl

theorem preBand_projection_corner_fixed (m : ℕ) (hm : 0<m) (p : Fin 2) (x : E2)
  (hx : x∈trimmedBandSource m hm) :
  DoubleTwistSeifertOuterPlanarCarrier.cornerComposition m (PlanarLift.projection (preBand m hm p x))=
    PlanarLift.projection (preBand m hm p x) := by
  apply DoubleTwistSeifertOuterPlanarCarrier.cornerComposition_fixed_twistSlabs
  rw [preBand_projection_eq]
  have hs:=trimmed_clock_quarter_bounds m hm x hx
  have hw : width m=2*(m:ℝ)+2:=rfl
  fin_cases p
  · left
    change (1:ℝ)+x 0∈Icc 0 (width m)
    constructor <;>linarith [hs.1,hs.2]
  · right
    change width m+5+x 0∈Icc (width m+4) (2*width m+4)
    constructor <;>linarith [hs.1,hs.2]

theorem preBand_outer_projection_unroundedBoundary (m : ℕ) (hm : 0<m) (p : Fin 2) (x : E2)
  (hx : x∈trimmedBandSource m hm)
  (ho : preBand m hm p x∈range (DoubleTwistSeifertGlobalBridgeCut.spatialCurve m hm)) :
  PlanarLift.projection (preBand m hm p x)∈DoubleTwistSeifertOuterPlanarCarrier.unroundedBoundary m hm := by
  have hf : PlanarLift.projection (preBand m hm p x)∈
    frontier (DoubleTwistSeifertOuterPlanarCarrier.outerPlanarCarrier m hm) := by
    obtain ⟨z,hz⟩:=ho
    rw [←hz]
    rw [DoubleTwistSeifertGlobalBridgeCut.spatialCurve,PlanarLift.projection_lift]
    exact DoubleTwistSeifertOuterPlanarCarrier.actualCircle_mem_frontier m hm z
  rw [DoubleTwistSeifertOuterPlanarCarrier.outerPlanarCarrier_frontier_eq_rounded_outline] at hf
  obtain ⟨q,hq,he⟩:=hf
  have hfix:=preBand_projection_corner_fixed m hm p x hx
  have hqeq : q=PlanarLift.projection (preBand m hm p x) :=
    (DoubleTwistSeifertOuterPlanarCarrier.cornerComposition m).injective (he.trans hfix.symm)
  exact hqeq ▸hq

theorem preBand_outer_projection_row_edges (m : ℕ) (hm : 0<m) (p : Fin 2) (x : E2)
  (hx : x∈trimmedBandSource m hm)
  (ho : preBand m hm p x∈range (DoubleTwistSeifertGlobalBridgeCut.spatialCurve m hm)) :
  PlanarLift.projection (preBand m hm p x)∈DoubleTwistSeifertOuterPlanarCarrier.unroundedEdge m hm
      (DoubleTwistSeifertOuterPlanarCarrier.firstRowEdge p) ∨
    PlanarLift.projection (preBand m hm p x)∈DoubleTwistSeifertOuterPlanarCarrier.unroundedEdge m hm
      (DoubleTwistSeifertOuterPlanarCarrier.lastRowEdge p) := by
  let q : Fin 2→ℝ:=PlanarLift.projection (preBand m hm p x)
  have hE : q=DoubleTwistSeifertOuterPlanarCarrier.physicalSheetPoint m p (x 0) (physicalY m x) :=
    preBand_projection_eq m hm p x
  have hX : q 0=physicalTranslation m p 0+x 0:=congrArg (fun t : Fin 2→ℝ=>t 0) hE
  have hY : q 1=physicalTranslation m p 1+physicalY m x:=congrArg (fun t : Fin 2→ℝ=>t 1) hE
  have hs:=trimmed_clock_quarter_bounds m hm x hx
  have hA:=abs_le.mp (physicalY_abs_le_one m hm x hx)
  have hw : width m=2*(m:ℝ)+2:=rfl
  have hW:=width_ge_two m
  have hB : q∈DoubleTwistSeifertOuterPlanarCarrier.unroundedBoundary m hm :=
    preBand_outer_projection_unroundedBoundary m hm p x hx ho
  obtain ⟨i,hi⟩:=Set.mem_iUnion.mp hB
  fin_cases p
  · have hxL : 1<q 0:=by rw [hX];change (1:ℝ)<1+x 0;linarith [hs.1]
    have hxR : q 0<width m-1:=by rw [hX];change (1:ℝ)+x 0<width m-1;linarith [hs.2]
    have hyL : -1≤q 1:=by rw [hY];simpa [physicalTranslation] using hA.1
    have hyR : q 1≤1:=by rw [hY];simpa [physicalTranslation] using hA.2
    fin_cases i
    · change q 1=4 ∧q 0∈Icc (-3) (2*width m+7) at hi
      exfalso;linarith [hi.1,hi.2.1,hi.2.2]

    · change q 0=(-3) ∧q 1∈Icc 1 4 at hi
      exfalso;linarith [hi.1,hi.2.1,hi.2.2]

    · change q 0=2*width m+7 ∧q 1∈Icc (-3) 4 at hi
      exfalso;linarith [hi.1,hi.2.1,hi.2.2]

    · change q 0=(-2) ∧q 1∈Icc (-3) (-1) at hi
      exfalso;linarith [hi.1,hi.2.1,hi.2.2]

    · change q 0=2*width m+6 ∧q 1∈Icc (-1) 1 at hi
      exfalso;linarith [hi.1,hi.2.1,hi.2.2]

    · change q 1=1 ∧q 0∈Icc (-3) 1 at hi
      exfalso;linarith [hi.1,hi.2.1,hi.2.2]

    · change q 1=1 ∧q 0∈Icc (width m-1) (2*width m+6) at hi
      exfalso;linarith [hi.1,hi.2.1,hi.2.2]

    · change q 1=(-1) ∧q 0∈Icc (-2) 1 at hi
      exfalso;linarith [hi.1,hi.2.1,hi.2.2]

    · change q 1=(-1) ∧q 0∈Icc (width m-1) (width m+5) at hi
      exfalso;linarith [hi.1,hi.2.1,hi.2.2]

    · change q 1=(-1) ∧q 0∈Icc (2*width m+3) (2*width m+6) at hi
      exfalso;linarith [hi.1,hi.2.1,hi.2.2]

    · change q 1=(-3) ∧q 0∈Icc (-2) (width m+5) at hi
      exfalso;linarith [hi.1,hi.2.1,hi.2.2]

    · change q 1=(-3) ∧q 0∈Icc (2*width m+3) (2*width m+7) at hi
      exfalso;linarith [hi.1,hi.2.1,hi.2.2]

    · change q 1∈Icc (-1) 1 ∧q 0=DoubleTwistSeifertOuterPlanarCarrier.kLeft m hm (q 1) at hi
      exact Or.inl hi

    · change q 1∈Icc (-1) 1 ∧q 0=DoubleTwistSeifertOuterPlanarCarrier.kRight m hm (q 1) at hi
      exact Or.inr hi

    · change q 1∈Icc (-3) (-1) ∧q 0=DoubleTwistSeifertOuterPlanarCarrier.lLeft m hm (q 1) at hi
      have heY : q 1=(-1):=le_antisymm hi.1.2 hyL
      rw [heY,DoubleTwistSeifertOuterPlanarCarrier.lLeft_neg_one] at hi
      exfalso;linarith [hi.2]

    · change q 1∈Icc (-3) (-1) ∧q 0=DoubleTwistSeifertOuterPlanarCarrier.lRight m hm (q 1) at hi
      have heY : q 1=(-1):=le_antisymm hi.1.2 hyL
      rw [heY,DoubleTwistSeifertOuterPlanarCarrier.lRight_neg_one] at hi
      exfalso;linarith [hi.2]

  · have hxL : width m+5<q 0:=by rw [hX];change width m+5<width m+5+x 0;linarith [hs.1]
    have hxR : q 0<2*width m+3:=by rw [hX];change width m+5+x 0<2*width m+3;linarith [hs.2]
    have hyL : -3≤q 1:=by rw [hY];change (-3:ℝ)≤-2+physicalY m x;linarith [hA.1]
    have hyR : q 1≤-1:=by rw [hY];change (-2:ℝ)+physicalY m x≤-1;linarith [hA.2]
    fin_cases i
    · change q 1=4 ∧q 0∈Icc (-3) (2*width m+7) at hi
      exfalso;linarith [hi.1,hi.2.1,hi.2.2]

    · change q 0=(-3) ∧q 1∈Icc 1 4 at hi
      exfalso;linarith [hi.1,hi.2.1,hi.2.2]

    · change q 0=2*width m+7 ∧q 1∈Icc (-3) 4 at hi
      exfalso;linarith [hi.1,hi.2.1,hi.2.2]

    · change q 0=(-2) ∧q 1∈Icc (-3) (-1) at hi
      exfalso;linarith [hi.1,hi.2.1,hi.2.2]

    · change q 0=2*width m+6 ∧q 1∈Icc (-1) 1 at hi
      exfalso;linarith [hi.1,hi.2.1,hi.2.2]

    · change q 1=1 ∧q 0∈Icc (-3) 1 at hi
      exfalso;linarith [hi.1,hi.2.1,hi.2.2]

    · change q 1=1 ∧q 0∈Icc (width m-1) (2*width m+6) at hi
      exfalso;linarith [hi.1,hi.2.1,hi.2.2]

    · change q 1=(-1) ∧q 0∈Icc (-2) 1 at hi
      exfalso;linarith [hi.1,hi.2.1,hi.2.2]

    · change q 1=(-1) ∧q 0∈Icc (width m-1) (width m+5) at hi
      exfalso;linarith [hi.1,hi.2.1,hi.2.2]

    · change q 1=(-1) ∧q 0∈Icc (2*width m+3) (2*width m+6) at hi
      exfalso;linarith [hi.1,hi.2.1,hi.2.2]

    · change q 1=(-3) ∧q 0∈Icc (-2) (width m+5) at hi
      exfalso;linarith [hi.1,hi.2.1,hi.2.2]

    · change q 1=(-3) ∧q 0∈Icc (2*width m+3) (2*width m+7) at hi
      exfalso;linarith [hi.1,hi.2.1,hi.2.2]

    · change q 1∈Icc (-1) 1 ∧q 0=DoubleTwistSeifertOuterPlanarCarrier.kLeft m hm (q 1) at hi
      have heY : q 1=(-1):=le_antisymm hyR hi.1.1
      rw [heY,DoubleTwistSeifertOuterPlanarCarrier.kLeft_neg_end] at hi
      exfalso;linarith [hi.2]

    · change q 1∈Icc (-1) 1 ∧q 0=DoubleTwistSeifertOuterPlanarCarrier.kRight m hm (q 1) at hi
      have heY : q 1=(-1):=le_antisymm hyR hi.1.1
      rw [heY,DoubleTwistSeifertOuterPlanarCarrier.kRight_neg_end] at hi
      exfalso;linarith [hi.2]

    · change q 1∈Icc (-3) (-1) ∧q 0=DoubleTwistSeifertOuterPlanarCarrier.lLeft m hm (q 1) at hi
      exact Or.inl hi

    · change q 1∈Icc (-3) (-1) ∧q 0=DoubleTwistSeifertOuterPlanarCarrier.lRight m hm (q 1) at hi
      exact Or.inr hi


theorem firstRow_source_radius (m : ℕ) (hm : 0<m) (p : Fin 2) (x : E2) (y : ℝ)
  (hx : x∈trimmedBandSource m hm) (hy : |y|≤1)
  (hr : PlanarLift.projection (preBand m hm p x)=DoubleTwistSeifertOuterPlanarCarrier.firstRowPoint m hm p y) :
  |y|≤DoubleTwistSeifertOuterPlanarCarrier.firstR m hm := by
  have he:=(preBand_projection_eq m hm p x).symm.trans hr
  have hX:=congrArg (fun q : Fin 2→ℝ=>q 0) he
  have hY:=congrArg (fun q : Fin 2→ℝ=>q 1) he
  change physicalTranslation m p 0+x 0=physicalTranslation m p 0+
    DoubleTwistSeifertOuterPlanarCarrier.firstInverse
      (DoubleTwistSeifertOuterPlanarCarrier.gap (DoubleTwistSeifertOuterPlanarCarrier.firstR m hm) y) at hX
  change physicalTranslation m p 1+physicalY m x=physicalTranslation m p 1+y at hY
  have hs:=add_left_cancel hX
  have hYeq:=add_left_cancel hY
  have hG:=DoubleTwistSeifertOuterPlanarCarrier.gap_closed_bounds
    (DoubleTwistSeifertOuterPlanarCarrier.firstR m hm) (firstRadius_pos m hm)
    (targetRadius_le m (zeroHalf m hm)) y hy
  have hI:=DoubleTwistSeifertOuterPlanarCarrier.firstInverse_strictAntiOn
    (show (0:ℝ)∈Icc (0:ℝ) 1 from ⟨le_rfl,by norm_num⟩) ⟨hG.1.le,hG.2⟩ hG.1
  rw [DoubleTwistSeifertOuterPlanarCarrier.firstInverse_zero] at hI
  have hbefore : x 0<firstClock m hm:=by rw [hs,firstClock_eq];exact hI
  rcases hx.1.2 with hg|hg
  · change firstClock m hm≤x 0 at hg
    exact (not_le_of_gt hbefore hg).elim
  · have hR:=hg.1
    rw [hYeq] at hR
    exact hR

theorem lastRow_source_radius (m : ℕ) (hm : 0<m) (p : Fin 2) (x : E2) (y : ℝ)
  (hx : x∈trimmedBandSource m hm) (hy : |y|≤1)
  (hr : PlanarLift.projection (preBand m hm p x)=DoubleTwistSeifertOuterPlanarCarrier.lastRowPoint m hm p y) :
  |y|≤DoubleTwistSeifertOuterPlanarCarrier.lastR m hm := by
  have he:=(preBand_projection_eq m hm p x).symm.trans hr
  have hX:=congrArg (fun q : Fin 2→ℝ=>q 0) he
  have hY:=congrArg (fun q : Fin 2→ℝ=>q 1) he
  change physicalTranslation m p 0+x 0=physicalTranslation m p 0+
    DoubleTwistSeifertOuterPlanarCarrier.lastInverse m
      (DoubleTwistSeifertOuterPlanarCarrier.gap (DoubleTwistSeifertOuterPlanarCarrier.lastR m hm) y) at hX
  change physicalTranslation m p 1+physicalY m x=physicalTranslation m p 1+y at hY
  have hs:=add_left_cancel hX
  have hYeq:=add_left_cancel hY
  have hG:=DoubleTwistSeifertOuterPlanarCarrier.gap_closed_bounds
    (DoubleTwistSeifertOuterPlanarCarrier.lastR m hm) (lastRadius_pos m hm)
    (targetRadius_le m (lastHalf m hm)) y hy
  have hI:=DoubleTwistSeifertOuterPlanarCarrier.firstInverse_strictAntiOn
    (show (0:ℝ)∈Icc (0:ℝ) 1 from ⟨le_rfl,by norm_num⟩) ⟨hG.1.le,hG.2⟩ hG.1
  rw [DoubleTwistSeifertOuterPlanarCarrier.firstInverse_zero] at hI
  have hafter : lastClock m hm<x 0 := by
    rw [hs,lastClock_eq]
    unfold DoubleTwistSeifertOuterPlanarCarrier.lastInverse
    linarith
  rcases hx.2 with hg|hg
  · change x 0≤lastClock m hm at hg
    exact (not_le_of_gt hafter hg).elim
  · have hR:=hg.1
    rw [hYeq] at hR
    exact hR

theorem firstCapIndex_endBox (m : ℕ) (hm : 0<m) (p : Fin 2) :
  endBox m hm (DoubleTwistSeifertOuterPlanarCarrier.firstCapIndex p)=p := by
  rw [endBox_eq_vector]
  fin_cases p <;>rfl

theorem lastCapIndex_endBox (m : ℕ) (hm : 0<m) (p : Fin 2) :
  endBox m hm (DoubleTwistSeifertOuterPlanarCarrier.lastCapIndex p)=p := by
  rw [endBox_eq_vector]
  fin_cases p <;>rfl

theorem preBand_outer_height_zero (m : ℕ) (hm : 0<m) (p : Fin 2) (x : E2)
  (ho : preBand m hm p x∈range (DoubleTwistSeifertGlobalBridgeCut.spatialCurve m hm)) :
  preBand m hm p x 2=0 := by
  obtain ⟨z,hz⟩:=ho
  have he:=congrArg (fun w : Space=>w 2) hz
  change 0=preBand m hm p x 2 at he
  exact he.symm

theorem preBand_full_axis (m : ℕ) (hm : 0<m) (a : Fin 4) (y : ℝ)
  (hy : |y|≤endRadius m hm a) :
  preBand m hm (endBox m hm a) (endCoordinates m hm a (y,0))=
    DoubleTwistSeifertGlobalPortSources.portGraph m hm a y := by
  have hfull : |y|≤3*endRadius m hm a/2:=by linarith [endRadius_pos m hm a]
  have hzero : |(0:ℝ)|≤DoubleTwistSeifertPositivePortMotion.commonFoldWidth m hm:=
    by simpa only [abs_zero] using (DoubleTwistSeifertPositivePortMotion.commonFoldWidth_spec m hm).1.le
  have h:=DoubleTwistSeifertPositivePortMotion.positiveRibbon_fullSignedCap m hm a y 0 hfull hzero
  simpa [preBand,DoubleTwistSeifertGlobalPortSources.frame,DoubleTwistSeifertGlobalPortSources.portGraph] using h

theorem preBand_eq_axis_of_projection (m : ℕ) (hm : 0<m) (p : Fin 2) (x : E2) (a : Fin 4) (y : ℝ)
  (ho : preBand m hm p x∈range (DoubleTwistSeifertGlobalBridgeCut.spatialCurve m hm))
  (hP : PlanarLift.projection (preBand m hm p x)=endPlaneForward m hm a (y,0)) :
  preBand m hm p x=DoubleTwistSeifertGlobalPortSources.portGraph m hm a y := by
  have hQ : PlanarLift.projection (DoubleTwistSeifertGlobalPortSources.portGraph m hm a y)=
    endPlaneForward m hm a (y,0) := by
    rw [portGraph_fold_axis,DoubleTwistSeifertNegativeBowl.portFoldAmbient_projection]
    simp
  have hPQ:=hP.trans hQ.symm
  ext i;fin_cases i
  · exact congrArg (fun q : Fin 2→ℝ=>q 0) hPQ
  · exact congrArg (fun q : Fin 2→ℝ=>q 1) hPQ
  · change preBand m hm p x 2=0
    exact preBand_outer_height_zero m hm p x ho

theorem preBand_outer_preimage (m : ℕ) (hm : 0<m) (p : Fin 2) (x : E2)
  (hx : x∈trimmedBandSource m hm) :
  preBand m hm p x∈range (DoubleTwistSeifertGlobalBridgeCut.spatialCurve m hm) ↔
    ∃(a : Fin 4)(y : ℝ),endBox m hm a=p ∧ |y|≤endRadius m hm a ∧
      x=endCoordinates m hm a (y,0) := by
  constructor
  · intro ho
    rcases preBand_outer_projection_row_edges m hm p x hx ho with hr|hr
    · obtain ⟨y,hy,hRow⟩:=DoubleTwistSeifertOuterPlanarCarrier.firstRowEdge_has_row_point m hm p _ hr
      let a:=DoubleTwistSeifertOuterPlanarCarrier.firstCapIndex p
      have hBox : endBox m hm a=p:=firstCapIndex_endBox m hm p
      have hR : |y|≤endRadius m hm a := by
        rw [DoubleTwistSeifertOuterPlanarCarrier.firstCapIndex_radius]
        exact firstRow_source_radius m hm p x y hx hy hRow
      have hSmall : |y|<2*endRadius m hm a:=by linarith [endRadius_pos m hm a]
      have hPlane : PlanarLift.projection (preBand m hm p x)=endPlaneForward m hm a (y,0) :=
        hRow.trans ((DoubleTwistSeifertOuterPlanarCarrier.firstRowPoint_eq_localCap m hm p y).trans
          (DoubleTwistSeifertOuterPlanarCarrier.endPlaneForward_localCapPoint m hm a y 0 hSmall).symm)
      have hWorld:=preBand_eq_axis_of_projection m hm p x a y ho hPlane
      have hAxis:=preBand_full_axis m hm a y hR
      rw [hBox] at hAxis
      exact ⟨a,y,hBox,hR,preBand_injective m hm p (hWorld.trans hAxis.symm)⟩
    · obtain ⟨y,hy,hRow⟩:=DoubleTwistSeifertOuterPlanarCarrier.lastRowEdge_has_row_point m hm p _ hr
      let a:=DoubleTwistSeifertOuterPlanarCarrier.lastCapIndex p
      have hBox : endBox m hm a=p:=lastCapIndex_endBox m hm p
      have hR : |y|≤endRadius m hm a := by
        rw [DoubleTwistSeifertOuterPlanarCarrier.lastCapIndex_radius]
        exact lastRow_source_radius m hm p x y hx hy hRow
      have hSmall : |y|<2*endRadius m hm a:=by linarith [endRadius_pos m hm a]
      have hPlane : PlanarLift.projection (preBand m hm p x)=endPlaneForward m hm a (y,0) :=
        hRow.trans ((DoubleTwistSeifertOuterPlanarCarrier.lastRowPoint_eq_localCap m hm p y).trans
          (DoubleTwistSeifertOuterPlanarCarrier.endPlaneForward_localCapPoint m hm a y 0 hSmall).symm)
      have hWorld:=preBand_eq_axis_of_projection m hm p x a y ho hPlane
      have hAxis:=preBand_full_axis m hm a y hR
      rw [hBox] at hAxis
      exact ⟨a,y,hBox,hR,preBand_injective m hm p (hWorld.trans hAxis.symm)⟩
  · rintro ⟨a,y,hBox,hy,hx⟩
    subst x
    rw [←hBox,preBand_full_axis m hm a y hy]
    refine ⟨DoubleTwistSeifertGlobalPortSources.portSource m hm a y,?_⟩
    have hFull : y∈Icc (-3*endRadius m hm a/2) (3*endRadius m hm a/2) :=
      ⟨by linarith [(abs_le.mp hy).1,endRadius_pos m hm a],
        by linarith [(abs_le.mp hy).2,endRadius_pos m hm a]⟩
    exact DoubleTwistSeifertGlobalPortSources.portSource_eq m hm a y (fullCap_mem_portNeighborhood m hm a y hFull)

theorem abs_le_capGap_actual (r a y : ℝ) (ha : 0<a) : |y|≤capGap r a y := by
  have hs:=capGap_sq r a ha y
  have hp:=capGap_pos r a ha y
  have hb:=mul_nonneg (sq_nonneg a) (capBump_nonneg r y)
  rw [capRadicand] at hs
  nlinarith [sq_abs y,abs_nonneg y]

theorem axisSource_mem_trimmedBandSource (m : ℕ) (hm : 0<m) (a : Fin 4) (y : ℝ)
  (hy : |y|≤endRadius m hm a) : endCoordinates m hm a (y,0)∈trimmedBandSource m hm := by
  have hR:=endRadius_pos m hm a
  have hfull : |y|≤3*endRadius m hm a/2:=by linarith
  have hzero : |(0:ℝ)|≤DoubleTwistSeifertPositivePortMotion.commonFoldWidth m hm:=
    by simpa only [abs_zero] using (DoubleTwistSeifertPositivePortMotion.commonFoldWidth_spec m hm).1.le
  have hrect:=DoubleTwistSeifertPositivePortMotion.fullSignedCap_mem_closedEndRectangle m hm a y 0 hfull hzero
  apply (endCoordinates_trim_iff m hm a (y,0) hrect).mpr
  have hC : cosineCoordinate m (endPhaseParameter m hm a (y,0))=
    capGap (endRadius m hm a) (endRadius m hm a/2) y := by
    simpa only [endPhaseParameter,mul_zero,add_zero] using
      endClock_cosine m hm a y (by linarith)
  refine ⟨hy,?_,?_⟩
  · rw [hC]
    exact abs_le_capGap_actual _ _ _ (by linarith)
  · rw [hC]

theorem finalBand_full_axis (m : ℕ) (hm : 0<m) (a : Fin 4) (y : ℝ)
  (hy : |y|≤endRadius m hm a) :
  finalBand m hm (endBox m hm a) (endCoordinates m hm a (y,0))=
    DoubleTwistSeifertGlobalPortSources.portGraph m hm a y := by
  have hfull : |y|≤3*endRadius m hm a/2:=by linarith [endRadius_pos m hm a]
  have hzero : |(0:ℝ)|≤DoubleTwistSeifertPositivePortMotion.commonFoldWidth m hm:=
    by simpa only [abs_zero] using (DoubleTwistSeifertPositivePortMotion.commonFoldWidth_spec m hm).1.le
  have h:=finalBand_full_signed_cap m hm a y 0 hfull hzero
  have hF : finalBand m hm (endBox m hm a) (endCoordinates m hm a (y,0))=
    DoubleTwistSeifertNegativeBowl.portFoldAmbient m hm a (y,0) :=
    by simpa only [neg_zero,worldGraph] using h
  exact hF.trans (portGraph_fold_axis m hm a y).symm

theorem portGraph_mem_bowl (m : ℕ) (hm : 0<m) (a : Fin 4) (y : ℝ)
  (hy : |y|≤endRadius m hm a) :
  DoubleTwistSeifertGlobalPortSources.portGraph m hm a y∈DoubleTwistSeifertNegativeBowl.negativeBowlSet m hm := by
  have hfull : y∈Icc (-3*endRadius m hm a/2) (3*endRadius m hm a/2) :=
    ⟨by linarith [(abs_le.mp hy).1,endRadius_pos m hm a],
      by linarith [(abs_le.mp hy).2,endRadius_pos m hm a]⟩
  have he:=bowlBoundaryCircle_port_axis m hm a y hfull
  rw [←portGraph_fold_axis m hm a y] at he
  rw [←he]
  exact (DoubleTwistSeifertNegativeBowl.bowlBoundaryCircle m hm
    (DoubleTwistSeifertGlobalPortSources.portSource m hm a y)).property

theorem band_bowl_intersection (m : ℕ) (hm : 0<m) (p : Fin 2) :
  bandImage m hm p ∩DoubleTwistSeifertNegativeBowl.negativeBowlSet m hm=
    ⋃a : {a : Fin 4 // endBox m hm a=p},attachingAxis m hm a.val := by
  ext w
  constructor
  · intro hw
    obtain ⟨x,hx,hxw⟩:=hw.1
    have ho : finalBand m hm p x∈range (DoubleTwistSeifertGlobalBridgeCut.spatialCurve m hm) :=
      hxw.symm ▸band_bowl_intersection_subset_outer m hm p hw
    have hp:=(finalBand_outer_iff_preBand_outer m hm p x).mp ho
    obtain ⟨a,y,hBox,hy,hE⟩:=(preBand_outer_preimage m hm p x hx).mp hp
    apply Set.mem_iUnion.mpr
    refine ⟨⟨a,hBox⟩,y,abs_le.mp hy,?_⟩
    have he : finalBand m hm p x=DoubleTwistSeifertGlobalPortSources.portGraph m hm a y := by
      rw [hE,←hBox]
      exact finalBand_full_axis m hm a y hy
    exact he.symm.trans hxw
  · intro hw
    obtain ⟨a,y,hy,hyw⟩:=Set.mem_iUnion.mp hw
    have hAbs:|y|≤endRadius m hm a.val:=abs_le.mpr hy
    constructor
    · refine ⟨endCoordinates m hm a.val (y,0),axisSource_mem_trimmedBandSource m hm a.val y hAbs,?_⟩
      have hB:=finalBand_full_axis m hm a.val y hAbs
      have hP:=congrArg (fun b : Fin 2=>finalBand m hm b (endCoordinates m hm a.val (y,0))) a.property
      exact hP.symm.trans (hB.trans hyw)
    · exact hyw ▸portGraph_mem_bowl m hm a.val y hAbs

theorem attachingAxis_subset_reserved (m : ℕ) (hm : 0<m) (a : Fin 4) :
  attachingAxis m hm a⊆DoubleTwistSeifertGlobalPortSeparation.reservedTube m hm a
    (DoubleTwistSeifertPositivePortMotion.rootRadius m hm) := by
  rintro w ⟨y,hy,rfl⟩
  have hfull : |y|≤3*endRadius m hm a/2:=by linarith [(abs_le.mpr hy),endRadius_pos m hm a]
  have hzero : |(0:ℝ)|≤DoubleTwistSeifertPositivePortMotion.commonFoldWidth m hm:=
    by simpa only [abs_zero] using (DoubleTwistSeifertPositivePortMotion.commonFoldWidth_spec m hm).1.le
  have h:=DoubleTwistSeifertPositivePortMotion.fullSignedCap_mem_reserved m hm a y 0 hfull hzero
  simpa [DoubleTwistSeifertGlobalPortSources.portGraph,DoubleTwistSeifertGlobalPortSources.frame] using h

theorem attachingAxes_pairwise_disjoint (m : ℕ) (hm : 0<m) :
  Pairwise (fun a b : Fin 4=>Disjoint (attachingAxis m hm a) (attachingAxis m hm b)) := by
  intro a b hab
  exact (DoubleTwistSeifertGlobalPortSeparation.reservedTube_pairwise_disjoint m hm
    (DoubleTwistSeifertPositivePortMotion.rootRadius m hm)
    (DoubleTwistSeifertPositivePortMotion.rootRadius_pos m hm)
    (DoubleTwistSeifertPositivePortMotion.rootRadius_le_safe m hm) hab).mono
      (attachingAxis_subset_reserved m hm a) (attachingAxis_subset_reserved m hm b)

private def restrictEuclideanPartialDiffeomorph
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (D : PartialDiffeomorph 𝓘(ℝ,E) 𝓘(ℝ,F) E F ∞)
    (U : Set E) (hU : IsOpen U) : PartialDiffeomorph 𝓘(ℝ,E) 𝓘(ℝ,F) E F ∞ := by
  let e:=D.toOpenPartialHomeomorph.restrOpen U hU
  exact {
    toPartialEquiv:=e.toPartialEquiv
    open_source:=e.open_source
    open_target:=e.open_target
    contMDiffOn_toFun:=fun q hq=>(D.contMDiffOn_toFun q hq.1).mono (fun _ hy=>hy.1)

    contMDiffOn_invFun:=fun q hq=>(D.contMDiffOn_invFun q hq.1).mono (fun _ hy=>hy.1)}

/-- Only the genuine public (F,y) inverse is consumed here. Its old candidate-carrier
membership conclusion is deliberately not a theorem about the new World. -/
def endpointBasePairChart (m : ℕ) (hm : 0<m) (a : Fin 4) (eta : Fin 2) :
    PartialDiffeomorph 𝓘(ℝ,Pair) 𝓘(ℝ,Pair) Pair Pair ∞ :=
  (exists_candidateCarrier_transition_halfplane_chart m hm 0 a eta).choose

theorem endpointBasePairChart_spec (m : ℕ) (hm : 0<m) (a : Fin 4) (eta : Fin 2) :
    endTransitionAnchor m hm a eta∈(endpointBasePairChart m hm a eta).source ∧
    (endpointBasePairChart m hm a eta).source⊆endTransitionWindow m hm a eta ∧
    (∀q,endpointBasePairChart m hm a eta q=(endFreeBoundaryFunction m hm a eta q,q.1)) ∧
    endpointBasePairChart m hm a eta (endTransitionAnchor m hm a eta)=
      (0,(endTransitionAnchor m hm a eta).1) := by
  have h:=(exists_candidateCarrier_transition_halfplane_chart m hm 0 a eta).choose_spec
  exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩

def endpointPairGuard (m : ℕ) (hm : 0<m) (a : Fin 4) : Set Pair :=
  {q | |q.1|<3*endRadius m hm a/2 ∧
    |q.2|<DoubleTwistSeifertPositivePortMotion.commonFoldWidth m hm ∧
    PlanarLift.projection (worldGraph m hm a q)∈
      DoubleTwistSeifertNegativeBowl.bowlPortPriorityOpen m hm a}

theorem endpointPairGuard_isOpen (m : ℕ) (hm : 0<m) (a : Fin 4) :
    IsOpen (endpointPairGuard m hm a) :=
  (isOpen_lt continuous_fst.abs continuous_const).inter
    ((isOpen_lt continuous_snd.abs continuous_const).inter
      ((DoubleTwistSeifertNegativeBowl.bowlPortPriorityOpen_spec m hm a).1.preimage
        (PlanarLift.projection.continuous.comp (worldGraph_contDiff m hm a).continuous)))

theorem endpointAnchor_mem_pairGuard (m : ℕ) (hm : 0<m) (a : Fin 4) (eta : Fin 2) :
    endpointAnchor m hm a eta∈endpointPairGuard m hm a := by
  have hR:=endRadius_pos m hm a
  have hy : |(endpointAnchor m hm a eta).1|=endRadius m hm a := by
    fin_cases eta <;>simp [endpointAnchor,endTransitionAnchor,strandSign,abs_of_pos hR]
  refine ⟨by rw [hy];linarith,?_,?_⟩
  · simpa [endpointAnchor,endTransitionAnchor] using
      (DoubleTwistSeifertPositivePortMotion.commonFoldWidth_spec m hm).1
  · apply (DoubleTwistSeifertNegativeBowl.bowlPortPriorityOpen_spec m hm a).2.1
    simp only [worldGraph,endpointAnchor,endTransitionAnchor,neg_zero]
    apply DoubleTwistSeifertNegativeBowl.portFold_projection_mem_priorityCompact
      m hm a ((endpointAnchor m hm a eta).1,0)
    change _∈Icc (-3*endRadius m hm a/2) (3*endRadius m hm a/2) ×ˢ Icc (0:ℝ) (1/16)
    refine ⟨?_,by norm_num⟩
    have hb:=abs_le.mp (show |(endpointAnchor m hm a eta).1|≤endRadius m hm a from hy.le)
    constructor <;>linarith [hb.1,hb.2]

def endpointReflectedPairChart (m : ℕ) (hm : 0<m) (a : Fin 4) (eta : Fin 2) :
    PartialDiffeomorph 𝓘(ℝ,Pair) 𝓘(ℝ,Pair) Pair Pair ∞ :=
  reflectSecond.toDiffeomorph.toPartialDiffeomorph.trans (endpointBasePairChart m hm a eta)

def endpointPairChart (m : ℕ) (hm : 0<m) (a : Fin 4) (eta : Fin 2) :
    PartialDiffeomorph 𝓘(ℝ,Pair) 𝓘(ℝ,Pair) Pair Pair ∞ :=
  restrictEuclideanPartialDiffeomorph (endpointReflectedPairChart m hm a eta)
    (endpointPairGuard m hm a) (endpointPairGuard_isOpen m hm a)

theorem endpointPairChart_anchor (m : ℕ) (hm : 0<m) (a : Fin 4) (eta : Fin 2) :
    endpointAnchor m hm a eta∈(endpointPairChart m hm a eta).source := by
  change (_∈univ ∧reflectSecond (endpointAnchor m hm a eta)∈
    (endpointBasePairChart m hm a eta).source) ∧_
  have he : reflectSecond (endpointAnchor m hm a eta)=endTransitionAnchor m hm a eta := by
    simp [reflectSecond_apply,endpointAnchor,endTransitionAnchor]
  exact ⟨⟨mem_univ _,he ▸(endpointBasePairChart_spec m hm a eta).1⟩,
    endpointAnchor_mem_pairGuard m hm a eta⟩

theorem endpointPairChart_formula (m : ℕ) (hm : 0<m) (a : Fin 4) (eta : Fin 2) (q : Pair) :
    endpointPairChart m hm a eta q=(endpointF m hm a eta q,q.1) := by
  change endpointBasePairChart m hm a eta (reflectSecond q)=_
  rw [(endpointBasePairChart_spec m hm a eta).2.2.1]
  rfl

theorem endpointPairChart_source_guard (m : ℕ) (hm : 0<m) (a : Fin 4) (eta : Fin 2) (q : Pair)
    (hq : q∈(endpointPairChart m hm a eta).source) :
    (q.1,-q.2)∈endTransitionWindow m hm a eta ∧
    |q.1|<3*endRadius m hm a/2 ∧
    |q.2|<DoubleTwistSeifertPositivePortMotion.commonFoldWidth m hm ∧
    PlanarLift.projection (worldGraph m hm a q)∈DoubleTwistSeifertNegativeBowl.bowlPortPriorityOpen m hm a :=
  ⟨(endpointBasePairChart_spec m hm a eta).2.1 hq.1.2,hq.2⟩

theorem endpointPairChart_left_inv (m : ℕ) (hm : 0<m) (a : Fin 4) (eta : Fin 2) (q : Pair)
    (hq : q∈(endpointPairChart m hm a eta).source) :
    (endpointPairChart m hm a eta).symm (endpointPairChart m hm a eta q)=q :=
  (endpointPairChart m hm a eta).left_inv hq

theorem endpointPairChart_right_inv (m : ℕ) (hm : 0<m) (a : Fin 4) (eta : Fin 2) (u : Pair)
    (hu : u∈(endpointPairChart m hm a eta).target) :
    endpointPairChart m hm a eta ((endpointPairChart m hm a eta).symm u)=u :=
  (endpointPairChart m hm a eta).right_inv hu

theorem endpointPairChart_map_source (m : ℕ) (hm : 0<m) (a : Fin 4) (eta : Fin 2) :
    MapsTo (endpointPairChart m hm a eta) (endpointPairChart m hm a eta).source
      (endpointPairChart m hm a eta).target := fun _ hq=>(endpointPairChart m hm a eta).map_source hq

theorem endpointPairChart_map_target (m : ℕ) (hm : 0<m) (a : Fin 4) (eta : Fin 2) :
    MapsTo (endpointPairChart m hm a eta).symm (endpointPairChart m hm a eta).target
      (endpointPairChart m hm a eta).source := fun _ hq=>(endpointPairChart m hm a eta).map_target hq

/-- Exact whole lower-graph/upper-band source union near each actual endpoint.
This is a source-set theorem, not the old candidate-carrier membership theorem. -/
theorem endpoint_graph_source_iff (m : ℕ) (hm : 0<m) (a : Fin 4) (eta : Fin 2) (q : Pair)
    (hq : q∈(endpointPairChart m hm a eta).source) :
    (q.2≤0 ∨endCoordinates m hm a (q.1,-q.2)∈trimmedBandSource m hm) ↔
      0≤endpointF m hm a eta q := by
  have hG:=endpointPairChart_source_guard m hm a eta q hq
  have hrect:=DoubleTwistSeifertPositivePortMotion.fullSignedCap_mem_closedEndRectangle m hm a q.1 (-q.2)
    hG.2.1.le (by simpa only [abs_neg] using hG.2.2.1.le)
  have hside:=endDiskSide_cosine_iff m hm a (q.1,-q.2) hrect
  have hT:=endCoordinates_trim_iff m hm a (q.1,-q.2) hrect
  have hab : |q.1|=strandSign eta*q.1 := by
    have hs:=hG.1.2.2
    fin_cases eta
    · simp [strandSign] at hs ⊢
      exact hs.le
    · simp [strandSign] at hs ⊢
      exact hs.le
  have hgap:=abs_le_capGap_actual (endRadius m hm a) (endRadius m hm a/2) q.1 (by linarith [endRadius_pos m hm a])
  have hF : 0≤endpointF m hm a eta q ↔
      |q.1|≤cosineCoordinate m (endPhaseParameter m hm a (q.1,-q.2)) := by
    simp only [endpointF,reflectSecond_apply,endFreeBoundaryFunction,sub_nonneg,hab]
  rw [hF,hT]
  constructor
  · rintro (hz|⟨_,hC,_⟩)
    · exact hgap.trans (hside.mp (neg_nonneg.mpr hz))
    · exact hC
  · intro hC
    by_cases hG : capGap (endRadius m hm a) (endRadius m hm a/2) q.1≤
      cosineCoordinate m (endPhaseParameter m hm a (q.1,-q.2))
    · exact Or.inl (neg_nonneg.mp (hside.mpr hG))
    · right
      have hyR : |q.1|≤endRadius m hm a := by
        by_contra hn
        have hout:=capGap_outside (endRadius m hm a) (endRadius m hm a/2)
          (endRadius_pos m hm a) q.1 (le_of_not_ge hn)
        exact hG (hout ▸hC)
      exact ⟨hyR,hC,le_of_not_ge hG⟩

def graphNormal (m : ℕ) (hm : 0<m) (a : Fin 4) (w : Space) : ℝ :=
  DoubleTwistSeifertGlobalPortSources.frameInverse m hm a (attachingSides a) w 1-
    DoubleTwistSeifertOuterPlanarCarrier.insideSign a*(w 2)^2

def graphStraighten (m : ℕ) (hm : 0<m) (a : Fin 4) (w : Space) : Space :=
  ![graphNormal m hm a w,(graphInverse m hm a w).1,(graphInverse m hm a w).2]

def graphThickening (m : ℕ) (hm : 0<m) (a : Fin 4) (u : Space) : Space :=
  DoubleTwistSeifertGlobalPortSources.frame m hm a (attachingSides a)
    ![u 1,DoubleTwistSeifertOuterPlanarCarrier.insideSign a*(u 2)^2+u 0,u 2]

theorem graphStraighten_contDiff (m : ℕ) (hm : 0<m) (a : Fin 4) : ContDiff ℝ ∞ (graphStraighten m hm a) := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · exact (((contDiff_apply ℝ ℝ 1).comp
      (DoubleTwistSeifertGlobalPortSources.frameInverse_smooth m hm a (attachingSides a))).sub
        (contDiff_const.mul ((contDiff_apply ℝ ℝ 2).pow 2)))
  · exact (graphInverse_contDiff m hm a).fst
  · exact (graphInverse_contDiff m hm a).snd

theorem graphThickening_contDiff (m : ℕ) (hm : 0<m) (a : Fin 4) : ContDiff ℝ ∞ (graphThickening m hm a) := by
  apply (DoubleTwistSeifertGlobalPortSources.frame_smooth m hm a (attachingSides a)).comp
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · exact contDiff_apply ℝ ℝ 1
  · exact (contDiff_const.mul ((contDiff_apply ℝ ℝ 2).pow 2)).add (contDiff_apply ℝ ℝ 0)
  · exact contDiff_apply ℝ ℝ 2

@[simp] theorem graphThickening_graphStraighten (m : ℕ) (hm : 0<m) (a : Fin 4) (w : Space) :
    graphThickening m hm a (graphStraighten m hm a w)=w := by
  have he : (![ (graphStraighten m hm a w) 1,
      DoubleTwistSeifertOuterPlanarCarrier.insideSign a*((graphStraighten m hm a w) 2)^2+
        (graphStraighten m hm a w) 0,(graphStraighten m hm a w) 2] : Space)=
      DoubleTwistSeifertGlobalPortSources.frameInverse m hm a (attachingSides a) w := by
    ext i
    fin_cases i <;>simp [graphStraighten,graphNormal,graphInverse,
      DoubleTwistSeifertGlobalPortSources.frameInverse]
  change DoubleTwistSeifertGlobalPortSources.frame m hm a (attachingSides a) _=w
  rw [he,DoubleTwistSeifertGlobalPortSources.frame_frameInverse]

@[simp] theorem graphStraighten_graphThickening (m : ℕ) (hm : 0<m) (a : Fin 4) (u : Space) :
    graphStraighten m hm a (graphThickening m hm a u)=u := by
  have hInv:=DoubleTwistSeifertGlobalPortSources.frameInverse_frame m hm a (attachingSides a)
    (![u 1,DoubleTwistSeifertOuterPlanarCarrier.insideSign a*(u 2)^2+u 0,u 2] : Space)
  ext i
  fin_cases i
  · change _-_ =u 0
    rw [show DoubleTwistSeifertGlobalPortSources.frameInverse m hm a (attachingSides a)
      (graphThickening m hm a u)=_ from hInv]
    simp [graphThickening,DoubleTwistSeifertGlobalPortSources.frame]
  · simp [graphStraighten,graphInverse,graphThickening,DoubleTwistSeifertGlobalPortSources.frame]
  · rfl

def graphAmbientDiffeomorph (m : ℕ) (hm : 0<m) (a : Fin 4) :
    Diffeomorph 𝓘(ℝ,Space) 𝓘(ℝ,Space) Space Space ∞ where
  toEquiv:={
    toFun:=graphStraighten m hm a
    invFun:=graphThickening m hm a
    left_inv:=graphThickening_graphStraighten m hm a
    right_inv:=graphStraighten_graphThickening m hm a}
  contMDiff_toFun:=(graphStraighten_contDiff m hm a).contMDiff
  contMDiff_invFun:=(graphThickening_contDiff m hm a).contMDiff

@[simp] theorem graphStraighten_worldGraph (m : ℕ) (hm : 0<m) (a : Fin 4) (q : Pair) :
    graphStraighten m hm a (worldGraph m hm a q)=![0,q.1,q.2] := by
  have hg:=graphInverse_worldGraph m hm a q
  have hi:=DoubleTwistSeifertGlobalPortSources.frameInverse_frame m hm a (attachingSides a)
    (![q.1,DoubleTwistSeifertOuterPlanarCarrier.insideSign a*q.2^2,q.2] : Space)
  have he : worldGraph m hm a q=DoubleTwistSeifertGlobalPortSources.frame m hm a (attachingSides a)
    ![q.1,DoubleTwistSeifertOuterPlanarCarrier.insideSign a*q.2^2,q.2] := by
    simp [worldGraph,DoubleTwistSeifertNegativeBowl.portFoldAmbient]
  ext i
  fin_cases i
  · simp only [graphStraighten,graphNormal,he,hi]
    simp [DoubleTwistSeifertGlobalPortSources.frame]
  · simp [graphStraighten,hg]
  · simp [graphStraighten,hg]

/-- Lift a proved genuine two-dimensional inverse chart with a literal transverse
coordinate. The family supplies the actual F chart, never an assumed inverse. -/
def liftPairPartialChart
    (D : PartialDiffeomorph 𝓘(ℝ,Pair) 𝓘(ℝ,Pair) Pair Pair ∞) :
    PartialDiffeomorph 𝓘(ℝ,Space) 𝓘(ℝ,Space) Space Space ∞ where
  toFun w:=![w 0,(D (w 1,w 2)).1,(D (w 1,w 2)).2]
  invFun u:=![u 0,(D.symm (u 1,u 2)).1,(D.symm (u 1,u 2)).2]
  source:={w | (w 1,w 2)∈D.source}
  target:={u | (u 1,u 2)∈D.target}
  map_source':=by
    intro w hw
    change (D (w 1,w 2)).1∈{v | (v,(D (w 1,w 2)).2)∈D.target}
    exact D.map_source hw
  map_target':=by
    intro u hu
    exact D.map_target hu
  left_inv':=by
    intro w hw
    have he:=D.left_inv hw
    ext i
    fin_cases i
    · rfl
    · exact congrArg Prod.fst he
    · exact congrArg Prod.snd he
  right_inv':=by
    intro u hu
    have he:=D.right_inv hu
    ext i
    fin_cases i
    · rfl
    · exact congrArg Prod.fst he
    · exact congrArg Prod.snd he
  open_source:=D.open_source.preimage ((continuous_apply 1).prodMk (continuous_apply 2))
  open_target:=D.open_target.preimage ((continuous_apply 1).prodMk (continuous_apply 2))
  contMDiffOn_toFun:=by
    have hp : ContDiff ℝ ∞ (fun w : Space=>(w 1,w 2)) :=
      (contDiff_apply ℝ ℝ 1).prodMk (contDiff_apply ℝ ℝ 2)
    have hD:=D.contMDiffOn.contDiffOn.comp hp.contDiffOn (fun _ hw=>hw)
    apply ContDiffOn.contMDiffOn
    apply contDiffOn_pi.mpr
    intro i
    fin_cases i
    · exact (contDiff_apply ℝ ℝ 0).contDiffOn
    · exact hD.fst
    · exact hD.snd
  contMDiffOn_invFun:=by
    have hp : ContDiff ℝ ∞ (fun w : Space=>(w 1,w 2)) :=
      (contDiff_apply ℝ ℝ 1).prodMk (contDiff_apply ℝ ℝ 2)
    have hD:=D.symm.contMDiffOn.contDiffOn.comp hp.contDiffOn (fun _ hw=>hw)
    apply ContDiffOn.contMDiffOn
    apply contDiffOn_pi.mpr
    intro i
    fin_cases i
    · exact (contDiff_apply ℝ ℝ 0).contDiffOn
    · exact hD.fst
    · exact hD.snd

/-- Genuine ambient inverse for (graph-normal,F,y), prior to the necessary whole
World piece-exclusion restriction. No unrestricted World iff is asserted. -/
def endpointUnrestrictedAmbientChart (m : ℕ) (hm : 0<m) (a : Fin 4) (eta : Fin 2) :
    PartialDiffeomorph 𝓘(ℝ,Space) 𝓘(ℝ,Space) Space Space ∞ :=
  (graphAmbientDiffeomorph m hm a).toPartialDiffeomorph.trans
    (liftPairPartialChart (endpointPairChart m hm a eta))

theorem endpointUnrestrictedAmbientChart_source (m : ℕ) (hm : 0<m) (a : Fin 4) (eta : Fin 2) :
    (endpointUnrestrictedAmbientChart m hm a eta).source=
      {w | graphInverse m hm a w∈(endpointPairChart m hm a eta).source} := by
  ext w
  change (w∈univ ∧((graphStraighten m hm a w) 1,(graphStraighten m hm a w) 2)∈
    (endpointPairChart m hm a eta).source)↔_
  change (w∈univ ∧graphInverse m hm a w∈(endpointPairChart m hm a eta).source)↔_
  simp only [mem_univ,true_and,mem_ofPred_eq]

theorem endpointUnrestrictedAmbientChart_formula (m : ℕ) (hm : 0<m) (a : Fin 4) (eta : Fin 2) (w : Space) :
    endpointUnrestrictedAmbientChart m hm a eta w=
      ![graphNormal m hm a w,endpointF m hm a eta (graphInverse m hm a w),(graphInverse m hm a w).1] := by
  change ![(graphStraighten m hm a w) 0,
    (endpointPairChart m hm a eta ((graphStraighten m hm a w) 1,(graphStraighten m hm a w) 2)).1,
    (endpointPairChart m hm a eta ((graphStraighten m hm a w) 1,(graphStraighten m hm a w) 2)).2]=_
  simp only [graphStraighten,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    endpointPairChart_formula]
  rfl

theorem endpointUnrestrictedAmbientChart_anchor (m : ℕ) (hm : 0<m) (a : Fin 4) (eta : Fin 2) :
    worldGraph m hm a (endpointAnchor m hm a eta)∈(endpointUnrestrictedAmbientChart m hm a eta).source := by
  rw [endpointUnrestrictedAmbientChart_source]
  change graphInverse m hm a (worldGraph m hm a (endpointAnchor m hm a eta))∈(endpointPairChart m hm a eta).source
  rw [graphInverse_worldGraph]
  exact endpointPairChart_anchor m hm a eta

theorem endpointUnrestrictedAmbientChart_inverse_formula (m : ℕ) (hm : 0<m) (a : Fin 4) (eta : Fin 2) (u : Space) :
    let q:=(endpointPairChart m hm a eta).symm (u 1,u 2)
    (endpointUnrestrictedAmbientChart m hm a eta).symm u=
      DoubleTwistSeifertGlobalPortSources.frame m hm a (attachingSides a)
        ![q.1,DoubleTwistSeifertOuterPlanarCarrier.insideSign a*q.2^2+u 0,q.2] := rfl

def endCapCoordinateGuard (m : ℕ) (hm : 0<m) (a : Fin 4) : Set Pair :=
  {q | |q.1|<3*endRadius m hm a/2 ∧|q.2|<DoubleTwistSeifertPositivePortMotion.commonFoldWidth m hm}

theorem endCapCoordinateGuard_isOpen (m : ℕ) (hm : 0<m) (a : Fin 4) :
    IsOpen (endCapCoordinateGuard m hm a) :=
  (isOpen_lt continuous_fst.abs continuous_const).inter (isOpen_lt continuous_snd.abs continuous_const)

/-- A real open source parametrization of the final signed cap, including a root
cosine nonzero guard inherited from the genuine public root chart. -/
def capCoordinateChart (m : ℕ) (hm : 0<m) (a : Fin 4) :
    PartialDiffeomorph 𝓘(ℝ,Pair) 𝓘(ℝ,E2) Pair E2 ∞ :=
  restrictEuclideanPartialDiffeomorph
    (reflectSecond.toDiffeomorph.toPartialDiffeomorph.trans (rootEndCoordinateChart m hm a))
    (endCapCoordinateGuard m hm a) (endCapCoordinateGuard_isOpen m hm a)

theorem capCoordinateChart_formula (m : ℕ) (hm : 0<m) (a : Fin 4) (q : Pair) :
    capCoordinateChart m hm a q=endCoordinates m hm a (q.1,-q.2) := rfl

theorem capCoordinateChart_source_guard (m : ℕ) (hm : 0<m) (a : Fin 4) (q : Pair)
    (hq : q∈(capCoordinateChart m hm a).source) :
    |q.1|<3*endRadius m hm a/2 ∧|q.2|<DoubleTwistSeifertPositivePortMotion.commonFoldWidth m hm ∧
      (q.1,-q.2)∈endChartWindow m hm a := by
  refine ⟨hq.2.1,hq.2.2,?_⟩
  exact (rootEndCoordinateChart_source m hm a) ▸hq.1.2

theorem capCoordinateChart_axis_mem_source (m : ℕ) (hm : 0<m) (a : Fin 4) (y : ℝ)
    (hy : |y|≤endRadius m hm a) : (y,0)∈(capCoordinateChart m hm a).source := by
  have hfull : |y|<3*endRadius m hm a/2:=by linarith [endRadius_pos m hm a]
  have he:=(DoubleTwistSeifertPositivePortMotion.commonFoldWidth_spec m hm).1
  have hrect:=DoubleTwistSeifertPositivePortMotion.fullSignedCap_mem_closedEndRectangle m hm a y 0
    hfull.le (by simpa only [abs_zero] using he.le)
  change (_∈univ ∧reflectSecond (y,0)∈(rootEndCoordinateChart m hm a).source) ∧_
  refine ⟨⟨mem_univ _,?_⟩,hfull,by simpa only [abs_zero] using he⟩
  rw [rootEndCoordinateChart_source]
  simpa only [reflectSecond_apply,neg_zero] using (closedEndRectangle_valid m hm a (y,0) hrect).1

theorem capCoordinateChart_target_inverse (m : ℕ) (hm : 0<m) (a : Fin 4) (x : E2)
    (hx : x∈(capCoordinateChart m hm a).target) :
    x=endCoordinates m hm a (((capCoordinateChart m hm a).symm x).1,-((capCoordinateChart m hm a).symm x).2) := by
  exact ((capCoordinateChart m hm a).right_inv hx).symm

/-- Generated by removing actual compact far-source images of BOTH whole bands.
The output controls whole BS, not only already-decoded rectangle inputs. -/
theorem exists_band_cap_control_neighborhood (m : ℕ) (hm : 0<m) (a : Fin 4) (y : ℝ)
    (hy : |y|≤endRadius m hm a) :
    ∃W : Set Space,IsOpen W ∧DoubleTwistSeifertGlobalPortSources.portGraph m hm a y∈W ∧
      ∀p : Fin 2,∀x∈trimmedBandSource m hm,finalBand m hm p x∈W →
        p=endBox m hm a ∧x∈(capCoordinateChart m hm a).target := by
  let U : Fin 2→Set E2:=fun p=>if p=endBox m hm a then (capCoordinateChart m hm a).target else ∅
  have hU : ∀p,IsOpen (U p) := by
    intro p
    by_cases hp : p=endBox m hm a
    · simpa only [U,ite_eq_left hp] using (capCoordinateChart m hm a).open_target
    · simp only [U,ite_eq_right hp]
      exact isOpen_empty
  let far : Set Space:=⋃p : Fin 2,finalBand m hm p ''(trimmedBandSource m hm \U p)
  have hfar : IsCompact far:=isCompact_iUnion (fun p : Fin 2=>
    ((trimmedBandSource_isCompact m hm).diff (hU p)).image (finalBand_contDiff m hm p).continuous)
  have haxis:=finalBand_full_axis m hm a y hy
  have hsource:=axisSource_mem_trimmedBandSource m hm a y hy
  have htarget : endCoordinates m hm a (y,0)∈(capCoordinateChart m hm a).target := by
    simpa only [capCoordinateChart_formula,neg_zero] using
      (capCoordinateChart m hm a).map_source (capCoordinateChart_axis_mem_source m hm a y hy)
  have hnot : DoubleTwistSeifertGlobalPortSources.portGraph m hm a y∉far := by
    intro hw
    obtain ⟨p,x,hx,he⟩:=mem_iUnion.mp hw
    by_cases hp : p=endBox m hm a
    · have hx0 : x=endCoordinates m hm a (y,0) :=
        (finalBand_injective m hm p) (he.trans (hp ▸haxis.symm))
      exact hx.2 (by simpa only [U,ite_eq_left hp,hx0] using htarget)
    · have hdis:=bandImages_pairwise_disjoint m hm hp
      exact Set.disjoint_left.mp hdis ⟨x,hx.1,he⟩ ⟨endCoordinates m hm a (y,0),hsource,haxis⟩
  refine ⟨farᶜ,hfar.isClosed.isOpen_compl,hnot,?_⟩
  intro p x hx hw
  have hin : x∈U p := by
    by_contra hn
    exact hw (mem_iUnion.mpr ⟨p,x,⟨hx,hn⟩,rfl⟩)
  have hp : p=endBox m hm a := by
    by_contra hn
    simp only [U,ite_eq_right hn,mem_empty_iff_false] at hin
  exact ⟨hp,by simpa only [U,ite_eq_left hp] using hin⟩

theorem worldGraph_graphInverse_of_normal_zero (m : ℕ) (hm : 0<m) (a : Fin 4) (w : Space)
    (hn : graphNormal m hm a w=0) : worldGraph m hm a (graphInverse m hm a w)=w := by
  have hL:=graphThickening_graphStraighten m hm a w
  rw [show graphStraighten m hm a w=![0,(graphInverse m hm a w).1,(graphInverse m hm a w).2] from
    by simp only [graphStraighten,hn]] at hL
  have he : graphThickening m hm a (![0,(graphInverse m hm a w).1,(graphInverse m hm a w).2] : Space)=
      worldGraph m hm a (graphInverse m hm a w) := by
    simp [graphThickening,worldGraph,DoubleTwistSeifertNegativeBowl.portFoldAmbient]
  exact he ▸hL

@[simp] theorem graphNormal_worldGraph (m : ℕ) (hm : 0<m) (a : Fin 4) (q : Pair) :
    graphNormal m hm a (worldGraph m hm a q)=0 :=
  congrArg (fun w : Space=>w 0) (graphStraighten_worldGraph m hm a q)

theorem portFoldInverse_reflected_graphInverse (m : ℕ) (hm : 0<m) (a : Fin 4) (w : Space) :
    DoubleTwistSeifertNegativeBowl.portFoldInverse m hm a w=reflectSecond (graphInverse m hm a w) := rfl

theorem worldGraph_bowl_iff_of_priority (m : ℕ) (hm : 0<m) (a : Fin 4) (q : Pair)
    (hp : PlanarLift.projection (worldGraph m hm a q)∈DoubleTwistSeifertNegativeBowl.bowlPortPriorityOpen m hm a) :
    worldGraph m hm a q∈DoubleTwistSeifertNegativeBowl.negativeBowlSet m hm ↔q.2≤0 := by
  constructor
  · intro hw
    simpa [worldGraph,DoubleTwistSeifertNegativeBowl.portFoldAmbient,
      DoubleTwistSeifertGlobalPortSources.frame] using hw.1
  · intro hz
    exact DoubleTwistSeifertNegativeBowl.portFold_mem_bowl_of_priority m hm a (q.1,-q.2)
      (neg_nonneg.mpr hz) hp

/-- Complete literal World germ, generated by compact far-source exclusion and the
actual selected defining function's open priority germ. No desired corridor input. -/
theorem exists_cap_world_germ (m : ℕ) (hm : 0<m) (a : Fin 4) (y : ℝ)
    (hy : |y|≤endRadius m hm a) :
    ∃W : Set Space,IsOpen W ∧DoubleTwistSeifertGlobalPortSources.portGraph m hm a y∈W ∧
      MapsTo (graphInverse m hm a) W (capCoordinateChart m hm a).source ∧
      ∀w∈W,w∈positiveCarrierSet m hm ↔graphNormal m hm a w=0 ∧
        ((graphInverse m hm a w).2≤0 ∨endCoordinates m hm a
          ((graphInverse m hm a w).1,-(graphInverse m hm a w).2)∈trimmedBandSource m hm) := by
  obtain ⟨W,hW,hWy,hControl⟩:=exists_band_cap_control_neighborhood m hm a y hy
  let P : Set Space:=PlanarLift.projection ⁻¹'DoubleTwistSeifertNegativeBowl.bowlPortPriorityOpen m hm a
  let Q : Set Space:=graphInverse m hm a ⁻¹'(capCoordinateChart m hm a).source
  have hP : IsOpen P:=(DoubleTwistSeifertNegativeBowl.bowlPortPriorityOpen_spec m hm a).1.preimage
    PlanarLift.projection.continuous
  have hQ : IsOpen Q:=(capCoordinateChart m hm a).open_source.preimage (graphInverse_contDiff m hm a).continuous
  have hgy : graphInverse m hm a (DoubleTwistSeifertGlobalPortSources.portGraph m hm a y)=(y,0) := by
    rw [portGraph_fold_axis m hm a y]
    simpa only [worldGraph,neg_zero] using graphInverse_worldGraph m hm a (y,0)
  have hPy : DoubleTwistSeifertGlobalPortSources.portGraph m hm a y∈P := by
    apply (DoubleTwistSeifertNegativeBowl.bowlPortPriorityOpen_spec m hm a).2.1
    rw [portGraph_fold_axis m hm a y]
    apply DoubleTwistSeifertNegativeBowl.portFold_projection_mem_priorityCompact m hm a (y,0)
    change (y,0)∈Icc (-3*endRadius m hm a/2) (3*endRadius m hm a/2) ×ˢ Icc (0:ℝ) (1/16)
    exact ⟨⟨by linarith [(abs_le.mp hy).1,endRadius_pos m hm a],
      by linarith [(abs_le.mp hy).2,endRadius_pos m hm a]⟩,by norm_num⟩
  have hQy : DoubleTwistSeifertGlobalPortSources.portGraph m hm a y∈Q := by
    change graphInverse m hm a _∈(capCoordinateChart m hm a).source
    rw [hgy]
    exact capCoordinateChart_axis_mem_source m hm a y hy
  refine ⟨W∩P∩Q,(hW.inter hP).inter hQ,⟨⟨hWy,hPy⟩,hQy⟩,fun _ hw=>hw.2,?_⟩
  intro w hw
  have hq : graphInverse m hm a w∈(capCoordinateChart m hm a).source:=hw.2
  have hguard:=capCoordinateChart_source_guard m hm a _ hq
  constructor
  · intro hWorld
    rcases hWorld with hBowl|hBands
    · have hfold:=DoubleTwistSeifertNegativeBowl.portFold_foldInverse_of_bowl_priority m hm a w hBowl hw.1.2
      rw [portFoldInverse_reflected_graphInverse] at hfold
      have he : worldGraph m hm a (graphInverse m hm a w)=w :=hfold
      refine ⟨?_,Or.inl hBowl.1⟩
      rw [←he,graphNormal_worldGraph]
    · obtain ⟨p,x,hx,he⟩:=mem_iUnion.mp hBands
      obtain ⟨hp,hxt⟩:=hControl p x hx (he ▸hw.1.1)
      let q:=(capCoordinateChart m hm a).symm x
      have hqs : q∈(capCoordinateChart m hm a).source:=(capCoordinateChart m hm a).map_target hxt
      have hg:=capCoordinateChart_source_guard m hm a q hqs
      have hxq : x=endCoordinates m hm a (q.1,-q.2):=capCoordinateChart_target_inverse m hm a x hxt
      have hF : worldGraph m hm a q=w := by
        rw [←finalBand_full_signed_cap m hm a q.1 q.2 hg.1.le hg.2.1.le,←hxq,←hp]
        exact he
      have hqi : graphInverse m hm a w=q :=by rw [←hF,graphInverse_worldGraph]
      refine ⟨?_,Or.inr ?_⟩
      · rw [←hF,graphNormal_worldGraph]
      · rw [hqi,←hxq]
        exact hx
  · rintro ⟨hn,hSource⟩
    have he:=worldGraph_graphInverse_of_normal_zero m hm a w hn
    rcases hSource with hz|hBS
    · apply Or.inl
      rw [←he]
      apply (worldGraph_bowl_iff_of_priority m hm a (graphInverse m hm a w) ?_).mpr hz
      rw [he]
      exact hw.1.2
    · apply Or.inr
      apply mem_iUnion.mpr
      refine ⟨endBox m hm a,endCoordinates m hm a
        ((graphInverse m hm a w).1,-(graphInverse m hm a w).2),hBS,?_⟩
      exact (finalBand_full_signed_cap m hm a _ _ hguard.1.le hguard.2.1.le).trans he

/-- Each of the eight endpoint neighborhoods has a proved WHOLE World half-plane
iff. Compact source exclusion is generated above; the F inverse is actual IFT. -/
theorem exists_endpoint_world_germ (m : ℕ) (hm : 0<m) (a : Fin 4) (eta : Fin 2) :
    ∃W : Set Space,IsOpen W ∧worldGraph m hm a (endpointAnchor m hm a eta)∈W ∧
      MapsTo (graphInverse m hm a) W (endpointPairChart m hm a eta).source ∧
      ∀w∈W,w∈positiveCarrierSet m hm ↔graphNormal m hm a w=0 ∧
        0≤endpointF m hm a eta (graphInverse m hm a w) := by
  have hR:=endRadius_pos m hm a
  have hy : |(endpointAnchor m hm a eta).1|≤endRadius m hm a :=by
    fin_cases eta <;>simp [endpointAnchor,endTransitionAnchor,strandSign,abs_of_pos hR]
  obtain ⟨W,hW,hWy,_,hWG⟩:=exists_cap_world_germ m hm a (endpointAnchor m hm a eta).1 hy
  let Q : Set Space:=graphInverse m hm a ⁻¹'(endpointPairChart m hm a eta).source
  have hQ : IsOpen Q:=(endpointPairChart m hm a eta).open_source.preimage
    (graphInverse_contDiff m hm a).continuous
  have he : worldGraph m hm a (endpointAnchor m hm a eta)=
      DoubleTwistSeifertGlobalPortSources.portGraph m hm a (endpointAnchor m hm a eta).1 := by
    simp only [worldGraph,endpointAnchor,endTransitionAnchor,neg_zero,←portGraph_fold_axis]
  refine ⟨W∩Q,hW.inter hQ,⟨he.symm ▸hWy,?_⟩,fun _ hw=>hw.2,?_⟩
  · change graphInverse m hm a (worldGraph m hm a (endpointAnchor m hm a eta))∈
      (endpointPairChart m hm a eta).source
    rw [graphInverse_worldGraph]
    exact endpointPairChart_anchor m hm a eta
  · intro w hw
    rw [hWG w hw.1,endpoint_graph_source_iff m hm a eta (graphInverse m hm a w) hw.2]

def endpointWorldOpen (m : ℕ) (hm : 0<m) (a : Fin 4) (eta : Fin 2) : Set Space :=
  (exists_endpoint_world_germ m hm a eta).choose

theorem endpointWorldOpen_spec (m : ℕ) (hm : 0<m) (a : Fin 4) (eta : Fin 2) :
    IsOpen (endpointWorldOpen m hm a eta) ∧worldGraph m hm a (endpointAnchor m hm a eta)∈endpointWorldOpen m hm a eta ∧
      MapsTo (graphInverse m hm a) (endpointWorldOpen m hm a eta) (endpointPairChart m hm a eta).source ∧
      ∀w∈endpointWorldOpen m hm a eta,w∈positiveCarrierSet m hm ↔graphNormal m hm a w=0 ∧
        0≤endpointF m hm a eta (graphInverse m hm a w) :=
  (exists_endpoint_world_germ m hm a eta).choose_spec

def endpointAmbientChart (m : ℕ) (hm : 0<m) (a : Fin 4) (eta : Fin 2) :
    PartialDiffeomorph 𝓘(ℝ,Space) 𝓘(ℝ,Space) Space Space ∞ :=
  restrictEuclideanPartialDiffeomorph (endpointUnrestrictedAmbientChart m hm a eta)
    (endpointWorldOpen m hm a eta) (endpointWorldOpen_spec m hm a eta).1

theorem endpointAmbientChart_source (m : ℕ) (hm : 0<m) (a : Fin 4) (eta : Fin 2) :
    (endpointAmbientChart m hm a eta).source=endpointWorldOpen m hm a eta := by
  ext w
  change (w∈(endpointUnrestrictedAmbientChart m hm a eta).source ∧w∈endpointWorldOpen m hm a eta)↔_
  rw [endpointUnrestrictedAmbientChart_source]
  constructor
  · exact And.right
  · intro hw
    exact ⟨(endpointWorldOpen_spec m hm a eta).2.2.1 hw,hw⟩

theorem endpointAmbientChart_anchor (m : ℕ) (hm : 0<m) (a : Fin 4) (eta : Fin 2) :
    worldGraph m hm a (endpointAnchor m hm a eta)∈(endpointAmbientChart m hm a eta).source := by
  rw [endpointAmbientChart_source]
  exact (endpointWorldOpen_spec m hm a eta).2.1

theorem endpointAmbientChart_formula (m : ℕ) (hm : 0<m) (a : Fin 4) (eta : Fin 2) (w : Space) :
    endpointAmbientChart m hm a eta w=
      ![graphNormal m hm a w,endpointF m hm a eta (graphInverse m hm a w),(graphInverse m hm a w).1] :=
  endpointUnrestrictedAmbientChart_formula m hm a eta w

theorem endpoint_whole_world_iff (m : ℕ) (hm : 0<m) (a : Fin 4) (eta : Fin 2) (w : Space)
    (hw : w∈(endpointAmbientChart m hm a eta).source) :
    w∈positiveCarrierSet m hm ↔endpointAmbientChart m hm a eta w 0=0 ∧
      0≤endpointAmbientChart m hm a eta w 1 := by
  rw [endpointAmbientChart_source] at hw
  simpa only [endpointAmbientChart_formula,Matrix.cons_val_zero,Matrix.cons_val_one] using
    (endpointWorldOpen_spec m hm a eta).2.2.2 w hw

theorem endpointAmbientChart_left_inv (m : ℕ) (hm : 0<m) (a : Fin 4) (eta : Fin 2) (w : Space)
    (hw : w∈(endpointAmbientChart m hm a eta).source) :
    (endpointAmbientChart m hm a eta).symm (endpointAmbientChart m hm a eta w)=w :=
  (endpointAmbientChart m hm a eta).left_inv hw

theorem endpointAmbientChart_right_inv (m : ℕ) (hm : 0<m) (a : Fin 4) (eta : Fin 2) (u : Space)
    (hu : u∈(endpointAmbientChart m hm a eta).target) :
    endpointAmbientChart m hm a eta ((endpointAmbientChart m hm a eta).symm u)=u :=
  (endpointAmbientChart m hm a eta).right_inv hu

theorem endpointAmbientChart_map_source (m : ℕ) (hm : 0<m) (a : Fin 4) (eta : Fin 2) :
    MapsTo (endpointAmbientChart m hm a eta) (endpointAmbientChart m hm a eta).source
      (endpointAmbientChart m hm a eta).target :=fun _ hw=>(endpointAmbientChart m hm a eta).map_source hw

theorem endpointAmbientChart_map_target (m : ℕ) (hm : 0<m) (a : Fin 4) (eta : Fin 2) :
    MapsTo (endpointAmbientChart m hm a eta).symm (endpointAmbientChart m hm a eta).target
      (endpointAmbientChart m hm a eta).source :=fun _ hu=>(endpointAmbientChart m hm a eta).map_target hu

theorem endpointAmbientChart_inverse_formula (m : ℕ) (hm : 0<m) (a : Fin 4) (eta : Fin 2) (u : Space) :
    let q:=(endpointPairChart m hm a eta).symm (u 1,u 2)
    (endpointAmbientChart m hm a eta).symm u=
      DoubleTwistSeifertGlobalPortSources.frame m hm a (attachingSides a)
        ![q.1,DoubleTwistSeifertOuterPlanarCarrier.insideSign a*q.2^2+u 0,q.2] :=rfl

private theorem cap_graph_source_of_margin (m : ℕ) (hm : 0<m) (a : Fin 4) (q : Pair)
    (hq : q∈(capCoordinateChart m hm a).source)
    (hC : |q.1|<cosineCoordinate m (endPhaseParameter m hm a (q.1,-q.2))) :
    q.2≤0 ∨endCoordinates m hm a (q.1,-q.2)∈trimmedBandSource m hm := by
  by_cases hz : q.2≤0
  · exact Or.inl hz
  · right
    have hg:=capCoordinateChart_source_guard m hm a q hq
    have hrect:=DoubleTwistSeifertPositivePortMotion.fullSignedCap_mem_closedEndRectangle m hm a q.1 (-q.2)
      hg.1.le (by simpa only [abs_neg] using hg.2.1.le)
    have hside:=endDiskSide_cosine_iff m hm a (q.1,-q.2) hrect
    have hG : cosineCoordinate m (endPhaseParameter m hm a (q.1,-q.2))<
        capGap (endRadius m hm a) (endRadius m hm a/2) q.1 := by
      apply lt_of_not_ge
      intro hn
      exact hz (neg_nonneg.mp (hside.mpr hn))
    apply (endCoordinates_trim_iff m hm a (q.1,-q.2) hrect).mpr
    have hyR : |q.1|≤endRadius m hm a := by
      by_contra hn
      have hout:=capGap_outside (endRadius m hm a) (endRadius m hm a/2)
        (endRadius_pos m hm a) q.1 (le_of_not_ge hn)
      rw [hout] at hG
      exact (not_lt_of_ge hC.le) hG
    exact ⟨hyR,hC.le,hG.le⟩

/-- Every actual interior attaching-axis point has a whole open graph germ on
both signs of height. Axis height zero is not a native boundary criterion. -/
theorem seamInterior_exists_world_germ (m : ℕ) (hm : 0<m) (a : Fin 4) (y : ℝ)
    (hy : |y|<endRadius m hm a) :
    ∃(W : Set Space)(U : Set Pair),IsOpen W ∧IsOpen U ∧
      worldGraph m hm a (y,0)∈W ∧(y,0)∈U ∧MapsTo (worldGraph m hm a) U W ∧
      W∩positiveCarrierSet m hm=worldGraph m hm a ''U ∧
      MapsTo (graphInverse m hm a) (W∩positiveCarrierSet m hm) U := by
  obtain ⟨W,hW,hWy,hqW,hWG⟩:=exists_cap_world_germ m hm a y hy.le
  let K : Set Space:={w | |(graphInverse m hm a w).1|<cosineCoordinate m
    (endPhaseParameter m hm a ((graphInverse m hm a w).1,-(graphInverse m hm a w).2))}
  have hK : IsOpen K:=isOpen_lt (graphInverse_contDiff m hm a).continuous.fst.abs
    (((cosineCoordinate_smooth m).comp ((endPhaseParameter_smooth m hm a).comp
      ((graphInverse_contDiff m hm a).fst.prodMk (graphInverse_contDiff m hm a).snd.neg))).continuous)
  have hKaxis : worldGraph m hm a (y,0)∈K := by
    change |(graphInverse m hm a (worldGraph m hm a (y,0))).1|<cosineCoordinate m
      (endPhaseParameter m hm a ((graphInverse m hm a (worldGraph m hm a (y,0))).1,
        -(graphInverse m hm a (worldGraph m hm a (y,0))).2))
    rw [graphInverse_worldGraph]
    simp only [endPhaseParameter,neg_zero,mul_zero,add_zero]
    rw [endClock_cosine m hm a y (by linarith [endRadius_pos m hm a])]
    exact DoubleTwistSeifertBandDomain.capGap_gt_abs _ (endRadius_pos m hm a) y hy
  have hWaxis : worldGraph m hm a (y,0)∈W := by
    have he : worldGraph m hm a (y,0)=DoubleTwistSeifertGlobalPortSources.portGraph m hm a y :=by
      simp only [worldGraph,neg_zero,←portGraph_fold_axis]
    exact he.symm ▸hWy
  let V:=W∩K
  have hV : IsOpen V:=hW.inter hK
  have hVaxis : worldGraph m hm a (y,0)∈V:=⟨hWaxis,hKaxis⟩
  have hWorld : ∀w∈V,w∈positiveCarrierSet m hm ↔graphNormal m hm a w=0 := by
    intro w hw
    rw [hWG w hw.1]
    have hSrc:=cap_graph_source_of_margin m hm a (graphInverse m hm a w) (hqW hw.1) hw.2
    exact and_iff_left hSrc
  let U:=worldGraph m hm a ⁻¹'V
  refine ⟨V,U,hV,hV.preimage (worldGraph_contDiff m hm a).continuous,hVaxis,hVaxis,fun _ h=>h,?_,?_⟩
  · ext w
    constructor
    · rintro ⟨hw,hWorldW⟩
      have he:=worldGraph_graphInverse_of_normal_zero m hm a w ((hWorld w hw).mp hWorldW)
      have hUq : graphInverse m hm a w∈U :=by
        change worldGraph m hm a (graphInverse m hm a w)∈V
        rw [he]
        exact hw
      exact ⟨graphInverse m hm a w,hUq,he⟩
    · rintro ⟨q,hq,rfl⟩
      exact ⟨hq,(hWorld _ hq).mpr (graphNormal_worldGraph m hm a q)⟩
  · intro w hw
    have he:=worldGraph_graphInverse_of_normal_zero m hm a w ((hWorld w hw.1).mp hw.2)
    change worldGraph m hm a (graphInverse m hm a w)∈V
    rw [he]
    exact hw.1

def ambientSurfaceSlice (u : E2) : Space:=![0,u 0,u 1]

def ambientSurfaceCoordinates (w : Space) : E2:=WithLp.toLp 2 ![w 1,w 2]

theorem ambientSurfaceSlice_contDiff : ContDiff ℝ ∞ ambientSurfaceSlice := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · exact contDiff_const
  · exact (PiLp.proj 2 (fun _ : Fin 2=>ℝ) 0 : E2→L[ℝ]ℝ).contDiff
  · exact (PiLp.proj 2 (fun _ : Fin 2=>ℝ) 1 : E2→L[ℝ]ℝ).contDiff

theorem ambientSurfaceCoordinates_contDiff : ContDiff ℝ ∞ ambientSurfaceCoordinates :=
  pairEuclidean.contDiff.comp ((contDiff_apply ℝ ℝ 1).prodMk (contDiff_apply ℝ ℝ 2))

def endpointRawForward (m : ℕ) (hm : 0<m) (a : Fin 4) (eta : Fin 2) (w : Space) : E2:=
  ambientSurfaceCoordinates (endpointAmbientChart m hm a eta w)

def endpointRawInverse (m : ℕ) (hm : 0<m) (a : Fin 4) (eta : Fin 2) (u : E2) : Space:=
  (endpointAmbientChart m hm a eta).symm (ambientSurfaceSlice u)

def endpointCoordinateOpen (m : ℕ) (hm : 0<m) (a : Fin 4) (eta : Fin 2) : Set E2:=
  ambientSurfaceSlice ⁻¹'(endpointAmbientChart m hm a eta).target

theorem endpointCoordinateOpen_isOpen (m : ℕ) (hm : 0<m) (a : Fin 4) (eta : Fin 2) :
    IsOpen (endpointCoordinateOpen m hm a eta) :=
  (endpointAmbientChart m hm a eta).open_target.preimage ambientSurfaceSlice_contDiff.continuous

theorem endpointRawForward_contDiffOn (m : ℕ) (hm : 0<m) (a : Fin 4) (eta : Fin 2) :
    ContDiffOn ℝ ∞ (endpointRawForward m hm a eta) (endpointAmbientChart m hm a eta).source :=
  ambientSurfaceCoordinates_contDiff.comp_contDiffOn (endpointAmbientChart m hm a eta).contMDiffOn.contDiffOn

theorem endpointRawInverse_contDiffOn (m : ℕ) (hm : 0<m) (a : Fin 4) (eta : Fin 2) :
    ContDiffOn ℝ ∞ (endpointRawInverse m hm a eta) (endpointCoordinateOpen m hm a eta) :=
  (endpointAmbientChart m hm a eta).symm.contMDiffOn.contDiffOn.comp
    ambientSurfaceSlice_contDiff.contDiffOn (fun _ hu=>hu)

theorem endpointRawForward_inverse (m : ℕ) (hm : 0<m) (a : Fin 4) (eta : Fin 2) (u : E2)
    (hu : u∈endpointCoordinateOpen m hm a eta) :
    endpointRawForward m hm a eta (endpointRawInverse m hm a eta u)=u := by
  have he:=(endpointAmbientChart m hm a eta).right_inv hu
  ext i
  fin_cases i
  · exact congrArg (fun w : Space=>w 1) he
  · exact congrArg (fun w : Space=>w 2) he

theorem endpointRawForward_slice_of_world (m : ℕ) (hm : 0<m) (a : Fin 4) (eta : Fin 2) (w : PositiveCarrier m hm)
    (hw : (w : Space)∈(endpointAmbientChart m hm a eta).source) :
    ambientSurfaceSlice (endpointRawForward m hm a eta w)=endpointAmbientChart m hm a eta w := by
  have hn:=((endpoint_whole_world_iff m hm a eta w hw).mp w.property).1
  ext i
  fin_cases i
  · exact hn.symm
  · rfl
  · rfl

theorem endpointRawInverse_forward (m : ℕ) (hm : 0<m) (a : Fin 4) (eta : Fin 2) (w : PositiveCarrier m hm)
    (hw : (w : Space)∈(endpointAmbientChart m hm a eta).source) :
    endpointRawInverse m hm a eta (endpointRawForward m hm a eta w)=(w : Space) := by
  change (endpointAmbientChart m hm a eta).symm (ambientSurfaceSlice (endpointRawForward m hm a eta w))=(w : Space)
  rw [endpointRawForward_slice_of_world m hm a eta w hw]
  exact (endpointAmbientChart m hm a eta).left_inv hw

theorem endpointRawInverse_mem (m : ℕ) (hm : 0<m) (a : Fin 4) (eta : Fin 2) (u : E2)
    (hu : u∈endpointCoordinateOpen m hm a eta) (h0 : 0≤u 0) :
    endpointRawInverse m hm a eta u∈positiveCarrierSet m hm := by
  have ht : ambientSurfaceSlice u∈(endpointAmbientChart m hm a eta).target:=hu
  have hx:=(endpointAmbientChart m hm a eta).map_target ht
  apply (endpoint_whole_world_iff m hm a eta _ hx).mpr
  have he:=(endpointAmbientChart m hm a eta).right_inv ht
  refine ⟨?_,?_⟩
  · exact congrArg (fun w : Space=>w 0) he
  · have h1:=congrArg (fun w : Space=>w 1) he
    change endpointAmbientChart m hm a eta (endpointRawInverse m hm a eta u) 1=u 0 at h1
    change 0≤endpointAmbientChart m hm a eta (endpointRawInverse m hm a eta u) 1
    rw [h1]
    exact h0

def positiveBase (m : ℕ) (hm : 0<m) : PositiveCarrier m hm :=
  ⟨(DoubleTwistSeifertNegativeBowl.bowlBoundaryCircle m hm 1 : Space),
    Or.inl (DoubleTwistSeifertNegativeBowl.bowlBoundaryCircle m hm 1).property⟩

def endpointNativeInverse (m : ℕ) (hm : 0<m) (a : Fin 4) (eta : Fin 2) (u : NativeHalfSpace) : PositiveCarrier m hm := by
  classical
  exact if hu : (𝓡∂ 2) u∈endpointCoordinateOpen m hm a eta then
    ⟨endpointRawInverse m hm a eta ((𝓡∂ 2) u),endpointRawInverse_mem m hm a eta _ hu u.property⟩
  else positiveBase m hm

theorem endpointNativeInverse_ambient (m : ℕ) (hm : 0<m) (a : Fin 4) (eta : Fin 2) (u : NativeHalfSpace)
    (hu : (𝓡∂ 2) u∈endpointCoordinateOpen m hm a eta) :
    (endpointNativeInverse m hm a eta u : Space)=endpointRawInverse m hm a eta ((𝓡∂ 2) u) := by
  simp only [endpointNativeInverse,dite_eq_left hu]

theorem endpointNativeForward_model (m : ℕ) (hm : 0<m) (a : Fin 4) (eta : Fin 2) (w : PositiveCarrier m hm)
    (hw : (w : Space)∈(endpointAmbientChart m hm a eta).source) :
    (𝓡∂ 2) ((𝓡∂ 2).symm (endpointRawForward m hm a eta w))=endpointRawForward m hm a eta w := by
  apply (𝓡∂ 2).right_inv
  rw [range_modelWithCornersEuclideanHalfSpace]
  exact ((endpoint_whole_world_iff m hm a eta w hw).mp w.property).2

def endpointNativeChart (m : ℕ) (hm : 0<m) (a : Fin 4) (eta : Fin 2) :
    OpenPartialHomeomorph (PositiveCarrier m hm) NativeHalfSpace where
  toFun w:=(𝓡∂ 2).symm (endpointRawForward m hm a eta w)
  invFun:=endpointNativeInverse m hm a eta
  source:={w : PositiveCarrier m hm | (w : Space)∈(endpointAmbientChart m hm a eta).source}
  target:={u : NativeHalfSpace | (𝓡∂ 2) u∈endpointCoordinateOpen m hm a eta}
  map_source':=by
    intro w hw
    change (𝓡∂ 2) ((𝓡∂ 2).symm (endpointRawForward m hm a eta w))∈endpointCoordinateOpen m hm a eta
    rw [endpointNativeForward_model m hm a eta w hw]
    change ambientSurfaceSlice (endpointRawForward m hm a eta w)∈(endpointAmbientChart m hm a eta).target
    rw [endpointRawForward_slice_of_world m hm a eta w hw]
    exact (endpointAmbientChart m hm a eta).map_source hw
  map_target':=by
    intro u hu
    change (endpointNativeInverse m hm a eta u : Space)∈(endpointAmbientChart m hm a eta).source
    rw [endpointNativeInverse_ambient m hm a eta u hu]
    exact (endpointAmbientChart m hm a eta).map_target hu
  left_inv':=by
    intro w hw
    apply Subtype.ext
    have ht : (𝓡∂ 2) ((𝓡∂ 2).symm (endpointRawForward m hm a eta w))∈endpointCoordinateOpen m hm a eta := by
      rw [endpointNativeForward_model m hm a eta w hw]
      change ambientSurfaceSlice (endpointRawForward m hm a eta w)∈(endpointAmbientChart m hm a eta).target
      rw [endpointRawForward_slice_of_world m hm a eta w hw]
      exact (endpointAmbientChart m hm a eta).map_source hw
    rw [endpointNativeInverse_ambient m hm a eta _ ht,endpointNativeForward_model m hm a eta w hw]
    exact endpointRawInverse_forward m hm a eta w hw
  right_inv':=by
    intro u hu
    rw [endpointNativeInverse_ambient m hm a eta u hu,endpointRawForward_inverse m hm a eta _ hu]
    exact (𝓡∂ 2).left_inv u
  open_source:=(endpointAmbientChart m hm a eta).open_source.preimage continuous_subtype_val
  open_target:=(endpointCoordinateOpen_isOpen m hm a eta).preimage (𝓡∂ 2).continuous_toFun
  continuousOn_toFun:=by
    have hI : Continuous (𝓡∂ 2).symm:=by fun_prop
    exact hI.comp_continuousOn ((endpointRawForward_contDiffOn m hm a eta).continuousOn.comp
      continuous_subtype_val.continuousOn (fun _ hw=>hw))
  continuousOn_invFun:=by
    have hraw : ContinuousOn (fun u : NativeHalfSpace=>endpointRawInverse m hm a eta ((𝓡∂ 2) u))
        {u : NativeHalfSpace | (𝓡∂ 2) u∈endpointCoordinateOpen m hm a eta} :=
      (endpointRawInverse_contDiffOn m hm a eta).continuousOn.comp
        (𝓡∂ 2).continuous_toFun.continuousOn (fun _ hu=>hu)
    have hv : ContinuousOn (fun u : NativeHalfSpace=>(endpointNativeInverse m hm a eta u : Space))
        {u : NativeHalfSpace | (𝓡∂ 2) u∈endpointCoordinateOpen m hm a eta} :=
      hraw.congr (fun u hu=>endpointNativeInverse_ambient m hm a eta u hu)
    exact Topology.IsInducing.subtypeVal.continuousOn_iff.mpr hv

theorem endpointNativeChart_symm_ambient (m : ℕ) (hm : 0<m) (a : Fin 4) (eta : Fin 2) (u : NativeHalfSpace)
    (hu : u∈(endpointNativeChart m hm a eta).target) :
    ((endpointNativeChart m hm a eta).symm u : Space)=endpointRawInverse m hm a eta ((𝓡∂ 2) u) :=
  endpointNativeInverse_ambient m hm a eta u hu

@[simp] theorem endpointNativeChart_source (m : ℕ) (hm : 0<m) (a : Fin 4) (eta : Fin 2) :
    (endpointNativeChart m hm a eta).source=Subtype.val ⁻¹'(endpointAmbientChart m hm a eta).source :=rfl

@[simp] theorem endpointNativeChart_target (m : ℕ) (hm : 0<m) (a : Fin 4) (eta : Fin 2) :
    (endpointNativeChart m hm a eta).target=(𝓡∂ 2) ⁻¹'endpointCoordinateOpen m hm a eta :=rfl

theorem endpointNativeChart_model (m : ℕ) (hm : 0<m) (a : Fin 4) (eta : Fin 2) (w : PositiveCarrier m hm)
    (hw : w∈(endpointNativeChart m hm a eta).source) :
    (𝓡∂ 2) (endpointNativeChart m hm a eta w)=endpointRawForward m hm a eta w :=
  endpointNativeForward_model m hm a eta w hw

@[simp] theorem endpointF_anchor_zero (m : ℕ) (hm : 0<m) (a : Fin 4) (eta : Fin 2) :
    endpointF m hm a eta (endpointAnchor m hm a eta)=0 := by
  have he : reflectSecond (endpointAnchor m hm a eta)=endTransitionAnchor m hm a eta :=by
    simp [reflectSecond_apply,endpointAnchor,endTransitionAnchor]
  change endFreeBoundaryFunction m hm a eta (reflectSecond (endpointAnchor m hm a eta))=0
  rw [he]
  exact endFreeBoundaryFunction_anchor_zero m hm a eta

theorem endpointAnchor_mem_world (m : ℕ) (hm : 0<m) (a : Fin 4) (eta : Fin 2) :
    worldGraph m hm a (endpointAnchor m hm a eta)∈positiveCarrierSet m hm := by
  apply (endpoint_whole_world_iff m hm a eta _ (endpointAmbientChart_anchor m hm a eta)).mpr
  simp only [endpointAmbientChart_formula,Matrix.cons_val_zero,Matrix.cons_val_one,
    graphNormal_worldGraph,graphInverse_worldGraph,endpointF_anchor_zero,le_refl,true_and]

def endpointCarrierPoint (m : ℕ) (hm : 0<m) (a : Fin 4) (eta : Fin 2) : PositiveCarrier m hm :=
  ⟨worldGraph m hm a (endpointAnchor m hm a eta),endpointAnchor_mem_world m hm a eta⟩

theorem endpointNativeChart_mem_source (m : ℕ) (hm : 0<m) (a : Fin 4) (eta : Fin 2) :
    endpointCarrierPoint m hm a eta∈(endpointNativeChart m hm a eta).source :=
  endpointAmbientChart_anchor m hm a eta

theorem endpointNativeChart_center (m : ℕ) (hm : 0<m) (a : Fin 4) (eta : Fin 2) :
    (𝓡∂ 2) (endpointNativeChart m hm a eta (endpointCarrierPoint m hm a eta))=
      pairEuclidean (0,(endpointAnchor m hm a eta).1) := by
  rw [endpointNativeChart_model m hm a eta _ (endpointNativeChart_mem_source m hm a eta)]
  change ambientSurfaceCoordinates (endpointAmbientChart m hm a eta (worldGraph m hm a (endpointAnchor m hm a eta)))=_
  rw [endpointAmbientChart_formula,graphInverse_worldGraph,graphNormal_worldGraph,endpointF_anchor_zero]
  rfl

theorem endpointNativeChart_symm_ambient_contMDiffOn (m : ℕ) (hm : 0<m) (a : Fin 4) (eta : Fin 2) :
    ContMDiffOn (𝓡∂ 2) 𝓘(ℝ,Space) ∞
      (fun u : NativeHalfSpace=>((endpointNativeChart m hm a eta).symm u : Space))
      (endpointNativeChart m hm a eta).target := by
  have hmod : ContMDiff (𝓡∂ 2) 𝓘(ℝ,E2) ∞ (𝓡∂ 2):=(𝓡∂ 2).contMDiff
  have hraw : ContMDiffOn (𝓡∂ 2) 𝓘(ℝ,Space) ∞
      (fun u : NativeHalfSpace=>endpointRawInverse m hm a eta ((𝓡∂ 2) u))
      (endpointNativeChart m hm a eta).target :=
    (endpointRawInverse_contDiffOn m hm a eta).contMDiffOn.comp hmod.contMDiffOn (fun _ hu=>hu)
  exact hraw.congr (fun u hu=>endpointNativeChart_symm_ambient m hm a eta u hu)

private theorem endCoordinates_unique_of_projection (m : ℕ) (hm : 0<m) (p : Fin 2) (x : E2) (a : Fin 4) (y : ℝ)
    (hBox : endBox m hm a=p) (hy : |y|≤endRadius m hm a)
    (hP : PlanarLift.projection (preBand m hm p x)=endPlaneForward m hm a (y,0)) :
    x=endCoordinates m hm a (y,0) := by
  rw [preBand_projection_eq] at hP
  have h0:=congrArg (fun v : Fin 2→ℝ=>v 0) hP
  have h1:=congrArg (fun v : Fin 2→ℝ=>v 1) hP
  change physicalTranslation m p 0+x 0=physicalTranslation m (endBox m hm a) 0+
    endClock m hm a y+strandSign (attachingSides a)*0 at h0
  change physicalTranslation m p 1+physicalY m x=physicalTranslation m (endBox m hm a) 1+y at h1
  rw [hBox,mul_zero,add_zero] at h0
  rw [hBox] at h1
  have hs:=add_left_cancel h0
  have hY:=add_left_cancel h1
  have hc : cosineCoordinate m (x 0)≠0 :=by
    rw [hs,endClock_cosine m hm a y (by linarith [endRadius_pos m hm a])]
    exact (capGap_pos _ _ (by linarith [endRadius_pos m hm a]) y).ne'
  ext i
  fin_cases i
  · rw [endCoordinates_formula]
    change x 0=endClock m hm a y+strandSign (attachingSides a)*0
    simpa only [mul_zero,add_zero] using hs
  · rw [endCoordinates_formula]
    change x 1=y/cosineCoordinate m (endPhaseParameter m hm a (y,0))
    simp only [endPhaseParameter,mul_zero,add_zero]
    rw [←hs]
    apply (eq_div_iff hc).mpr
    exact hY

/-- Every first trimming-gate level equality is an actual attaching-axis point.
The proof uses the TRUE global half-cell inverse, including its topological endpoints. -/
theorem firstGate_level_mem_attachingAxes (m : ℕ) (hm : 0<m) (p : Fin 2) (x : E2)
    (hx : x∈trimmedBandSource m hm) (hs : x 0≤firstClock m hm)
    (hy : |physicalY m x|≤firstRadius m hm)
    (hC : cosineCoordinate m (x 0)=capGap (firstRadius m hm) (firstRadius m hm/2) (physicalY m x)) :
    finalBand m hm p x∈attachingAxes m hm := by
  let a:=DoubleTwistSeifertOuterPlanarCarrier.firstCapIndex p
  have hBox : endBox m hm a=p:=firstCapIndex_endBox m hm p
  have hR : endRadius m hm a=firstRadius m hm:=DoubleTwistSeifertOuterPlanarCarrier.firstCapIndex_radius m hm p
  have hyR : |physicalY m x|≤endRadius m hm a:=hR.symm ▸hy
  have hquarter:=trimmed_clock_quarter_bounds m hm x hx
  have hsI : x 0∈Icc (0:ℝ) (1/2):=⟨by linarith,by rw [←firstClock_eq m hm];exact hs⟩
  have hInv:=DoubleTwistSeifertOuterPlanarCarrier.firstInverse_halfCos (x 0) hsI
  rw [←DoubleTwistSeifertOuterPlanarCarrier.cosine_firstCell m hm (x 0) ⟨hsI.1,by linarith [hsI.2]⟩,hC] at hInv
  have hRow : PlanarLift.projection (preBand m hm p x)=
      DoubleTwistSeifertOuterPlanarCarrier.firstRowPoint m hm p (physicalY m x) :=by
    rw [preBand_projection_eq]
    change DoubleTwistSeifertOuterPlanarCarrier.physicalSheetPoint m p (x 0) (physicalY m x)=
      DoubleTwistSeifertOuterPlanarCarrier.physicalSheetPoint m p
        (DoubleTwistSeifertOuterPlanarCarrier.firstInverse
          (capGap (firstRadius m hm) (firstRadius m hm/2) (physicalY m x))) (physicalY m x)
    rw [hInv]
  have hPlane : PlanarLift.projection (preBand m hm p x)=endPlaneForward m hm a (physicalY m x,0) :=
    hRow.trans ((DoubleTwistSeifertOuterPlanarCarrier.firstRowPoint_eq_localCap m hm p _).trans
      (DoubleTwistSeifertOuterPlanarCarrier.endPlaneForward_localCapPoint m hm a _ 0
        (by linarith [endRadius_pos m hm a])).symm)
  have he:=endCoordinates_unique_of_projection m hm p x a (physicalY m x) hBox hyR hPlane
  apply mem_iUnion.mpr
  refine ⟨a,physicalY m x,abs_le.mp hyR,?_⟩
  have hSame:=congrArg (finalBand m hm p) he
  have hEnd : finalBand m hm p (endCoordinates m hm a (physicalY m x,0))=
      DoubleTwistSeifertGlobalPortSources.portGraph m hm a (physicalY m x) :=by
    rw [←hBox]
    exact finalBand_full_axis m hm a _ hyR
  exact (hSame.trans hEnd).symm

theorem lastGate_level_mem_attachingAxes (m : ℕ) (hm : 0<m) (p : Fin 2) (x : E2)
    (hx : x∈trimmedBandSource m hm) (hs : lastClock m hm≤x 0)
    (hy : |physicalY m x|≤lastRadius m hm)
    (hC : cosineCoordinate m (x 0)=capGap (lastRadius m hm) (lastRadius m hm/2) (physicalY m x)) :
    finalBand m hm p x∈attachingAxes m hm := by
  let a:=DoubleTwistSeifertOuterPlanarCarrier.lastCapIndex p
  have hBox : endBox m hm a=p:=lastCapIndex_endBox m hm p
  have hR : endRadius m hm a=lastRadius m hm:=DoubleTwistSeifertOuterPlanarCarrier.lastCapIndex_radius m hm p
  have hyR : |physicalY m x|≤endRadius m hm a:=hR.symm ▸hy
  have hquarter:=trimmed_clock_quarter_bounds m hm x hx
  have hsI : 2*(m:ℝ)-x 0∈Icc (0:ℝ) (1/2):=by
    constructor
    · linarith [hquarter.2]
    · rw [lastClock_eq] at hs
      linarith
  have hInv : DoubleTwistSeifertOuterPlanarCarrier.lastInverse m (cosineCoordinate m (x 0))=x 0 :=by
    rw [DoubleTwistSeifertOuterPlanarCarrier.cosine_lastCell m hm (x 0)
      ⟨by linarith [hsI.2],by linarith [hsI.1]⟩,
      DoubleTwistSeifertOuterPlanarCarrier.lastInverse,
      DoubleTwistSeifertOuterPlanarCarrier.firstInverse_halfCos _ hsI]
    ring
  rw [hC] at hInv
  have hRow : PlanarLift.projection (preBand m hm p x)=
      DoubleTwistSeifertOuterPlanarCarrier.lastRowPoint m hm p (physicalY m x) :=by
    rw [preBand_projection_eq]
    change DoubleTwistSeifertOuterPlanarCarrier.physicalSheetPoint m p (x 0) (physicalY m x)=
      DoubleTwistSeifertOuterPlanarCarrier.physicalSheetPoint m p
        (DoubleTwistSeifertOuterPlanarCarrier.lastInverse m
          (capGap (lastRadius m hm) (lastRadius m hm/2) (physicalY m x))) (physicalY m x)
    rw [hInv]
  have hPlane : PlanarLift.projection (preBand m hm p x)=endPlaneForward m hm a (physicalY m x,0) :=
    hRow.trans ((DoubleTwistSeifertOuterPlanarCarrier.lastRowPoint_eq_localCap m hm p _).trans
      (DoubleTwistSeifertOuterPlanarCarrier.endPlaneForward_localCapPoint m hm a _ 0
        (by linarith [endRadius_pos m hm a])).symm)
  have he:=endCoordinates_unique_of_projection m hm p x a (physicalY m x) hBox hyR hPlane
  apply mem_iUnion.mpr
  refine ⟨a,physicalY m x,abs_le.mp hyR,?_⟩
  have hSame:=congrArg (finalBand m hm p) he
  have hEnd : finalBand m hm p (endCoordinates m hm a (physicalY m x,0))=
      DoubleTwistSeifertGlobalPortSources.portGraph m hm a (physicalY m x) :=by
    rw [←hBox]
    exact finalBand_full_axis m hm a _ hyR
  exact (hSame.trans hEnd).symm

theorem firstGate_open_alternative (m : ℕ) (hm : 0<m) (p : Fin 2) (x : E2)
    (hx : x∈trimmedBandSource m hm) (ho : finalBand m hm p x∉attachingAxes m hm) :
    firstClock m hm<x 0 ∨|physicalY m x|<firstRadius m hm ∧
      cosineCoordinate m (x 0)<capGap (firstRadius m hm) (firstRadius m hm/2) (physicalY m x) := by
  by_cases hs : firstClock m hm<x 0
  · exact Or.inl hs
  · right
    have hsle:=le_of_not_gt hs
    have hquarter:=trimmed_clock_quarter_bounds m hm x hx
    have hsI : x 0∈Icc (0:ℝ) (1/2):=⟨by linarith,by rw [←firstClock_eq m hm];exact hsle⟩
    have hCn : 0≤cosineCoordinate m (x 0) :=by
      rw [DoubleTwistSeifertOuterPlanarCarrier.cosine_firstCell m hm (x 0) ⟨hsI.1,by linarith [hsI.2]⟩]
      have hanti:=DoubleTwistSeifertOuterPlanarCarrier.halfCos_strictAntiOn.antitoneOn
        (show x 0∈Icc (0:ℝ) 1 from ⟨hsI.1,by linarith [hsI.2]⟩)
        (show (1/2:ℝ)∈Icc (0:ℝ) 1 from by norm_num) hsI.2
      simpa only [DoubleTwistSeifertOuterPlanarCarrier.halfCos_half] using hanti
    have hYc : |physicalY m x|≤cosineCoordinate m (x 0) :=by
      rw [physicalY,abs_mul,abs_of_nonneg hCn]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right
        (trimmedBandSource_subset_boxBand m hm hx).2 hCn
    rcases hx.1.2 with hge|hactive
    · have he : x 0=firstClock m hm:=le_antisymm hsle hge
      have hC0 : cosineCoordinate m (x 0)=0 :=by
        rw [he,firstClock_eq,DoubleTwistSeifertOuterPlanarCarrier.cosine_firstCell m hm (1/2) (by norm_num)]
        exact DoubleTwistSeifertOuterPlanarCarrier.halfCos_half
      have hY0 : physicalY m x=0 :=by simp [physicalY,hC0]
      rw [hY0,abs_zero,hC0]
      exact ⟨firstRadius_pos m hm,capGap_pos _ _ (by linarith [firstRadius_pos m hm]) 0⟩
    · have hCstrict : cosineCoordinate m (x 0)<capGap (firstRadius m hm) (firstRadius m hm/2) (physicalY m x) :=by
        apply lt_of_le_of_ne hactive.2
        intro he
        exact ho (firstGate_level_mem_attachingAxes m hm p x hx hsle hactive.1 he)
      have hYstrict : |physicalY m x|<firstRadius m hm :=by
        by_contra hn
        rw [capGap_outside _ _ (firstRadius_pos m hm) _ (le_of_not_gt hn)] at hCstrict
        exact not_lt_of_ge hYc hCstrict
      exact ⟨hYstrict,hCstrict⟩

theorem lastGate_open_alternative (m : ℕ) (hm : 0<m) (p : Fin 2) (x : E2)
    (hx : x∈trimmedBandSource m hm) (ho : finalBand m hm p x∉attachingAxes m hm) :
    x 0<lastClock m hm ∨|physicalY m x|<lastRadius m hm ∧
      cosineCoordinate m (x 0)<capGap (lastRadius m hm) (lastRadius m hm/2) (physicalY m x) := by
  by_cases hs : x 0<lastClock m hm
  · exact Or.inl hs
  · right
    have hsle:=le_of_not_gt hs
    have hquarter:=trimmed_clock_quarter_bounds m hm x hx
    have hsI : 2*(m:ℝ)-x 0∈Icc (0:ℝ) (1/2):=by
      constructor
      · linarith [hquarter.2]
      · rw [lastClock_eq] at hsle
        linarith
    have hCn : 0≤cosineCoordinate m (x 0) :=by
      rw [DoubleTwistSeifertOuterPlanarCarrier.cosine_lastCell m hm (x 0)
        ⟨by linarith [hsI.2],by linarith [hsI.1]⟩]
      have hanti:=DoubleTwistSeifertOuterPlanarCarrier.halfCos_strictAntiOn.antitoneOn
        (show 2*(m:ℝ)-x 0∈Icc (0:ℝ) 1 from ⟨hsI.1,by linarith [hsI.2]⟩)
        (show (1/2:ℝ)∈Icc (0:ℝ) 1 from by norm_num) hsI.2
      simpa only [DoubleTwistSeifertOuterPlanarCarrier.halfCos_half] using hanti
    have hYc : |physicalY m x|≤cosineCoordinate m (x 0) :=by
      rw [physicalY,abs_mul,abs_of_nonneg hCn]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right
        (trimmedBandSource_subset_boxBand m hm hx).2 hCn
    rcases hx.2 with hle|hactive
    · have he : x 0=lastClock m hm:=le_antisymm hle hsle
      have hC0 : cosineCoordinate m (x 0)=0 :=by
        rw [he,lastClock_eq,DoubleTwistSeifertOuterPlanarCarrier.cosine_lastCell m hm
          (2*(m:ℝ)-1/2) ⟨by linarith,by linarith⟩]
        rw [show 2*(m:ℝ)-(2*(m:ℝ)-1/2)=(1/2:ℝ) by ring]
        exact DoubleTwistSeifertOuterPlanarCarrier.halfCos_half
      have hY0 : physicalY m x=0 :=by simp [physicalY,hC0]
      rw [hY0,abs_zero,hC0]
      exact ⟨lastRadius_pos m hm,capGap_pos _ _ (by linarith [lastRadius_pos m hm]) 0⟩
    · have hCstrict : cosineCoordinate m (x 0)<capGap (lastRadius m hm) (lastRadius m hm/2) (physicalY m x) :=by
        apply lt_of_le_of_ne hactive.2
        intro he
        exact ho (lastGate_level_mem_attachingAxes m hm p x hx hsle hactive.1 he)
      have hYstrict : |physicalY m x|<lastRadius m hm :=by
        by_contra hn
        rw [capGap_outside _ _ (lastRadius_pos m hm) _ (le_of_not_gt hn)] at hCstrict
        exact not_lt_of_ge hYc hCstrict
      exact ⟨hYstrict,hCstrict⟩

def firstGateOpen (m : ℕ) (hm : 0<m) : Set E2:=
  {x | firstClock m hm<x 0} ∪{x | |physicalY m x|<firstRadius m hm ∧
    cosineCoordinate m (x 0)<capGap (firstRadius m hm) (firstRadius m hm/2) (physicalY m x)}

def lastGateOpen (m : ℕ) (hm : 0<m) : Set E2:=
  {x | x 0<lastClock m hm} ∪{x | |physicalY m x|<lastRadius m hm ∧
    cosineCoordinate m (x 0)<capGap (lastRadius m hm) (lastRadius m hm/2) (physicalY m x)}

theorem firstGateOpen_isOpen (m : ℕ) (hm : 0<m) : IsOpen (firstGateOpen m hm) :=by
  have hS : Continuous (fun x : E2=>x 0):=(PiLp.proj 2 (fun _ : Fin 2=>ℝ) 0 : E2→L[ℝ]ℝ).continuous
  have hC:=(cosineCoordinate_smooth m).continuous.comp hS
  have hY:=(physicalY_smooth m).continuous
  have hG:=(capGap_smooth (firstRadius m hm) (firstRadius m hm/2)
    (by linarith [firstRadius_pos m hm])).continuous.comp hY
  exact (isOpen_lt continuous_const hS).union
    ((isOpen_lt hY.abs continuous_const).inter (isOpen_lt hC hG))

theorem lastGateOpen_isOpen (m : ℕ) (hm : 0<m) : IsOpen (lastGateOpen m hm) :=by
  have hS : Continuous (fun x : E2=>x 0):=(PiLp.proj 2 (fun _ : Fin 2=>ℝ) 0 : E2→L[ℝ]ℝ).continuous
  have hC:=(cosineCoordinate_smooth m).continuous.comp hS
  have hY:=(physicalY_smooth m).continuous
  have hG:=(capGap_smooth (lastRadius m hm) (lastRadius m hm/2)
    (by linarith [lastRadius_pos m hm])).continuous.comp hY
  exact (isOpen_lt hS continuous_const).union
    ((isOpen_lt hY.abs continuous_const).inter (isOpen_lt hC hG))

/-- An actual generated open set whose only remaining source inequality is the
ordinary transverse strip. The coarse/end walls are genuinely excluded. -/
def bandSourceRegularOpen (m : ℕ) (hm : 0<m) : Set E2:=
  (({x | -1<x 0 ∧x 0<width m-1} ∩{x | coarseLower m hm<x 0 ∧x 0<coarseUpper m hm})
    ∩firstGateOpen m hm) ∩lastGateOpen m hm

theorem bandSourceRegularOpen_isOpen (m : ℕ) (hm : 0<m) : IsOpen (bandSourceRegularOpen m hm) :=by
  have hS : Continuous (fun x : E2=>x 0):=(PiLp.proj 2 (fun _ : Fin 2=>ℝ) 0 : E2→L[ℝ]ℝ).continuous
  exact ((((isOpen_lt continuous_const hS).inter (isOpen_lt hS continuous_const)).inter
    ((isOpen_lt continuous_const hS).inter (isOpen_lt hS continuous_const))).inter
      (firstGateOpen_isOpen m hm)).inter (lastGateOpen_isOpen m hm)

theorem bandSourceRegularOpen_mem (m : ℕ) (hm : 0<m) (p : Fin 2) (x : E2)
    (hx : x∈trimmedBandSource m hm) (ho : finalBand m hm p x∉attachingAxes m hm) :
    x∈bandSourceRegularOpen m hm :=
  ⟨⟨⟨trimmedBandSource_no_artificial_end m hm x hx,trimmedBandSource_strict_clock_strip m hm x hx⟩,
    firstGate_open_alternative m hm p x hx ho⟩,lastGate_open_alternative m hm p x hx ho⟩

theorem bandSourceRegularOpen_strip_iff (m : ℕ) (hm : 0<m) (x : E2)
    (hx : x∈bandSourceRegularOpen m hm) : x∈trimmedBandSource m hm ↔|x 1|≤1 :=by
  constructor
  · exact fun hx=>(trimmedBandSource_subset_boxBand m hm hx).2
  · intro hu
    refine ⟨⟨⟨⟨⟨hx.1.1.1.1.le,hx.1.1.1.2.le⟩,hu⟩,⟨hx.1.1.2.1.le,hx.1.1.2.2.le⟩⟩,?_⟩,?_⟩
    · rcases hx.1.2 with hs|hG
      · change firstClock m hm<x 0 at hs
        exact Or.inl hs.le
      · exact Or.inr ⟨hG.1.le,hG.2.le⟩
    · rcases hx.2 with hs|hG
      · change x 0<lastClock m hm at hs
        exact Or.inl hs.le
      · exact Or.inr ⟨hG.1.le,hG.2.le⟩

/-- Reuse the actual global split-ribbon ambient diffeomorphism and the actual
final port slice. This supplies a literal strong band normal form globally. -/
def finalBandAmbientDiffeomorph (m : ℕ) (hm : 0<m) (p : Fin 2) : Diffeomorph 𝓘(ℝ,Space) 𝓘(ℝ,Space) Space Space ∞ :=
  ((SplitTwistRibbon.ambientDiffeomorph (fullPhase m) (positiveHeight m hm) (splitBeta m hm)
    (actualPhase_smooth m) (positiveHeight_smooth m hm) (splitBeta_smooth m hm) (splitDenominator_pos m hm)).trans
      (boxTranslationDiffeomorph m p)).trans (DoubleTwistSeifertPositivePortMotion.positivePortSlice m hm 1)

theorem finalBandAmbientDiffeomorph_planeInclusion (m : ℕ) (hm : 0<m) (p : Fin 2) (x : E2) :
    finalBandAmbientDiffeomorph m hm p (SplitTwistRibbon.planeInclusion x)=finalBand m hm p x :=by
  change DoubleTwistSeifertPositivePortMotion.positivePortMap m hm
    (1,physicalTranslation m p+SplitTwistRibbon.ambientMap (fullPhase m) (positiveHeight m hm)
      (splitBeta m hm) (SplitTwistRibbon.planeInclusion x))=finalBand m hm p x
  rw [SplitTwistRibbon.ambientMap_planeInclusion]
  rfl

theorem finalBandAmbientDiffeomorph_inverse_band (m : ℕ) (hm : 0<m) (p : Fin 2) (x : E2) :
    (finalBandAmbientDiffeomorph m hm p).symm (finalBand m hm p x)=SplitTwistRibbon.planeInclusion x :=by
  rw [←finalBandAmbientDiffeomorph_planeInclusion m hm p x]
  exact (finalBandAmbientDiffeomorph m hm p).symm_apply_apply _

def bandAmbientSource (m : ℕ) (hm : 0<m) (p : Fin 2) (w : Space) : E2:=
  SplitTwistRibbon.planeCoordinates ((finalBandAmbientDiffeomorph m hm p).symm w)

def bandAmbientNormal (m : ℕ) (hm : 0<m) (p : Fin 2) (w : Space) : ℝ:=
  ((finalBandAmbientDiffeomorph m hm p).symm w) 2

theorem bandAmbientSource_contDiff (m : ℕ) (hm : 0<m) (p : Fin 2) : ContDiff ℝ ∞ (bandAmbientSource m hm p) :=
  SplitTwistRibbon.planeCoordinates_smooth.comp (finalBandAmbientDiffeomorph m hm p).symm.contMDiff.contDiff

theorem bandAmbientNormal_contDiff (m : ℕ) (hm : 0<m) (p : Fin 2) : ContDiff ℝ ∞ (bandAmbientNormal m hm p) :=
  (contDiff_apply ℝ ℝ 2).comp (finalBandAmbientDiffeomorph m hm p).symm.contMDiff.contDiff

@[simp] theorem bandAmbientSource_finalBand (m : ℕ) (hm : 0<m) (p : Fin 2) (x : E2) :
    bandAmbientSource m hm p (finalBand m hm p x)=x :=by
  rw [bandAmbientSource,finalBandAmbientDiffeomorph_inverse_band]
  exact SplitTwistRibbon.planeCoordinates_leftInverse x

@[simp] theorem bandAmbientNormal_finalBand (m : ℕ) (hm : 0<m) (p : Fin 2) (x : E2) :
    bandAmbientNormal m hm p (finalBand m hm p x)=0 :=by
  rw [bandAmbientNormal,finalBandAmbientDiffeomorph_inverse_band]
  rfl

theorem finalBand_bandAmbientSource_of_normal_zero (m : ℕ) (hm : 0<m) (p : Fin 2) (w : Space)
    (hn : bandAmbientNormal m hm p w=0) : finalBand m hm p (bandAmbientSource m hm p w)=w :=by
  have hP : SplitTwistRibbon.planeInclusion (bandAmbientSource m hm p w)=
      (finalBandAmbientDiffeomorph m hm p).symm w :=by
    ext i
    fin_cases i
    · rfl
    · rfl
    · exact hn.symm
  have he:=(finalBandAmbientDiffeomorph m hm p).apply_symm_apply w
  rw [←hP,finalBandAmbientDiffeomorph_planeInclusion] at he
  exact he

def bandAwayOpen (m : ℕ) (hm : 0<m) (p : Fin 2) : Set Space:=
  (DoubleTwistSeifertNegativeBowl.negativeBowlSet m hm ∪⋃q : {q : Fin 2 // q≠p},bandImage m hm q.val)ᶜ

theorem bandAwayOpen_isOpen (m : ℕ) (hm : 0<m) (p : Fin 2) : IsOpen (bandAwayOpen m hm p) :=
  ((DoubleTwistSeifertNegativeBowl.negativeBowlSet_isCompact m hm).union
    (isCompact_iUnion (fun q : {q : Fin 2 // q≠p}=>bandImage_isCompact m hm q.val))).isClosed.isOpen_compl

theorem bandAwayOpen_mem (m : ℕ) (hm : 0<m) (p : Fin 2) (x : E2)
    (hx : x∈trimmedBandSource m hm) (ho : finalBand m hm p x∉attachingAxes m hm) :
    finalBand m hm p x∈bandAwayOpen m hm p :=by
  intro hw
  rcases hw with hBowl|hOther
  · have hInt : finalBand m hm p x∈bandImage m hm p ∩DoubleTwistSeifertNegativeBowl.negativeBowlSet m hm:=
      ⟨⟨x,hx,rfl⟩,hBowl⟩
    rw [band_bowl_intersection m hm p] at hInt
    obtain ⟨a,ha⟩:=mem_iUnion.mp hInt
    exact ho (mem_iUnion.mpr ⟨a.val,ha⟩)
  · obtain ⟨q,hq⟩:=mem_iUnion.mp hOther
    exact Set.disjoint_left.mp (bandImages_pairwise_disjoint m hm q.property) hq ⟨x,hx,rfl⟩

theorem bandAwayOpen_world_iff (m : ℕ) (hm : 0<m) (p : Fin 2) (w : Space)
    (hw : w∈bandAwayOpen m hm p) : w∈positiveCarrierSet m hm ↔w∈bandImage m hm p :=by
  constructor
  · rintro (hBowl|hBands)
    · exact (hw (Or.inl hBowl)).elim
    · obtain ⟨q,hq⟩:=mem_iUnion.mp hBands
      by_cases he : q=p
      · exact he ▸hq
      · exact (hw (Or.inr (mem_iUnion.mpr ⟨⟨q,he⟩,hq⟩))).elim
  · exact fun h=>Or.inr (mem_iUnion.mpr ⟨p,h⟩)

def bandWorldOpen (m : ℕ) (hm : 0<m) (p : Fin 2) : Set Space:=
  bandAwayOpen m hm p ∩bandAmbientSource m hm p ⁻¹'bandSourceRegularOpen m hm

theorem bandWorldOpen_isOpen (m : ℕ) (hm : 0<m) (p : Fin 2) : IsOpen (bandWorldOpen m hm p) :=
  (bandAwayOpen_isOpen m hm p).inter ((bandSourceRegularOpen_isOpen m hm).preimage
    (bandAmbientSource_contDiff m hm p).continuous)

theorem bandWorldOpen_mem (m : ℕ) (hm : 0<m) (p : Fin 2) (x : E2)
    (hx : x∈trimmedBandSource m hm) (ho : finalBand m hm p x∉attachingAxes m hm) :
    finalBand m hm p x∈bandWorldOpen m hm p :=by
  refine ⟨bandAwayOpen_mem m hm p x hx ho,?_⟩
  change bandAmbientSource m hm p (finalBand m hm p x)∈bandSourceRegularOpen m hm
  rw [bandAmbientSource_finalBand]
  exact bandSourceRegularOpen_mem m hm p x hx ho

/-- Entire nonincident World is the literal single strip in global strong band
normal coordinates; Bowl and the OTHER whole band were actually excluded. -/
theorem band_whole_world_iff (m : ℕ) (hm : 0<m) (p : Fin 2) (w : Space)
    (hw : w∈bandWorldOpen m hm p) :
    w∈positiveCarrierSet m hm ↔bandAmbientNormal m hm p w=0 ∧|(bandAmbientSource m hm p w) 1|≤1 :=by
  rw [bandAwayOpen_world_iff m hm p w hw.1]
  constructor
  · rintro ⟨x,hx,rfl⟩
    rw [bandAmbientSource_finalBand,bandAmbientNormal_finalBand]
    exact ⟨rfl,(trimmedBandSource_subset_boxBand m hm hx).2⟩
  · rintro ⟨hn,hu⟩
    exact ⟨bandAmbientSource m hm p w,(bandSourceRegularOpen_strip_iff m hm _ hw.2).mpr hu,
      finalBand_bandAmbientSource_of_normal_zero m hm p w hn⟩

/-- Literal affine reorder (n,tangent,transverse) to (n,boundary-normal,tangent).
Its nonzero scalar is elementary and will be instantiated by generated ±1. -/
def normalBoundaryAffine (shift slope : ℝ) (hslope : slope≠0) :
    Diffeomorph 𝓘(ℝ,Space) 𝓘(ℝ,Space) Space Space ∞ where
  toFun w:=![w 0,shift+slope*w 2,w 1]
  invFun u:=![u 0,u 2,(u 1-shift)/slope]
  left_inv w:=by
    ext i
    fin_cases i
    · rfl
    · rfl
    · change (shift+slope*w 2-shift)/slope=w 2
      exact (div_eq_iff hslope).mpr (by ring)
  right_inv u:=by
    ext i
    fin_cases i
    · rfl
    · change shift+slope*((u 1-shift)/slope)=u 1
      field_simp [hslope]
      ring
    · rfl
  contMDiff_toFun:=by
    apply ContDiff.contMDiff
    apply contDiff_pi.mpr
    intro i
    fin_cases i
    · exact contDiff_apply ℝ ℝ 0
    · exact contDiff_const.add (contDiff_const.mul (contDiff_apply ℝ ℝ 2))
    · exact contDiff_apply ℝ ℝ 1
  contMDiff_invFun:=by
    apply ContDiff.contMDiff
    apply contDiff_pi.mpr
    intro i
    fin_cases i
    · exact contDiff_apply ℝ ℝ 0
    · exact contDiff_apply ℝ ℝ 2
    · exact ((contDiff_apply ℝ ℝ 1).sub contDiff_const).div_const slope

def bandNormalReorder : Diffeomorph 𝓘(ℝ,Space) 𝓘(ℝ,Space) Space Space ∞ where
  toFun w:=![w 2,w 0,w 1]
  invFun u:=![u 1,u 2,u 0]
  left_inv w:=by ext i;fin_cases i <;>rfl
  right_inv u:=by ext i;fin_cases i <;>rfl
  contMDiff_toFun:=by
    apply ContDiff.contMDiff
    apply contDiff_pi.mpr
    intro i
    fin_cases i <;>exact contDiff_apply ℝ ℝ _
  contMDiff_invFun:=by
    apply ContDiff.contMDiff
    apply contDiff_pi.mpr
    intro i
    fin_cases i <;>exact contDiff_apply ℝ ℝ _

/-- A generated true interior ambient half-plane normal form, with positive native
normal everywhere on its actual source, not only along the surface. -/
theorem exists_seam_ambient_normal_form (m : ℕ) (hm : 0<m) (a : Fin 4) (y : ℝ)
    (hy : |y|<endRadius m hm a) :
    ∃Phi : PartialDiffeomorph 𝓘(ℝ,Space) 𝓘(ℝ,Space) Space Space ∞,
      worldGraph m hm a (y,0)∈Phi.source ∧
      (∀w∈Phi.source,0<Phi w 1) ∧(∀w,Phi w 1=1+w 2) ∧
      ∀w∈Phi.source,w∈positiveCarrierSet m hm ↔Phi w 0=0 ∧0≤Phi w 1 :=by
  obtain ⟨W,U,hW,hU,hW0,hU0,_,hWorld,_⟩:=seamInterior_exists_world_germ m hm a y hy
  let Q : Set Space:=graphInverse m hm a ⁻¹'U
  let Z : Set Space:={w | |w 2|<(1/2:ℝ)}
  let V:=W∩Q∩Z
  have hQ : IsOpen Q:=hU.preimage (graphInverse_contDiff m hm a).continuous
  have hZ : IsOpen Z:=isOpen_lt (continuous_apply (2:Fin 3)).abs continuous_const
  have hV : IsOpen V:=(hW.inter hQ).inter hZ
  have hV0 : worldGraph m hm a (y,0)∈V:=by
    refine ⟨⟨hW0,?_⟩,?_⟩
    · change graphInverse m hm a (worldGraph m hm a (y,0))∈U
      rw [graphInverse_worldGraph]
      exact hU0
    · change |worldGraph m hm a (y,0) 2|<(1/2:ℝ)
      simp [worldGraph,DoubleTwistSeifertNegativeBowl.portFoldAmbient,
        DoubleTwistSeifertGlobalPortSources.frame]
  let D:=(graphAmbientDiffeomorph m hm a).trans (normalBoundaryAffine 1 1 one_ne_zero)
  let Phi:=restrictEuclideanPartialDiffeomorph D.toPartialDiffeomorph V hV
  have hSource : ∀w,w∈Phi.source ↔w∈V:=fun w=>by change (w∈univ ∧w∈V)↔w∈V;simp
  have h0 (w : Space) : Phi w 0=graphNormal m hm a w:=rfl
  have h1 (w : Space) : Phi w 1=1+w 2:=by
    change 1+1*(graphInverse m hm a w).2=1+w 2
    simp [graphInverse]
  refine ⟨Phi,(hSource _).mpr hV0,?_,h1,?_⟩
  · intro w hw
    have hzRaw : |w 2|<(1/2:ℝ):=((hSource w).mp hw).2
    have hz:=abs_lt.mp hzRaw
    rw [h1]
    linarith [hz.1]
  · intro w hw
    have hv:=(hSource w).mp hw
    have hzRaw : |w 2|<(1/2:ℝ):=hv.2
    have hz:=abs_lt.mp hzRaw
    rw [h0,h1]
    have hpositive : 0≤1+w 2:=by linarith [hz.1]
    rw [and_iff_left hpositive]
    constructor
    · intro hwWorld
      have himage : w∈worldGraph m hm a ''U:=hWorld ▸⟨hv.1.1,hwWorld⟩
      obtain ⟨q,_,rfl⟩:=himage
      exact graphNormal_worldGraph m hm a q
    · intro hn
      have he:=worldGraph_graphInverse_of_normal_zero m hm a w hn
      have himage : w∈worldGraph m hm a ''U:=⟨graphInverse m hm a w,hv.1.2,he⟩
      have hAll : w∈W∩positiveCarrierSet m hm:=hWorld.symm ▸himage
      exact hAll.2

def bandCoordinateSlope (x : E2) : ℝ:=if x 1=1 then -1 else 1

def bandCoordinateShift (x : E2) : ℝ:=if x 1=1 then 1 else if x 1=-1 then 1 else 1-x 1

theorem bandCoordinateSlope_ne_zero (x : E2) : bandCoordinateSlope x≠0:=by
  unfold bandCoordinateSlope
  split <;>norm_num

def bandCoordinateWindow (m : ℕ) (hm : 0<m) (p : Fin 2) (x : E2) : Set Space:=
  if x 1=1 then {w | (1/2:ℝ)<(bandAmbientSource m hm p w) 1}
  else if x 1=-1 then {w | (bandAmbientSource m hm p w) 1<(-1/2:ℝ)}
  else {w | |(bandAmbientSource m hm p w) 1|<1 ∧|(bandAmbientSource m hm p w) 1-x 1|<(1/2:ℝ)}

theorem bandCoordinateWindow_isOpen (m : ℕ) (hm : 0<m) (p : Fin 2) (x : E2) :
    IsOpen (bandCoordinateWindow m hm p x) :=by
  have hu : Continuous (fun w : Space=>(bandAmbientSource m hm p w) 1):=
    (PiLp.proj 2 (fun _ : Fin 2=>ℝ) 1 : E2→L[ℝ]ℝ).continuous.comp (bandAmbientSource_contDiff m hm p).continuous
  unfold bandCoordinateWindow
  split
  · exact isOpen_lt continuous_const hu
  · split
    · exact isOpen_lt hu continuous_const
    · exact (isOpen_lt hu.abs continuous_const).inter (isOpen_lt (hu.sub continuous_const).abs continuous_const)

theorem bandCoordinateWindow_mem (m : ℕ) (hm : 0<m) (p : Fin 2) (x : E2)
    (hx : x∈trimmedBandSource m hm) : finalBand m hm p x∈bandCoordinateWindow m hm p x :=by
  have hu:=(trimmedBandSource_subset_boxBand m hm hx).2
  have hcoord:=bandAmbientSource_finalBand m hm p x
  unfold bandCoordinateWindow
  split
  · rename_i h1
    simpa only [mem_ofPred_eq,hcoord,h1] using (show (1/2:ℝ)<1 by norm_num)
  · rename_i h1
    split
    · rename_i hm1
      simpa only [mem_ofPred_eq,hcoord,hm1] using (show (-1:ℝ) < -1/2 by norm_num)
    · rename_i hm1
      change |(bandAmbientSource m hm p (finalBand m hm p x)) 1|<1 ∧
        |(bandAmbientSource m hm p (finalBand m hm p x)) 1-x 1|<(1/2:ℝ)
      rw [hcoord]
      refine ⟨abs_lt.mpr ⟨lt_of_le_of_ne (abs_le.mp hu).1 (Ne.symm hm1),lt_of_le_of_ne (abs_le.mp hu).2 h1⟩,?_⟩
      simp

theorem bandCoordinateWindow_strip_iff (m : ℕ) (hm : 0<m) (p : Fin 2) (x : E2) (w : Space)
    (hw : w∈bandCoordinateWindow m hm p x) :
    |(bandAmbientSource m hm p w) 1|≤1 ↔
      0≤bandCoordinateShift x+bandCoordinateSlope x*(bandAmbientSource m hm p w) 1 :=by
  unfold bandCoordinateWindow at hw
  by_cases h1 : x 1=1
  · rw [ite_eq_left h1] at hw
    simp only [bandCoordinateShift,bandCoordinateSlope,ite_eq_left h1,neg_one_mul]
    change (1/2:ℝ)<(bandAmbientSource m hm p w) 1 at hw
    constructor
    · intro h
      linarith [(abs_le.mp h).2]
    · intro h
      apply abs_le.mpr
      constructor <;>linarith
  · rw [ite_eq_right h1] at hw
    by_cases hm1 : x 1=-1
    · rw [ite_eq_left hm1] at hw
      simp only [bandCoordinateShift,bandCoordinateSlope,ite_eq_right h1,ite_eq_left hm1,one_mul]
      change (bandAmbientSource m hm p w) 1<(-1/2:ℝ) at hw
      constructor
      · intro h
        linarith [(abs_le.mp h).1]
      · intro h
        apply abs_le.mpr
        constructor <;>linarith
    · rw [ite_eq_right hm1] at hw
      simp only [bandCoordinateShift,bandCoordinateSlope,ite_eq_right h1,ite_eq_right hm1,one_mul]
      exact iff_of_true hw.1.le (by linarith [(abs_lt.mp hw.2).1])

/-- The boundary/interior affine branch is chosen from the literal source point.
Both whole nonincident pieces and all trimming gates were proved earlier. -/
theorem exists_band_ambient_normal_form (m : ℕ) (hm : 0<m) (p : Fin 2) (x : E2)
    (hx : x∈trimmedBandSource m hm) (ho : finalBand m hm p x∉attachingAxes m hm) :
    ∃Phi : PartialDiffeomorph 𝓘(ℝ,Space) 𝓘(ℝ,Space) Space Space ∞,
      finalBand m hm p x∈Phi.source ∧
      (∀w,Phi w 1=bandCoordinateShift x+bandCoordinateSlope x*(bandAmbientSource m hm p w) 1) ∧
      ∀w∈Phi.source,w∈positiveCarrierSet m hm ↔Phi w 0=0 ∧0≤Phi w 1 :=by
  let D:=((finalBandAmbientDiffeomorph m hm p).symm.trans bandNormalReorder).trans
    (normalBoundaryAffine (bandCoordinateShift x) (bandCoordinateSlope x) (bandCoordinateSlope_ne_zero x))
  let V:=bandWorldOpen m hm p ∩bandCoordinateWindow m hm p x
  have hV : IsOpen V:=(bandWorldOpen_isOpen m hm p).inter (bandCoordinateWindow_isOpen m hm p x)
  let Phi:=restrictEuclideanPartialDiffeomorph D.toPartialDiffeomorph V hV
  have hSource : ∀w,w∈Phi.source ↔w∈V:=fun w=>by change (w∈univ ∧w∈V)↔w∈V;simp
  have h0 (w : Space) : Phi w 0=bandAmbientNormal m hm p w:=rfl
  have h1 (w : Space) : Phi w 1=bandCoordinateShift x+bandCoordinateSlope x*(bandAmbientSource m hm p w) 1:=rfl
  refine ⟨Phi,(hSource _).mpr ⟨bandWorldOpen_mem m hm p x hx ho,bandCoordinateWindow_mem m hm p x hx⟩,h1,?_⟩
  intro w hw
  have hv:=(hSource w).mp hw
  rw [h0,h1,band_whole_world_iff m hm p w hv.1,bandCoordinateWindow_strip_iff m hm p x w hv.2]

def planeAmbientLift (p : Fin 2→ℝ) (z : ℝ) : Space:=![p 0,p 1,z]

@[simp] theorem projection_planeAmbientLift (p : Fin 2→ℝ) (z : ℝ) :
    PlanarLift.projection (planeAmbientLift p z)=p :=by
  ext i
  fin_cases i <;>rfl

/-- Actual Pi-plane/Euclidean-chart lift. The finite adapter is explicit; no
Euclidean norm and Pi max norm are identified. -/
def liftPlanarPartialChart
    (D : PartialDiffeomorph 𝓘(ℝ,Fin 2→ℝ) 𝓘(ℝ,E2) (Fin 2→ℝ) E2 ∞) :
    PartialDiffeomorph 𝓘(ℝ,Space) 𝓘(ℝ,Space) Space Space ∞ where
  toFun w:=![(D (PlanarLift.projection w)) 0,(D (PlanarLift.projection w)) 1,w 2]
  invFun u:=planeAmbientLift (D.symm (pairEuclidean (u 0,u 1))) (u 2)
  source:=PlanarLift.projection ⁻¹'D.source
  target:={u | pairEuclidean (u 0,u 1)∈D.target}
  map_source':=by
    intro w hw
    have he : pairEuclidean ((D (PlanarLift.projection w)) 0,(D (PlanarLift.projection w)) 1)=D (PlanarLift.projection w) :=by
      ext i;fin_cases i <;>rfl
    change pairEuclidean ((D (PlanarLift.projection w)) 0,(D (PlanarLift.projection w)) 1)∈D.target
    rw [he]
    exact D.map_source hw
  map_target':=by
    intro u hu
    change PlanarLift.projection (planeAmbientLift (D.symm (pairEuclidean (u 0,u 1))) (u 2))∈D.source
    rw [projection_planeAmbientLift]
    exact D.map_target hu
  left_inv':=by
    intro w hw
    have he : pairEuclidean ((D (PlanarLift.projection w)) 0,(D (PlanarLift.projection w)) 1)=D (PlanarLift.projection w) :=by
      ext i;fin_cases i <;>rfl
    have hinv:=D.left_inv hw
    change planeAmbientLift (D.symm (pairEuclidean ((D (PlanarLift.projection w)) 0,
      (D (PlanarLift.projection w)) 1))) (w 2)=w
    rw [he]
    ext i
    fin_cases i
    · exact congrArg (fun p : Fin 2→ℝ=>p 0) hinv
    · exact congrArg (fun p : Fin 2→ℝ=>p 1) hinv
    · rfl
  right_inv':=by
    intro u hu
    have he:=D.right_inv hu
    ext i
    fin_cases i
    · change (D (PlanarLift.projection (planeAmbientLift (D.symm (pairEuclidean (u 0,u 1))) (u 2)))) 0=u 0
      rw [projection_planeAmbientLift]
      exact congrArg (fun v : E2=>v 0) he
    · change (D (PlanarLift.projection (planeAmbientLift (D.symm (pairEuclidean (u 0,u 1))) (u 2)))) 1=u 1
      rw [projection_planeAmbientLift]
      exact congrArg (fun v : E2=>v 1) he
    · rfl
  open_source:=D.open_source.preimage PlanarLift.projection.continuous
  open_target:=D.open_target.preimage (pairEuclidean.continuous.comp ((continuous_apply 0).prodMk (continuous_apply 1)))
  contMDiffOn_toFun:=by
    have hD:=D.contMDiffOn.contDiffOn.comp PlanarLift.projection.contDiff.contDiffOn (fun _ hw=>hw)
    apply ContDiffOn.contMDiffOn
    apply contDiffOn_pi.mpr
    intro i
    fin_cases i
    · exact (PiLp.proj 2 (fun _ : Fin 2=>ℝ) 0 : E2→L[ℝ]ℝ).contDiff.comp_contDiffOn hD
    · exact (PiLp.proj 2 (fun _ : Fin 2=>ℝ) 1 : E2→L[ℝ]ℝ).contDiff.comp_contDiffOn hD
    · exact (contDiff_apply ℝ ℝ 2).contDiffOn
  contMDiffOn_invFun:=by
    have hp : ContDiff ℝ ∞ (fun u : Space=>pairEuclidean (u 0,u 1)):=
      pairEuclidean.contDiff.comp ((contDiff_apply ℝ ℝ 0).prodMk (contDiff_apply ℝ ℝ 1))
    have hD:=D.symm.contMDiffOn.contDiffOn.comp hp.contDiffOn (fun _ hu=>hu)
    apply ContDiffOn.contMDiffOn
    apply contDiffOn_pi.mpr
    intro i
    fin_cases i
    · change ContDiffOn ℝ ∞ (fun u : Space=>(D.symm (pairEuclidean (u 0,u 1))) 0) _
      exact (ContinuousLinearMap.proj (0 : Fin 2) : (Fin 2→ℝ)→L[ℝ]ℝ).contDiff.comp_contDiffOn hD
    · change ContDiffOn ℝ ∞ (fun u : Space=>(D.symm (pairEuclidean (u 0,u 1))) 1) _
      exact (ContinuousLinearMap.proj (1 : Fin 2) : (Fin 2→ℝ)→L[ℝ]ℝ).contDiff.comp_contDiffOn hD
    · exact (contDiff_apply ℝ ℝ 2).contDiffOn

def bowlBoundaryPolynomial : Diffeomorph 𝓘(ℝ,Space) 𝓘(ℝ,Space) Space Space ∞ where
  toFun w:=![w 0-(w 2)^2,-w 2,w 1]
  invFun u:=![(u 1)^2+u 0,u 2,-u 1]
  left_inv w:=by
    ext i
    fin_cases i
    · change (-w 2)^2+(w 0-(w 2)^2)=w 0
      ring
    · rfl
    · change -(-w 2)=w 2
      simp
  right_inv u:=by
    ext i
    fin_cases i
    · change ((u 1)^2+u 0)-(-u 1)^2=u 0
      ring
    · change -(-u 1)=u 1
      simp
    · rfl
  contMDiff_toFun:=by
    apply ContDiff.contMDiff
    apply contDiff_pi.mpr
    intro i
    fin_cases i
    · exact (contDiff_apply ℝ ℝ 0).sub ((contDiff_apply ℝ ℝ 2).pow 2)
    · exact (contDiff_apply ℝ ℝ 2).neg
    · exact contDiff_apply ℝ ℝ 1
  contMDiff_invFun:=by
    apply ContDiff.contMDiff
    apply contDiff_pi.mpr
    intro i
    fin_cases i
    · exact ((contDiff_apply ℝ ℝ 1).pow 2).add (contDiff_apply ℝ ℝ 0)
    · exact contDiff_apply ℝ ℝ 2
    · exact (contDiff_apply ℝ ℝ 1).neg

def bowlBoundaryPlanarDiffeomorph (m : ℕ) (hm : 0<m) (z : Circle) :
    PartialDiffeomorph 𝓘(ℝ,Fin 2→ℝ) 𝓘(ℝ,E2) (Fin 2→ℝ) E2 ∞ where
  toPartialEquiv:=(DoubleTwistSeifertNegativeBowl.bowlDefiningChart m hm z).toPartialEquiv
  open_source:=(DoubleTwistSeifertNegativeBowl.bowlDefiningChart m hm z).open_source
  open_target:=(DoubleTwistSeifertNegativeBowl.bowlDefiningChart m hm z).open_target
  contMDiffOn_toFun:=(DoubleTwistSeifertNegativeBowl.bowlDefiningChart_spec m hm z).2.2.1.contMDiffOn
  contMDiffOn_invFun:=(DoubleTwistSeifertNegativeBowl.bowlDefiningChart_spec m hm z).2.2.2.contMDiffOn

/-- Literal 3D inverse normal form at the entire true bowl boundary. The inverse
uses f=rho²+n in the actual planar IFT chart; sqrt is not used at boundary. -/
def bowlBoundaryAmbientChart (m : ℕ) (hm : 0<m) (z : Circle) :
    PartialDiffeomorph 𝓘(ℝ,Space) 𝓘(ℝ,Space) Space Space ∞ :=
  (liftPlanarPartialChart (bowlBoundaryPlanarDiffeomorph m hm z)).trans bowlBoundaryPolynomial.toPartialDiffeomorph

theorem bowlBoundaryAmbientChart_source (m : ℕ) (hm : 0<m) (z : Circle) :
    (bowlBoundaryAmbientChart m hm z).source=
      PlanarLift.projection ⁻¹'(DoubleTwistSeifertNegativeBowl.bowlDefiningChart m hm z).source :=by
  ext w
  change (_∈(DoubleTwistSeifertNegativeBowl.bowlDefiningChart m hm z).source ∧_∈univ)↔_
  simp only [mem_univ,and_true,mem_preimage]

theorem bowlBoundaryAmbientChart_formula (m : ℕ) (hm : 0<m) (z : Circle) (w : Space) :
    bowlBoundaryAmbientChart m hm z w=
      ![DoubleTwistSeifertNegativeBowl.definingFunction m hm (PlanarLift.projection w)-(w 2)^2,-w 2,
        DoubleTwistSeifertNegativeBowl.bowlBoundaryTangent m hm z (PlanarLift.projection w)] :=by
  ext i
  fin_cases i
  · exact congrArg (fun t=>t-(w 2)^2) (DoubleTwistSeifertNegativeBowl.bowlDefiningChart_normal m hm z (PlanarLift.projection w))
  · rfl
  · exact DoubleTwistSeifertNegativeBowl.bowlDefiningChart_tangent m hm z (PlanarLift.projection w)

theorem bowlBoundaryAmbientChart_bowl_iff (m : ℕ) (hm : 0<m) (z : Circle) (w : Space) :
    w∈DoubleTwistSeifertNegativeBowl.negativeBowlSet m hm ↔bowlBoundaryAmbientChart m hm z w 0=0 ∧
      0≤bowlBoundaryAmbientChart m hm z w 1 :=by
  rw [bowlBoundaryAmbientChart_formula]
  change (w 2≤0 ∧(w 2)^2=DoubleTwistSeifertNegativeBowl.definingFunction m hm (PlanarLift.projection w))↔
    DoubleTwistSeifertNegativeBowl.definingFunction m hm (PlanarLift.projection w)-(w 2)^2=0 ∧0≤-w 2
  constructor
  · rintro ⟨hz,hf⟩
    exact ⟨sub_eq_zero.mpr hf.symm,neg_nonneg.mpr hz⟩
  · rintro ⟨hn,hz⟩
    exact ⟨neg_nonneg.mp hz,(sub_eq_zero.mp hn).symm⟩

theorem bowlBoundaryAmbientChart_mem_source (m : ℕ) (hm : 0<m) (z : Circle) :
    (DoubleTwistSeifertNegativeBowl.bowlBoundaryCircle m hm z : Space)∈(bowlBoundaryAmbientChart m hm z).source :=by
  rw [bowlBoundaryAmbientChart_source,mem_preimage,DoubleTwistSeifertNegativeBowl.bowlBoundaryCircle_ambient,PlanarLift.projection_lift]
  exact (DoubleTwistSeifertNegativeBowl.bowlDefiningChart_spec m hm z).2.1

def bowlAwayOpen (m : ℕ) (hm : 0<m) : Set Space:=(⋃p : Fin 2,bandImage m hm p)ᶜ

theorem bowlAwayOpen_isOpen (m : ℕ) (hm : 0<m) : IsOpen (bowlAwayOpen m hm) :=
  (isCompact_iUnion (fun p : Fin 2=>bandImage_isCompact m hm p)).isClosed.isOpen_compl

theorem bowlAwayOpen_mem (m : ℕ) (hm : 0<m) (w : DoubleTwistSeifertNegativeBowl.Bowl m hm)
    (ho : (w : Space)∉attachingAxes m hm) : (w : Space)∈bowlAwayOpen m hm :=by
  intro hBands
  obtain ⟨p,hp⟩:=mem_iUnion.mp hBands
  have hInt : (w : Space)∈bandImage m hm p ∩DoubleTwistSeifertNegativeBowl.negativeBowlSet m hm:=⟨hp,w.property⟩
  rw [band_bowl_intersection m hm p] at hInt
  obtain ⟨a,ha⟩:=mem_iUnion.mp hInt
  exact ho (mem_iUnion.mpr ⟨a.val,ha⟩)

theorem bowlAwayOpen_world_iff (m : ℕ) (hm : 0<m) (w : Space) (hw : w∈bowlAwayOpen m hm) :
    w∈positiveCarrierSet m hm ↔w∈DoubleTwistSeifertNegativeBowl.negativeBowlSet m hm :=by
  constructor
  · rintro (hBowl|hBands)
    · exact hBowl
    · exact (hw hBands).elim
  · exact Or.inl

/-- Actual whole World boundary normal form away the attaching axes. Other whole
pieces are excluded by the proved exact intersection theorem. -/
theorem exists_boundary_bowl_ambient_normal_form (m : ℕ) (hm : 0<m) (z : Circle)
    (ho : (DoubleTwistSeifertNegativeBowl.bowlBoundaryCircle m hm z : Space)∉attachingAxes m hm) :
    ∃Phi : PartialDiffeomorph 𝓘(ℝ,Space) 𝓘(ℝ,Space) Space Space ∞,
      (DoubleTwistSeifertNegativeBowl.bowlBoundaryCircle m hm z : Space)∈Phi.source ∧
      (∀w,Phi w 1=-w 2) ∧
      ∀w∈Phi.source,w∈positiveCarrierSet m hm ↔Phi w 0=0 ∧0≤Phi w 1 :=by
  let Phi:=restrictEuclideanPartialDiffeomorph (bowlBoundaryAmbientChart m hm z)
    (bowlAwayOpen m hm) (bowlAwayOpen_isOpen m hm)
  refine ⟨Phi,⟨bowlBoundaryAmbientChart_mem_source m hm z,
    bowlAwayOpen_mem m hm (DoubleTwistSeifertNegativeBowl.bowlBoundaryCircle m hm z) ho⟩,?_,?_⟩
  · intro w
    exact congrArg (fun v : Space=>v 1) (bowlBoundaryAmbientChart_formula m hm z w)
  · intro w hw
    change w∈(bowlBoundaryAmbientChart m hm z).source ∧w∈bowlAwayOpen m hm at hw
    exact (bowlAwayOpen_world_iff m hm w hw.2).trans (bowlBoundaryAmbientChart_bowl_iff m hm z w)

/-- Actual local height-graph coordinate change. Smoothness is asserted only on
its true open base domain; inverse laws are algebraically proved. -/
def heightGraphPartialChart (g : E2→ℝ) (U : Set E2) (hU : IsOpen U) (hg : ContDiffOn ℝ ∞ g U) :
    PartialDiffeomorph 𝓘(ℝ,Space) 𝓘(ℝ,Space) Space Space ∞ where
  toFun w:=![w 2+g (pairEuclidean (w 0,w 1)),w 0,w 1]
  invFun u:=![u 1,u 2,u 0-g (pairEuclidean (u 1,u 2))]
  source:={w | pairEuclidean (w 0,w 1)∈U}
  target:={u | pairEuclidean (u 1,u 2)∈U}
  map_source':=by intro w hw;exact hw
  map_target':=by intro u hu;exact hu
  left_inv':=by
    intro w _
    ext i
    fin_cases i
    · rfl
    · rfl
    · change w 2+g (pairEuclidean (w 0,w 1))-g (pairEuclidean (w 0,w 1))=w 2
      simp
  right_inv':=by
    intro u _
    ext i
    fin_cases i
    · change u 0-g (pairEuclidean (u 1,u 2))+g (pairEuclidean (u 1,u 2))=u 0
      simp
    · rfl
    · rfl
  open_source:=hU.preimage (pairEuclidean.continuous.comp ((continuous_apply 0).prodMk (continuous_apply 1)))
  open_target:=hU.preimage (pairEuclidean.continuous.comp ((continuous_apply 1).prodMk (continuous_apply 2)))
  contMDiffOn_toFun:=by
    have hp : ContDiff ℝ ∞ (fun w : Space=>pairEuclidean (w 0,w 1)):=
      pairEuclidean.contDiff.comp ((contDiff_apply ℝ ℝ 0).prodMk (contDiff_apply ℝ ℝ 1))
    have hG:=hg.comp hp.contDiffOn (fun _ hw=>hw)
    apply ContDiffOn.contMDiffOn
    apply contDiffOn_pi.mpr
    intro i
    fin_cases i
    · exact (contDiff_apply ℝ ℝ 2).contDiffOn.add hG
    · exact (contDiff_apply ℝ ℝ 0).contDiffOn
    · exact (contDiff_apply ℝ ℝ 1).contDiffOn
  contMDiffOn_invFun:=by
    have hp : ContDiff ℝ ∞ (fun w : Space=>pairEuclidean (w 1,w 2)):=
      pairEuclidean.contDiff.comp ((contDiff_apply ℝ ℝ 1).prodMk (contDiff_apply ℝ ℝ 2))
    have hG:=hg.comp hp.contDiffOn (fun _ hw=>hw)
    apply ContDiffOn.contMDiffOn
    apply contDiffOn_pi.mpr
    intro i
    fin_cases i
    · exact (contDiff_apply ℝ ℝ 1).contDiffOn
    · exact (contDiff_apply ℝ ℝ 2).contDiffOn
    · exact (contDiff_apply ℝ ℝ 0).contDiffOn.sub hG

def bowlInteriorPlanarDiffeomorph (m : ℕ) (hm : 0<m)
    (p : DoubleTwistSeifertOuterPlanarCarrier.CarrierInterior m hm) :
    PartialDiffeomorph 𝓘(ℝ,Fin 2→ℝ) 𝓘(ℝ,E2) (Fin 2→ℝ) E2 ∞ where
  toPartialEquiv:=(DoubleTwistSeifertOuterPlanarCarrier.carrierInteriorAmbientChart m hm p).toPartialEquiv
  open_source:=(DoubleTwistSeifertOuterPlanarCarrier.carrierInteriorAmbientChart m hm p).open_source
  open_target:=(DoubleTwistSeifertOuterPlanarCarrier.carrierInteriorAmbientChart m hm p).open_target
  contMDiffOn_toFun:=(DoubleTwistSeifertOuterPlanarCarrier.carrierInteriorAmbientChart_contDiffOn m hm p).contMDiffOn
  contMDiffOn_invFun:=(DoubleTwistSeifertOuterPlanarCarrier.carrierInteriorAmbientChart_symm_contDiffOn m hm p).contMDiffOn

def bowlInteriorRootProfile (m : ℕ) (hm : 0<m)
    (p : DoubleTwistSeifertOuterPlanarCarrier.CarrierInterior m hm) (u : E2) : ℝ:=
  Real.sqrt (DoubleTwistSeifertNegativeBowl.definingFunction m hm
    ((DoubleTwistSeifertOuterPlanarCarrier.carrierInteriorAmbientChart m hm p).symm u))

theorem bowlInteriorRootProfile_contDiffOn (m : ℕ) (hm : 0<m)
    (p : DoubleTwistSeifertOuterPlanarCarrier.CarrierInterior m hm) :
    ContDiffOn ℝ ∞ (bowlInteriorRootProfile m hm p)
      (DoubleTwistSeifertOuterPlanarCarrier.carrierInteriorAmbientChart m hm p).target :=by
  have hF:=(DoubleTwistSeifertNegativeBowl.definingFunction_smooth m hm).comp_contDiffOn
    (DoubleTwistSeifertOuterPlanarCarrier.carrierInteriorAmbientChart_symm_contDiffOn m hm p)
  apply hF.sqrt
  intro u hu
  have hpos:=(DoubleTwistSeifertNegativeBowl.definingFunction_pos_iff m hm _).mpr
    ((DoubleTwistSeifertOuterPlanarCarrier.carrierInteriorAmbientChart m hm p).map_target hu).2.1
  exact hpos.ne'

/-- Interior sqrt appears only on a proved f>0 open chart, never as a smooth
boundary inverse. The genuine 3D inverse retains the transverse height. -/
def bowlInteriorAmbientChart (m : ℕ) (hm : 0<m)
    (p : DoubleTwistSeifertOuterPlanarCarrier.CarrierInterior m hm) :
    PartialDiffeomorph 𝓘(ℝ,Space) 𝓘(ℝ,Space) Space Space ∞ :=
  (liftPlanarPartialChart (bowlInteriorPlanarDiffeomorph m hm p)).trans
    (heightGraphPartialChart (bowlInteriorRootProfile m hm p)
      (DoubleTwistSeifertOuterPlanarCarrier.carrierInteriorAmbientChart m hm p).target
      (DoubleTwistSeifertOuterPlanarCarrier.carrierInteriorAmbientChart m hm p).open_target
      (bowlInteriorRootProfile_contDiffOn m hm p))

theorem bowlInteriorAmbientChart_source (m : ℕ) (hm : 0<m)
    (p : DoubleTwistSeifertOuterPlanarCarrier.CarrierInterior m hm) :
    (bowlInteriorAmbientChart m hm p).source=
      PlanarLift.projection ⁻¹'(DoubleTwistSeifertOuterPlanarCarrier.carrierInteriorAmbientChart m hm p).source :=by
  ext w
  let C:=DoubleTwistSeifertOuterPlanarCarrier.carrierInteriorAmbientChart m hm p
  have he : pairEuclidean ((C (PlanarLift.projection w)) 0,(C (PlanarLift.projection w)) 1)=C (PlanarLift.projection w):=by
    ext i;fin_cases i <;>rfl
  change (PlanarLift.projection w∈C.source ∧pairEuclidean ((C (PlanarLift.projection w)) 0,
    (C (PlanarLift.projection w)) 1)∈C.target)↔PlanarLift.projection w∈C.source
  rw [he]
  exact ⟨And.left,fun hw=>⟨hw,C.map_source hw⟩⟩

theorem bowlInteriorAmbientChart_formula (m : ℕ) (hm : 0<m)
    (p : DoubleTwistSeifertOuterPlanarCarrier.CarrierInterior m hm) (w : Space)
    (hw : w∈(bowlInteriorAmbientChart m hm p).source) :
    bowlInteriorAmbientChart m hm p w=
      ![w 2+Real.sqrt (DoubleTwistSeifertNegativeBowl.definingFunction m hm (PlanarLift.projection w)),
        (DoubleTwistSeifertOuterPlanarCarrier.carrierInteriorAmbientChart m hm p (PlanarLift.projection w)) 0,
        (DoubleTwistSeifertOuterPlanarCarrier.carrierInteriorAmbientChart m hm p (PlanarLift.projection w)) 1] :=by
  let C:=DoubleTwistSeifertOuterPlanarCarrier.carrierInteriorAmbientChart m hm p
  have he : pairEuclidean ((C (PlanarLift.projection w)) 0,(C (PlanarLift.projection w)) 1)=C (PlanarLift.projection w):=by
    ext i;fin_cases i <;>rfl
  have hSource : PlanarLift.projection w∈C.source:=by
    rw [bowlInteriorAmbientChart_source] at hw
    exact hw
  have hInv : C.symm (pairEuclidean ((C (PlanarLift.projection w)) 0,(C (PlanarLift.projection w)) 1))=PlanarLift.projection w :=
    he.symm ▸C.left_inv hSource
  ext i
  fin_cases i
  · change w 2+Real.sqrt (DoubleTwistSeifertNegativeBowl.definingFunction m hm
      (C.symm (pairEuclidean ((C (PlanarLift.projection w)) 0,(C (PlanarLift.projection w)) 1))))=_
    rw [hInv]
    rfl
  · rfl
  · rfl

theorem bowlInteriorAmbientChart_bowl_iff (m : ℕ) (hm : 0<m)
    (p : DoubleTwistSeifertOuterPlanarCarrier.CarrierInterior m hm) (w : Space)
    (hw : w∈(bowlInteriorAmbientChart m hm p).source) :
    w∈DoubleTwistSeifertNegativeBowl.negativeBowlSet m hm ↔bowlInteriorAmbientChart m hm p w 0=0 ∧
      0≤bowlInteriorAmbientChart m hm p w 1 :=by
  have hSource : PlanarLift.projection w∈(DoubleTwistSeifertOuterPlanarCarrier.carrierInteriorAmbientChart m hm p).source:=by
    rw [bowlInteriorAmbientChart_source] at hw
    exact hw
  have hf:=(DoubleTwistSeifertNegativeBowl.definingFunction_pos_iff m hm _).mpr hSource.2.1
  have hpos : 0<(DoubleTwistSeifertOuterPlanarCarrier.carrierInteriorAmbientChart m hm p (PlanarLift.projection w)) 0:=hSource.2.2
  rw [bowlInteriorAmbientChart_formula m hm p w hw]
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one]
  change (w 2≤0 ∧(w 2)^2=DoubleTwistSeifertNegativeBowl.definingFunction m hm (PlanarLift.projection w))↔
    w 2+Real.sqrt (DoubleTwistSeifertNegativeBowl.definingFunction m hm (PlanarLift.projection w))=0 ∧_
  rw [and_iff_left hpos.le]
  constructor
  · rintro ⟨hz,hfEq⟩
    rw [←hfEq,Real.sqrt_sq_eq_abs,abs_of_nonpos hz]
    ring
  · intro hN
    have hz : w 2=-Real.sqrt (DoubleTwistSeifertNegativeBowl.definingFunction m hm (PlanarLift.projection w)):=by linarith
    refine ⟨hz ▸neg_nonpos.mpr (Real.sqrt_nonneg _),?_⟩
    rw [hz,neg_sq]
    exact Real.sq_sqrt hf.le

theorem bowlInteriorAmbientChart_normal_readout (m : ℕ) (hm : 0<m)
    (p : DoubleTwistSeifertOuterPlanarCarrier.CarrierInterior m hm) (w : Space) :
    bowlInteriorAmbientChart m hm p w 1=
      (DoubleTwistSeifertOuterPlanarCarrier.carrierInteriorAmbientChart m hm p (PlanarLift.projection w)) 0 :=rfl

theorem bowlInteriorAmbientChart_mem_source (m : ℕ) (hm : 0<m)
    (p : DoubleTwistSeifertOuterPlanarCarrier.CarrierInterior m hm) :
    DoubleTwistSeifertNegativeBowl.negativeBowlLift m hm p∈(bowlInteriorAmbientChart m hm p).source :=by
  rw [bowlInteriorAmbientChart_source,mem_preimage,DoubleTwistSeifertNegativeBowl.projection_negativeBowlLift]
  exact DoubleTwistSeifertOuterPlanarCarrier.carrierInteriorAmbientChart_mem_source m hm p

/-- The actual same-projection negative-bowl interior point supplies the genuine
whole World normal form; the readout is retained by the existential contract. -/
theorem exists_interior_bowl_ambient_normal_form (m : ℕ) (hm : 0<m)
    (p : DoubleTwistSeifertOuterPlanarCarrier.CarrierInterior m hm)
    (ho : DoubleTwistSeifertNegativeBowl.negativeBowlLift m hm p∉attachingAxes m hm) :
    ∃Phi : PartialDiffeomorph 𝓘(ℝ,Space) 𝓘(ℝ,Space) Space Space ∞,
      DoubleTwistSeifertNegativeBowl.negativeBowlLift m hm p∈Phi.source ∧
      (∀w,Phi w 1=(DoubleTwistSeifertOuterPlanarCarrier.carrierInteriorAmbientChart m hm p (PlanarLift.projection w)) 0) ∧
      (∀w∈Phi.source,0<Phi w 1) ∧
      ∀w∈Phi.source,w∈positiveCarrierSet m hm ↔Phi w 0=0 ∧0≤Phi w 1 :=by
  have hB : DoubleTwistSeifertNegativeBowl.negativeBowlLift m hm p∈DoubleTwistSeifertNegativeBowl.negativeBowlSet m hm:=
    DoubleTwistSeifertNegativeBowl.negativeBowlLift_mem m hm p (interior_subset p.property)
  let Phi:=restrictEuclideanPartialDiffeomorph (bowlInteriorAmbientChart m hm p)
    (bowlAwayOpen m hm) (bowlAwayOpen_isOpen m hm)
  refine ⟨Phi,⟨bowlInteriorAmbientChart_mem_source m hm p,bowlAwayOpen_mem m hm ⟨_,hB⟩ ho⟩,
    bowlInteriorAmbientChart_normal_readout m hm p,?_,?_⟩
  · intro w hw
    change w∈(bowlInteriorAmbientChart m hm p).source ∧w∈bowlAwayOpen m hm at hw
    have hC : PlanarLift.projection w∈(DoubleTwistSeifertOuterPlanarCarrier.carrierInteriorAmbientChart m hm p).source:=by
      rw [bowlInteriorAmbientChart_source] at hw
      exact hw.1
    rw [show Phi w 1=bowlInteriorAmbientChart m hm p w 1 from rfl,bowlInteriorAmbientChart_normal_readout]
    exact hC.2.2
  · intro w hw
    change w∈(bowlInteriorAmbientChart m hm p).source ∧w∈bowlAwayOpen m hm at hw
    exact (bowlAwayOpen_world_iff m hm w hw.2).trans (bowlInteriorAmbientChart_bowl_iff m hm p w hw.1)

abbrev BowlOffAxis (m : ℕ) (hm : 0<m) :=
  {w : DoubleTwistSeifertNegativeBowl.Bowl m hm // (w : Space)∉attachingAxes m hm}

abbrev BandOffAxis (m : ℕ) (hm : 0<m) :=
  Σp : Fin 2,{x : E2 // x∈trimmedBandSource m hm ∧finalBand m hm p x∉attachingAxes m hm}

abbrev SeamInterior (m : ℕ) (hm : 0<m) :=Σa : Fin 4,{y : ℝ // |y|<endRadius m hm a}

abbrev PositiveAtlasIndex (m : ℕ) (hm : 0<m) :=
  BowlOffAxis m hm ⊕(BandOffAxis m hm ⊕(SeamInterior m hm ⊕(Fin 4×Fin 2)))

def positiveAtlasCenter (m : ℕ) (hm : 0<m) : PositiveAtlasIndex m hm→Space:=
  Sum.elim (fun b=>b.val)
    (Sum.elim (fun b=>finalBand m hm b.1 b.2.val)
      (Sum.elim (fun s=>worldGraph m hm s.1 (s.2.val,0))
        (fun e=>worldGraph m hm e.1 (endpointAnchor m hm e.1 e.2))))

/-- The actual first native coordinate, preserved in the selected chart contract.
The branch is determined by the geometric center, not by a desired conclusion. -/
def bowlNormalReadout (m : ℕ) (hm : 0<m) (b : DoubleTwistSeifertNegativeBowl.Bowl m hm) (w : Space) : ℝ:=
  if (b : Space) 2=0 then -w 2 else 1+w 0-(b : Space) 0

def positiveRawNormalValue (m : ℕ) (hm : 0<m) : PositiveAtlasIndex m hm→Space→ℝ:=
  Sum.elim (fun b=>bowlNormalReadout m hm b.val)
    (Sum.elim (fun b w=>bandCoordinateShift b.2.val+bandCoordinateSlope b.2.val*(bandAmbientSource m hm b.1 w) 1)
      (Sum.elim (fun _ w=>1+w 2) (fun e w=>endpointF m hm e.1 e.2 (graphInverse m hm e.1 w))))

theorem positiveRawNormalValue_contDiff (m : ℕ) (hm : 0<m) (a : PositiveAtlasIndex m hm) :
    ContDiff ℝ ∞ (positiveRawNormalValue m hm a) :=by
  cases a with
  | inl b=>
      change ContDiff ℝ ∞ (fun w : Space=>
        if (b.val : Space) 2=0 then -w 2 else 1+w 0-(b.val : Space) 0)
      split
      · exact (contDiff_apply ℝ ℝ 2).neg
      · exact (contDiff_const.add (contDiff_apply ℝ ℝ 0)).sub contDiff_const
  | inr a=>
      cases a with
      | inl b=>
          exact contDiff_const.add (contDiff_const.mul
            ((PiLp.proj 2 (fun _ : Fin 2=>ℝ) 1 : E2→L[ℝ]ℝ).contDiff.comp (bandAmbientSource_contDiff m hm b.1)))
      | inr a=>
          cases a with
          | inl _=>exact contDiff_const.add (contDiff_apply ℝ ℝ 2)
          | inr e=>exact (endpointF_contDiff m hm e.1 e.2).comp (graphInverse_contDiff m hm e.1)

private theorem bowlInterior_first_coordinate (m : ℕ) (hm : 0<m)
    (p : DoubleTwistSeifertOuterPlanarCarrier.CarrierInterior m hm) (w : Space) :
    (DoubleTwistSeifertOuterPlanarCarrier.carrierInteriorAmbientChart m hm p (PlanarLift.projection w)) 0=
      1+w 0-(p : Fin 2→ℝ) 0 :=by
  change w 0+(1-(p : Fin 2→ℝ) 0)=1+w 0-(p : Fin 2→ℝ) 0
  ring

/-- Exhaustive actual Bowl-off-axis case: original height zero uses its genuine
whole outer Circle, otherwise f>0 supplies the actual interior point. -/
theorem exists_bowl_ambient_normal_form (m : ℕ) (hm : 0<m)
    (b : DoubleTwistSeifertNegativeBowl.Bowl m hm) (ho : (b : Space)∉attachingAxes m hm) :
    ∃Phi : PartialDiffeomorph 𝓘(ℝ,Space) 𝓘(ℝ,Space) Space Space ∞,
      (b : Space)∈Phi.source ∧(∀w,Phi w 1=bowlNormalReadout m hm b w) ∧
      ∀w∈Phi.source,w∈positiveCarrierSet m hm ↔Phi w 0=0 ∧0≤Phi w 1 :=by
  by_cases hz : (b : Space) 2=0
  · have hMem : b∈range (DoubleTwistSeifertNegativeBowl.bowlBoundaryCircle m hm):=by
      rw [←DoubleTwistSeifertNegativeBowl.bowl_height_zero_eq_circle]
      exact hz
    obtain ⟨z,he⟩:=hMem
    have hVal:=congrArg Subtype.val he
    have hoZ : (DoubleTwistSeifertNegativeBowl.bowlBoundaryCircle m hm z : Space)∉attachingAxes m hm:=by
      rw [hVal]
      exact ho
    obtain ⟨Phi,hSource,hRead,hWorld⟩:=exists_boundary_bowl_ambient_normal_form m hm z hoZ
    refine ⟨Phi,?_,?_,hWorld⟩
    · rw [←hVal]
      exact hSource
    · intro w
      rw [bowlNormalReadout,ite_eq_left hz]
      exact hRead w
  · have hpos : 0<DoubleTwistSeifertNegativeBowl.definingFunction m hm (PlanarLift.projection b) :=by
      rw [←b.property.2]
      exact sq_pos_of_ne_zero hz
    let p : DoubleTwistSeifertOuterPlanarCarrier.CarrierInterior m hm:=
      ⟨PlanarLift.projection b,(DoubleTwistSeifertNegativeBowl.definingFunction_pos_iff m hm _).mp hpos⟩
    have he : DoubleTwistSeifertNegativeBowl.negativeBowlLift m hm p=(b : Space):=
      DoubleTwistSeifertNegativeBowl.negativeBowlLift_projection m hm b b.property
    have hoP : DoubleTwistSeifertNegativeBowl.negativeBowlLift m hm p∉attachingAxes m hm:=by
      rw [he]
      exact ho
    obtain ⟨Phi,hSource,hRead,_,hWorld⟩:=exists_interior_bowl_ambient_normal_form m hm p hoP
    refine ⟨Phi,?_,?_,hWorld⟩
    · rw [←he]
      exact hSource
    · intro w
      rw [bowlNormalReadout,ite_eq_right hz,hRead w,bowlInterior_first_coordinate]
      rfl

/-- Every actual geometric index generates its genuine ambient normal form,
true two inverses, whole World iff and SAME raw first-coordinate readout. -/
theorem exists_positiveAmbientChart (m : ℕ) (hm : 0<m) (a : PositiveAtlasIndex m hm) :
    ∃Phi : PartialDiffeomorph 𝓘(ℝ,Space) 𝓘(ℝ,Space) Space Space ∞,
      positiveAtlasCenter m hm a∈Phi.source ∧(∀w,Phi w 1=positiveRawNormalValue m hm a w) ∧
      ∀w∈Phi.source,w∈positiveCarrierSet m hm ↔Phi w 0=0 ∧0≤Phi w 1 :=by
  cases a with
  | inl b=>exact exists_bowl_ambient_normal_form m hm b.val b.property
  | inr a=>
      cases a with
      | inl b=>exact exists_band_ambient_normal_form m hm b.1 b.2.val b.2.property.1 b.2.property.2
      | inr a=>
          cases a with
          | inl s=>
              obtain ⟨Phi,hSource,_,hRead,hWorld⟩:=exists_seam_ambient_normal_form m hm s.1 s.2.val s.2.property
              exact ⟨Phi,hSource,hRead,hWorld⟩
          | inr e=>
              refine ⟨endpointAmbientChart m hm e.1 e.2,endpointAmbientChart_anchor m hm e.1 e.2,?_,?_⟩
              · intro w
                exact congrArg (fun v : Space=>v 1) (endpointAmbientChart_formula m hm e.1 e.2 w)
              · exact endpoint_whole_world_iff m hm e.1 e.2

def positiveAmbientChart (m : ℕ) (hm : 0<m) (a : PositiveAtlasIndex m hm) :
    PartialDiffeomorph 𝓘(ℝ,Space) 𝓘(ℝ,Space) Space Space ∞ :=(exists_positiveAmbientChart m hm a).choose

theorem positiveAmbientChart_spec (m : ℕ) (hm : 0<m) (a : PositiveAtlasIndex m hm) :
    positiveAtlasCenter m hm a∈(positiveAmbientChart m hm a).source ∧
      (∀w,positiveAmbientChart m hm a w 1=positiveRawNormalValue m hm a w) ∧
      ∀w∈(positiveAmbientChart m hm a).source,w∈positiveCarrierSet m hm ↔
        positiveAmbientChart m hm a w 0=0 ∧0≤positiveAmbientChart m hm a w 1 :=
  (exists_positiveAmbientChart m hm a).choose_spec

theorem positiveAtlasCenter_mem (m : ℕ) (hm : 0<m) (a : PositiveAtlasIndex m hm) :
    positiveAtlasCenter m hm a∈positiveCarrierSet m hm :=by
  cases a with
  | inl b=>exact Or.inl b.val.property
  | inr a=>
      cases a with
      | inl b=>exact Or.inr (mem_iUnion.mpr ⟨b.1,b.2.val,b.2.property.1,rfl⟩)
      | inr a=>
          cases a with
          | inl s=>
              have he : worldGraph m hm s.1 (s.2.val,0)=DoubleTwistSeifertGlobalPortSources.portGraph m hm s.1 s.2.val:=by
                simp only [worldGraph,neg_zero,←portGraph_fold_axis]
              change worldGraph m hm s.1 (s.2.val,0)∈positiveCarrierSet m hm
              apply Or.inl
              rw [he]
              exact portGraph_mem_bowl m hm s.1 s.2.val s.2.property.le
          | inr e=>exact endpointAnchor_mem_world m hm e.1 e.2

def positiveAtlasPoint (m : ℕ) (hm : 0<m) (a : PositiveAtlasIndex m hm) : PositiveCarrier m hm:=
  ⟨positiveAtlasCenter m hm a,positiveAtlasCenter_mem m hm a⟩

/-- Every literal World point is the center of an actual geometric index.
The axis classification is exhaustive: strict radial parameter is a seam,
and either endpoint radius gives one of the actual eight endpoints. -/
theorem exists_positiveAtlasIndex_center (m : ℕ) (hm : 0<m) (w : PositiveCarrier m hm) :
    ∃a : PositiveAtlasIndex m hm,positiveAtlasPoint m hm a=w :=by
  by_cases hAxis : (w : Space)∈attachingAxes m hm
  · obtain ⟨a,ha⟩:=mem_iUnion.mp hAxis
    obtain ⟨y,hy,he⟩:=ha
    have hGraph : worldGraph m hm a (y,0)=(w : Space):=by
      simp only [worldGraph,neg_zero,←portGraph_fold_axis]
      exact he
    have hAbsLe : |y|≤endRadius m hm a:=abs_le.mpr hy
    by_cases hStrict : |y|<endRadius m hm a
    · refine ⟨Sum.inr (Sum.inr (Sum.inl ⟨a,⟨y,hStrict⟩⟩)),?_⟩
      apply Subtype.ext
      exact hGraph
    · have hAbs : |y|=endRadius m hm a:=le_antisymm hAbsLe (le_of_not_gt hStrict)
      by_cases hy0 : 0≤y
      · have hyR : y=endRadius m hm a:=by simpa only [abs_of_nonneg hy0] using hAbs
        refine ⟨Sum.inr (Sum.inr (Sum.inr (a,0))),?_⟩
        apply Subtype.ext
        change worldGraph m hm a (endpointAnchor m hm a 0)=(w : Space)
        simpa [endpointAnchor,endTransitionAnchor,strandSign,hyR] using hGraph
      · have hyR : y= -endRadius m hm a:=by
          rw [abs_of_neg (lt_of_not_ge hy0)] at hAbs
          linarith
        refine ⟨Sum.inr (Sum.inr (Sum.inr (a,1))),?_⟩
        apply Subtype.ext
        change worldGraph m hm a (endpointAnchor m hm a 1)=(w : Space)
        simpa [endpointAnchor,endTransitionAnchor,strandSign,hyR] using hGraph
  · rcases w.property with hBowl|hBand
    · refine ⟨Sum.inl ⟨⟨(w : Space),hBowl⟩,hAxis⟩,?_⟩
      apply Subtype.ext
      rfl
    · obtain ⟨p,hp⟩:=mem_iUnion.mp hBand
      obtain ⟨x,hx,he⟩:=hp
      have hxAxis : finalBand m hm p x∉attachingAxes m hm:=by
        rw [he]
        exact hAxis
      refine ⟨Sum.inr (Sum.inl ⟨p,⟨x,hx,hxAxis⟩⟩),?_⟩
      apply Subtype.ext
      exact he

def positiveSelectedIndex (m : ℕ) (hm : 0<m) (w : PositiveCarrier m hm) : PositiveAtlasIndex m hm:=
  (exists_positiveAtlasIndex_center m hm w).choose

theorem positiveSelectedIndex_center (m : ℕ) (hm : 0<m) (w : PositiveCarrier m hm) :
    positiveAtlasPoint m hm (positiveSelectedIndex m hm w)=w :=
  (exists_positiveAtlasIndex_center m hm w).choose_spec

def positiveWorldOpen (m : ℕ) (hm : 0<m) (a : PositiveAtlasIndex m hm) : Set Space:=
  (positiveAmbientChart m hm a).source

def positiveRawForward (m : ℕ) (hm : 0<m) (a : PositiveAtlasIndex m hm) (w : Space) : E2:=
  ambientSurfaceCoordinates (positiveAmbientChart m hm a w)

def positiveRawInverse (m : ℕ) (hm : 0<m) (a : PositiveAtlasIndex m hm) (u : E2) : Space:=
  (positiveAmbientChart m hm a).symm (ambientSurfaceSlice u)

def positiveCoordinateOpen (m : ℕ) (hm : 0<m) (a : PositiveAtlasIndex m hm) : Set E2:=
  ambientSurfaceSlice ⁻¹'(positiveAmbientChart m hm a).target

theorem positiveWorldOpen_isOpen (m : ℕ) (hm : 0<m) (a : PositiveAtlasIndex m hm) :
    IsOpen (positiveWorldOpen m hm a) :=(positiveAmbientChart m hm a).open_source

theorem positiveCoordinateOpen_isOpen (m : ℕ) (hm : 0<m) (a : PositiveAtlasIndex m hm) :
    IsOpen (positiveCoordinateOpen m hm a) :=
  (positiveAmbientChart m hm a).open_target.preimage ambientSurfaceSlice_contDiff.continuous

theorem positiveRawForward_contDiffOn (m : ℕ) (hm : 0<m) (a : PositiveAtlasIndex m hm) :
    ContDiffOn ℝ ∞ (positiveRawForward m hm a) (positiveWorldOpen m hm a) :=
  ambientSurfaceCoordinates_contDiff.comp_contDiffOn (positiveAmbientChart m hm a).contMDiffOn.contDiffOn

theorem positiveRawInverse_contDiffOn (m : ℕ) (hm : 0<m) (a : PositiveAtlasIndex m hm) :
    ContDiffOn ℝ ∞ (positiveRawInverse m hm a) (positiveCoordinateOpen m hm a) :=
  (positiveAmbientChart m hm a).symm.contMDiffOn.contDiffOn.comp
    ambientSurfaceSlice_contDiff.contDiffOn (fun _ hu=>hu)

theorem ambientSurfaceCoordinates_slice (u : E2) :
    ambientSurfaceCoordinates (ambientSurfaceSlice u)=u :=by
  ext i
  fin_cases i <;>rfl

theorem positiveRawForward_inverse (m : ℕ) (hm : 0<m) (a : PositiveAtlasIndex m hm) (u : E2)
    (hu : u∈positiveCoordinateOpen m hm a) :
    positiveRawForward m hm a (positiveRawInverse m hm a u)=u :=by
  change ambientSurfaceCoordinates
    (positiveAmbientChart m hm a ((positiveAmbientChart m hm a).symm (ambientSurfaceSlice u)))=u
  have he:=(positiveAmbientChart m hm a).right_inv hu
  exact (congrArg ambientSurfaceCoordinates he).trans (ambientSurfaceCoordinates_slice u)

theorem positiveRawForward_slice_of_world (m : ℕ) (hm : 0<m) (a : PositiveAtlasIndex m hm)
    (w : PositiveCarrier m hm) (hw : (w : Space)∈positiveWorldOpen m hm a) :
    ambientSurfaceSlice (positiveRawForward m hm a w)=positiveAmbientChart m hm a w :=by
  have h0:=((positiveAmbientChart_spec m hm a).2.2 (w : Space) hw).mp w.property
  ext i
  fin_cases i
  · exact h0.1.symm
  · rfl
  · rfl

theorem positiveRawInverse_forward (m : ℕ) (hm : 0<m) (a : PositiveAtlasIndex m hm)
    (w : PositiveCarrier m hm) (hw : (w : Space)∈positiveWorldOpen m hm a) :
    positiveRawInverse m hm a (positiveRawForward m hm a w)=(w : Space) :=by
  change (positiveAmbientChart m hm a).symm
    (ambientSurfaceSlice (positiveRawForward m hm a w))=(w : Space)
  rw [positiveRawForward_slice_of_world m hm a w hw]
  exact (positiveAmbientChart m hm a).left_inv hw

theorem positiveRawForward_mem_coordinateOpen (m : ℕ) (hm : 0<m) (a : PositiveAtlasIndex m hm)
    (w : PositiveCarrier m hm) (hw : (w : Space)∈positiveWorldOpen m hm a) :
    positiveRawForward m hm a w∈positiveCoordinateOpen m hm a :=by
  change ambientSurfaceSlice (positiveRawForward m hm a w)∈(positiveAmbientChart m hm a).target
  rw [positiveRawForward_slice_of_world m hm a w hw]
  exact (positiveAmbientChart m hm a).map_source hw

theorem positiveRawForward_mem_model_range (m : ℕ) (hm : 0<m) (a : PositiveAtlasIndex m hm)
    (w : PositiveCarrier m hm) (hw : (w : Space)∈positiveWorldOpen m hm a) :
    positiveRawForward m hm a w∈range (𝓡∂ 2) :=by
  rw [range_modelWithCornersEuclideanHalfSpace]
  change 0≤positiveAmbientChart m hm a w 1
  exact (((positiveAmbientChart_spec m hm a).2.2 (w : Space) hw).mp w.property).2

theorem positiveRawInverse_mem_worldOpen (m : ℕ) (hm : 0<m) (a : PositiveAtlasIndex m hm)
    (u : E2) (hu : u∈positiveCoordinateOpen m hm a) :
    positiveRawInverse m hm a u∈positiveWorldOpen m hm a :=
  (positiveAmbientChart m hm a).map_target hu

theorem positiveRawInverse_mem_world (m : ℕ) (hm : 0<m) (a : PositiveAtlasIndex m hm)
    (u : E2) (hu : u∈positiveCoordinateOpen m hm a) (h0 : 0≤u 0) :
    positiveRawInverse m hm a u∈positiveCarrierSet m hm :=by
  refine ((positiveAmbientChart_spec m hm a).2.2 _
    (positiveRawInverse_mem_worldOpen m hm a u hu)).mpr ?_
  have he : positiveAmbientChart m hm a (positiveRawInverse m hm a u)=ambientSurfaceSlice u:=
    (positiveAmbientChart m hm a).right_inv hu
  refine ⟨congrArg (fun w : Space=>w 0) he,?_⟩
  exact h0.trans_eq (congrArg (fun w : Space=>w 1) he).symm

theorem positiveSelectedIndex_mem_worldOpen (m : ℕ) (hm : 0<m) (w : PositiveCarrier m hm) :
    (w : Space)∈positiveWorldOpen m hm (positiveSelectedIndex m hm w) :=by
  have he:=congrArg Subtype.val (positiveSelectedIndex_center m hm w)
  rw [←he]
  exact (positiveAmbientChart_spec m hm (positiveSelectedIndex m hm w)).1

theorem positiveWorldOpen_source_cover (m : ℕ) (hm : 0<m) :
    (⋃a : PositiveAtlasIndex m hm,(Subtype.val : PositiveCarrier m hm→Space) ⁻¹'positiveWorldOpen m hm a)=univ :=by
  apply eq_univ_of_forall
  intro w
  exact mem_iUnion.mpr ⟨positiveSelectedIndex m hm w,positiveSelectedIndex_mem_worldOpen m hm w⟩

/-- The actual inverse is used only on the generated coordinate target.
The arbitrary totalization outside this target never enters a chart proof. -/
def positiveNativeInverse (m : ℕ) (hm : 0<m) (a : PositiveAtlasIndex m hm)
    (u : NativeHalfSpace) : PositiveCarrier m hm :=by
  classical
  exact if hu : (𝓡∂ 2) u∈positiveCoordinateOpen m hm a then
    ⟨positiveRawInverse m hm a ((𝓡∂ 2) u),positiveRawInverse_mem_world m hm a ((𝓡∂ 2) u) hu u.property⟩
    else positiveBase m hm

theorem positiveNativeInverse_ambient (m : ℕ) (hm : 0<m) (a : PositiveAtlasIndex m hm)
    (u : NativeHalfSpace) (hu : (𝓡∂ 2) u∈positiveCoordinateOpen m hm a) :
    (positiveNativeInverse m hm a u : Space)=positiveRawInverse m hm a ((𝓡∂ 2) u) :=by
  simp only [positiveNativeInverse,dite_eq_left hu]

theorem positiveNativeForward_model (m : ℕ) (hm : 0<m) (a : PositiveAtlasIndex m hm)
    (w : PositiveCarrier m hm) (hw : (w : Space)∈positiveWorldOpen m hm a) :
    (𝓡∂ 2) ((𝓡∂ 2).symm (positiveRawForward m hm a w))=positiveRawForward m hm a w :=
  (𝓡∂ 2).right_inv (positiveRawForward_mem_model_range m hm a w hw)

/-- Uniform generated World-subtype native chart from each genuine ambient
normal form. Both inverse laws consume the proved actual range/World guards. -/
def positiveNativeChart (m : ℕ) (hm : 0<m) (a : PositiveAtlasIndex m hm) :
    OpenPartialHomeomorph (PositiveCarrier m hm) NativeHalfSpace where
  toFun w:=(𝓡∂ 2).symm (positiveRawForward m hm a w)
  invFun:=positiveNativeInverse m hm a
  source:=(Subtype.val : PositiveCarrier m hm→Space) ⁻¹'positiveWorldOpen m hm a
  target:=(𝓡∂ 2) ⁻¹'positiveCoordinateOpen m hm a
  map_source' w hw:=by
    change (𝓡∂ 2) ((𝓡∂ 2).symm (positiveRawForward m hm a w))∈positiveCoordinateOpen m hm a
    rw [positiveNativeForward_model m hm a w hw]
    exact positiveRawForward_mem_coordinateOpen m hm a w hw
  map_target' u hu:=by
    change (positiveNativeInverse m hm a u : Space)∈positiveWorldOpen m hm a
    rw [positiveNativeInverse_ambient m hm a u hu]
    exact positiveRawInverse_mem_worldOpen m hm a ((𝓡∂ 2) u) hu
  left_inv' w hw:=by
    apply Subtype.ext
    have hModel:=positiveNativeForward_model m hm a w hw
    have hTarget : (𝓡∂ 2) ((𝓡∂ 2).symm (positiveRawForward m hm a w))∈positiveCoordinateOpen m hm a:=by
      rw [hModel]
      exact positiveRawForward_mem_coordinateOpen m hm a w hw
    calc
      (positiveNativeInverse m hm a ((𝓡∂ 2).symm (positiveRawForward m hm a w)) : Space)=
          positiveRawInverse m hm a ((𝓡∂ 2) ((𝓡∂ 2).symm (positiveRawForward m hm a w))) :=
        positiveNativeInverse_ambient m hm a _ hTarget
      _ =positiveRawInverse m hm a (positiveRawForward m hm a w) :=congrArg (positiveRawInverse m hm a) hModel
      _ =(w : Space) :=positiveRawInverse_forward m hm a w hw
  right_inv' u hu:=by
    change (𝓡∂ 2).symm (positiveRawForward m hm a (positiveNativeInverse m hm a u))=u
    calc
      (𝓡∂ 2).symm (positiveRawForward m hm a (positiveNativeInverse m hm a u))=
          (𝓡∂ 2).symm (positiveRawForward m hm a (positiveRawInverse m hm a ((𝓡∂ 2) u))) :=
        congrArg (fun w : Space=>(𝓡∂ 2).symm (positiveRawForward m hm a w))
          (positiveNativeInverse_ambient m hm a u hu)
      _ =(𝓡∂ 2).symm ((𝓡∂ 2) u) :=congrArg (𝓡∂ 2).symm (positiveRawForward_inverse m hm a ((𝓡∂ 2) u) hu)
      _ =u :=(𝓡∂ 2).left_inv u
  open_source:=(positiveWorldOpen_isOpen m hm a).preimage continuous_subtype_val
  open_target:=(positiveCoordinateOpen_isOpen m hm a).preimage (𝓡∂ 2).continuous
  continuousOn_toFun:=(𝓡∂ 2).continuous_symm.comp_continuousOn
    ((positiveRawForward_contDiffOn m hm a).continuousOn.comp continuous_subtype_val.continuousOn (fun _ hw=>hw))
  continuousOn_invFun:=by
    apply Topology.IsEmbedding.subtypeVal.continuousOn_iff.mpr
    exact ((positiveRawInverse_contDiffOn m hm a).continuousOn.comp
      (𝓡∂ 2).continuous.continuousOn (fun _ hu=>hu)).congr
        (fun u hu=>positiveNativeInverse_ambient m hm a u hu)

theorem positiveNativeChart_source (m : ℕ) (hm : 0<m) (a : PositiveAtlasIndex m hm) :
    (positiveNativeChart m hm a).source=(Subtype.val : PositiveCarrier m hm→Space) ⁻¹'positiveWorldOpen m hm a :=rfl

theorem positiveNativeChart_target (m : ℕ) (hm : 0<m) (a : PositiveAtlasIndex m hm) :
    (positiveNativeChart m hm a).target=(𝓡∂ 2) ⁻¹'positiveCoordinateOpen m hm a :=rfl

theorem positiveNativeChart_model (m : ℕ) (hm : 0<m) (a : PositiveAtlasIndex m hm)
    (w : PositiveCarrier m hm) (hw : w∈(positiveNativeChart m hm a).source) :
    (𝓡∂ 2) (positiveNativeChart m hm a w)=positiveRawForward m hm a w :=
  positiveNativeForward_model m hm a w hw

theorem positiveNativeChart_inverse_ambient (m : ℕ) (hm : 0<m) (a : PositiveAtlasIndex m hm)
    (u : NativeHalfSpace) (hu : u∈(positiveNativeChart m hm a).target) :
    ((positiveNativeChart m hm a).symm u : Space)=positiveRawInverse m hm a ((𝓡∂ 2) u) :=
  positiveNativeInverse_ambient m hm a u hu

theorem positiveNativeChart_mem_source (m : ℕ) (hm : 0<m) (a : PositiveAtlasIndex m hm) :
    positiveAtlasPoint m hm a∈(positiveNativeChart m hm a).source :=
  (positiveAmbientChart_spec m hm a).1

theorem positiveSelectedIndex_mem_source (m : ℕ) (hm : 0<m) (w : PositiveCarrier m hm) :
    w∈(positiveNativeChart m hm (positiveSelectedIndex m hm w)).source :=
  positiveSelectedIndex_mem_worldOpen m hm w

theorem positiveNativeChart_source_cover (m : ℕ) (hm : 0<m) :
    (⋃a : PositiveAtlasIndex m hm,(positiveNativeChart m hm a).source)=univ :=
  positiveWorldOpen_source_cover m hm

theorem positiveNativeChart_normal_readout (m : ℕ) (hm : 0<m) (a : PositiveAtlasIndex m hm)
    (w : PositiveCarrier m hm) (hw : w∈(positiveNativeChart m hm a).source) :
    ((𝓡∂ 2) (positiveNativeChart m hm a w)) 0=positiveRawNormalValue m hm a w :=by
  rw [positiveNativeChart_model m hm a w hw]
  change positiveAmbientChart m hm a w 1=positiveRawNormalValue m hm a w
  exact (positiveAmbientChart_spec m hm a).2.1 w

theorem positiveNativeChart_symm_ambient_contMDiffOn (m : ℕ) (hm : 0<m) (a : PositiveAtlasIndex m hm) :
    ContMDiffOn (𝓡∂ 2) 𝓘(ℝ,Space) ∞
      (fun u : NativeHalfSpace=>((positiveNativeChart m hm a).symm u : Space))
      (positiveNativeChart m hm a).target :=by
  exact ((positiveRawInverse_contDiffOn m hm a).contMDiffOn.comp
    (𝓡∂ 2).contMDiff.contMDiffOn (fun _ hu=>hu)).congr
      (fun u hu=>positiveNativeChart_inverse_ambient m hm a u hu)

/-- All orders of all geometric chart kinds use the written raw coordinates.
The model inverse is smooth only on the actual range, supplied here by the
whole World membership of the inverse chart and the second source guard. -/
theorem positiveNativeChart_transition_contMDiff (m : ℕ) (hm : 0<m)
    (a b : PositiveAtlasIndex m hm) :
    ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) ∞
      ((positiveNativeChart m hm a).symm.trans (positiveNativeChart m hm b))
      ((positiveNativeChart m hm a).symm.trans (positiveNativeChart m hm b)).source :=by
  have hInverse : ContMDiffOn (𝓡∂ 2) 𝓘(ℝ,Space) ∞
      (fun u : NativeHalfSpace=>((positiveNativeChart m hm a).symm u : Space))
      ((positiveNativeChart m hm a).symm.trans (positiveNativeChart m hm b)).source :=
    (positiveNativeChart_symm_ambient_contMDiffOn m hm a).mono (fun _ hu=>hu.1)
  have hRaw : ContMDiffOn (𝓡∂ 2) 𝓘(ℝ,E2) ∞
      (fun u : NativeHalfSpace=>positiveRawForward m hm b ((positiveNativeChart m hm a).symm u))
      ((positiveNativeChart m hm a).symm.trans (positiveNativeChart m hm b)).source :=
    (positiveRawForward_contDiffOn m hm b).contMDiffOn.comp hInverse (fun _ hu=>hu.2)
  change ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) ∞
    (fun u : NativeHalfSpace=>(𝓡∂ 2).symm
      (positiveRawForward m hm b ((positiveNativeChart m hm a).symm u))) _
  exact (𝓡∂ 2).contMDiffOn_symm.comp hRaw
    (fun u hu=>positiveRawForward_mem_model_range m hm b ((positiveNativeChart m hm a).symm u) hu.2)

/-- Genuine inverse transition, on the forward transition's actual target. -/
theorem positiveNativeChart_inverse_transition_contMDiff (m : ℕ) (hm : 0<m)
    (a b : PositiveAtlasIndex m hm) :
    ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) ∞
      ((positiveNativeChart m hm a).symm.trans (positiveNativeChart m hm b)).symm
      ((positiveNativeChart m hm a).symm.trans (positiveNativeChart m hm b)).target :=by
  change ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) ∞
    ((positiveNativeChart m hm a).symm.trans (positiveNativeChart m hm b)).symm
    ((positiveNativeChart m hm a).symm.trans (positiveNativeChart m hm b)).symm.source
  simpa only [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,OpenPartialHomeomorph.symm_symm] using
    positiveNativeChart_transition_contMDiff m hm b a

@[instance_reducible] def positiveChartedSpace (m : ℕ) (hm : 0<m) :
    ChartedSpace NativeHalfSpace (PositiveCarrier m hm) where
  atlas:=range (positiveNativeChart m hm)
  chartAt w:=positiveNativeChart m hm (positiveSelectedIndex m hm w)
  mem_chart_source:=positiveSelectedIndex_mem_source m hm
  chart_mem_atlas w:=mem_range_self (positiveSelectedIndex m hm w)

theorem positiveNativeChart_mem_atlas (m : ℕ) (hm : 0<m) (a : PositiveAtlasIndex m hm) :
    letI:=positiveChartedSpace m hm
    positiveNativeChart m hm a∈atlas NativeHalfSpace (PositiveCarrier m hm) :=by
  let _ :=positiveChartedSpace m hm
  exact mem_range_self a

theorem positive_isManifold (m : ℕ) (hm : 0<m) :
    letI:=positiveChartedSpace m hm
    IsManifold (𝓡∂ 2) ∞ (PositiveCarrier m hm) :=by
  let _ :=positiveChartedSpace m hm
  apply isManifold_of_contDiffOn (𝓡∂ 2) ∞ (PositiveCarrier m hm)
  intro e e' he he'
  change e∈range (positiveNativeChart m hm) at he
  change e'∈range (positiveNativeChart m hm) at he'
  obtain ⟨a,rfl⟩:=he
  obtain ⟨b,rfl⟩:=he'
  exact ((𝓡∂ 2).contMDiff.comp_contMDiffOn
    ((positiveNativeChart_transition_contMDiff m hm a b).comp
      ((𝓡∂ 2).contMDiffOn_symm.mono (fun _ hu=>hu.2)) (fun _ hu=>hu.1))).contDiffOn

/-- The actual scalar complement has ambient order (normal, two tangent coordinates). -/
def surfaceComplementLinear : (E2×ℝ)≃ₗ[ℝ]Space where
  toFun q:=![q.2,q.1 0,q.1 1]
  invFun w:=(WithLp.toLp 2 ![w 1,w 2],w 0)
  left_inv q:=by
    apply Prod.ext
    · ext i
      fin_cases i <;>rfl
    · rfl
  right_inv w:=by
    ext i
    fin_cases i <;>rfl
  map_add' q r:=by
    ext i
    fin_cases i <;>rfl
  map_smul' c q:=by
    ext i
    fin_cases i <;>rfl

def surfaceComplementEquiv : (E2×ℝ)≃L[ℝ]Space:=surfaceComplementLinear.toContinuousLinearEquiv

theorem positiveNativeChart_extended_target (m : ℕ) (hm : 0<m) (a : PositiveAtlasIndex m hm) :
    ((positiveNativeChart m hm a).extend (𝓡∂ 2)).target=
      positiveCoordinateOpen m hm a∩range (𝓡∂ 2) :=by
  ext u
  rw [OpenPartialHomeomorph.extend_target]
  constructor
  · intro hu
    have hcoord:=hu.1
    change (𝓡∂ 2) ((𝓡∂ 2).symm u)∈positiveCoordinateOpen m hm a at hcoord
    exact ⟨(𝓡∂ 2).right_inv hu.2 ▸hcoord,hu.2⟩
  · intro hu
    refine ⟨?_,hu.2⟩
    change (𝓡∂ 2) ((𝓡∂ 2).symm u)∈positiveCoordinateOpen m hm a
    exact ((𝓡∂ 2).right_inv hu.2).symm ▸hu.1

theorem positiveNativeChart_extended_inverse_ambient (m : ℕ) (hm : 0<m) (a : PositiveAtlasIndex m hm)
    (u : E2) (hu : u∈((positiveNativeChart m hm a).extend (𝓡∂ 2)).target) :
    (((positiveNativeChart m hm a).extend (𝓡∂ 2)).symm u : Space)=positiveRawInverse m hm a u :=by
  rw [OpenPartialHomeomorph.extend_target] at hu
  change ((positiveNativeChart m hm a).symm ((𝓡∂ 2).symm u) : Space)=positiveRawInverse m hm a u
  exact (positiveNativeChart_inverse_ambient m hm a ((𝓡∂ 2).symm u) hu.1).trans
    (congrArg (positiveRawInverse m hm a) ((𝓡∂ 2).right_inv hu.2))

theorem positiveNativeChart_extended_ambient_normal_form (m : ℕ) (hm : 0<m) (a : PositiveAtlasIndex m hm)
    (u : E2) (hu : u∈((positiveNativeChart m hm a).extend (𝓡∂ 2)).target) :
    positiveAmbientChart m hm a (((positiveNativeChart m hm a).extend (𝓡∂ 2)).symm u : Space)=
      ambientSurfaceSlice u :=by
  have hInverse:=positiveNativeChart_extended_inverse_ambient m hm a u hu
  have hcoord : u∈positiveCoordinateOpen m hm a:=by
    rw [positiveNativeChart_extended_target] at hu
    exact hu.1
  exact (congrArg (positiveAmbientChart m hm a) hInverse).trans
    ((positiveAmbientChart m hm a).right_inv hcoord)

theorem positiveAmbientChart_mem_maximalAtlas (m : ℕ) (hm : 0<m) (a : PositiveAtlasIndex m hm) :
    (positiveAmbientChart m hm a).toOpenPartialHomeomorph∈
      IsManifold.maximalAtlas 𝓘(ℝ,Space) ∞ Space :=by
  exact (positiveAmbientChart m hm a).toOpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
    (positiveAmbientChart m hm a).contMDiffOn (positiveAmbientChart m hm a).symm.contMDiffOn

/-- Strong inclusion from the actual scalar-complement normal form, including
native boundary. No rank-only argument or generic immersion composition is used. -/
theorem positiveInclusion_isImmersionOfComplement (m : ℕ) (hm : 0<m) :
    letI:=positiveChartedSpace m hm
    Manifold.IsImmersionOfComplement ℝ (𝓡∂ 2) 𝓘(ℝ,Space) ∞
      (Subtype.val : PositiveCarrier m hm→Space) :=by
  let _ :=positiveChartedSpace m hm
  let _ : IsManifold (𝓡∂ 2) ∞ (PositiveCarrier m hm):=positive_isManifold m hm
  intro w
  let a:=positiveSelectedIndex m hm w
  refine IsImmersionAtOfComplement.mk_of_charts surfaceComplementEquiv
    (positiveNativeChart m hm a) (positiveAmbientChart m hm a).toOpenPartialHomeomorph
    (positiveSelectedIndex_mem_source m hm w) (positiveSelectedIndex_mem_worldOpen m hm w)
    ?_ (positiveAmbientChart_mem_maximalAtlas m hm a) (fun _ hw=>hw) ?_
  · change chartAt NativeHalfSpace w∈IsManifold.maximalAtlas (𝓡∂ 2) ∞ (PositiveCarrier m hm)
    exact IsManifold.chart_mem_maximalAtlas w
  · intro u hu
    change positiveAmbientChart m hm a (((positiveNativeChart m hm a).extend (𝓡∂ 2)).symm u : Space)=
      ambientSurfaceSlice u
    exact positiveNativeChart_extended_ambient_normal_form m hm a u hu

theorem positiveInclusion_contMDiff (m : ℕ) (hm : 0<m) :
    letI:=positiveChartedSpace m hm
    ContMDiff (𝓡∂ 2) 𝓘(ℝ,Space) ∞ (Subtype.val : PositiveCarrier m hm→Space) :=by
  let _ :=positiveChartedSpace m hm
  exact (positiveInclusion_isImmersionOfComplement m hm).contMDiff

theorem positiveInclusion_isSmoothEmbedding (m : ℕ) (hm : 0<m) :
    letI:=positiveChartedSpace m hm
    Manifold.IsSmoothEmbedding (𝓡∂ 2) 𝓘(ℝ,Space) ∞ (Subtype.val : PositiveCarrier m hm→Space) :=by
  let _ :=positiveChartedSpace m hm
  exact ⟨(positiveInclusion_isImmersionOfComplement m hm).isImmersion,Topology.IsEmbedding.subtypeVal⟩

/-- Intrinsic interior is read from any actual chart's positive normal coordinate,
using its genuine open coordinate domain and the native manifold atlas. -/
theorem positiveNativeChart_intrinsic_interior_iff (m : ℕ) (hm : 0<m) (a : PositiveAtlasIndex m hm)
    (w : PositiveCarrier m hm) (hw : w∈(positiveNativeChart m hm a).source) :
    letI:=positiveChartedSpace m hm
    (𝓡∂ 2).IsInteriorPoint w ↔0<positiveRawNormalValue m hm a w :=by
  let _ :=positiveChartedSpace m hm
  let _ : IsManifold (𝓡∂ 2) ∞ (PositiveCarrier m hm):=positive_isManifold m hm
  rw [(𝓡∂ 2).isInteriorPoint_iff_of_mem_atlas (show (∞ : ℕ∞ω)≠0 by simp)
    (positiveNativeChart_mem_atlas m hm a) hw]
  rw [positiveNativeChart_extended_target,interior_inter,
    (positiveCoordinateOpen_isOpen m hm a).interior_eq,interior_range_modelWithCornersEuclideanHalfSpace]
  change ((𝓡∂ 2) (positiveNativeChart m hm a w)∈positiveCoordinateOpen m hm a ∧
    0<((𝓡∂ 2) (positiveNativeChart m hm a w)) 0) ↔0<positiveRawNormalValue m hm a w
  have hcoord : (𝓡∂ 2) (positiveNativeChart m hm a w)∈positiveCoordinateOpen m hm a:=
    (positiveNativeChart m hm a).map_source hw
  rw [positiveNativeChart_normal_readout m hm a w hw]
  simp only [hcoord,true_and]

theorem positiveNativeChart_intrinsic_boundary_iff (m : ℕ) (hm : 0<m) (a : PositiveAtlasIndex m hm)
    (w : PositiveCarrier m hm) (hw : w∈(positiveNativeChart m hm a).source) :
    letI:=positiveChartedSpace m hm
    (𝓡∂ 2).IsBoundaryPoint w ↔positiveRawNormalValue m hm a w=0 :=by
  let _ :=positiveChartedSpace m hm
  let _ : IsManifold (𝓡∂ 2) ∞ (PositiveCarrier m hm):=positive_isManifold m hm
  rw [(𝓡∂ 2).isBoundaryPoint_iff_not_isInteriorPoint,
    positiveNativeChart_intrinsic_interior_iff m hm a w hw]
  have hn : 0≤positiveRawNormalValue m hm a w:=by
    rw [←positiveNativeChart_normal_readout m hm a w hw]
    exact (positiveNativeChart m hm a w).property
  constructor
  · intro h
    exact le_antisymm (le_of_not_gt h) hn
  · intro h
    rw [h]
    exact lt_irrefl 0

theorem bowlOffAxis_intrinsic_boundary_iff (m : ℕ) (hm : 0<m) (b : BowlOffAxis m hm) :
    letI:=positiveChartedSpace m hm
    (𝓡∂ 2).IsBoundaryPoint (positiveAtlasPoint m hm (Sum.inl b)) ↔(b.val : Space) 2=0 :=by
  let _ :=positiveChartedSpace m hm
  rw [positiveNativeChart_intrinsic_boundary_iff m hm (Sum.inl b) _
    (positiveNativeChart_mem_source m hm (Sum.inl b))]
  change (if (b.val : Space) 2=0 then -(b.val : Space) 2 else
    1+(b.val : Space) 0-(b.val : Space) 0)=0 ↔(b.val : Space) 2=0
  by_cases hz : (b.val : Space) 2=0
  · simp [hz]
  · simp [hz]

/-- Whole attaching-axis interior is intrinsic interior, despite actual height zero. -/
theorem seamInterior_intrinsic_interior (m : ℕ) (hm : 0<m) (s : SeamInterior m hm) :
    letI:=positiveChartedSpace m hm
    (𝓡∂ 2).IsInteriorPoint (positiveAtlasPoint m hm (Sum.inr (Sum.inr (Sum.inl s)))) :=by
  let _ :=positiveChartedSpace m hm
  rw [positiveNativeChart_intrinsic_interior_iff m hm (Sum.inr (Sum.inr (Sum.inl s))) _
    (positiveNativeChart_mem_source m hm (Sum.inr (Sum.inr (Sum.inl s))))]
  change 0<1+(worldGraph m hm s.1 (s.2.val,0)) 2
  norm_num [worldGraph,DoubleTwistSeifertNegativeBowl.portFoldAmbient_height]

theorem endpoint_intrinsic_boundary (m : ℕ) (hm : 0<m) (a : Fin 4) (eta : Fin 2) :
    letI:=positiveChartedSpace m hm
    (𝓡∂ 2).IsBoundaryPoint (positiveAtlasPoint m hm (Sum.inr (Sum.inr (Sum.inr (a,eta))))) :=by
  let _ :=positiveChartedSpace m hm
  rw [positiveNativeChart_intrinsic_boundary_iff m hm (Sum.inr (Sum.inr (Sum.inr (a,eta)))) _
    (positiveNativeChart_mem_source m hm (Sum.inr (Sum.inr (Sum.inr (a,eta)))))]
  change endpointF m hm a eta (graphInverse m hm a (worldGraph m hm a (endpointAnchor m hm a eta)))=0
  rw [graphInverse_worldGraph,endpointF_anchor_zero]



theorem bandOffAxis_intrinsic_boundary_iff (m : ℕ) (hm : 0<m) (b : BandOffAxis m hm) :
    letI:=positiveChartedSpace m hm
    (𝓡∂ 2).IsBoundaryPoint (positiveAtlasPoint m hm (Sum.inr (Sum.inl b))) ↔|b.2.val 1|=1 :=by
  let _ :=positiveChartedSpace m hm
  rw [positiveNativeChart_intrinsic_boundary_iff m hm (Sum.inr (Sum.inl b)) _
    (positiveNativeChart_mem_source m hm (Sum.inr (Sum.inl b)))]
  change bandCoordinateShift b.2.val+bandCoordinateSlope b.2.val*
    (bandAmbientSource m hm b.1 (finalBand m hm b.1 b.2.val)) 1=0 ↔|b.2.val 1|=1
  rw [bandAmbientSource_finalBand]
  by_cases hp : b.2.val 1=1
  · simp [bandCoordinateShift,bandCoordinateSlope,hp]
  · by_cases hn : b.2.val 1=-1
    · norm_num [bandCoordinateShift,bandCoordinateSlope,hn]
    · have habs : |b.2.val 1|≠1:=by
        intro he
        obtain h|h:=eq_or_eq_neg_of_abs_eq he
        · exact hp h
        · exact hn h
      simp [bandCoordinateShift,bandCoordinateSlope,hp,hn,habs]
/-- Exhaustive literal geometric boundary: retained Bowl outer points, free band
edges away from attaching axes, and the eight actual attachment endpoints. -/
def positiveGeometricBoundarySet (m : ℕ) (hm : 0<m) : Set Space:=
  {w | (∃b : BowlOffAxis m hm,(b.val : Space) 2=0 ∧(b.val : Space)=w) ∨
    (∃b : BandOffAxis m hm,|b.2.val 1|=1 ∧finalBand m hm b.1 b.2.val=w) ∨
    ∃(a : Fin 4)(eta : Fin 2),worldGraph m hm a (endpointAnchor m hm a eta)=w}

theorem positiveCarrier_intrinsic_boundary_iff_geometry (m : ℕ) (hm : 0<m)
    (w : PositiveCarrier m hm) :
    letI:=positiveChartedSpace m hm
    (𝓡∂ 2).IsBoundaryPoint w ↔(w : Space)∈positiveGeometricBoundarySet m hm :=by
  let _ :=positiveChartedSpace m hm
  let _ : IsManifold (𝓡∂ 2) ∞ (PositiveCarrier m hm):=positive_isManifold m hm
  constructor
  · intro hw
    obtain ⟨a,rfl⟩:=exists_positiveAtlasIndex_center m hm w
    cases a with
    | inl b=>
        exact Or.inl ⟨b,(bowlOffAxis_intrinsic_boundary_iff m hm b).mp hw,rfl⟩
    | inr a=>
        cases a with
        | inl b=>
            exact Or.inr (Or.inl ⟨b,(bandOffAxis_intrinsic_boundary_iff m hm b).mp hw,rfl⟩)
        | inr a=>
            cases a with
            | inl s=>
                exact False.elim (((𝓡∂ 2).isBoundaryPoint_iff_not_isInteriorPoint _).mp hw
                  (seamInterior_intrinsic_interior m hm s))
            | inr e=>exact Or.inr (Or.inr ⟨e.1,e.2,rfl⟩)
  · intro hw
    rcases hw with ⟨b,hb,he⟩|⟨b,hb,he⟩|⟨a,eta,he⟩
    · have heq : positiveAtlasPoint m hm (Sum.inl b)=w:=Subtype.ext he
      rw [←heq]
      exact (bowlOffAxis_intrinsic_boundary_iff m hm b).mpr hb
    · have heq : positiveAtlasPoint m hm (Sum.inr (Sum.inl b))=w:=Subtype.ext he
      rw [←heq]
      exact (bandOffAxis_intrinsic_boundary_iff m hm b).mpr hb
    · have heq : positiveAtlasPoint m hm (Sum.inr (Sum.inr (Sum.inr (a,eta))))=w:=Subtype.ext he
      rw [←heq]
      exact endpoint_intrinsic_boundary m hm a eta

theorem positiveCarrier_intrinsic_boundary_set (m : ℕ) (hm : 0<m) :
    letI:=positiveChartedSpace m hm
    (𝓡∂ 2).boundary (PositiveCarrier m hm)=
      Subtype.val ⁻¹' positiveGeometricBoundarySet m hm :=by
  let _ :=positiveChartedSpace m hm
  ext w
  exact positiveCarrier_intrinsic_boundary_iff_geometry m hm w

theorem positiveCarrier_intrinsic_interior_iff_geometry (m : ℕ) (hm : 0<m)
    (w : PositiveCarrier m hm) :
    letI:=positiveChartedSpace m hm
    (𝓡∂ 2).IsInteriorPoint w ↔(w : Space)∉positiveGeometricBoundarySet m hm :=by
  let _ :=positiveChartedSpace m hm
  let _ : IsManifold (𝓡∂ 2) ∞ (PositiveCarrier m hm):=positive_isManifold m hm
  rw [(𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint,
    positiveCarrier_intrinsic_boundary_iff_geometry m hm w]

/-- The actual preparation has finished for every real parameter at least one. -/
theorem positiveProfile_final (m : ℕ) (hm : 0<m) (tau : ℝ) (htau : 1≤tau) :
    profileAt m hm tau=positiveHeight m hm :=by
  funext s
  simp [profileAt,Real.smoothTransition.one_of_one_le htau]

theorem finalBoundary_original_rawClock (m : ℕ) (hm : 0<m) (t : ℝ)
    (ht : t∈Icc (0:ℝ) (period m)) :
    finalBoundary m hm (Circle.exp (2*Real.pi/period m*t))=
      DoubleTwistSeifertPositivePortMotion.positivePortMap m hm
        (1,rawPreparedCurve m hm 2 t) :=by
  simpa only [finalBoundary,mul_one,sub_self,add_zero,show (2:ℝ)-1=1 by norm_num] using
    DoubleTwistSeifertPositivePortMotion.stagedCurve_rawClock m hm 1 t ht

theorem finalBoundary_box_clock (m : ℕ) (hm : 0<m) (p i : Fin 2) (s : ℝ)
    (hs : s∈Icc (-1) (width m-1)) :
    finalBoundary m hm (Circle.exp (2*Real.pi/period m*traversalClock m (physicalBoxTraversal p i) s))=
      finalBand m hm p (ribbonEdge i s) :=by
  simpa only [finalBoundary,mul_one,show (2:ℝ)-1=1 by norm_num,
    positiveProfile_final m hm 2 (by norm_num),finalBand,preBand] using
    DoubleTwistSeifertPositivePortMotion.stagedCurve_box_clock m hm 1 p i s hs

theorem finalBoundary_raw_box (m : ℕ) (hm : 0<m) (b : Fin 4) (t : ℝ)
    (ht : t∈Icc (boxStart m b) (boxStart m b+width m)) :
    finalBoundary m hm (Circle.exp (2*Real.pi/period m*t))=
      DoubleTwistSeifertPositivePortMotion.positivePortMap m hm
        (1,boxTranslation m b+SplitTwistRibbon.ribbonMap (fullPhase m)
          (positiveHeight m hm) (splitBeta m hm) (ribbonEdge (boxLabel b) (boxParameter m b t))) :=by
  simpa only [finalBoundary,mul_one,show (2:ℝ)-1=1 by norm_num,
    positiveProfile_final m hm 2 (by norm_num)] using
    DoubleTwistSeifertPositivePortMotion.stagedCurve_raw_box m hm 1 b t ht

theorem finalBoundary_off_active_clock (m : ℕ) (hm : 0<m) (t : ℝ)
    (ht : t∈Ico (0:ℝ) (period m))
    (ho : t∉DoubleTwistSeifertBoundaryHeightTrack.activeSourceClocks m) :
    finalBoundary m hm (Circle.exp (2*Real.pi/period m*t))=
      DoubleTwistSeifertPositivePortMotion.positivePortMap m hm (1,rawCurve m t) :=by
  simpa only [finalBoundary,mul_one,show (2:ℝ)-1=1 by norm_num] using
    DoubleTwistSeifertPositivePortMotion.stagedCurve_off_active_clock m hm 1 t ht ho

theorem finalBoundary_whole_corner (m : ℕ) (hm : 0<m) (j : Fin 8) (t : ℝ)
    (ht : t∈DoubleTwistIntervals.cornerInterval m j) :
    finalBoundary m hm (Circle.exp (2*Real.pi/period m*t))=
      DoubleTwistSeifertPositivePortMotion.positivePortMap m hm (1,rawCurve m t) :=by
  rw [finalBoundary,DoubleTwistSeifertPositivePortMotion.stagedCurve_as_prepared]
  norm_num only
  rw [preparedCurve_whole_corner m hm 2 j t ht]
/-- Every retained free band edge retains its original full-circle label. -/
theorem freeBandPoint_mem_finalBoundary_range (m : ℕ) (hm : 0<m) (p : Fin 2)
    (x : E2) (hx : x∈trimmedBandSource m hm) (hu : |x 1|=1) :
    finalBand m hm p x∈range (finalBoundary m hm) :=by
  have hs : x 0∈Icc (-1) (width m-1):=
    (trimmedBandSource_subset_boxBand m hm hx).1
  obtain hp|hn:=eq_or_eq_neg_of_abs_eq hu
  · have he : ribbonEdge 0 (x 0)=x:=by
      ext i
      fin_cases i <;>simp [ribbonEdge,strandSign,hp]
    refine ⟨Circle.exp (2*Real.pi/period m*traversalClock m (physicalBoxTraversal p 0) (x 0)),?_⟩
    rw [finalBoundary_box_clock m hm p 0 (x 0) hs,he]
  · have he : ribbonEdge 1 (x 0)=x:=by
      ext i
      fin_cases i <;>simp [ribbonEdge,strandSign,hn]
    refine ⟨Circle.exp (2*Real.pi/period m*traversalClock m (physicalBoxTraversal p 1) (x 0)),?_⟩
    rw [finalBoundary_box_clock m hm p 1 (x 0) hs,he]

theorem bandOffAxis_boundary_mem_finalBoundary_range (m : ℕ) (hm : 0<m)
    (b : BandOffAxis m hm) :
    letI:=positiveChartedSpace m hm
    (𝓡∂ 2).IsBoundaryPoint (positiveAtlasPoint m hm (Sum.inr (Sum.inl b))) →
      finalBand m hm b.1 b.2.val∈range (finalBoundary m hm) :=by
  let _ :=positiveChartedSpace m hm
  intro hb
  exact freeBandPoint_mem_finalBoundary_range m hm b.1 b.2.val b.2.property.1
    ((bandOffAxis_intrinsic_boundary_iff m hm b).mp hb)

/-- Actual inverse coordinates of each of the eight attachment endpoints. -/
def endpointBandSource (m : ℕ) (hm : 0<m) (a : Fin 4) (eta : Fin 2) : E2:=
  endCoordinates m hm a (endpointAnchor m hm a eta)

theorem endpoint_anchor_abs (m : ℕ) (hm : 0<m) (a : Fin 4) (eta : Fin 2) :
    |(endpointAnchor m hm a eta).1|=endRadius m hm a :=by
  fin_cases eta <;>simp [endpointAnchor,endTransitionAnchor,strandSign,abs_of_pos (endRadius_pos m hm a)]

theorem endpointBandSource_mem (m : ℕ) (hm : 0<m) (a : Fin 4) (eta : Fin 2) :
    endpointBandSource m hm a eta∈trimmedBandSource m hm :=by
  exact axisSource_mem_trimmedBandSource m hm a (strandSign eta*endRadius m hm a)
    (by simpa only [endpointAnchor,endTransitionAnchor] using (endpoint_anchor_abs m hm a eta).le)

theorem endpointBandSource_free (m : ℕ) (hm : 0<m) (a : Fin 4) (eta : Fin 2) :
    |endpointBandSource m hm a eta 1|=1 :=by
  have hF:=endFreeBoundaryFunction_anchor_zero m hm a eta
  have hcos : cosineCoordinate m (endClock m hm a (strandSign eta*endRadius m hm a))=
      endRadius m hm a:=by
    fin_cases eta <;>
      simp [endFreeBoundaryFunction,endPhaseParameter,endTransitionAnchor,strandSign] at hF ⊢ <;>linarith
  have hR : endRadius m hm a≠0:=(endRadius_pos m hm a).ne'
  simp only [endpointBandSource,endpointAnchor,endTransitionAnchor,endCoordinates_formula,
    mul_zero,add_zero]
  change |strandSign eta*endRadius m hm a/
    cosineCoordinate m (endClock m hm a (strandSign eta*endRadius m hm a))|=1
  rw [hcos,mul_div_cancel_right₀ _ hR]
  fin_cases eta <;>norm_num [strandSign]

theorem endpointBandSource_finalBand (m : ℕ) (hm : 0<m) (a : Fin 4) (eta : Fin 2) :
    finalBand m hm (endBox m hm a) (endpointBandSource m hm a eta)=
      worldGraph m hm a (endpointAnchor m hm a eta) :=by
  have hf:=finalBand_full_axis m hm a (strandSign eta*endRadius m hm a)
    (by simpa only [endpointAnchor,endTransitionAnchor] using (endpoint_anchor_abs m hm a eta).le)
  simpa only [endpointBandSource,endpointAnchor,endTransitionAnchor,worldGraph,neg_zero,
    portGraph_fold_axis] using hf

theorem endpoint_mem_finalBoundary_range (m : ℕ) (hm : 0<m) (a : Fin 4) (eta : Fin 2) :
    worldGraph m hm a (endpointAnchor m hm a eta)∈range (finalBoundary m hm) :=by
  rw [←endpointBandSource_finalBand m hm a eta]
  exact freeBandPoint_mem_finalBoundary_range m hm (endBox m hm a) (endpointBandSource m hm a eta)
    (endpointBandSource_mem m hm a eta) (endpointBandSource_free m hm a eta)
/-- All actual inverse end clocks remain in the original full box interval. -/
theorem endClock_full_box_bounds (m : ℕ) (hm : 0<m) (a : Fin 4) (y : ℝ) :
    endClock m hm a y∈Icc (-1) (width m-1) :=by
  have hs:=cosineChart_source_range m (endRoot m hm a) (endClock_mem_source m hm a y)
  have hk' : ((endRoot m hm a).val : ℝ)<2*(m:ℝ):=by
    exact_mod_cast (endRoot m hm a).isLt
  have hz : 0≤((endRoot m hm a).val : ℝ):=Nat.cast_nonneg _
  dsimp only [rootParameter] at hs
  constructor
  · linarith [hs.1]
  · dsimp only [width]
    linarith [hs.2]

/-- This formula covers the full signed cap, including retained outer tails. -/
theorem finalBand_full_signedCap (m : ℕ) (hm : 0<m) (a : Fin 4) (y r : ℝ)
    (hy : |y|≤3*endRadius m hm a/2) (hr : |r|≤DoubleTwistSeifertPositivePortMotion.commonFoldWidth m hm) :
    finalBand m hm (endBox m hm a) (endCoordinates m hm a (y,r))=
      DoubleTwistSeifertNegativeBowl.portFoldAmbient m hm a (y,r) :=by
  exact DoubleTwistSeifertPositivePortMotion.independent_final_actualRibbon_cap m hm a y r hy hr

/-- The full untrimmed box edge still has the SAME original Circle clock. -/
theorem freeBoxPoint_mem_finalBoundary_range (m : ℕ) (hm : 0<m) (p : Fin 2)
    (x : E2) (hs : x 0∈Icc (-1) (width m-1)) (hu : |x 1|=1) :
    finalBand m hm p x∈range (finalBoundary m hm) :=by
  obtain hp|hn:=eq_or_eq_neg_of_abs_eq hu
  · have he : ribbonEdge 0 (x 0)=x:=by
      ext i
      fin_cases i <;>simp [ribbonEdge,strandSign,hp]
    refine ⟨Circle.exp (2*Real.pi/period m*traversalClock m (physicalBoxTraversal p 0) (x 0)),?_⟩
    rw [finalBoundary_box_clock m hm p 0 (x 0) hs,he]
  · have he : ribbonEdge 1 (x 0)=x:=by
      ext i
      fin_cases i <;>simp [ribbonEdge,strandSign,hn]
    refine ⟨Circle.exp (2*Real.pi/period m*traversalClock m (physicalBoxTraversal p 1) (x 0)),?_⟩
    rw [finalBoundary_box_clock m hm p 1 (x 0) hs,he]

/-- Every full retained cap tail is exhausted by an actual original box clock;
the deleted attaching-axis interior is excluded by the true radius guard. -/
theorem capOuterTail_mem_finalBoundary_range (m : ℕ) (hm : 0<m) (a : Fin 4) (y : ℝ)
    (hy : |y|≤3*endRadius m hm a/2) (hout : endRadius m hm a≤|y|) :
    worldGraph m hm a (y,0)∈range (finalBoundary m hm) :=by
  let x : E2:=endCoordinates m hm a (y,0)
  have hR:=endRadius_pos m hm a
  have hylt : |y|<2*endRadius m hm a:=by linarith
  have hcos : cosineCoordinate m (endClock m hm a y)=|y|:=by
    rw [endClock_cosine m hm a y hylt,capGap_outside _ _ hR y hout]
  have hab : 0 < |y| :=hR.trans_le hout
  have hs : x 0∈Icc (-1) (width m-1):=by
    simpa [x,endCoordinates_formula] using endClock_full_box_bounds m hm a y
  have hu : |x 1|=1:=by
    dsimp only [x]
    rw [endCoordinates_formula]
    change |y/cosineCoordinate m (endClock m hm a y+strandSign (attachingSides a)*0)|=1
    rw [mul_zero,add_zero,hcos,abs_div,abs_abs,div_self hab.ne']
  have hr : |(0:ℝ)|≤DoubleTwistSeifertPositivePortMotion.commonFoldWidth m hm:=by
    simpa only [abs_zero] using (DoubleTwistSeifertPositivePortMotion.commonFoldWidth_spec m hm).1.le
  have hf : finalBand m hm (endBox m hm a) x=worldGraph m hm a (y,0):=by
    simpa only [x,worldGraph,neg_zero] using finalBand_full_signedCap m hm a y 0 hy hr
  rw [←hf]
  exact freeBoxPoint_mem_finalBoundary_range m hm (endBox m hm a) x hs hu
/-- Actual retained old cut is before the true first height gap. -/
theorem outerFirstCut_le_firstGap (m : ℕ) (hm : 0<m) :
    DoubleTwistSeifertOuterPlanarCarrier.firstCut m hm≤firstGapClock m hm :=by
  have hR:=targetRadius_pos m (zeroHalf m hm)
  have hRle:=targetRadius_le m (zeroHalf m hm)
  have hg:=DoubleTwistSeifertLensFilling.footprintGap_pos m hm
  have hgap:=footprintGap_le_firstRadius_half m hm
  have hsmall : DoubleTwistSeifertLensFilling.footprintGap m hm/2∈Icc (0:ℝ) 1:=by
    constructor <;>dsimp only [firstRadius] at hgap <;>linarith
  have hlarge : 3*DoubleTwistSeifertOuterPlanarCarrier.firstR m hm/2∈Icc (0:ℝ) 1:=by
    constructor <;>dsimp only [DoubleTwistSeifertOuterPlanarCarrier.firstR] <;>linarith
  have hlt : DoubleTwistSeifertLensFilling.footprintGap m hm/2<3*DoubleTwistSeifertOuterPlanarCarrier.firstR m hm/2:=by
    dsimp only [firstRadius] at hgap
    dsimp only [DoubleTwistSeifertOuterPlanarCarrier.firstR]
    linarith
  have h:=DoubleTwistSeifertOuterPlanarCarrier.firstInverse_strictAntiOn hsmall hlarge hlt
  simpa only [DoubleTwistSeifertOuterPlanarCarrier.firstCut,firstGapClock_true] using h.le

/-- Actual retained old last cut is after the true final height gap. -/
theorem lastGap_le_outerLastCut (m : ℕ) (hm : 0<m) :
    lastGapClock m hm≤DoubleTwistSeifertOuterPlanarCarrier.lastCut m hm :=by
  have hR:=targetRadius_pos m (lastHalf m hm)
  have hRle:=targetRadius_le m (lastHalf m hm)
  have hg:=DoubleTwistSeifertLensFilling.footprintGap_pos m hm
  have hgap:=footprintGap_le_lastRadius_half m hm
  have hsmall : DoubleTwistSeifertLensFilling.footprintGap m hm/2∈Icc (0:ℝ) 1:=by
    constructor <;>dsimp only [lastRadius] at hgap <;>linarith
  have hlarge : 3*DoubleTwistSeifertOuterPlanarCarrier.lastR m hm/2∈Icc (0:ℝ) 1:=by
    constructor <;>dsimp only [DoubleTwistSeifertOuterPlanarCarrier.lastR] <;>linarith
  have hlt : DoubleTwistSeifertLensFilling.footprintGap m hm/2<3*DoubleTwistSeifertOuterPlanarCarrier.lastR m hm/2:=by
    dsimp only [lastRadius] at hgap
    dsimp only [DoubleTwistSeifertOuterPlanarCarrier.lastR]
    linarith
  have h:=DoubleTwistSeifertOuterPlanarCarrier.lastInverse_strictMonoOn m hsmall hlarge hlt
  simpa only [DoubleTwistSeifertOuterPlanarCarrier.lastCut,lastGapClock_true] using h.le

/-- All five original retained old-clock windows, tested against all four actual
boxes, have phase outside the respective genuine cap cuts. -/
theorem selectedOldClock_boxParameter_outside_cuts (m : ℕ) (hm : 0<m) (b : Fin 4) (t : ℝ)
    (ht : t∈DoubleTwistSeifertOuterPlanarCarrier.outerSelectedClockSet m hm)
    (hb : t∈Icc (boxStart m b) (boxStart m b+width m)) :
    boxParameter m b t≤DoubleTwistSeifertOuterPlanarCarrier.firstCut m hm ∨
      DoubleTwistSeifertOuterPlanarCarrier.lastCut m hm≤boxParameter m b t :=by
  obtain ⟨i,hi⟩:=mem_iUnion.mp ht
  have hmR : (1:ℝ)≤m:=by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hm)
  have hf0:=(DoubleTwistSeifertOuterPlanarCarrier.firstCut_bounds m hm).1
  have hf1:=(DoubleTwistSeifertOuterPlanarCarrier.firstCut_bounds m hm).2
  have hl0:=(DoubleTwistSeifertOuterPlanarCarrier.lastCut_bounds m hm).1
  have hl1:=(DoubleTwistSeifertOuterPlanarCarrier.lastCut_bounds m hm).2
  fin_cases i <;>fin_cases b <;>
    norm_num [DoubleTwistSeifertOuterPlanarCarrier.outerSelectedClockInterval,boxStart,
      boxParameter,boxOrientation,boxPhaseStart,width,period] at hi hb ⊢
  all_goals first | (left;linarith) | (right;linarith)

theorem selectedOldClock_positiveHeight_zero (m : ℕ) (hm : 0<m) (b : Fin 4) (t : ℝ)
    (ht : t∈DoubleTwistSeifertOuterPlanarCarrier.outerSelectedClockSet m hm)
    (hb : t∈Icc (boxStart m b) (boxStart m b+width m)) :
    positiveHeight m hm (boxParameter m b t)=0 :=by
  obtain h|h:=selectedOldClock_boxParameter_outside_cuts m hm b t ht hb
  · exact positiveHeight_zero_left m hm _ (h.trans (outerFirstCut_le_firstGap m hm))
  · exact positiveHeight_zero_right m hm _ ((lastGap_le_outerLastCut m hm).trans h)
/-- The first actual cut excludes the whole split-coefficient support. -/
theorem splitBeta_zero_before_outerFirstCut (m : ℕ) (hm : 0<m) (s : ℝ)
    (hs : s≤DoubleTwistSeifertOuterPlanarCarrier.firstCut m hm) : splitBeta m hm s=0 :=by
  by_cases hzero : s≤0
  · exact splitBeta_zero_left m hm s hzero
  have hR : 0<DoubleTwistSeifertOuterPlanarCarrier.firstR m hm:=targetRadius_pos m (zeroHalf m hm)
  have hRle : DoubleTwistSeifertOuterPlanarCarrier.firstR m hm≤1/64:=targetRadius_le m (zeroHalf m hm)
  have hgap : DoubleTwistSeifertLensFilling.footprintGap m hm≤
      DoubleTwistSeifertOuterPlanarCarrier.firstR m hm/2:=footprintGap_le_firstRadius_half m hm
  have hcut:=DoubleTwistSeifertOuterPlanarCarrier.firstCut_bounds m hm
  have hsi : s∈Icc (0:ℝ) 1:=⟨(lt_of_not_ge hzero).le,by linarith [hcut.2]⟩
  have hci : DoubleTwistSeifertOuterPlanarCarrier.firstCut m hm∈Icc (0:ℝ) 1:=by
    constructor <;>linarith [hcut.1,hcut.2]
  have harg : 3*DoubleTwistSeifertOuterPlanarCarrier.firstR m hm/2∈Icc (0:ℝ) 1:=by
    constructor <;>linarith
  have hc:=DoubleTwistSeifertOuterPlanarCarrier.halfCos_strictAntiOn.antitoneOn hsi hci hs
  rw [DoubleTwistSeifertOuterPlanarCarrier.firstCut,
    DoubleTwistSeifertOuterPlanarCarrier.halfCos_firstInverse _ harg] at hc
  apply splitBeta_eq_zero
  change splitThreshold m hm≤|cosineCoordinate m s|
  rw [DoubleTwistSeifertOuterPlanarCarrier.cosine_firstCell m hm s hsi]
  exact (show splitThreshold m hm≤3*DoubleTwistSeifertOuterPlanarCarrier.firstR m hm/2 by
    linarith [splitThreshold_le_gap m hm]).trans (hc.trans (le_abs_self _))

/-- The last actual cut likewise excludes the whole split support. -/
theorem splitBeta_zero_after_outerLastCut (m : ℕ) (hm : 0<m) (s : ℝ)
    (hs : DoubleTwistSeifertOuterPlanarCarrier.lastCut m hm≤s) : splitBeta m hm s=0 :=by
  by_cases hzero : 2*(m:ℝ)≤s
  · exact splitBeta_zero_right m hm s hzero
  have hR : 0<DoubleTwistSeifertOuterPlanarCarrier.lastR m hm:=targetRadius_pos m (lastHalf m hm)
  have hRle : DoubleTwistSeifertOuterPlanarCarrier.lastR m hm≤1/64:=targetRadius_le m (lastHalf m hm)
  have hgap : DoubleTwistSeifertLensFilling.footprintGap m hm≤
      DoubleTwistSeifertOuterPlanarCarrier.lastR m hm/2:=footprintGap_le_lastRadius_half m hm
  have hcut:=DoubleTwistSeifertOuterPlanarCarrier.lastCut_bounds m hm
  have hsi : 2*(m:ℝ)-s∈Icc (0:ℝ) 1:=by
    constructor <;>linarith [hcut.1,hcut.2]
  have hlast : s∈Icc (2*(m:ℝ)-1) (2*(m:ℝ)):=by
    constructor <;>linarith [hcut.1]
  have harg : 3*DoubleTwistSeifertOuterPlanarCarrier.lastR m hm/2∈Icc (0:ℝ) 1:=by
    constructor <;>linarith
  have hci : DoubleTwistSeifertOuterPlanarCarrier.firstInverse
      (3*DoubleTwistSeifertOuterPlanarCarrier.lastR m hm/2)∈Icc (0:ℝ) 1:=by
    have hb:=DoubleTwistSeifertOuterPlanarCarrier.firstInverse_bounds
      (3*DoubleTwistSeifertOuterPlanarCarrier.lastR m hm/2)
    exact ⟨hb.1,by linarith [hb.2]⟩
  have hphase : 2*(m:ℝ)-s≤DoubleTwistSeifertOuterPlanarCarrier.firstInverse
      (3*DoubleTwistSeifertOuterPlanarCarrier.lastR m hm/2):=by
    dsimp only [DoubleTwistSeifertOuterPlanarCarrier.lastCut,
      DoubleTwistSeifertOuterPlanarCarrier.lastInverse] at hs
    linarith
  have hc:=DoubleTwistSeifertOuterPlanarCarrier.halfCos_strictAntiOn.antitoneOn hsi hci hphase
  rw [DoubleTwistSeifertOuterPlanarCarrier.halfCos_firstInverse _ harg] at hc
  apply splitBeta_eq_zero
  change splitThreshold m hm≤|cosineCoordinate m s|
  rw [DoubleTwistSeifertOuterPlanarCarrier.cosine_lastCell m hm s hlast]
  exact (show splitThreshold m hm≤3*DoubleTwistSeifertOuterPlanarCarrier.lastR m hm/2 by
    linarith [splitThreshold_le_gap m hm]).trans (hc.trans (le_abs_self _))

theorem selectedOldClock_splitBeta_zero (m : ℕ) (hm : 0<m) (b : Fin 4) (t : ℝ)
    (ht : t∈DoubleTwistSeifertOuterPlanarCarrier.outerSelectedClockSet m hm)
    (hb : t∈Icc (boxStart m b) (boxStart m b+width m)) :
    splitBeta m hm (boxParameter m b t)=0 :=by
  obtain h|h:=selectedOldClock_boxParameter_outside_cuts m hm b t ht hb
  · exact splitBeta_zero_before_outerFirstCut m hm _ h
  · exact splitBeta_zero_after_outerLastCut m hm _ h

/-- The actual zero-height lift of the original projected clock. -/
def oldClockFlatPoint (m : ℕ) (t : ℝ) : Space:=
  ![DoubleTwistProjection.rawProjected m t 0,DoubleTwistProjection.rawProjected m t 1,0]

theorem oldClockFlatPoint_mem_outer_range (m : ℕ) (hm : 0<m) (t : ℝ)
    (ht : t∈DoubleTwistSeifertOuterPlanarCarrier.outerSelectedClockSet m hm) :
    oldClockFlatPoint m t∈range (DoubleTwistSeifertGlobalBridgeCut.spatialCurve m hm) :=by
  have hp:=DoubleTwistSeifertOuterPlanarCarrier.rawProjected_selected_mem_frontier m hm t ht
  rw [DoubleTwistSeifertOuterPlanarCarrier.outerPlanarCarrier_frontier m hm] at hp
  obtain ⟨z,hz⟩:=hp
  refine ⟨z,?_⟩
  change ![DoubleTwistSeifertCircles.actualSeifertCircle m hm none z 0,
    DoubleTwistSeifertCircles.actualSeifertCircle m hm none z 1,0]=_
  rw [hz]
  rfl

theorem oldClockFlatPoint_positivePort_fixed (m : ℕ) (hm : 0<m) (t : ℝ)
    (ht : t∈DoubleTwistSeifertOuterPlanarCarrier.outerSelectedClockSet m hm) :
    DoubleTwistSeifertPositivePortMotion.positivePortMap m hm (1,oldClockFlatPoint m t)=
      oldClockFlatPoint m t :=by
  obtain ⟨z,hz⟩:=oldClockFlatPoint_mem_outer_range m hm t ht
  rw [←hz]
  exact DoubleTwistSeifertPositivePortMotion.independent_whole_outer_fixed m hm (fun _=>1) z

theorem selectedOldClock_finalBoundary_box (m : ℕ) (hm : 0<m) (b : Fin 4) (t : ℝ)
    (ht : t∈DoubleTwistSeifertOuterPlanarCarrier.outerSelectedClockSet m hm)
    (hb : t∈Icc (boxStart m b) (boxStart m b+width m)) :
    finalBoundary m hm (Circle.exp (2*Real.pi/period m*t))=oldClockFlatPoint m t :=by
  have hH:=selectedOldClock_positiveHeight_zero m hm b t ht hb
  have hB:=selectedOldClock_splitBeta_zero m hm b t ht hb
  have hraw:=DoubleTwistEmbedding.rawCurve_box_source m b t hb
  have he : boxTranslation m b+SplitTwistRibbon.ribbonMap (fullPhase m)
      (positiveHeight m hm) (splitBeta m hm) (ribbonEdge (boxLabel b) (boxParameter m b t))=
      oldClockFlatPoint m t:=by
    have htrans : boxTranslation m b 2=0:=by fin_cases b <;>rfl
    ext j
    fin_cases j
    · simp [oldClockFlatPoint,DoubleTwistProjection.rawProjected,Function.comp_apply,hraw,
        PlanarLift.projection,SplitTwistRibbon.ribbonMap,SplitTwistRibbon.cosCoefficient,ribbonEdge,strand]
    · simp [oldClockFlatPoint,DoubleTwistProjection.rawProjected,Function.comp_apply,hraw,
        PlanarLift.projection,SplitTwistRibbon.ribbonMap,SplitTwistRibbon.cosCoefficient,ribbonEdge,strand]
    · change boxTranslation m b 2+(positiveHeight m hm (boxParameter m b t)+
        strandSign (boxLabel b)*(splitBeta m hm (boxParameter m b t)*
          Real.sin (fullPhase m (boxParameter m b t))))=0
      rw [htrans,hH,hB]
      ring
  rw [finalBoundary_raw_box m hm b t hb,he,oldClockFlatPoint_positivePort_fixed m hm t ht]

theorem oldClockFlatPoint_mem_finalBoundary_range_of_box (m : ℕ) (hm : 0<m) (b : Fin 4) (t : ℝ)
    (ht : t∈DoubleTwistSeifertOuterPlanarCarrier.outerSelectedClockSet m hm)
    (hb : t∈Icc (boxStart m b) (boxStart m b+width m)) :
    oldClockFlatPoint m t∈range (finalBoundary m hm):=
  ⟨Circle.exp (2*Real.pi/period m*t),selectedOldClock_finalBoundary_box m hm b t ht hb⟩
private theorem baseline_third_coordinate_zero (m : ℕ) (t : ℝ) : baseline m t 2=0 :=by
  have hv : ∀i : Fin 9,runVelocity i 2=0:=by intro i;fin_cases i <;>rfl
  have hj : ∀i : Fin 8,velocityJump i 2=0:=by
    intro i
    simp only [velocityJump,Pi.sub_apply,hv,sub_self]
  simp [baseline,Finset.sum_apply,Pi.add_apply,Pi.smul_apply,hj,startPoint]
  change (t •runVelocity 0) 2=0
  rw [Pi.smul_apply,hv]
  simp

/-- Every original off-box clock has actual height zero; no geometric witness
or ambient fixed-point certificate is assumed. -/
theorem rawCurve_eq_oldClockFlatPoint_of_off_box (m : ℕ) (t : ℝ)
    (hn : ∀b : Fin 4,t∉Icc (boxStart m b) (boxStart m b+width m)) :
    rawCurve m t=oldClockFlatPoint m t :=by
  have hc : ∀b : Fin 4,correction m (boxLabel b) (boxParameter m b t)=0:=by
    intro b
    rcases lt_or_ge t (boxStart m b) with h|h
    · exact correction_zero_collar m _ _ (boxParameter_before m b t (by linarith))
    · have h' : boxStart m b+width m<t:=lt_of_not_ge (fun h' =>hn b ⟨h,h'⟩)
      exact correction_zero_collar m _ _ (boxParameter_after m b t (by linarith))
  have he : rawCurve m t=baseline m t:=by simp [rawCurve,hc]
  have hz : rawCurve m t 2=0:=by rw [he];exact baseline_third_coordinate_zero m t
  ext j
  fin_cases j
  · rfl
  · rfl
  · change rawCurve m t 2=0
    exact hz

theorem zero_mem_selectedOldClocks (m : ℕ) (hm : 0<m) :
    (0:ℝ)∈DoubleTwistSeifertOuterPlanarCarrier.outerSelectedClockSet m hm :=by
  change (0:ℝ)∈⋃i : Fin 5,DoubleTwistSeifertOuterPlanarCarrier.outerSelectedClockInterval m hm i
  refine mem_iUnion.mpr ⟨2,?_⟩
  have hf:=(DoubleTwistSeifertOuterPlanarCarrier.firstCut_bounds m hm).1
  norm_num [DoubleTwistSeifertOuterPlanarCarrier.outerSelectedClockInterval]
  linarith

theorem oldClockFlatPoint_wrap (m : ℕ) : oldClockFlatPoint m (period m)=oldClockFlatPoint m 0 :=by
  have hs:=DoubleTwistProjection.rawProjected_seam m 0
    (by constructor <;>linarith [radius_pos])
  have he:=congrArg (fun q : Fin 2→ℝ=>(![q 0,q 1,0] : Space)) hs
  simpa only [oldClockFlatPoint,zero_add] using he

/-- ALL retained old sources, both closed wrap representatives, and every box
and off-box case keep the SAME original Circle parameter. -/
theorem selectedOldClock_finalBoundary (m : ℕ) (hm : 0<m) (t : ℝ)
    (ht : t∈DoubleTwistSeifertOuterPlanarCarrier.outerSelectedClockSet m hm) :
    finalBoundary m hm (Circle.exp (2*Real.pi/period m*t))=oldClockFlatPoint m t :=by
  have hIcc : t∈Icc (0:ℝ) (period m):=by
    obtain ⟨i,hi⟩:=mem_iUnion.mp ht
    exact DoubleTwistSeifertOuterPlanarCarrier.outerSelectedClockInterval_subset m hm i hi
  by_cases hwrap : t=period m
  · subst t
    have hclock : finalBoundary m hm (Circle.exp (2*Real.pi/period m*period m))=
        finalBoundary m hm (Circle.exp (2*Real.pi/period m*0)):=by
      rw [finalBoundary_original_rawClock m hm (period m) ⟨(period_pos m).le,le_rfl⟩,
        finalBoundary_original_rawClock m hm 0 ⟨le_rfl,(period_pos m).le⟩,rawPreparedCurve_wrap]
    rw [hclock,selectedOldClock_finalBoundary_box m hm 0 0 (zero_mem_selectedOldClocks m hm)
      (by norm_num [boxStart];exact (width_ge_two m).trans' (by norm_num : (0:ℝ)≤2))]
    exact (oldClockFlatPoint_wrap m).symm
  by_cases hbox : ∃b : Fin 4,t∈Icc (boxStart m b) (boxStart m b+width m)
  · obtain ⟨b,hb⟩:=hbox
    exact selectedOldClock_finalBoundary_box m hm b t ht hb
  have hn : ∀b : Fin 4,t∉Icc (boxStart m b) (boxStart m b+width m):=by
    intro b hb
    exact hbox ⟨b,hb⟩
  have hIco : t∈Ico (0:ℝ) (period m):=⟨hIcc.1,lt_of_le_of_ne hIcc.2 hwrap⟩
  have hp : preparedCurve m hm (2,Circle.exp (2*Real.pi/period m*t))=rawCurve m t:=by
    obtain h|h:=preparedCurve_raw_source_cover m hm 2 t hIco
    · obtain ⟨b,hb,_⟩:=h
      exact False.elim (hbox ⟨b,hb⟩)
    · exact h
  rw [finalBoundary,DoubleTwistSeifertPositivePortMotion.stagedCurve_as_prepared]
  norm_num only
  rw [hp,rawCurve_eq_oldClockFlatPoint_of_off_box m t hn,
    oldClockFlatPoint_positivePort_fixed m hm t ht]

theorem oldClockFlatPoint_mem_finalBoundary_range (m : ℕ) (hm : 0<m) (t : ℝ)
    (ht : t∈DoubleTwistSeifertOuterPlanarCarrier.outerSelectedClockSet m hm) :
    oldClockFlatPoint m t∈range (finalBoundary m hm):=
  ⟨Circle.exp (2*Real.pi/period m*t),selectedOldClock_finalBoundary m hm t ht⟩

theorem outerOldPoint_mem_finalBoundary_range (m : ℕ) (hm : 0<m) (p : Fin 2→ℝ)
    (hp : p∈⋃a : Fin 4,DoubleTwistSeifertOuterPlanarCarrier.outerOldImage m hm a) :
    (![p 0,p 1,0] : Space)∈range (finalBoundary m hm) :=by
  rw [DoubleTwistSeifertOuterPlanarCarrier.outerOldUnion_eq_raw_selected m hm] at hp
  obtain ⟨t,ht,rfl⟩:=hp
  exact oldClockFlatPoint_mem_finalBoundary_range m hm t ht
/-- The full signed cap axis uses the SAME actual old/cap dictionary. -/
theorem worldGraph_full_cap_projection (m : ℕ) (hm : 0<m) (a : Fin 4) (y : ℝ)
    (hy : |y|≤3*endRadius m hm a/2) :
    PlanarLift.projection (worldGraph m hm a (y,0))=
      DoubleTwistSeifertOuterPlanarCarrier.localCapPoint m hm a y 0 :=by
  have hylt : |y|<2*endRadius m hm a:=by linarith [endRadius_pos m hm a]
  have hp:=endPlaneForward_projection_frame m hm a (y,0) 0
  have hf : DoubleTwistSeifertGlobalPortSources.frame m hm a (attachingSides a) ![y,0,0]=
      DoubleTwistSeifertGlobalPortSources.portGraph m hm a y:=by
    simp [DoubleTwistSeifertGlobalPortSources.frame,DoubleTwistSeifertGlobalPortSources.portGraph]
  rw [hf,DoubleTwistSeifertOuterPlanarCarrier.endPlaneForward_localCapPoint m hm a y 0 hylt] at hp
  change PlanarLift.projection (DoubleTwistSeifertNegativeBowl.portFoldAmbient m hm a (y,-0))=_
  rw [neg_zero,←portGraph_fold_axis]
  exact hp.symm

/-- WHOLE Bowl outer boundary away from attaching axes: both every retained old
source and every retained full cap tail occur on the SAME original Circle. -/
theorem bowlOffAxis_height_zero_mem_finalBoundary_range (m : ℕ) (hm : 0<m)
    (b : BowlOffAxis m hm) (hz : (b.val : Space) 2=0) :
    (b.val : Space)∈range (finalBoundary m hm) :=by
  have hp:=(DoubleTwistSeifertNegativeBowl.bowl_height_zero_iff_frontier m hm b.val).mp hz
  change PlanarLift.projection (b.val : Space)∈
    frontier (DoubleTwistSeifertOuterPlanarCarrier.outerPlanarCarrier m hm) at hp
  rw [DoubleTwistSeifertOuterPlanarCarrier.outerPlanarCarrier_frontier m hm,
    DoubleTwistSeifertOuterPlanarCarrier.outerCircle_range_eq_raw_selected_caps m hm] at hp
  rcases hp with hold|hcap
  · obtain ⟨t,ht,he⟩:=hold
    have heq : oldClockFlatPoint m t=(b.val : Space):=by
      ext j
      fin_cases j
      · exact congrArg (fun p : Fin 2→ℝ=>p 0) he
      · exact congrArg (fun p : Fin 2→ℝ=>p 1) he
      · exact hz.symm
    rw [←heq]
    exact oldClockFlatPoint_mem_finalBoundary_range m hm t ht
  · obtain ⟨a,ha⟩:=mem_iUnion.mp hcap
    rw [DoubleTwistSeifertOuterPlanarCarrier.outerCapImage_eq_localCap_image m hm a] at ha
    obtain ⟨y,hy,he⟩:=ha
    have hyabs : |y|≤3*endRadius m hm a/2:=abs_le.mpr hy
    have hproj:=(worldGraph_full_cap_projection m hm a y hyabs).trans he
    have heq : worldGraph m hm a (y,0)=(b.val : Space):=by
      ext j
      fin_cases j
      · exact congrArg (fun p : Fin 2→ℝ=>p 0) hproj
      · exact congrArg (fun p : Fin 2→ℝ=>p 1) hproj
      · change worldGraph m hm a (y,0) 2=(b.val : Space) 2
        rw [worldGraph,DoubleTwistSeifertNegativeBowl.portFoldAmbient_height]
        simpa only [neg_zero] using hz.symm
    have hout : endRadius m hm a≤|y|:=by
      by_contra hsmall
      have hyR : |y|≤endRadius m hm a:=(lt_of_not_ge hsmall).le
      have haxis : DoubleTwistSeifertGlobalPortSources.portGraph m hm a y∈attachingAxis m hm a:=
        ⟨y,abs_le.mp hyR,rfl⟩
      have haxes : worldGraph m hm a (y,0)∈attachingAxes m hm:=by
        apply mem_iUnion.mpr
        refine ⟨a,?_⟩
        simpa only [worldGraph,neg_zero,←portGraph_fold_axis] using haxis
      exact b.property (heq ▸haxes)
    rw [←heq]
    exact capOuterTail_mem_finalBoundary_range m hm a y hyabs hout

theorem positiveGeometricBoundarySet_subset_finalBoundary_range (m : ℕ) (hm : 0<m) :
    positiveGeometricBoundarySet m hm⊆range (finalBoundary m hm) :=by
  intro w hw
  rcases hw with ⟨b,hb,he⟩|⟨b,hb,he⟩|⟨a,eta,he⟩
  · rw [←he]
    exact bowlOffAxis_height_zero_mem_finalBoundary_range m hm b hb
  · rw [←he]
    exact freeBandPoint_mem_finalBoundary_range m hm b.1 b.2.val b.2.property.1 hb
  · rw [←he]
    exact endpoint_mem_finalBoundary_range m hm a eta

theorem positiveGeometricBoundarySet_subset_world (m : ℕ) (hm : 0<m) :
    positiveGeometricBoundarySet m hm⊆positiveCarrierSet m hm :=by
  intro w hw
  rcases hw with ⟨b,hb,he⟩|⟨b,hb,he⟩|⟨a,eta,he⟩
  · rw [←he]
    exact Or.inl b.val.property
  · rw [←he]
    exact Or.inr (mem_iUnion.mpr ⟨b.1,⟨b.2.val,b.2.property.1,rfl⟩⟩)
  · rw [←he]
    exact positiveAtlasCenter_mem m hm (Sum.inr (Sum.inr (Sum.inr (a,eta))))

/-- Actual entire intrinsic boundary image is covered by the original Circle;
this is one proved direction, with the reverse whole-circle direction still separate. -/
theorem positiveCarrier_intrinsic_boundary_image_subset_finalBoundary_range (m : ℕ) (hm : 0<m) :
    letI:=positiveChartedSpace m hm
    Subtype.val ''(𝓡∂ 2).boundary (PositiveCarrier m hm)⊆range (finalBoundary m hm) :=by
  let _ :=positiveChartedSpace m hm
  rintro w ⟨x,hx,rfl⟩
  exact positiveGeometricBoundarySet_subset_finalBoundary_range m hm
    ((positiveCarrier_intrinsic_boundary_iff_geometry m hm x).mp hx)

/-- The SAME whole original Circle remains an ambient strong embedding. -/
theorem finalBoundary_isSmoothEmbedding (m : ℕ) (hm : 0<m) :
    IsSmoothEmbedding (𝓡 1) 𝓘(ℝ,Space) ∞ (finalBoundary m hm) :=
  DoubleTwistSeifertPositivePortMotion.stagedCurve_native_embedding m hm 1

theorem finalBoundary_continuous (m : ℕ) (hm : 0<m) : Continuous (finalBoundary m hm) :=
  (finalBoundary_isSmoothEmbedding m hm).isEmbedding.continuous

theorem finalBoundary_injective (m : ℕ) (hm : 0<m) : Injective (finalBoundary m hm) :=
  (finalBoundary_isSmoothEmbedding m hm).isEmbedding.injective

/-- Every original Circle label has an actual clock in the single fundamental traversal. -/
theorem originalCircle_exists_clock (m : ℕ) (z : Circle) :
    ∃t∈Ico (0:ℝ) (period m), Circle.exp (2*Real.pi/period m*t)=z :=by
  obtain ⟨x,hx⟩:=PeriodicCircleCurve.scaled_exp_surjective (period_pos m) z
  obtain ⟨t,ht,he⟩:=(AddCircle.scaled_exp_map_periodic (T:=period m)).exists_mem_Ico₀
    (period_pos m) x
  exact ⟨t,ht,he.symm.trans hx⟩

/-- All four literal gaps between the full boxes belong to retained old clocks. -/
theorem off_box_clock_mem_selectedOldClocks (m : ℕ) (hm : 0<m) (t : ℝ)
    (ht : t∈Ico (0:ℝ) (period m))
    (ho : ∀b : Fin 4, t∉Icc (boxStart m b) (boxStart m b+width m)) :
    t∈DoubleTwistSeifertOuterPlanarCarrier.outerSelectedClockSet m hm :=by
  have hf:=DoubleTwistSeifertOuterPlanarCarrier.firstCut_bounds m hm
  have hl:=DoubleTwistSeifertOuterPlanarCarrier.lastCut_bounds m hm
  have h0 : width m<t:=by
    by_contra hn
    exact ho 0 (by simpa [boxStart] using
      (show t∈Icc (0:ℝ) (width m) from ⟨ht.1,le_of_not_gt hn⟩))
  change t∈⋃i,DoubleTwistSeifertOuterPlanarCarrier.outerSelectedClockInterval m hm i
  by_cases hpre1 : t<2*width m+10
  · apply Set.mem_iUnion.mpr
    refine ⟨0,?_⟩
    change 1+DoubleTwistSeifertOuterPlanarCarrier.lastCut m hm≤t ∧
      t≤3*width m+9-DoubleTwistSeifertOuterPlanarCarrier.lastCut m hm
    dsimp only [width] at h0 hpre1 ⊢
    constructor <;>linarith [hl.2]
  have h1 : 3*width m+10<t:=by
    by_contra hn
    exact ho 1 (by simpa [boxStart] using
      (show t∈Icc (2*width m+10) (2*width m+10+width m) from
        ⟨le_of_not_gt hpre1,by linarith [le_of_not_gt hn]⟩))
  by_cases hpre2 : t<3*width m+14
  · apply Set.mem_iUnion.mpr
    refine ⟨4,?_⟩
    change 3*width m+9-DoubleTwistSeifertOuterPlanarCarrier.firstCut m hm≤t ∧
      t≤4*width m+13-DoubleTwistSeifertOuterPlanarCarrier.lastCut m hm
    dsimp only [width] at h1 hpre2 ⊢
    constructor
    · linarith [hf.1]
    · linarith [hl.2]
  have h2 : 4*width m+14<t:=by
    by_contra hn
    exact ho 2 (by simpa [boxStart] using
      (show t∈Icc (3*width m+14) (3*width m+14+width m) from
        ⟨le_of_not_gt hpre2,by linarith [le_of_not_gt hn]⟩))
  by_cases hpre3 : t<5*width m+24
  · apply Set.mem_iUnion.mpr
    refine ⟨3,?_⟩
    change 4*width m+13-DoubleTwistSeifertOuterPlanarCarrier.firstCut m hm≤t ∧
      t≤5*width m+25+DoubleTwistSeifertOuterPlanarCarrier.firstCut m hm
    constructor <;>linarith [hf.1]
  have h3 : 6*width m+24<t:=by
    by_contra hn
    exact ho 3 (by simpa [boxStart] using
      (show t∈Icc (5*width m+24) (5*width m+24+width m) from
        ⟨le_of_not_gt hpre3,by linarith [le_of_not_gt hn]⟩))
  apply Set.mem_iUnion.mpr
  refine ⟨1,?_⟩
  change 5*width m+25+DoubleTwistSeifertOuterPlanarCarrier.lastCut m hm≤t ∧ t≤period m
  constructor
  · dsimp only [width] at h3 ⊢
    linarith [hl.2]
  · exact ht.2.le

/-- Exhaustive original-circle source cover uses actual boxes or a genuine old-source gap. -/
theorem originalCircle_clock_source_cover (m : ℕ) (hm : 0<m) (z : Circle) :
    ∃t∈Ico (0:ℝ) (period m), Circle.exp (2*Real.pi/period m*t)=z ∧
      ((∃b : Fin 4,t∈Icc (boxStart m b) (boxStart m b+width m)) ∨
       (t∈DoubleTwistSeifertOuterPlanarCarrier.outerSelectedClockSet m hm ∧
        ∀b : Fin 4,t∉Icc (boxStart m b) (boxStart m b+width m))) :=by
  classical
  obtain ⟨t,ht,he⟩:=originalCircle_exists_clock m z
  refine ⟨t,ht,he,?_⟩
  by_cases hb : ∃b : Fin 4,t∈Icc (boxStart m b) (boxStart m b+width m)
  · exact Or.inl hb
  · have ho : ∀b : Fin 4,t∉Icc (boxStart m b) (boxStart m b+width m):=by
      simpa only [not_exists] using hb
    exact Or.inr ⟨off_box_clock_mem_selectedOldClocks m hm t ht ho,ho⟩
/-- The surviving old source cannot meet any retained attachment axis. The actual
cap/old collision theorem forces the full cap endpoint at |y|=3R/2, outside the axis. -/
theorem outerOldPoint_not_mem_attachingAxes (m : ℕ) (hm : 0<m) (p : Fin 2→ℝ)
    (hp : p∈⋃a,DoubleTwistSeifertOuterPlanarCarrier.outerOldImage m hm a) :
    ![p 0,p 1,0]∉attachingAxes m hm :=by
  intro haxis
  obtain ⟨d,hd⟩:=Set.mem_iUnion.mp hp
  obtain ⟨u,hu,heu⟩:=hd
  obtain ⟨a,ha⟩:=Set.mem_iUnion.mp haxis
  obtain ⟨y,hy,hey⟩:=ha
  have hR:=endRadius_pos m hm a
  have habs : |y|≤endRadius m hm a:=abs_le.mpr hy
  have hfull : |y|≤3*endRadius m hm a/2:=by linarith
  have hproj : PlanarLift.projection (DoubleTwistSeifertGlobalPortSources.portGraph m hm a y)=
      DoubleTwistSeifertOuterPlanarCarrier.localCapPoint m hm a y 0 :=by
    rw [portGraph_fold_axis]
    simpa only [worldGraph,neg_zero] using worldGraph_full_cap_projection m hm a y hfull
  have hcap : DoubleTwistSeifertSourcePieces.capArc m
      (DoubleTwistSeifertGlobalPortSources.portDart m hm a)
      (DoubleTwistSeifertGlobalPortSources.portParameter m hm a y)=p :=by
    rw [←DoubleTwistSeifertOuterPlanarCarrier.endPlaneForward_axis_cap,
      DoubleTwistSeifertOuterPlanarCarrier.endPlaneForward_localCapPoint m hm a y 0 (by linarith)]
    rw [←hproj,hey]
    ext i
    fin_cases i <;>rfl
  have hmem:=DoubleTwistSeifertGlobalPortSources.portParameter_mem m hm a y
    (by change y∈Icc (-(3*endRadius m hm a/2)) (3*endRadius m hm a/2); exact abs_le.mp hfull)
  have he:=DoubleTwistSeifertSourcePieces.capArc_oldArc_only_end_parameters m
    (DoubleTwistSeifertGlobalPortSources.portDart m hm a)
    (DoubleTwistSeifertCircles.globalCycleDart m hm d)
    (DoubleTwistSeifertGlobalPortSources.portParameter m hm a y) u hmem hu (hcap.trans heu.symm)
  have hD:=DoubleTwistSeifertGlobalPortSources.portDirection_ne_zero m hm a
  have hcancel : DoubleTwistSeifertGlobalPortSources.portDirection m hm a*
      DoubleTwistSeifertGlobalPortSources.portParameter m hm a y=y :=by
    dsimp only [DoubleTwistSeifertGlobalPortSources.portParameter]
    field_simp
  have hscaled:=KnotHolonomy.Geometry.OrientedSmoothingClockOrder.portalTime_scaled_abs m
    (DoubleTwistSeifertGlobalPortSources.portDart m hm a).1
  change |DoubleTwistSeifertGlobalPortSources.portDirection m hm a*
    KnotHolonomy.Geometry.OrientedSmoothingClockOrder.portalTime m
      (DoubleTwistSeifertGlobalPortSources.portDart m hm a).1|=3*endRadius m hm a/2 at hscaled
  have heq : |y|=3*endRadius m hm a/2:=by
    rw [←hcancel]
    rcases he with he|he
    · rw [he,mul_neg,abs_neg,hscaled]
    · rw [he,hscaled]
  linarith

/-- Every whole retained old clock is a literal off-axis Bowl boundary point. -/
theorem oldClockFlatPoint_mem_positiveGeometricBoundarySet (m : ℕ) (hm : 0<m) (t : ℝ)
    (ht : t∈DoubleTwistSeifertOuterPlanarCarrier.outerSelectedClockSet m hm) :
    oldClockFlatPoint m t∈positiveGeometricBoundarySet m hm :=by
  have hp : DoubleTwistProjection.rawProjected m t∈
      ⋃a,DoubleTwistSeifertOuterPlanarCarrier.outerOldImage m hm a:=by
    rw [DoubleTwistSeifertOuterPlanarCarrier.outerOldUnion_eq_raw_selected]
    exact ⟨t,ht,rfl⟩
  have haway : oldClockFlatPoint m t∉attachingAxes m hm:=
    outerOldPoint_not_mem_attachingAxes m hm _ hp
  obtain ⟨z,hz⟩:=oldClockFlatPoint_mem_outer_range m hm t ht
  have hb : (DoubleTwistSeifertNegativeBowl.bowlBoundaryCircle m hm z : Space)=oldClockFlatPoint m t:=
    (DoubleTwistSeifertNegativeBowl.bowlBoundaryCircle_ambient m hm z).trans hz
  refine Or.inl ⟨⟨DoubleTwistSeifertNegativeBowl.bowlBoundaryCircle m hm z,?_⟩,?_,hb⟩
  · simpa only [hb] using haway
  · rw [hb]
    rfl
/-- A full cap tail beyond its retained axis meets none of the four actual axes. -/
theorem worldGraph_cap_tail_not_mem_attachingAxes (m : ℕ) (hm : 0<m) (a : Fin 4) (y : ℝ)
    (hy : |y|≤3*endRadius m hm a/2) (hout : endRadius m hm a < |y|) :
    worldGraph m hm a (y,0)∉attachingAxes m hm :=by
  intro haxis
  obtain ⟨b,hb⟩:=Set.mem_iUnion.mp haxis
  obtain ⟨z,hz,he⟩:=hb
  have hR:=endRadius_pos m hm b
  have haN : y∈DoubleTwistSeifertGlobalPortSources.portNeighborhood m hm a:=
    DoubleTwistSeifertGlobalPortSources.portInterval_subset_neighborhood m hm a
      (by change y∈Icc (-(3*endRadius m hm a/2)) (3*endRadius m hm a/2);exact abs_le.mp hy)
  have hbN : z∈DoubleTwistSeifertGlobalPortSources.portNeighborhood m hm b:=
    DoubleTwistSeifertGlobalPortSources.portInterval_subset_neighborhood m hm b
      (by change z∈Icc (-(3*endRadius m hm b/2)) (3*endRadius m hm b/2)
          constructor <;>linarith [hz.1,hz.2])
  have hey : DoubleTwistSeifertGlobalPortSources.portGraph m hm b z=
      DoubleTwistSeifertGlobalPortSources.portGraph m hm a y:=by
    simpa only [worldGraph,neg_zero,←portGraph_fold_axis] using he
  by_cases hba : b=a
  · subst b
    have he1:=congrArg (fun w:Space=>w 1) hey
    simp only [DoubleTwistSeifertGlobalPortSources.portGraph,Matrix.cons_val_one,
      Matrix.cons_val_zero] at he1
    have habsz : |z|≤endRadius m hm a:=abs_le.mpr hz
    have hyz : z=y:=by linarith
    rw [hyz] at habsz
    exact (not_le_of_gt hout) habsz
  · exact DoubleTwistSeifertGlobalPortSeparation.portGraph_ne m hm b a hba z y hbN haN hey

/-- Every whole retained outer cap tail is either an off-axis Bowl boundary point
or one of the same eight literal attachment endpoints. -/
theorem capOuterTail_mem_positiveGeometricBoundarySet (m : ℕ) (hm : 0<m) (a : Fin 4) (y : ℝ)
    (hy : |y|≤3*endRadius m hm a/2) (hout : endRadius m hm a≤|y|) :
    worldGraph m hm a (y,0)∈positiveGeometricBoundarySet m hm :=by
  by_cases heq : |y|=endRadius m hm a
  · obtain hp|hn:=eq_or_eq_neg_of_abs_eq heq
    · refine Or.inr (Or.inr ⟨a,0,?_⟩)
      simp only [endpointAnchor,endTransitionAnchor,strandSign,Fin.isValue,ite_true,one_mul,hp]
    · refine Or.inr (Or.inr ⟨a,1,?_⟩)
      simp [endpointAnchor,endTransitionAnchor,strandSign,hn]
  · have hstrict : endRadius m hm a < |y|:=lt_of_le_of_ne hout (Ne.symm heq)
    have haway:=worldGraph_cap_tail_not_mem_attachingAxes m hm a y hy hstrict
    have hb : (DoubleTwistSeifertNegativeBowl.bowlBoundaryCircle m hm
        (DoubleTwistSeifertGlobalPortSources.portSource m hm a y) : Space)=worldGraph m hm a (y,0):=by
      simpa only [worldGraph,neg_zero] using bowlBoundaryCircle_port_axis m hm a y
        (by constructor <;>linarith [(abs_le.mp hy).1,(abs_le.mp hy).2])
    refine Or.inl ⟨⟨DoubleTwistSeifertNegativeBowl.bowlBoundaryCircle m hm
      (DoubleTwistSeifertGlobalPortSources.portSource m hm a y),?_⟩,?_,hb⟩
    · simpa only [hb] using haway
    · rw [hb]
      change DoubleTwistSeifertNegativeBowl.portFoldAmbient m hm a (y,-(0:ℝ)) 2=0
      rw [DoubleTwistSeifertNegativeBowl.portFoldAmbient_height]
      norm_num
/-- Retained free edges on an attachment axis are actual endpoints. The strict
cap-gap inequality excludes every |y|<R, without an assumed boundary certificate. -/
theorem freeBandPoint_mem_positiveGeometricBoundarySet (m : ℕ) (hm : 0<m) (p : Fin 2)
    (x : E2) (hx : x∈trimmedBandSource m hm) (hu : |x 1|=1) :
    finalBand m hm p x∈positiveGeometricBoundarySet m hm :=by
  by_cases haway : finalBand m hm p x∉attachingAxes m hm
  · exact Or.inr (Or.inl ⟨⟨p,⟨x,hx,haway⟩⟩,hu,rfl⟩)
  · have haxis : finalBand m hm p x∈attachingAxes m hm:=not_not.mp haway
    obtain ⟨a,ha⟩:=Set.mem_iUnion.mp haxis
    obtain ⟨y,hy,hey⟩:=ha
    have hR:=endRadius_pos m hm a
    have habs : |y|≤endRadius m hm a:=abs_le.mpr hy
    have hb:=bowlBoundaryCircle_port_axis m hm a y
      (by constructor <;>linarith [hy.1,hy.2])
    have houter : finalBand m hm p x∈range (DoubleTwistSeifertGlobalBridgeCut.spatialCurve m hm):=by
      refine ⟨DoubleTwistSeifertGlobalPortSources.portSource m hm a y,?_⟩
      exact (DoubleTwistSeifertNegativeBowl.bowlBoundaryCircle_ambient m hm _).symm.trans
        (hb.trans ((portGraph_fold_axis m hm a y).symm.trans hey))
    obtain ⟨b,v,hbp,hv,hxv⟩:=(preBand_outer_preimage m hm p x hx).mp
      ((finalBand_outer_iff_preBand_outer m hm p x).mp houter)
    have hRb:=endRadius_pos m hm b
    have hgap:=capGap_pos (endRadius m hm b) (endRadius m hm b/2) (by linarith) v
    have hcos:=endClock_cosine m hm b v (by linarith)
    have hfree : |v/cosineCoordinate m (endClock m hm b v)|=1:=by
      rw [hxv,endCoordinates_formula] at hu
      simpa only [mul_zero,add_zero,Matrix.cons_val_one,Matrix.cons_val_zero] using hu
    rw [abs_div,hcos,abs_of_pos hgap] at hfree
    have hvgap : |v|=capGap (endRadius m hm b) (endRadius m hm b/2) v:=by
      exact (div_eq_one_iff_eq hgap.ne').mp hfree
    have hvR : |v|=endRadius m hm b:=by
      by_contra hn
      have hlt : |v|<endRadius m hm b:=lt_of_le_of_ne hv hn
      have hg:=DoubleTwistSeifertSourcePieces.capGap_inner_gt_abs
        (endRadius m hm b) (endRadius m hm b/2) v hRb (by linarith) hlt
      linarith
    have hw : finalBand m hm p x=worldGraph m hm b (v,0):=by
      rw [←hbp,hxv,finalBand_full_axis m hm b v hv]
      simp only [worldGraph,neg_zero,portGraph_fold_axis]
    obtain hp|hn:=eq_or_eq_neg_of_abs_eq hvR
    · refine Or.inr (Or.inr ⟨b,0,?_⟩)
      simpa [endpointAnchor,endTransitionAnchor,strandSign,hp] using hw.symm
    · refine Or.inr (Or.inr ⟨b,1,?_⟩)
      simpa [endpointAnchor,endTransitionAnchor,strandSign,hn] using hw.symm
/-- The actual strip cuts are exactly the retained old-source cap cuts. -/
theorem coarseLower_eq_outerFirstCut (m : ℕ) (hm : 0<m) :
    coarseLower m hm=DoubleTwistSeifertOuterPlanarCarrier.firstCut m hm :=
  (DoubleTwistSeifertOuterPlanarCarrier.firstCut_eq_actual m hm).symm

theorem coarseUpper_eq_outerLastCut (m : ℕ) (hm : 0<m) :
    coarseUpper m hm=DoubleTwistSeifertOuterPlanarCarrier.lastCut m hm :=
  (DoubleTwistSeifertOuterPlanarCarrier.lastCut_eq_actual m hm).symm

/-- Entire old remainders of ALL full box clocks, including both straight collars. -/
theorem fullBox_clock_mem_selectedOldClocks (m : ℕ) (hm : 0<m) (b : Fin 4) (s : ℝ)
    (hs : s∈Icc (-1) (width m-1))
    (hr : s≤DoubleTwistSeifertOuterPlanarCarrier.firstCut m hm ∨
      DoubleTwistSeifertOuterPlanarCarrier.lastCut m hm≤s) :
    traversalClock m b s∈DoubleTwistSeifertOuterPlanarCarrier.outerSelectedClockSet m hm :=by
  have hf:=DoubleTwistSeifertOuterPlanarCarrier.firstCut_bounds m hm
  have hl:=DoubleTwistSeifertOuterPlanarCarrier.lastCut_bounds m hm
  have hmR : (1:ℝ)≤m:=by exact_mod_cast hm
  have hw : width m=2*(m:ℝ)+2:=rfl
  change traversalClock m b s∈⋃i,DoubleTwistSeifertOuterPlanarCarrier.outerSelectedClockInterval m hm i
  rcases hr with hr|hr
  · fin_cases b
    · apply Set.mem_iUnion.mpr
      refine ⟨2,?_⟩
      norm_num [traversalClock,DoubleTwistSeifertOuterPlanarCarrier.outerSelectedClockInterval]
      constructor <;>linarith [hs.1]
    · apply Set.mem_iUnion.mpr
      refine ⟨4,?_⟩
      norm_num [traversalClock,DoubleTwistSeifertOuterPlanarCarrier.outerSelectedClockInterval]
      constructor <;>linarith [hs.1,hl.2]
    · apply Set.mem_iUnion.mpr
      refine ⟨3,?_⟩
      norm_num [traversalClock,DoubleTwistSeifertOuterPlanarCarrier.outerSelectedClockInterval]
      constructor <;>linarith [hs.1,hf.1]
    · apply Set.mem_iUnion.mpr
      refine ⟨3,?_⟩
      norm_num [traversalClock,DoubleTwistSeifertOuterPlanarCarrier.outerSelectedClockInterval]
      constructor <;>linarith [hs.1,hf.1]
  · fin_cases b
    · apply Set.mem_iUnion.mpr
      refine ⟨0,?_⟩
      norm_num [traversalClock,DoubleTwistSeifertOuterPlanarCarrier.outerSelectedClockInterval]
      constructor <;>linarith [hs.2,hl.2]
    · apply Set.mem_iUnion.mpr
      refine ⟨0,?_⟩
      norm_num [traversalClock,DoubleTwistSeifertOuterPlanarCarrier.outerSelectedClockInterval]
      constructor <;>linarith [hs.2,hl.2]
    · apply Set.mem_iUnion.mpr
      refine ⟨4,?_⟩
      norm_num [traversalClock,DoubleTwistSeifertOuterPlanarCarrier.outerSelectedClockInterval]
      constructor <;>linarith [hs.2,hf.1]
    · apply Set.mem_iUnion.mpr
      refine ⟨1,?_⟩
      norm_num [traversalClock,DoubleTwistSeifertOuterPlanarCarrier.outerSelectedClockInterval,period]
      constructor <;>linarith [hs.2]

/-- Every full free box edge outside the actual cap cuts is the SAME retained old point. -/
theorem freeBoxPoint_old_remainder_mem_geometry (m : ℕ) (hm : 0<m) (p i : Fin 2) (s : ℝ)
    (hs : s∈Icc (-1) (width m-1))
    (hr : s≤DoubleTwistSeifertOuterPlanarCarrier.firstCut m hm ∨
      DoubleTwistSeifertOuterPlanarCarrier.lastCut m hm≤s) :
    finalBand m hm p (ribbonEdge i s)∈positiveGeometricBoundarySet m hm :=by
  have hclock:=fullBox_clock_mem_selectedOldClocks m hm (physicalBoxTraversal p i) s hs hr
  have he :=(finalBoundary_box_clock m hm p i s hs).symm.trans
    (selectedOldClock_finalBoundary m hm _ hclock)
  rw [he]
  exact oldClockFlatPoint_mem_positiveGeometricBoundarySet m hm _ hclock
/-- Actual first outward half-cap phase data, proved from the literal cosine. -/
theorem firstOutwardPhase_data (m : ℕ) (hm : 0<m) (s : ℝ)
    (hs : s∈Icc (DoubleTwistSeifertOuterPlanarCarrier.firstCut m hm) (firstClock m hm)) :
    0≤cosineCoordinate m s ∧ cosineCoordinate m s≤3*firstRadius m hm/2 ∧
      actualInverse m (zeroHalf m hm) (cosineCoordinate m s)=s :=by
  rw [firstClock_eq] at hs
  have hf:=DoubleTwistSeifertOuterPlanarCarrier.firstCut_bounds m hm
  have hR:=firstRadius_pos m hm
  have hRle : firstRadius m hm≤1/64:=targetRadius_le m (zeroHalf m hm)
  have hsi : s∈Icc (0:ℝ) 1:=⟨by linarith [hs.1,hf.1],by linarith [hs.2]⟩
  have hsh : s∈Icc (0:ℝ) (1/2):=⟨hsi.1,hs.2⟩
  have hfi : DoubleTwistSeifertOuterPlanarCarrier.firstCut m hm∈Icc (0:ℝ) 1:=by
    constructor <;>linarith [hf.1,hf.2]
  have harg : 3*firstRadius m hm/2∈Icc (0:ℝ) 1:=by
    constructor <;>linarith
  have hc0 : 0≤cosineCoordinate m s:=by
    rw [DoubleTwistSeifertOuterPlanarCarrier.cosine_firstCell m hm s hsi]
    exact (DoubleTwistSeifertOuterPlanarCarrier.halfCos_nonneg_iff s hsi).mpr hs.2
  have hcU : cosineCoordinate m s≤3*firstRadius m hm/2:=by
    rw [DoubleTwistSeifertOuterPlanarCarrier.cosine_firstCell m hm s hsi]
    have hanti:=DoubleTwistSeifertOuterPlanarCarrier.halfCos_strictAntiOn.antitoneOn hfi hsi hs.1
    have hcut : DoubleTwistSeifertOuterPlanarCarrier.halfCos
        (DoubleTwistSeifertOuterPlanarCarrier.firstCut m hm)=3*firstRadius m hm/2:=
      DoubleTwistSeifertOuterPlanarCarrier.halfCos_firstInverse _ harg
    rw [hcut] at hanti
    exact hanti
  refine ⟨hc0,hcU,?_⟩
  rw [←DoubleTwistSeifertOuterPlanarCarrier.firstInverse_eq_actualInverse m hm _
    ⟨hc0,by change cosineCoordinate m s≤4*firstRadius m hm;linarith⟩,
    DoubleTwistSeifertOuterPlanarCarrier.cosine_firstCell m hm s hsi,
    DoubleTwistSeifertOuterPlanarCarrier.firstInverse_halfCos s hsh]

/-- Actual last outward half-cap phase data uses the same real cosine inverse. -/
theorem lastOutwardPhase_data (m : ℕ) (hm : 0<m) (s : ℝ)
    (hs : s∈Icc (lastClock m hm) (DoubleTwistSeifertOuterPlanarCarrier.lastCut m hm)) :
    0≤cosineCoordinate m s ∧ cosineCoordinate m s≤3*lastRadius m hm/2 ∧
      actualInverse m (lastHalf m hm) (cosineCoordinate m s)=s :=by
  rw [lastClock_eq] at hs
  have hf:=DoubleTwistSeifertOuterPlanarCarrier.lastCut_bounds m hm
  have hR:=lastRadius_pos m hm
  have hRle : lastRadius m hm≤1/64:=targetRadius_le m (lastHalf m hm)
  have hsi : s∈Icc (2*(m:ℝ)-1) (2*(m:ℝ)):=by
    constructor <;>linarith [hs.1,hs.2,hf.2]
  have hsq : 2*(m:ℝ)-s∈Icc (0:ℝ) 1:=by
    constructor <;>linarith [hsi.1,hsi.2]
  have hsqh : 2*(m:ℝ)-s∈Icc (0:ℝ) (1/2):=by
    constructor <;>linarith [hs.1,hsi.2]
  have hfi : 2*(m:ℝ)-DoubleTwistSeifertOuterPlanarCarrier.lastCut m hm∈Icc (0:ℝ) 1:=by
    constructor <;>linarith [hf.1,hf.2]
  have harg : 3*lastRadius m hm/2∈Icc (0:ℝ) 1:=by
    constructor <;>linarith
  have hc0 : 0≤cosineCoordinate m s:=by
    rw [DoubleTwistSeifertOuterPlanarCarrier.cosine_lastCell m hm s hsi]
    exact (DoubleTwistSeifertOuterPlanarCarrier.halfCos_nonneg_iff _ hsq).mpr hsqh.2
  have hcU : cosineCoordinate m s≤3*lastRadius m hm/2:=by
    rw [DoubleTwistSeifertOuterPlanarCarrier.cosine_lastCell m hm s hsi]
    have hanti:=DoubleTwistSeifertOuterPlanarCarrier.halfCos_strictAntiOn.antitoneOn hfi hsq
      (show 2*(m:ℝ)-DoubleTwistSeifertOuterPlanarCarrier.lastCut m hm≤2*(m:ℝ)-s by linarith [hs.2])
    have hcut : DoubleTwistSeifertOuterPlanarCarrier.halfCos
        (2*(m:ℝ)-DoubleTwistSeifertOuterPlanarCarrier.lastCut m hm)=3*lastRadius m hm/2:=by
      have he : 2*(m:ℝ)-DoubleTwistSeifertOuterPlanarCarrier.lastCut m hm=
          DoubleTwistSeifertOuterPlanarCarrier.firstInverse (3*lastRadius m hm/2):=by
        dsimp only [DoubleTwistSeifertOuterPlanarCarrier.lastCut,
          DoubleTwistSeifertOuterPlanarCarrier.lastInverse,
          DoubleTwistSeifertOuterPlanarCarrier.lastR,lastRadius]
        ring
      rw [he]
      exact DoubleTwistSeifertOuterPlanarCarrier.halfCos_firstInverse _ harg
    rw [hcut] at hanti
    exact hanti
  refine ⟨hc0,hcU,?_⟩
  rw [←DoubleTwistSeifertOuterPlanarCarrier.lastInverse_eq_actualInverse m hm _
    ⟨hc0,by change cosineCoordinate m s≤4*lastRadius m hm;linarith⟩,
    DoubleTwistSeifertOuterPlanarCarrier.lastInverse,
    DoubleTwistSeifertOuterPlanarCarrier.cosine_lastCell m hm s hsi,
    DoubleTwistSeifertOuterPlanarCarrier.firstInverse_halfCos _ hsqh]
  ring

/-- At a genuine free edge the two end gates reduce to their physical radius bounds;
the cosine inequality follows from |u|=1 and the actual cap-gap majorant. -/
theorem freeBoxPoint_mem_trimmed_of_endRadii (m : ℕ) (hm : 0<m) (x : E2)
    (hx : x∈DoubleTwistSeifertBandDomain.boxBandSource m) (hu : |x 1|=1)
    (hs : x 0∈Icc (DoubleTwistSeifertOuterPlanarCarrier.firstCut m hm)
      (DoubleTwistSeifertOuterPlanarCarrier.lastCut m hm))
    (hf : firstClock m hm≤x 0 ∨ |physicalY m x|≤firstRadius m hm)
    (hl : x 0≤lastClock m hm ∨ |physicalY m x|≤lastRadius m hm) :
    x∈trimmedBandSource m hm :=by
  have hY : |physicalY m x|=|cosineCoordinate m (x 0)|:=by
    simp only [physicalY,abs_mul,hu,one_mul]
  have hgap (R : ℝ) (hR : 0<R) :
      cosineCoordinate m (x 0)≤capGap R (R/2) (physicalY m x):=by
    calc cosineCoordinate m (x 0)≤|cosineCoordinate m (x 0)|:=le_abs_self _
         _ =|physicalY m x|:=hY.symm
         _ ≤capGap R (R/2) (physicalY m x):=abs_le_capGap_actual R (R/2) _ (by linarith)
  have hstrip : x∈trimClockStrip m hm:=by
    change coarseLower m hm≤x 0 ∧ x 0≤coarseUpper m hm
    rw [coarseLower_eq_outerFirstCut,coarseUpper_eq_outerLastCut]
    exact hs
  refine ⟨⟨⟨hx,hstrip⟩,?_⟩,?_⟩
  · rcases hf with hf|hf
    · exact Or.inl hf
    · exact Or.inr ⟨hf,hgap _ (firstRadius_pos m hm)⟩
  · rcases hl with hl|hl
    · exact Or.inl hl
    · exact Or.inr ⟨hl,hgap _ (lastRadius_pos m hm)⟩
/-- Actual free-edge inverse coordinates whenever the literal end cosine is the
cap-gap value. Later callers prove this numerical inverse on both outward cells. -/
theorem freePoint_eq_endCoordinates_of_actualInverse (m : ℕ) (hm : 0<m) (a : Fin 4) (x : E2)
    (hu : |x 1|=1) (hc0 : 0≤cosineCoordinate m (x 0))
    (hout : endRadius m hm a≤|physicalY m x|)
    (hinv : actualInverse m (endRoot m hm a) (cosineCoordinate m (x 0))=x 0) :
    x=endCoordinates m hm a (physicalY m x,0) :=by
  have hR:=endRadius_pos m hm a
  have hY : |physicalY m x|=cosineCoordinate m (x 0):=by
    simp only [physicalY,abs_mul,hu,one_mul,abs_of_nonneg hc0]
  have hc : 0<cosineCoordinate m (x 0):=by linarith
  have he : endClock m hm a (physicalY m x)=x 0:=by
    rw [endClock_formula,capGap_outside _ _ hR _ hout,hY]
    exact hinv
  symm
  rw [endCoordinates_formula]
  ext j
  fin_cases j
  · simp [he]
  · simp only [mul_zero,add_zero]
    rw [he]
    exact mul_div_cancel_right₀ (x 1) hc.ne'

/-- All actual first outward free-edge points beyond radius R are full signed cap tails. -/
theorem firstFreeBoxPoint_cap_tail_mem_geometry (m : ℕ) (hm : 0<m) (p : Fin 2) (x : E2)
    (hu : |x 1|=1)
    (hs : x 0∈Icc (DoubleTwistSeifertOuterPlanarCarrier.firstCut m hm) (firstClock m hm))
    (hout : firstRadius m hm≤|physicalY m x|) :
    finalBand m hm p x∈positiveGeometricBoundarySet m hm :=by
  let a:=DoubleTwistSeifertOuterPlanarCarrier.firstCapIndex p
  have hd:=firstOutwardPhase_data m hm (x 0) hs
  have hRa : endRadius m hm a=firstRadius m hm:=
    DoubleTwistSeifertOuterPlanarCarrier.firstCapIndex_radius m hm p
  have hroot : endRoot m hm a=zeroHalf m hm:=by
    dsimp only [a]
    rw [endRoot_eq_vector]
    fin_cases p <;>simp [DoubleTwistSeifertOuterPlanarCarrier.firstCapIndex]
  have hbox : endBox m hm a=p:=firstCapIndex_endBox m hm p
  have hY : |physicalY m x|=cosineCoordinate m (x 0):=by
    simp only [physicalY,abs_mul,hu,one_mul,abs_of_nonneg hd.1]
  have houta : endRadius m hm a≤|physicalY m x|:=by simpa only [hRa] using hout
  have hfull : |physicalY m x|≤3*endRadius m hm a/2:=by
    simpa only [hY,hRa] using hd.2.1
  have hsource:=freePoint_eq_endCoordinates_of_actualInverse m hm a x hu hd.1 houta
    (by rw [hroot];exact hd.2.2)
  have hzero : |(0:ℝ)|≤DoubleTwistSeifertPositivePortMotion.commonFoldWidth m hm:=by
    rw [abs_zero]
    exact (DoubleTwistSeifertPositivePortMotion.commonFoldWidth_spec m hm).1.le
  have hw : finalBand m hm p x=worldGraph m hm a (physicalY m x,0):=by
    calc
      finalBand m hm p x=finalBand m hm (endBox m hm a) (endCoordinates m hm a (physicalY m x,0)):=by
        rw [hbox]
        exact congrArg (finalBand m hm p) hsource
      _ =DoubleTwistSeifertNegativeBowl.portFoldAmbient m hm a (physicalY m x,0):=
        finalBand_full_signedCap m hm a (physicalY m x) 0 hfull hzero
      _ =worldGraph m hm a (physicalY m x,0):=by simp only [worldGraph,neg_zero]
  rw [hw]
  exact capOuterTail_mem_positiveGeometricBoundarySet m hm a (physicalY m x) hfull houta

/-- The last outward cell uses its own actual last inverse and the same full cap identity. -/
theorem lastFreeBoxPoint_cap_tail_mem_geometry (m : ℕ) (hm : 0<m) (p : Fin 2) (x : E2)
    (hu : |x 1|=1)
    (hs : x 0∈Icc (lastClock m hm) (DoubleTwistSeifertOuterPlanarCarrier.lastCut m hm))
    (hout : lastRadius m hm≤|physicalY m x|) :
    finalBand m hm p x∈positiveGeometricBoundarySet m hm :=by
  let a:=DoubleTwistSeifertOuterPlanarCarrier.lastCapIndex p
  have hd:=lastOutwardPhase_data m hm (x 0) hs
  have hRa : endRadius m hm a=lastRadius m hm:=
    DoubleTwistSeifertOuterPlanarCarrier.lastCapIndex_radius m hm p
  have hroot : endRoot m hm a=lastHalf m hm:=by
    dsimp only [a]
    rw [endRoot_eq_vector]
    fin_cases p <;>simp [DoubleTwistSeifertOuterPlanarCarrier.lastCapIndex]
  have hbox : endBox m hm a=p:=lastCapIndex_endBox m hm p
  have hY : |physicalY m x|=cosineCoordinate m (x 0):=by
    simp only [physicalY,abs_mul,hu,one_mul,abs_of_nonneg hd.1]
  have houta : endRadius m hm a≤|physicalY m x|:=by simpa only [hRa] using hout
  have hfull : |physicalY m x|≤3*endRadius m hm a/2:=by
    simpa only [hY,hRa] using hd.2.1
  have hsource:=freePoint_eq_endCoordinates_of_actualInverse m hm a x hu hd.1 houta
    (by rw [hroot];exact hd.2.2)
  have hzero : |(0:ℝ)|≤DoubleTwistSeifertPositivePortMotion.commonFoldWidth m hm:=by
    rw [abs_zero]
    exact (DoubleTwistSeifertPositivePortMotion.commonFoldWidth_spec m hm).1.le
  have hw : finalBand m hm p x=worldGraph m hm a (physicalY m x,0):=by
    calc
      finalBand m hm p x=finalBand m hm (endBox m hm a) (endCoordinates m hm a (physicalY m x,0)):=by
        rw [hbox]
        exact congrArg (finalBand m hm p) hsource
      _ =DoubleTwistSeifertNegativeBowl.portFoldAmbient m hm a (physicalY m x,0):=
        finalBand_full_signedCap m hm a (physicalY m x) 0 hfull hzero
      _ =worldGraph m hm a (physicalY m x,0):=by simp only [worldGraph,neg_zero]
  rw [hw]
  exact capOuterTail_mem_positiveGeometricBoundarySet m hm a (physicalY m x) hfull houta
/-- Exhaustive literal source split of every full free box edge: retained old,
retained band, first full cap tail, or last full cap tail. -/
theorem fullFreeBoxPoint_mem_geometry (m : ℕ) (hm : 0<m) (p : Fin 2) (x : E2)
    (hs : x 0∈Icc (-1) (width m-1)) (hu : |x 1|=1) :
    finalBand m hm p x∈positiveGeometricBoundarySet m hm :=by
  by_cases hr : x 0≤DoubleTwistSeifertOuterPlanarCarrier.firstCut m hm ∨
      DoubleTwistSeifertOuterPlanarCarrier.lastCut m hm≤x 0
  · obtain hp|hn:=eq_or_eq_neg_of_abs_eq hu
    · have he : ribbonEdge 0 (x 0)=x:=by
        ext j
        fin_cases j <;>simp [ribbonEdge,strandSign,hp]
      simpa only [he] using freeBoxPoint_old_remainder_mem_geometry m hm p 0 (x 0) hs hr
    · have he : ribbonEdge 1 (x 0)=x:=by
        ext j
        fin_cases j <;>simp [ribbonEdge,strandSign,hn]
      simpa only [he] using freeBoxPoint_old_remainder_mem_geometry m hm p 1 (x 0) hs hr
  · have hcuts : x 0∈Icc (DoubleTwistSeifertOuterPlanarCarrier.firstCut m hm)
        (DoubleTwistSeifertOuterPlanarCarrier.lastCut m hm):=
      ⟨(not_le.mp (not_or.mp hr).1).le,(not_le.mp (not_or.mp hr).2).le⟩
    by_cases hf : firstClock m hm≤x 0 ∨ |physicalY m x|≤firstRadius m hm
    · by_cases hl : x 0≤lastClock m hm ∨ |physicalY m x|≤lastRadius m hm
      · have hx : x∈trimmedBandSource m hm:=freeBoxPoint_mem_trimmed_of_endRadii m hm x
          ⟨hs,hu.le⟩ hu hcuts hf hl
        exact freeBandPoint_mem_positiveGeometricBoundarySet m hm p x hx hu
      · exact lastFreeBoxPoint_cap_tail_mem_geometry m hm p x hu
          ⟨(not_le.mp (not_or.mp hl).1).le,hcuts.2⟩
          (not_le.mp (not_or.mp hl).2).le
    · exact firstFreeBoxPoint_cap_tail_mem_geometry m hm p x hu
        ⟨hcuts.1,(not_le.mp (not_or.mp hf).1).le⟩
        (not_le.mp (not_or.mp hf).2).le

/-- Each full box clock has its literal physical box, side and phase coordinates. -/
theorem actualBoxClock_exists_pair_phase (m : ℕ) (b : Fin 4) (t : ℝ)
    (ht : t∈Icc (boxStart m b) (boxStart m b+width m)) :
    ∃(p i : Fin 2)(s : ℝ), s∈Icc (-1) (width m-1) ∧
      t=traversalClock m (physicalBoxTraversal p i) s :=by
  fin_cases b
  · refine ⟨0,0,t-1,?_,?_⟩
    · norm_num [boxStart] at ht
      constructor <;>linarith [ht.1,ht.2]
    · norm_num [physicalBoxTraversal,traversalClock]
  · refine ⟨1,0,3*width m+9-t,?_,?_⟩
    · norm_num [boxStart] at ht
      constructor <;>linarith [ht.1,ht.2]
    · norm_num [physicalBoxTraversal,traversalClock]
  · refine ⟨0,1,4*width m+13-t,?_,?_⟩
    · norm_num [boxStart] at ht
      constructor <;>linarith [ht.1,ht.2]
    · norm_num [physicalBoxTraversal,traversalClock]
  · refine ⟨1,1,t-(5*width m+25),?_,?_⟩
    · norm_num [boxStart] at ht
      constructor <;>linarith [ht.1,ht.2]
    · norm_num [physicalBoxTraversal,traversalClock]

/-- EVERY original Circle point lies on the actual geometric boundary. This uses
the entire fundamental clock and full boxes, collars, cap tails and genuine gaps. -/
theorem finalBoundary_mem_positiveGeometricBoundarySet (m : ℕ) (hm : 0<m) (z : Circle) :
    finalBoundary m hm z∈positiveGeometricBoundarySet m hm :=by
  obtain ⟨t,ht,he,hcover⟩:=originalCircle_clock_source_cover m hm z
  rw [←he]
  rcases hcover with ⟨b,hb⟩|⟨hselected,_⟩
  · obtain ⟨p,i,s,hs,htt⟩:=actualBoxClock_exists_pair_phase m b t hb
    rw [htt,finalBoundary_box_clock m hm p i s hs]
    exact fullFreeBoxPoint_mem_geometry m hm p (ribbonEdge i s)
      (by simpa [ribbonEdge] using hs)
      (by fin_cases i <;>norm_num [ribbonEdge,strandSign])
  · rw [selectedOldClock_finalBoundary m hm t hselected]
    exact oldClockFlatPoint_mem_positiveGeometricBoundarySet m hm t hselected

theorem finalBoundary_range_eq_positiveGeometricBoundarySet (m : ℕ) (hm : 0<m) :
    range (finalBoundary m hm)=positiveGeometricBoundarySet m hm :=by
  apply Set.Subset.antisymm
  · rintro w ⟨z,rfl⟩
    exact finalBoundary_mem_positiveGeometricBoundarySet m hm z
  · exact positiveGeometricBoundarySet_subset_finalBoundary_range m hm

theorem finalBoundary_mem_world (m : ℕ) (hm : 0<m) (z : Circle) :
    finalBoundary m hm z∈positiveCarrierSet m hm :=
  positiveGeometricBoundarySet_subset_world m hm (finalBoundary_mem_positiveGeometricBoundarySet m hm z)

/-- The SAME original Circle labels now valued in the literal positive carrier. -/
def positiveBoundaryCircle (m : ℕ) (hm : 0<m) (z : Circle) : PositiveCarrier m hm:=
  ⟨finalBoundary m hm z,finalBoundary_mem_world m hm z⟩

theorem positiveBoundaryCircle_continuous (m : ℕ) (hm : 0<m) :
    Continuous (positiveBoundaryCircle m hm) :=
  (finalBoundary_continuous m hm).subtype_mk (finalBoundary_mem_world m hm)

theorem positiveBoundaryCircle_injective (m : ℕ) (hm : 0<m) :
    Injective (positiveBoundaryCircle m hm) :=by
  intro x y he
  exact finalBoundary_injective m hm (congrArg Subtype.val he)

/-- Whole intrinsic boundary equality with the original Circle, in the SAME native carrier. -/
theorem positiveBoundaryCircle_range (m : ℕ) (hm : 0<m) :
    letI:=positiveChartedSpace m hm
    range (positiveBoundaryCircle m hm)=(𝓡∂ 2).boundary (PositiveCarrier m hm) :=by
  let _ :=positiveChartedSpace m hm
  ext w
  constructor
  · rintro ⟨z,rfl⟩
    exact (positiveCarrier_intrinsic_boundary_iff_geometry m hm _).mpr
      (finalBoundary_mem_positiveGeometricBoundarySet m hm z)
  · intro hw
    have hg:=(positiveCarrier_intrinsic_boundary_iff_geometry m hm w).mp hw
    obtain ⟨z,hz⟩:=positiveGeometricBoundarySet_subset_finalBoundary_range m hm hg
    exact ⟨z,Subtype.ext hz⟩

theorem positiveCarrier_intrinsic_boundary_image_eq_finalBoundary_range (m : ℕ) (hm : 0<m) :
    letI:=positiveChartedSpace m hm
    Subtype.val ''(𝓡∂ 2).boundary (PositiveCarrier m hm)=range (finalBoundary m hm) :=by
  let _ :=positiveChartedSpace m hm
  rw [←positiveBoundaryCircle_range]
  exact (Set.range_comp Subtype.val (positiveBoundaryCircle m hm)).symm
/-- Actual ambient regularity of the SAME original whole Circle. -/
theorem finalBoundary_contMDiff (m : ℕ) (hm : 0<m) :
    ContMDiff (𝓡 1) 𝓘(ℝ,Space) ∞ (finalBoundary m hm) :=
  (finalBoundary_isSmoothEmbedding m hm).isImmersion.contMDiff

/-- Native smoothness is lifted along the already proved literal scalar-complement
inclusion. This produces regularity only; native strong boundary clocks are separate. -/
theorem positiveBoundaryCircle_contMDiff (m : ℕ) (hm : 0<m) :
    letI:=positiveChartedSpace m hm
    letI:=positive_isManifold m hm
    ContMDiff (𝓡 1) (𝓡∂ 2) ∞ (positiveBoundaryCircle m hm) :=by
  let _ :=positiveChartedSpace m hm
  let _ : IsManifold (𝓡∂ 2) ∞ (PositiveCarrier m hm):=positive_isManifold m hm
  apply (ContMDiff.iff_comp_isImmersionOfComplement
    (positiveInclusion_isImmersionOfComplement m hm)).mpr
  exact ⟨positiveBoundaryCircle_continuous m hm,finalBoundary_contMDiff m hm⟩

/-- Genuine smooth boundary parametrization on the SAME original Circle and carrier. -/
def positiveBoundaryCircleMap (m : ℕ) (hm : 0<m) :
    letI:=positiveChartedSpace m hm
    letI:=positive_isManifold m hm
    C^∞⟮𝓡 1,Circle;𝓡∂ 2,PositiveCarrier m hm⟯ :=by
  let _ :=positiveChartedSpace m hm
  let _ : IsManifold (𝓡∂ 2) ∞ (PositiveCarrier m hm):=positive_isManifold m hm
  exact ⟨positiveBoundaryCircle m hm,positiveBoundaryCircle_contMDiff m hm⟩

theorem positiveBoundaryCircleMap_range (m : ℕ) (hm : 0<m) :
    letI:=positiveChartedSpace m hm
    letI:=positive_isManifold m hm
    range (positiveBoundaryCircleMap m hm)=(𝓡∂ 2).boundary (PositiveCarrier m hm) :=by
  let _ :=positiveChartedSpace m hm
  let _ : IsManifold (𝓡∂ 2) ∞ (PositiveCarrier m hm):=positive_isManifold m hm
  exact positiveBoundaryCircle_range m hm
/-- Literal cap bump grows as the absolute physical ordinate decreases. -/
theorem capBump_le_of_abs_le (R y z : ℝ) (hyz : |y|≤|z|) :
    capBump R z≤capBump R y :=by
  have hsq : y^2≤z^2:=by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg y) (abs_nonneg z)).mpr hyz
  apply Real.smoothTransition.monotone
  rw [div_pow,div_pow]
  exact sub_le_sub_left (div_le_div_of_nonneg_right hsq (sq_nonneg R)) 1

/-- A retained physical cap gate remains retained when its nonnegative cosine
is reduced while u stays fixed. This is the numerical source inequality needed
by actual phase paths, and follows from the real cap bump and squared gap. -/
theorem capGate_reduce_positive_cosine (R a u c d : ℝ) (ha : 0<a)
    (hu : |u|≤1) (hd : 0≤d) (hdc : d≤c)
    (hy : |u*c|≤R) (hgate : c≤capGap R a (u*c)) :
    |u*d|≤R ∧ d≤capGap R a (u*d) :=by
  have hc : 0≤c:=hd.trans hdc
  have hAbs : |u*d|≤|u*c|:=by
    rw [abs_mul,abs_mul,abs_of_nonneg hd,abs_of_nonneg hc]
    exact mul_le_mul_of_nonneg_left hdc (abs_nonneg u)
  have hB:=capBump_le_of_abs_le R (u*d) (u*c) hAbs
  have hBmul : a^2*capBump R (u*c)≤a^2*capBump R (u*d):=
    mul_le_mul_of_nonneg_left hB (sq_nonneg a)
  have hcdSq : d^2≤c^2:=(sq_le_sq₀ hd hc).mpr hdc
  have huBounds:=abs_le.mp hu
  have huProd : 0≤(1-u)*(u+1):=mul_nonneg (by linarith [huBounds.2]) (by linarith [huBounds.1])
  have huSq : 0≤1-u^2:=by nlinarith
  have hdecrease : d^2*(1-u^2)≤c^2*(1-u^2):=
    mul_le_mul_of_nonneg_right hcdSq huSq
  have hOld : c^2≤capGap R a (u*c)^2:=
    (sq_le_sq₀ hc (capGap_pos R a ha (u*c)).le).mpr hgate
  rw [capGap_sq R a ha (u*c)] at hOld
  have hNew : d^2≤capGap R a (u*d)^2:=by
    rw [capGap_sq R a ha (u*d)]
    dsimp only [capRadicand] at hOld ⊢
    nlinarith [hdecrease,hBmul]
  exact ⟨hAbs.trans hy,(sq_le_sq₀ hd (capGap_pos R a ha (u*d)).le).mp hNew⟩
/-- Literal phase/u coordinates for the actual source paths. -/
def phasePoint (s u : ℝ) : E2:=WithLp.toLp 2 ![s,u]

@[simp] theorem phasePoint_source (x : E2) : phasePoint (x 0) (x 1)=x :=by
  ext j
  fin_cases j <;>rfl

theorem firstClock_le_lastClock (m : ℕ) (hm : 0<m) : firstClock m hm≤lastClock m hm :=by
  rw [firstClock_eq,lastClock_eq]
  have hmR : (1:ℝ)≤m:=by exact_mod_cast hm
  linarith

/-- Every full central source rectangle lies in the literal trimmed source. -/
theorem phasePoint_central_mem_trimmed (m : ℕ) (hm : 0<m) (s u : ℝ)
    (hs : s∈Icc (firstClock m hm) (lastClock m hm)) (hu : |u|≤1) :
    phasePoint s u∈trimmedBandSource m hm :=by
  have hfirst:=coarseLower_lt_first m hm
  have hlast:=last_lt_coarseUpper m hm
  have hL:=coarseLower_quarter m hm
  have hU:=coarseUpper_quarter m hm
  refine ⟨⟨⟨?_,?_⟩,Or.inl hs.1⟩,Or.inl hs.2⟩
  · change (s∈Icc (-1) (width m-1)) ∧ |u|≤1
    refine ⟨⟨by linarith [hs.1],?_⟩,hu⟩
    dsimp only [width]
    linarith [hs.2]
  · change coarseLower m hm≤s ∧ s≤coarseUpper m hm
    constructor <;>linarith [hs.1,hs.2]

/-- Actual retained source points move toward the first root without losing either end gate. -/
theorem phasePoint_first_move_mem_trimmed (m : ℕ) (hm : 0<m) (x : E2)
    (hx : x∈trimmedBandSource m hm) (s : ℝ)
    (hs : s∈Icc (x 0) (firstClock m hm)) :
    phasePoint s (x 1)∈trimmedBandSource m hm :=by
  have hbox:=trimmedBandSource_subset_boxBand m hm hx
  have hcuts : DoubleTwistSeifertOuterPlanarCarrier.firstCut m hm≤x 0:=by
    rw [←coarseLower_eq_outerFirstCut]
    exact hx.1.1.2.1
  have hf:=DoubleTwistSeifertOuterPlanarCarrier.firstCut_bounds m hm
  have hhalf:=firstClock_eq m hm
  have hlast:=last_lt_coarseUpper m hm
  have hclocks:=firstClock_le_lastClock m hm
  have hold : x 0∈Icc (0:ℝ) 1:=by
    constructor <;>linarith [hcuts,hf.1,hs.1,hs.2]
  have hnew : s∈Icc (0:ℝ) 1:=by
    constructor <;>linarith [hcuts,hf.1,hs.1,hs.2]
  have hd:=firstOutwardPhase_data m hm s ⟨hcuts.trans hs.1,hs.2⟩
  have hanti : cosineCoordinate m s≤cosineCoordinate m (x 0):=by
    rw [DoubleTwistSeifertOuterPlanarCarrier.cosine_firstCell m hm s hnew,
      DoubleTwistSeifertOuterPlanarCarrier.cosine_firstCell m hm (x 0) hold]
    exact DoubleTwistSeifertOuterPlanarCarrier.halfCos_strictAntiOn.antitoneOn hold hnew hs.1
  refine ⟨⟨⟨?_,?_⟩,?_⟩,Or.inl (hs.2.trans hclocks)⟩
  · change (s∈Icc (-1) (width m-1)) ∧ |x 1|≤1
    refine ⟨⟨hbox.1.1.trans hs.1,?_⟩,hbox.2⟩
    have hmR : (1:ℝ)≤m:=by exact_mod_cast hm
    dsimp only [width]
    linarith [hs.2]
  · change coarseLower m hm≤s ∧ s≤coarseUpper m hm
    exact ⟨hx.1.1.2.1.trans hs.1,hs.2.trans (hclocks.trans hlast.le)⟩
  · rcases hx.1.2 with hclock|hgate
    · exact Or.inl (hclock.trans hs.1)
    · apply Or.inr
      change |x 1*cosineCoordinate m s|≤firstRadius m hm ∧
        cosineCoordinate m s≤capGap (firstRadius m hm) (firstRadius m hm/2) (x 1*cosineCoordinate m s)
      exact capGate_reduce_positive_cosine _ _ (x 1) (cosineCoordinate m (x 0))
        (cosineCoordinate m s) (by linarith [firstRadius_pos m hm]) hbox.2 hd.1 hanti hgate.1 hgate.2

/-- The other outward cell moves toward the last root by its own literal cosine monotonicity. -/
theorem phasePoint_last_move_mem_trimmed (m : ℕ) (hm : 0<m) (x : E2)
    (hx : x∈trimmedBandSource m hm) (s : ℝ)
    (hs : s∈Icc (lastClock m hm) (x 0)) :
    phasePoint s (x 1)∈trimmedBandSource m hm :=by
  have hbox:=trimmedBandSource_subset_boxBand m hm hx
  have hcuts : x 0≤DoubleTwistSeifertOuterPlanarCarrier.lastCut m hm:=by
    rw [←coarseUpper_eq_outerLastCut]
    exact hx.1.1.2.2
  have hf:=DoubleTwistSeifertOuterPlanarCarrier.lastCut_bounds m hm
  have hhalf:=lastClock_eq m hm
  have hfirst:=coarseLower_lt_first m hm
  have hclocks:=firstClock_le_lastClock m hm
  have hold : x 0∈Icc (2*(m:ℝ)-1) (2*(m:ℝ)):=by
    constructor <;>linarith [hcuts,hf.2,hs.1,hs.2]
  have hnew : s∈Icc (2*(m:ℝ)-1) (2*(m:ℝ)):=by
    constructor <;>linarith [hcuts,hf.2,hs.1,hs.2]
  have holdq : 2*(m:ℝ)-x 0∈Icc (0:ℝ) 1:=by
    constructor <;>linarith [hold.1,hold.2]
  have hnewq : 2*(m:ℝ)-s∈Icc (0:ℝ) 1:=by
    constructor <;>linarith [hnew.1,hnew.2]
  have hd:=lastOutwardPhase_data m hm s ⟨hs.1,hs.2.trans hcuts⟩
  have hanti : cosineCoordinate m s≤cosineCoordinate m (x 0):=by
    rw [DoubleTwistSeifertOuterPlanarCarrier.cosine_lastCell m hm s hnew,
      DoubleTwistSeifertOuterPlanarCarrier.cosine_lastCell m hm (x 0) hold]
    exact DoubleTwistSeifertOuterPlanarCarrier.halfCos_strictAntiOn.antitoneOn holdq hnewq
      (by linarith [hs.2])
  refine ⟨⟨⟨?_,?_⟩,Or.inl (hclocks.trans hs.1)⟩,?_⟩
  · change (s∈Icc (-1) (width m-1)) ∧ |x 1|≤1
    refine ⟨⟨?_,hs.2.trans hbox.1.2⟩,hbox.2⟩
    have hmR : (1:ℝ)≤m:=by exact_mod_cast hm
    linarith [hs.1]
  · change coarseLower m hm≤s ∧ s≤coarseUpper m hm
    exact ⟨hfirst.le.trans (hclocks.trans hs.1),hs.2.trans hx.1.1.2.2⟩
  · rcases hx.2 with hclock|hgate
    · exact Or.inl (hs.2.trans hclock)
    · apply Or.inr
      change |x 1*cosineCoordinate m s|≤lastRadius m hm ∧
        cosineCoordinate m s≤capGap (lastRadius m hm) (lastRadius m hm/2) (x 1*cosineCoordinate m s)
      exact capGate_reduce_positive_cosine _ _ (x 1) (cosineCoordinate m (x 0))
        (cosineCoordinate m s) (by linarith [lastRadius_pos m hm]) hbox.2 hd.1 hanti hgate.1 hgate.2
/-- Continuity of the actual two source coordinates used in the paths. -/
theorem phasePoint_continuous (s u : ℝ→ℝ) (hs : Continuous s) (hu : Continuous u) :
    Continuous (fun t=>phasePoint (s t) (u t)) :=by
  unfold phasePoint
  apply (PiLp.continuous_toLp (p:=2) (fun _ : Fin 2=>ℝ)).comp
  apply continuous_pi
  intro j
  fin_cases j
  · change Continuous s
    exact hs
  · change Continuous u
    exact hu

theorem firstPhase_joinedIn (m : ℕ) (hm : 0<m) (x : E2)
    (hx : x∈trimmedBandSource m hm) (hs : x 0≤firstClock m hm) :
    JoinedIn (trimmedBandSource m hm) x (phasePoint (firstClock m hm) (x 1)) :=by
  apply JoinedIn.ofLine (f:=fun t:ℝ=>phasePoint ((1-t)*x 0+t*firstClock m hm) (x 1))
    ((phasePoint_continuous _ _ (by fun_prop) continuous_const).continuousOn)
  · simp
  · simp
  · rintro y ⟨t,ht,rfl⟩
    apply phasePoint_first_move_mem_trimmed m hm x hx
    have hL:=mul_nonneg ht.1 (sub_nonneg.mpr hs)
    have hU:=mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hs)
    constructor <;>nlinarith

theorem lastPhase_joinedIn (m : ℕ) (hm : 0<m) (x : E2)
    (hx : x∈trimmedBandSource m hm) (hs : lastClock m hm≤x 0) :
    JoinedIn (trimmedBandSource m hm) x (phasePoint (lastClock m hm) (x 1)) :=by
  apply JoinedIn.ofLine (f:=fun t:ℝ=>phasePoint ((1-t)*x 0+t*lastClock m hm) (x 1))
    ((phasePoint_continuous _ _ (by fun_prop) continuous_const).continuousOn)
  · simp
  · simp
  · rintro y ⟨t,ht,rfl⟩
    apply phasePoint_last_move_mem_trimmed m hm x hx
    have hL:=mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hs)
    have hU:=mul_nonneg ht.1 (sub_nonneg.mpr hs)
    constructor <;>nlinarith

/-- Same central point for every actual trimmed source path. -/
def bandSourceCenter (m : ℕ) : E2:=phasePoint (m:ℝ) 0

theorem bandSourceCenter_clock (m : ℕ) (hm : 0<m) :
    (m:ℝ)∈Icc (firstClock m hm) (lastClock m hm) :=by
  rw [firstClock_eq,lastClock_eq]
  have hmR : (1:ℝ)≤m:=by exact_mod_cast hm
  constructor <;>linarith

theorem bandSourceCenter_mem (m : ℕ) (hm : 0<m) :
    bandSourceCenter m∈trimmedBandSource m hm :=
  phasePoint_central_mem_trimmed m hm _ _ (bandSourceCenter_clock m hm) (by norm_num)

/-- A literal central straight path changes both phase and u within the actual source. -/
theorem centralSource_joinedIn_center (m : ℕ) (hm : 0<m) (x : E2)
    (hs : x 0∈Icc (firstClock m hm) (lastClock m hm)) (hu : |x 1|≤1) :
    JoinedIn (trimmedBandSource m hm) x (bandSourceCenter m) :=by
  apply JoinedIn.ofLine (f:=fun t:ℝ=>phasePoint ((1-t)*x 0+t*(m:ℝ)) ((1-t)*x 1))
    ((phasePoint_continuous _ _ (by fun_prop) (by fun_prop)).continuousOn)
  · simp
  · simp [bandSourceCenter]
  · rintro y ⟨t,ht,rfl⟩
    apply phasePoint_central_mem_trimmed m hm
    · have hmid:=bandSourceCenter_clock m hm
      have hL1:=mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hs.1)
      have hL2:=mul_nonneg ht.1 (sub_nonneg.mpr hmid.1)
      have hU1:=mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hs.2)
      have hU2:=mul_nonneg ht.1 (sub_nonneg.mpr hmid.2)
      constructor <;>nlinarith
    · rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr ht.2)]
      calc (1-t)*|x 1|≤(1-t)*1:=mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr ht.2)
           _ ≤1:=by linarith [ht.1]

/-- Every actual source point joins the same center through its own literal outward/central cells. -/
theorem trimmedBandSource_joinedIn_center (m : ℕ) (hm : 0<m) (x : E2)
    (hx : x∈trimmedBandSource m hm) :
    JoinedIn (trimmedBandSource m hm) x (bandSourceCenter m) :=by
  have hbox:=trimmedBandSource_subset_boxBand m hm hx
  have hclocks:=firstClock_le_lastClock m hm
  by_cases hfirst : x 0≤firstClock m hm
  · exact (firstPhase_joinedIn m hm x hx hfirst).trans
      (centralSource_joinedIn_center m hm (phasePoint (firstClock m hm) (x 1))
        ⟨le_rfl,hclocks⟩ hbox.2)
  by_cases hlast : lastClock m hm≤x 0
  · exact (lastPhase_joinedIn m hm x hx hlast).trans
      (centralSource_joinedIn_center m hm (phasePoint (lastClock m hm) (x 1))
        ⟨hclocks,le_rfl⟩ hbox.2)
  exact centralSource_joinedIn_center m hm x
    ⟨(lt_of_not_ge hfirst).le,(lt_of_not_ge hlast).le⟩ hbox.2

theorem trimmedBandSource_isPathConnected (m : ℕ) (hm : 0<m) :
    IsPathConnected (trimmedBandSource m hm) :=by
  apply isPathConnected_iff.mpr
  refine ⟨⟨bandSourceCenter m,bandSourceCenter_mem m hm⟩,?_⟩
  intro x hx y hy
  exact (trimmedBandSource_joinedIn_center m hm x hx).trans
    (trimmedBandSource_joinedIn_center m hm y hy).symm

theorem trimmedBandSource_pathConnectedSpace (m : ℕ) (hm : 0<m) :
    PathConnectedSpace ↥(trimmedBandSource m hm) :=
  isPathConnected_iff_pathConnectedSpace.mp (trimmedBandSource_isPathConnected m hm)
/-- Pathconnectedness of the SAME literal Bowl, transported from its actual contraction. -/
theorem negativeBowlSet_isPathConnected (m : ℕ) (hm : 0<m) :
    IsPathConnected (DoubleTwistSeifertNegativeBowl.negativeBowlSet m hm) :=by
  let _ :=DoubleTwistSeifertNegativeBowl.bowl_contractibleSpace m hm
  have h:= (isPathConnected_univ : IsPathConnected
    (univ : Set (DoubleTwistSeifertNegativeBowl.Bowl m hm))).image continuous_subtype_val
  simpa only [image_univ,Subtype.range_val_subtype,ofPred_mem_eq] using h

theorem bandImage_isPathConnected (m : ℕ) (hm : 0<m) (p : Fin 2) :
    IsPathConnected (bandImage m hm p) :=
  (trimmedBandSource_isPathConnected m hm).image (finalBand_contDiff m hm p).continuous

/-- Each actual band meets the actual Bowl at its own proved retained closed axis point. -/
theorem negativeBowlSet_inter_bandImage_nonempty (m : ℕ) (hm : 0<m) (p : Fin 2) :
    (DoubleTwistSeifertNegativeBowl.negativeBowlSet m hm ∩ bandImage m hm p).Nonempty :=by
  let a:=DoubleTwistSeifertOuterPlanarCarrier.firstCapIndex p
  have hbox : endBox m hm a=p:=firstCapIndex_endBox m hm p
  have hz : |(0:ℝ)|≤endRadius m hm a:=by
    rw [abs_zero]
    exact (endRadius_pos m hm a).le
  refine ⟨DoubleTwistSeifertGlobalPortSources.portGraph m hm a 0,
    portGraph_mem_bowl m hm a 0 hz,?_⟩
  refine ⟨endCoordinates m hm a (0,0),axisSource_mem_trimmedBandSource m hm a 0 hz,?_⟩
  rw [←hbox]
  exact finalBand_full_axis m hm a 0 hz

/-- Entire literal Bowl/two-band world is pathconnected, using actual attachment intersections. -/
theorem positiveCarrierSet_isPathConnected (m : ℕ) (hm : 0<m) :
    IsPathConnected (positiveCarrierSet m hm) :=by
  have hB:=negativeBowlSet_isPathConnected m hm
  have h0:=hB.union (bandImage_isPathConnected m hm 0)
    (negativeBowlSet_inter_bandImage_nonempty m hm 0)
  have hI : ((DoubleTwistSeifertNegativeBowl.negativeBowlSet m hm ∪bandImage m hm 0) ∩
      bandImage m hm 1).Nonempty:=by
    obtain ⟨w,hb,h1⟩:=negativeBowlSet_inter_bandImage_nonempty m hm 1
    exact ⟨w,Or.inl hb,h1⟩
  have hworld:=h0.union (bandImage_isPathConnected m hm 1) hI
  have he : positiveCarrierSet m hm=
      (DoubleTwistSeifertNegativeBowl.negativeBowlSet m hm ∪bandImage m hm 0) ∪bandImage m hm 1:=by
    ext w
    change (w∈DoubleTwistSeifertNegativeBowl.negativeBowlSet m hm ∨
      w∈⋃p : Fin 2,bandImage m hm p) ↔
      (w∈DoubleTwistSeifertNegativeBowl.negativeBowlSet m hm ∨w∈bandImage m hm 0) ∨w∈bandImage m hm 1
    constructor
    · rintro (hb|hp)
      · exact Or.inl (Or.inl hb)
      · obtain ⟨p,hp⟩:=Set.mem_iUnion.mp hp
        fin_cases p
        · exact Or.inl (Or.inr hp)
        · exact Or.inr hp
    · rintro ((hb|h0)|h1)
      · exact Or.inl hb
      · exact Or.inr (Set.mem_iUnion.mpr ⟨0,h0⟩)
      · exact Or.inr (Set.mem_iUnion.mpr ⟨1,h1⟩)
  rw [he]
  exact hworld

theorem positiveCarrier_pathConnectedSpace (m : ℕ) (hm : 0<m) :
    PathConnectedSpace (PositiveCarrier m hm) :=
  isPathConnected_iff_pathConnectedSpace.mp (positiveCarrierSet_isPathConnected m hm)
/-- Raw Pi3 uses the Euclidean dot product for normal calibration. -/
theorem dot3_self_pos_of_ne_zero (v : Space) (hv : v≠0) : 0<dot3 v v :=by
  have hn : 0≤dot3 v v:=Finset.sum_nonneg (fun i _=>mul_self_nonneg (v i))
  have hne : dot3 v v≠0:=by
    intro hzero
    exact hv (dotProduct_self_eq_zero.mp hzero)
  exact lt_of_le_of_ne hn hne.symm

theorem dot3_smul_self (r : ℝ) (v : Space) : dot3 (r•v) (r•v)=r^2*dot3 v v :=by
  change (∑i : Fin 3,(r*v i)*(r*v i))=r^2*∑i : Fin 3,v i*v i
  calc (∑i : Fin 3,(r*v i)*(r*v i))=(∑i : Fin 3,r^2*(v i*v i)):=by
         apply Finset.sum_congr rfl
         intro i _
         ring
       _ =r^2*∑i : Fin 3,v i*v i:=(Finset.mul_sum _ _ _).symm

theorem dot3_smul_left (r : ℝ) (v w : Space) : dot3 (r•v) w=r*dot3 v w :=by
  change (∑i : Fin 3,(r*v i)*w i)=r*∑i : Fin 3,v i*w i
  simp only [mul_assoc,Finset.mul_sum]

/-- The actual normalizer satisfies the receiving Euclidean-unit contract. -/
theorem normalized3_dot_self (v : Space) (hv : v≠0) :
    dot3 (normalized3 v) (normalized3 v)=1 :=by
  have hd:=dot3_self_pos_of_ne_zero v hv
  have hs : Real.sqrt (dot3 v v)≠0:=(Real.sqrt_pos.mpr hd).ne'
  rw [normalized3,dot3_smul_self]
  calc (Real.sqrt (dot3 v v))⁻¹^2*dot3 v v=
        (Real.sqrt (dot3 v v))⁻¹^2*(Real.sqrt (dot3 v v))^2:=by rw [Real.sq_sqrt hd.le]
       _ =1:=by field_simp

theorem normalized3_dot_zero (v w : Space) (hvw : dot3 v w=0) :
    dot3 (normalized3 v) w=0 :=by
  rw [normalized3,dot3_smul_left,hvw,mul_zero]

/-- The actual oriented Bowl normal piece, with Euclidean unit calibration. -/
def bowlUnitNormal (m : ℕ) (hm : 0<m) (w : DoubleTwistSeifertNegativeBowl.Bowl m hm) : Space:=
  normalized3 (DoubleTwistSeifertNegativeBowl.bowlOrientedNormalAmbient m hm (w : Space))

theorem bowlUnitNormal_unit (m : ℕ) (hm : 0<m) (w : DoubleTwistSeifertNegativeBowl.Bowl m hm) :
    dot3 (bowlUnitNormal m hm w) (bowlUnitNormal m hm w)=1 :=
  normalized3_dot_self _ (DoubleTwistSeifertNegativeBowl.bowlOrientedNormalAmbient_ne_zero m hm w)

/-- The genuine strong embedding supplies injectivity of the actual ordinary derivative. -/
theorem finalBand_fderiv_injective (m : ℕ) (hm : 0<m) (p : Fin 2) (x : E2) :
    Injective (fderiv ℝ (finalBand m hm p) x) :=by
  have hi:=(finalBand_isSmoothEmbedding m hm p).isImmersion.mfderiv_injective (by simp) x
  intro v w hvw
  have he : mfderiv 𝓘(ℝ,E2) 𝓘(ℝ,Space) (finalBand m hm p) x
      ((NormedSpace.fromTangentSpace (𝕜:=ℝ) x).symm v)=
      mfderiv 𝓘(ℝ,E2) 𝓘(ℝ,Space) (finalBand m hm p) x
      ((NormedSpace.fromTangentSpace (𝕜:=ℝ) x).symm w):=by
    rw [mfderiv_eq_fderiv]
    simpa only [ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply] using
      congrArg (NormedSpace.fromTangentSpace (𝕜:=ℝ) (finalBand m hm p x)).symm hvw
  exact (NormedSpace.fromTangentSpace (𝕜:=ℝ) x).symm.injective (hi he)

/-- Cross product of the two actual band coordinate derivatives. -/
def bandTangentCross (m : ℕ) (hm : 0<m) (p : Fin 2) (x : E2) : Space:=
  cross3 ((fderiv ℝ (finalBand m hm p) x) (EuclideanSpace.basisFun (Fin 2) ℝ 0))
    ((fderiv ℝ (finalBand m hm p) x) (EuclideanSpace.basisFun (Fin 2) ℝ 1))

def bandOrientedNormal (m : ℕ) (hm : 0<m) (p : Fin 2) (x : E2) : Space:=
  bandOrientationSign p •bandTangentCross m hm p x

def bandUnitNormal (m : ℕ) (hm : 0<m) (p : Fin 2) (x : E2) : Space:=
  normalized3 (bandOrientedNormal m hm p x)

theorem bandOrientationSign_ne_zero (p : Fin 2) : bandOrientationSign p≠0 :=by
  fin_cases p <;> norm_num [bandOrientationSign,strandSign]

theorem bandTangentCross_ne_zero (m : ℕ) (hm : 0<m) (p : Fin 2) (x : E2) :
    bandTangentCross m hm p x≠0 :=by
  have hl:=(EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.linearIndependent.map'
    (fderiv ℝ (finalBand m hm p) x).toLinearMap
    (LinearMap.ker_eq_bot.mpr (finalBand_fderiv_injective m hm p x))
  have he : ((fderiv ℝ (finalBand m hm p) x).toLinearMap ∘
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis)=
      ![(fderiv ℝ (finalBand m hm p) x) (EuclideanSpace.basisFun (Fin 2) ℝ 0),
        (fderiv ℝ (finalBand m hm p) x) (EuclideanSpace.basisFun (Fin 2) ℝ 1)]:=by
    ext i
    fin_cases i <;> rfl
  rw [he] at hl
  exact crossProduct_ne_zero_iff_linearIndependent.mpr hl

theorem bandOrientedNormal_ne_zero (m : ℕ) (hm : 0<m) (p : Fin 2) (x : E2) :
    bandOrientedNormal m hm p x≠0 :=by
  intro hzero
  rcases smul_eq_zero.mp hzero with hs|hN
  · exact bandOrientationSign_ne_zero p hs
  · exact bandTangentCross_ne_zero m hm p x hN

theorem bandUnitNormal_unit (m : ℕ) (hm : 0<m) (p : Fin 2) (x : E2) :
    dot3 (bandUnitNormal m hm p x) (bandUnitNormal m hm p x)=1 :=
  normalized3_dot_self _ (bandOrientedNormal_ne_zero m hm p x)

/-- Every actual band tangent is perpendicular to the actual unnormalized cross product. -/
theorem bandTangentCross_orthogonal (m : ℕ) (hm : 0<m) (p : Fin 2) (x v : E2) :
    dot3 (bandTangentCross m hm p x) ((fderiv ℝ (finalBand m hm p) x) v)=0 :=by
  let b:=EuclideanSpace.basisFun (Fin 2) ℝ
  have hv:=b.toBasis.sum_repr v
  change (∑i : Fin 2,v i •b i)=v at hv
  have hv' : v=v 0 •b 0+v 1 •b 1:=by
    simpa only [Fin.sum_univ_two] using hv.symm
  have h0 : dot3 (bandTangentCross m hm p x) ((fderiv ℝ (finalBand m hm p) x) (b 0))=0:=by
    change dotProduct (crossProduct _ _) _=0
    rw [dotProduct_comm]
    exact dot_self_cross _ _
  have h1 : dot3 (bandTangentCross m hm p x) ((fderiv ℝ (finalBand m hm p) x) (b 1))=0:=by
    change dotProduct (crossProduct _ _) _=0
    rw [dotProduct_comm]
    exact dot_cross_self _ _
  rw [hv',map_add,map_smul,map_smul]
  change dotProduct (bandTangentCross m hm p x) _=0
  rw [dotProduct_add,dotProduct_smul,dotProduct_smul]
  change v 0*dot3 (bandTangentCross m hm p x) ((fderiv ℝ (finalBand m hm p) x) (b 0))+
    v 1*dot3 (bandTangentCross m hm p x) ((fderiv ℝ (finalBand m hm p) x) (b 1))=0
  rw [h0,h1,mul_zero,mul_zero,add_zero]

theorem bandUnitNormal_orthogonal (m : ℕ) (hm : 0<m) (p : Fin 2) (x v : E2) :
    dot3 (bandUnitNormal m hm p x) ((fderiv ℝ (finalBand m hm p) x) v)=0 :=by
  apply normalized3_dot_zero
  rw [bandOrientedNormal,dot3_smul_left,bandTangentCross_orthogonal,mul_zero]

theorem bandTangentCross_continuous (m : ℕ) (hm : 0<m) (p : Fin 2) :
    Continuous (bandTangentCross m hm p) :=by
  have h0 : Continuous (fun x : E2=>(fderiv ℝ (finalBand m hm p) x)
      (EuclideanSpace.basisFun (Fin 2) ℝ 0)):=
    ((finalBand_contDiff m hm p).continuous_fderiv_apply (by simp)).comp
      (continuous_id.prodMk continuous_const)
  have h1 : Continuous (fun x : E2=>(fderiv ℝ (finalBand m hm p) x)
      (EuclideanSpace.basisFun (Fin 2) ℝ 1)):=
    ((finalBand_contDiff m hm p).continuous_fderiv_apply (by simp)).comp
      (continuous_id.prodMk continuous_const)
  unfold bandTangentCross cross3
  apply continuous_pi
  intro i
  fin_cases i <;> dsimp only [Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val,Matrix.empty_val'] <;> fun_prop

theorem bandOrientedNormal_continuous (m : ℕ) (hm : 0<m) (p : Fin 2) :
    Continuous (bandOrientedNormal m hm p) :=
  (continuous_const : Continuous (fun _ : E2=>bandOrientationSign p)).smul (bandTangentCross_continuous m hm p)

/-- Normalization is continuous wherever the actual normal is nonzero. -/
theorem normalized3_continuous {X : Type*} [TopologicalSpace X] (f : X→Space)
    (hf : Continuous f) (hn : ∀x,f x≠0) : Continuous (fun x=>normalized3 (f x)) :=by
  have hd : Continuous (fun x=>dot3 (f x) (f x)):=by
    unfold dot3
    apply continuous_finsetSum
    intro i _
    exact ((continuous_apply i).comp hf).mul ((continuous_apply i).comp hf)
  have hs:=Real.continuous_sqrt.comp hd
  exact (hs.inv₀ (fun x=>(Real.sqrt_pos.mpr (dot3_self_pos_of_ne_zero _ (hn x))).ne')).smul hf

theorem bandUnitNormal_continuous (m : ℕ) (hm : 0<m) (p : Fin 2) :
    Continuous (bandUnitNormal m hm p) :=
  normalized3_continuous _ (bandOrientedNormal_continuous m hm p)
    (bandOrientedNormal_ne_zero m hm p)

theorem bowlUnitNormal_continuous (m : ℕ) (hm : 0<m) : Continuous (bowlUnitNormal m hm) :=
  normalized3_continuous _
    ((DoubleTwistSeifertNegativeBowl.bowlOrientedNormalAmbient_smooth m hm).continuous.comp
      continuous_subtype_val)
    (DoubleTwistSeifertNegativeBowl.bowlOrientedNormalAmbient_ne_zero m hm)

/-- The actual E2 coordinate basis decomposes every vector. -/
theorem e2_basis_decomposition (v : E2) :
    v=v 0 •EuclideanSpace.basisFun (Fin 2) ℝ 0+
      v 1 •EuclideanSpace.basisFun (Fin 2) ℝ 1 :=by
  have hv:=(EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.sum_repr v
  change (∑i : Fin 2,v i •EuclideanSpace.basisFun (Fin 2) ℝ i)=v at hv
  simpa only [Fin.sum_univ_two] using hv.symm

/-- Cross products transform by the written coordinate determinant. -/
theorem cross3_linear_coordinate_change (L : E2→L[ℝ]Space) (v w : E2) :
    cross3 (L v) (L w)=(v 0*w 1-v 1*w 0) •
      cross3 (L (EuclideanSpace.basisFun (Fin 2) ℝ 0))
        (L (EuclideanSpace.basisFun (Fin 2) ℝ 1)) :=by
  conv_lhs => rw [e2_basis_decomposition v,e2_basis_decomposition w,map_add,map_smul,
    map_smul,map_add,map_smul,map_smul]
  ext i
  fin_cases i <;> norm_num [cross3,Pi.add_apply,Pi.smul_apply,smul_eq_mul] <;> ring

theorem fderiv_pair_coordinate_y (F : Pair→E2) (q : Pair) (i : Fin 2)
    (hF : DifferentiableAt ℝ F q) :
    (fderiv ℝ F q (1,0)) i=deriv (fun y=>F (y,q.2) i) q.1 :=by
  have h:=hF.hasFDerivAt.comp_hasDerivAt q.1
    ((hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2))
  have hp:=(PiLp.proj 2 (fun _ : Fin 2=>ℝ) i : E2→L[ℝ]ℝ).hasFDerivAt.comp_hasDerivAt q.1 h
  exact hp.deriv.symm

theorem fderiv_pair_coordinate_r (F : Pair→E2) (q : Pair) (i : Fin 2)
    (hF : DifferentiableAt ℝ F q) :
    (fderiv ℝ F q (0,1)) i=deriv (fun r=>F (q.1,r) i) q.2 :=by
  have h:=hF.hasFDerivAt.comp_hasDerivAt q.2
    ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2))
  have hp:=(PiLp.proj 2 (fun _ : Fin 2=>ℝ) i : E2→L[ℝ]ℝ).hasFDerivAt.comp_hasDerivAt q.2 h
  exact hp.deriv.symm

/-- Every full retained closed axis is strictly within the genuine open end chart. -/
theorem axisPoint_mem_closedEndRectangle (m : ℕ) (hm : 0<m) (a : Fin 4) (y : ℝ)
    (hy : |y|≤endRadius m hm a) : (y,0)∈closedEndRectangle m hm a :=by
  have hR:=endRadius_pos m hm a
  have hY:=(fullEndWindow_spec m hm a).1
  have hW:=(fullEndWindow_spec m hm a).2.2.1
  have hy':=abs_le.mp hy
  change (-(3*endRadius m hm a/2+fullEndYPad m hm a/2)≤y ∧
    y≤3*endRadius m hm a/2+fullEndYPad m hm a/2) ∧
    (-(fullEndRWidth m hm a/2)≤0 ∧0≤fullEndRWidth m hm a/2)
  constructor <;> constructor <;> linarith

theorem endCoordinates_differentiableAt_axis (m : ℕ) (hm : 0<m) (a : Fin 4) (y : ℝ)
    (hy : |y|≤endRadius m hm a) : DifferentiableAt ℝ (endCoordinates m hm a) (y,0) :=by
  let D:=rootEndCoordinateChart m hm a
  have hq : (y,0)∈D.source:=by
    rw [rootEndCoordinateChart_source]
    exact (closedEndRectangle_valid m hm a _ (axisPoint_mem_closedEndRectangle m hm a y hy)).1
  have hs:=D.contMDiffOn_toFun.contDiffOn.contDiffAt (D.open_source.mem_nhds hq)
  exact hs.differentiableAt (by simp)

/-- The actual full-cap equation holds on a genuine ambient open germ at ALL retained axes. -/
theorem finalBand_endCoordinates_eventuallyEq_portFold (m : ℕ) (hm : 0<m) (a : Fin 4) (y : ℝ)
    (hy : |y|≤endRadius m hm a) :
    finalBand m hm (endBox m hm a) ∘endCoordinates m hm a =ᶠ[𝓝 (y,0)]
      DoubleTwistSeifertNegativeBowl.portFoldAmbient m hm a :=by
  let U : Set Pair:={q | |q.1|<3*endRadius m hm a/2 ∧
    |q.2|<DoubleTwistSeifertPositivePortMotion.commonFoldWidth m hm}
  have hU : IsOpen U:=(isOpen_lt continuous_fst.abs continuous_const).inter
    (isOpen_lt continuous_snd.abs continuous_const)
  have hq : (y,0)∈U:=by
    change |y|<3*endRadius m hm a/2 ∧|0|<DoubleTwistSeifertPositivePortMotion.commonFoldWidth m hm
    constructor
    · linarith [endRadius_pos m hm a]
    · simpa only [abs_zero] using (DoubleTwistSeifertPositivePortMotion.commonFoldWidth_spec m hm).1
  filter_upwards [hU.mem_nhds hq] with q hq
  rcases q with ⟨qy,qr⟩
  have h:=finalBand_full_signed_cap m hm a qy (-qr) hq.1.le
    (by simpa only [abs_neg] using hq.2.le)
  simpa only [worldGraph,neg_neg,Function.comp_apply] using h

/-- Genuine derivative identity follows from the full open cap germ, including both endpoints. -/
theorem finalBand_endCoordinates_fderiv_axis (m : ℕ) (hm : 0<m) (a : Fin 4) (y : ℝ)
    (hy : |y|≤endRadius m hm a) :
    (fderiv ℝ (finalBand m hm (endBox m hm a)) (endCoordinates m hm a (y,0))).comp
      (fderiv ℝ (endCoordinates m hm a) (y,0))=
        fderiv ℝ (DoubleTwistSeifertNegativeBowl.portFoldAmbient m hm a) (y,0) :=by
  have hF:=(finalBand_contDiff m hm (endBox m hm a)).differentiable (by simp)
    (endCoordinates m hm a (y,0))
  have hE:=endCoordinates_differentiableAt_axis m hm a y hy
  have hB:=(DoubleTwistSeifertNegativeBowl.portFoldAmbient_smooth m hm a).differentiable (by simp) (y,0)
  exact ((hF.hasFDerivAt.comp (y,0) hE.hasFDerivAt).congr_of_eventuallyEq
    (finalBand_endCoordinates_eventuallyEq_portFold m hm a y hy).symm).unique hB.hasFDerivAt

/-- Actual raw (y,r) density, without confusing it with the band normal vector multiplier. -/
theorem endCoordinates_fderiv_determinant_axis (m : ℕ) (hm : 0<m) (a : Fin 4) (y : ℝ)
    (hy : |y|≤endRadius m hm a) :
    (fderiv ℝ (endCoordinates m hm a) (y,0) (1,0)) 0*
      (fderiv ℝ (endCoordinates m hm a) (y,0) (0,1)) 1-
    (fderiv ℝ (endCoordinates m hm a) (y,0) (1,0)) 1*
      (fderiv ℝ (endCoordinates m hm a) (y,0) (0,1)) 0=
        -strandSign (attachingSides a)/cosineCoordinate m (endClock m hm a y) :=by
  have hE:=endCoordinates_differentiableAt_axis m hm a y hy
  rw [fderiv_pair_coordinate_y _ _ _ hE,fderiv_pair_coordinate_r _ _ _ hE,
    fderiv_pair_coordinate_y _ _ _ hE,fderiv_pair_coordinate_r _ _ _ hE,mul_comm
      (deriv (fun y'=>endCoordinates m hm a (y',0) 1) y)
      (deriv (fun r=>endCoordinates m hm a (y,r) 0) 0)]
  simpa only [endCoordinateJacobian,endPhaseParameter,mul_zero,add_zero] using
    endCoordinateJacobian_eq m hm a (y,0) (axisPoint_mem_closedEndRectangle m hm a y hy)

/-- The cosine is genuinely positive everywhere on every retained closed axis. -/
theorem endClock_cosine_pos_axis (m : ℕ) (hm : 0<m) (a : Fin 4) (y : ℝ)
    (hy : |y|≤endRadius m hm a) : 0<cosineCoordinate m (endClock m hm a y) :=by
  have hsmall : |y|<2*endRadius m hm a:=by linarith [endRadius_pos m hm a]
  rw [endClock_cosine m hm a y hsmall]
  exact capGap_pos _ _ (by linarith [endRadius_pos m hm a]) y

/-- Actual band normal VECTOR coefficient is epsilon times cosine, rather than epsilon/cosine. -/
theorem bandTangentCross_axis_formula (m : ℕ) (hm : 0<m) (a : Fin 4) (y : ℝ)
    (hy : |y|≤endRadius m hm a) :
    bandTangentCross m hm (endBox m hm a) (endCoordinates m hm a (y,0))=
      ![strandSign (attachingSides a)*cosineCoordinate m (endClock m hm a y),
        -(strandSign (attachingSides a)*cosineCoordinate m (endClock m hm a y))*
          deriv (endClock m hm a) y,0] :=by
  let L:=fderiv ℝ (finalBand m hm (endBox m hm a)) (endCoordinates m hm a (y,0))
  let v:=fderiv ℝ (endCoordinates m hm a) (y,0) (1,0)
  let w:=fderiv ℝ (endCoordinates m hm a) (y,0) (0,1)
  let ε:=strandSign (attachingSides a)
  let c:=cosineCoordinate m (endClock m hm a y)
  have hD:=finalBand_endCoordinates_fderiv_axis m hm a y hy
  have hv : L v=![deriv (endClock m hm a) y,1,0]:=by
    have h:=congrArg (fun A : Pair→L[ℝ]Space=>A (1,0)) hD
    change L v=fderiv ℝ (DoubleTwistSeifertNegativeBowl.portFoldAmbient m hm a) (y,0) (1,0) at h
    exact h.trans (DoubleTwistSeifertNegativeBowl.portFold_fderiv_y m hm a y 0)
  have hw : L w=DoubleTwistSeifertNegativeBowl.bowlInwardVector:=by
    have h:=congrArg (fun A : Pair→L[ℝ]Space=>A (0,1)) hD
    change L w=fderiv ℝ (DoubleTwistSeifertNegativeBowl.portFoldAmbient m hm a) (y,0) (0,1) at h
    exact h.trans (DoubleTwistSeifertNegativeBowl.portFold_fderiv_rho_axis m hm a y)
  have hC:=cross3_linear_coordinate_change L v w
  change cross3 (L v) (L w)=(v 0*w 1-v 1*w 0) •
    bandTangentCross m hm (endBox m hm a) (endCoordinates m hm a (y,0)) at hC
  have hdet : v 0*w 1-v 1*w 0= -ε/c:=endCoordinates_fderiv_determinant_axis m hm a y hy
  rw [hv,hw,hdet] at hC
  have hc : c≠0:=(endClock_cosine_pos_axis m hm a y hy).ne'
  have hε : ε^2=1:=by
    have hsign : ∀p : Fin 2,strandSign p^2=1:=by
      intro p
      fin_cases p <;> norm_num [strandSign]
    exact hsign (attachingSides a)
  have hcoef : (-ε*c)*(-ε/c)=1:=by
    calc (-ε*c)*(-ε/c)=ε^2:=by field_simp [hc]
         _ =1:=hε
  have hraw : bandTangentCross m hm (endBox m hm a) (endCoordinates m hm a (y,0))=
      (-ε*c) •cross3 ![deriv (endClock m hm a) y,1,0]
        DoubleTwistSeifertNegativeBowl.bowlInwardVector:=by
    calc bandTangentCross m hm (endBox m hm a) (endCoordinates m hm a (y,0))=
          (1 : ℝ) •bandTangentCross m hm (endBox m hm a) (endCoordinates m hm a (y,0)):=by rw [one_smul]
         _ =((-ε*c)*(-ε/c)) •bandTangentCross m hm (endBox m hm a)
            (endCoordinates m hm a (y,0)):=by rw [hcoef]
         _ =(-ε*c) •((-ε/c) •bandTangentCross m hm (endBox m hm a)
            (endCoordinates m hm a (y,0))):=by rw [smul_smul]
         _ =_:=by rw [←hC]
  rw [hraw]
  ext i
  fin_cases i <;> norm_num [cross3,DoubleTwistSeifertNegativeBowl.bowlInwardVector,
    Pi.smul_apply,smul_eq_mul,ε,c]

/-- Corrected oriented band vector is positive cosine times the actual oriented Bowl normal. -/
theorem bandOrientedNormal_axis_eq_cosine_bowlNormal (m : ℕ) (hm : 0<m) (a : Fin 4) (y : ℝ)
    (hy : |y|≤endRadius m hm a) :
    bandOrientedNormal m hm (endBox m hm a) (endCoordinates m hm a (y,0))=
      cosineCoordinate m (endClock m hm a y) •
        DoubleTwistSeifertNegativeBowl.bowlOrientedNormalAmbient m hm
          (DoubleTwistSeifertNegativeBowl.portFoldAmbient m hm a (y,0)) :=by
  have hfull : y∈Icc (-3*endRadius m hm a/2) (3*endRadius m hm a/2):=
    ⟨by linarith [(abs_le.mp hy).1,endRadius_pos m hm a],
      by linarith [(abs_le.mp hy).2,endRadius_pos m hm a]⟩
  rw [bandOrientedNormal,bandOrientationSign_endBox,bandTangentCross_axis_formula m hm a y hy,
    DoubleTwistSeifertNegativeBowl.bowlOrientedNormalAmbient,bowlGeneratedOrientationSign_eq_one,
    one_smul,DoubleTwistSeifertNegativeBowl.bowlNormalAmbient_port_axis m hm a y hfull]
  ext i
  fin_cases i <;> norm_num [Pi.smul_apply,smul_eq_mul] <;> ring

/-- Positive scaling changes normal length, while preserving the literal unit vector. -/
theorem normalized3_positive_smul (r : ℝ) (hr : 0<r) (v : Space) (hv : v≠0) :
    normalized3 (r•v)=normalized3 v :=by
  have hd:=dot3_self_pos_of_ne_zero v hv
  have hs : Real.sqrt (dot3 (r•v) (r•v))=r*Real.sqrt (dot3 v v):=by
    rw [dot3_smul_self,Real.sqrt_mul (sq_nonneg r),Real.sqrt_sq_eq_abs,abs_of_pos hr]
  have hne : Real.sqrt (dot3 v v)≠0:=(Real.sqrt_pos.mpr hd).ne'
  have hcoef : (r*Real.sqrt (dot3 v v))⁻¹*r=(Real.sqrt (dot3 v v))⁻¹:=by
    field_simp [hr.ne',hne]
  rw [normalized3,hs,smul_smul,hcoef]
  rfl

/-- SAME actual unit normals agree at all4 entire axes and all8 actual endpoints. -/
theorem bandUnitNormal_axis_eq_bowlUnitNormal (m : ℕ) (hm : 0<m) (a : Fin 4) (y : ℝ)
    (hy : |y|≤endRadius m hm a) :
    bandUnitNormal m hm (endBox m hm a) (endCoordinates m hm a (y,0))=
      normalized3 (DoubleTwistSeifertNegativeBowl.bowlOrientedNormalAmbient m hm
        (DoubleTwistSeifertNegativeBowl.portFoldAmbient m hm a (y,0))) :=by
  have hb : DoubleTwistSeifertNegativeBowl.portFoldAmbient m hm a (y,0)∈
      DoubleTwistSeifertNegativeBowl.negativeBowlSet m hm:=by
    rw [←portGraph_fold_axis]
    exact portGraph_mem_bowl m hm a y hy
  rw [bandUnitNormal,bandOrientedNormal_axis_eq_cosine_bowlNormal m hm a y hy]
  exact normalized3_positive_smul _ (endClock_cosine_pos_axis m hm a y hy) _
    (DoubleTwistSeifertNegativeBowl.bowlOrientedNormalAmbient_ne_zero m hm ⟨_,hb⟩)

/-- Actual normal readout on each entire band image, using the proved global ambient inverse. -/
def bandUnitNormalAmbient (m : ℕ) (hm : 0<m) (p : Fin 2) (w : Space) : Space:=
  bandUnitNormal m hm p (bandAmbientSource m hm p w)

theorem bandUnitNormalAmbient_continuous (m : ℕ) (hm : 0<m) (p : Fin 2) :
    Continuous (bandUnitNormalAmbient m hm p) :=
  (bandUnitNormal_continuous m hm p).comp (bandAmbientSource_contDiff m hm p).continuous

/-- The actual full intersection dictionary gives equality of the literal unit normal pieces. -/
theorem bandUnitNormalAmbient_eq_bowl_of_mem_inter (m : ℕ) (hm : 0<m) (p : Fin 2) (w : Space)
    (hp : w∈bandImage m hm p) (hb : w∈DoubleTwistSeifertNegativeBowl.negativeBowlSet m hm) :
    bandUnitNormalAmbient m hm p w=
      normalized3 (DoubleTwistSeifertNegativeBowl.bowlOrientedNormalAmbient m hm w) :=by
  have hi : w∈bandImage m hm p ∩DoubleTwistSeifertNegativeBowl.negativeBowlSet m hm:=⟨hp,hb⟩
  rw [band_bowl_intersection] at hi
  obtain ⟨a,ha⟩:=Set.mem_iUnion.mp hi
  obtain ⟨y,hy,hyw⟩:=ha
  have hy':=abs_le.mpr hy
  have hf:=finalBand_full_axis m hm a.val y hy'
  rw [a.property] at hf
  calc bandUnitNormalAmbient m hm p w=
        bandUnitNormal m hm (endBox m hm a.val) (endCoordinates m hm a.val (y,0)):=by
         rw [bandUnitNormalAmbient,←hyw,←hf,bandAmbientSource_finalBand,a.property]
       _ =normalized3 (DoubleTwistSeifertNegativeBowl.bowlOrientedNormalAmbient m hm
          (DoubleTwistSeifertNegativeBowl.portFoldAmbient m hm a.val (y,0))):=
            bandUnitNormal_axis_eq_bowlUnitNormal m hm a.val y hy'
       _ =normalized3 (DoubleTwistSeifertNegativeBowl.bowlOrientedNormalAmbient m hm w):=by
         rw [←portGraph_fold_axis,hyw]

/-- Generated actual global normal: Bowl priority, then the two disjoint literal bands. -/
def positiveUnitNormalAmbient (m : ℕ) (hm : 0<m) : Space→Space:=by
  classical
  exact fun w=>if w∈DoubleTwistSeifertNegativeBowl.negativeBowlSet m hm then
    normalized3 (DoubleTwistSeifertNegativeBowl.bowlOrientedNormalAmbient m hm w)
    else if w∈bandImage m hm 0 then bandUnitNormalAmbient m hm 0 w
      else bandUnitNormalAmbient m hm 1 w

def positiveUnitNormal (m : ℕ) (hm : 0<m) (w : PositiveCarrier m hm) : Space:=
  positiveUnitNormalAmbient m hm w.val

theorem positiveUnitNormalAmbient_eq_bowl (m : ℕ) (hm : 0<m) (w : Space)
    (hw : w∈DoubleTwistSeifertNegativeBowl.negativeBowlSet m hm) :
    positiveUnitNormalAmbient m hm w=
      normalized3 (DoubleTwistSeifertNegativeBowl.bowlOrientedNormalAmbient m hm w) :=by
  classical
  rw [positiveUnitNormalAmbient,ite_eq_left hw]

theorem positiveUnitNormalAmbient_eq_band (m : ℕ) (hm : 0<m) (p : Fin 2) (w : Space)
    (hw : w∈bandImage m hm p) :
    positiveUnitNormalAmbient m hm w=bandUnitNormalAmbient m hm p w :=by
  classical
  by_cases hb : w∈DoubleTwistSeifertNegativeBowl.negativeBowlSet m hm
  · rw [positiveUnitNormalAmbient_eq_bowl m hm w hb]
    exact (bandUnitNormalAmbient_eq_bowl_of_mem_inter m hm p w hw hb).symm
  · rw [positiveUnitNormalAmbient,ite_eq_right hb]
    fin_cases p
    · change w∈bandImage m hm 0 at hw
      change (if w∈bandImage m hm 0 then bandUnitNormalAmbient m hm 0 w
        else bandUnitNormalAmbient m hm 1 w)=bandUnitNormalAmbient m hm 0 w
      rw [ite_eq_left hw]
    · have hn : w∉bandImage m hm 0:=by
        intro h0
        exact Set.disjoint_left.mp (bandImages_pairwise_disjoint m hm
          (by decide : (0 : Fin 2)≠1)) h0 hw
      rw [ite_eq_right hn]
      rfl

theorem positiveCarrierSet_eq_finite_union (m : ℕ) (hm : 0<m) :
    positiveCarrierSet m hm=(DoubleTwistSeifertNegativeBowl.negativeBowlSet m hm ∪
      bandImage m hm 0) ∪bandImage m hm 1 :=by
  have he : (⋃p : Fin 2,bandImage m hm p)=bandImage m hm 0 ∪bandImage m hm 1:=by
    ext w
    simp only [Set.mem_iUnion,Set.mem_union]
    constructor
    · rintro ⟨p,hp⟩
      fin_cases p
      · exact Or.inl hp
      · exact Or.inr hp
    · rintro (h0|h1)
      · exact ⟨0,h0⟩
      · exact ⟨1,h1⟩
  rw [positiveCarrierSet,he,union_assoc]

/-- Gluing uses the ACTUAL closed Bowl/band cover and full intersection equality. -/
theorem positiveUnitNormalAmbient_continuousOn_world (m : ℕ) (hm : 0<m) :
    ContinuousOn (positiveUnitNormalAmbient m hm) (positiveCarrierSet m hm) :=by
  have hB : ContinuousOn (fun w : Space=>normalized3
      (DoubleTwistSeifertNegativeBowl.bowlOrientedNormalAmbient m hm w))
      (DoubleTwistSeifertNegativeBowl.negativeBowlSet m hm):=
    continuousOn_iff_continuous_domRestrict.mpr (bowlUnitNormal_continuous m hm)
  have hB' : ContinuousOn (positiveUnitNormalAmbient m hm)
      (DoubleTwistSeifertNegativeBowl.negativeBowlSet m hm):=
    hB.congr (fun w hw=>positiveUnitNormalAmbient_eq_bowl m hm w hw)
  have hP : ∀p : Fin 2,ContinuousOn (positiveUnitNormalAmbient m hm) (bandImage m hm p):=
    fun p=>(bandUnitNormalAmbient_continuous m hm p).continuousOn.congr
      (fun w hw=>positiveUnitNormalAmbient_eq_band m hm p w hw)
  rw [positiveCarrierSet_eq_finite_union]
  exact (hB'.union_of_isClosed (hP 0)
    (DoubleTwistSeifertNegativeBowl.negativeBowlSet_isCompact m hm).isClosed
    (bandImage_isCompact m hm 0).isClosed).union_of_isClosed (hP 1)
      ((DoubleTwistSeifertNegativeBowl.negativeBowlSet_isCompact m hm).isClosed.union
        (bandImage_isCompact m hm 0).isClosed) (bandImage_isCompact m hm 1).isClosed

theorem positiveUnitNormal_continuous (m : ℕ) (hm : 0<m) :
    Continuous (positiveUnitNormal m hm) :=
  continuousOn_iff_continuous_domRestrict.mp (positiveUnitNormalAmbient_continuousOn_world m hm)

/-- Actual global Euclidean-unit calibration on the SAME original native carrier. -/
theorem positiveUnitNormal_unit (m : ℕ) (hm : 0<m) (w : PositiveCarrier m hm) :
    dot3 (positiveUnitNormal m hm w) (positiveUnitNormal m hm w)=1 :=by
  rcases w.property with hb|hp
  · rw [positiveUnitNormal,positiveUnitNormalAmbient_eq_bowl m hm w.val hb]
    exact normalized3_dot_self _
      (DoubleTwistSeifertNegativeBowl.bowlOrientedNormalAmbient_ne_zero m hm ⟨w.val,hb⟩)
  · obtain ⟨p,hp⟩:=Set.mem_iUnion.mp hp
    rw [positiveUnitNormal,positiveUnitNormalAmbient_eq_band m hm p w.val hp]
    exact bandUnitNormal_unit m hm p (bandAmbientSource m hm p w.val)

theorem positiveUnitNormal_dotProduct_unit (m : ℕ) (hm : 0<m) (w : PositiveCarrier m hm) :
    dotProduct (positiveUnitNormal m hm w) (positiveUnitNormal m hm w)=1 :=
  positiveUnitNormal_unit m hm w

/-- Local equality into raw Space preserves the actual native vector derivative. -/
theorem positiveCarrier_mvfderiv_congr (m : ℕ) (hm : 0<m)
    (f g : PositiveCarrier m hm→Space) (w : PositiveCarrier m hm)
    (he : f=ᶠ[𝓝 w] g) :
    letI:=positiveChartedSpace m hm
    mvfderiv (𝓡∂ 2) f w=mvfderiv (𝓡∂ 2) g w :=by
  let _:=positiveChartedSpace m hm
  apply ContinuousLinearMap.ext
  intro v
  have h:=he.mfderiv_eq (I:=𝓡∂ 2) (I':=𝓘(ℝ,Space))
  exact congrArg (fun A : TangentSpace (𝓡∂ 2) w→L[ℝ]TangentSpace 𝓘(ℝ,Space) (f w)=>A v) h

/-- A locally constant actual ambient level annihilates the genuine native inclusion derivative. -/
theorem positiveCarrier_level_derivative_zero (m : ℕ) (hm : 0<m) (G : Space→ℝ)
    (hG : ContDiff ℝ ∞ G) (w : PositiveCarrier m hm)
    (he : (fun u : PositiveCarrier m hm=>G u.val)=ᶠ[𝓝 w] (fun _=>0)) :
    letI:=positiveChartedSpace m hm
    letI:=positive_isManifold m hm
    ∀v : TangentSpace (𝓡∂ 2) w,
      (fderiv ℝ G w.val) (mvfderiv (𝓡∂ 2) (fun u : PositiveCarrier m hm=>u.val) w v)=0 :=by
  let _:=positiveChartedSpace m hm
  let _:=positive_isManifold m hm
  intro v
  have hz : mvfderiv (𝓡∂ 2) (fun u : PositiveCarrier m hm=>G u.val) w=0:=by
    unfold mvfderiv
    rw [he.mfderiv_eq,mfderiv_const,ContinuousLinearMap.comp_zero,ContinuousLinearMap.comp_zero]
  have hc:=mvfderiv_comp_apply w
    (hG.contMDiff.mdifferentiableAt (by simp))
    ((positiveInclusion_contMDiff m hm).mdifferentiableAt (by simp)) v
  have heq : (fderiv ℝ G w.val)
      (mvfderiv (𝓡∂ 2) (fun u : PositiveCarrier m hm=>u.val) w v)=
      mvfderiv (𝓡∂ 2) (fun u : PositiveCarrier m hm=>G u.val) w v:=by
    rw [mvfderiv_eq_fderiv] at hc
    exact hc.symm
  rw [heq,hz,zero_apply]

/-- The actual Bowl-away open set gives a genuine constant-level germ on the native carrier. -/
theorem bowlLevel_native_eventually_zero_off_axes (m : ℕ) (hm : 0<m) (w : PositiveCarrier m hm)
    (hb : w.val∈DoubleTwistSeifertNegativeBowl.negativeBowlSet m hm)
    (ho : w.val∉attachingAxes m hm) :
    (fun u : PositiveCarrier m hm=>DoubleTwistSeifertNegativeBowl.bowlLevel m hm u.val)=ᶠ[𝓝 w]
      (fun _=>0) :=by
  have hW:=bowlAwayOpen_mem m hm ⟨w.val,hb⟩ ho
  have hU : {u : PositiveCarrier m hm | u.val∈bowlAwayOpen m hm}∈𝓝 w:=
    ((bowlAwayOpen_isOpen m hm).preimage
      (continuous_subtype_val : Continuous (fun u : PositiveCarrier m hm=>u.val))).mem_nhds hW
  filter_upwards [hU] with u hu
  have hb':=(bowlAwayOpen_world_iff m hm u.val hu).mp u.property
  exact DoubleTwistSeifertNegativeBowl.bowlLevel_zero_on_bowl m hm ⟨u.val,hb'⟩

/-- Actual native tangent orthogonality at every Bowl point away the axes, including Bowl boundary. -/
theorem positiveUnitNormal_native_orthogonal_bowl_off_axes (m : ℕ) (hm : 0<m)
    (w : PositiveCarrier m hm) (hb : w.val∈DoubleTwistSeifertNegativeBowl.negativeBowlSet m hm)
    (ho : w.val∉attachingAxes m hm) :
    letI:=positiveChartedSpace m hm
    letI:=positive_isManifold m hm
    ∀v : TangentSpace (𝓡∂ 2) w,dot3 (positiveUnitNormal m hm w)
      (mvfderiv (𝓡∂ 2) (fun u : PositiveCarrier m hm=>u.val) w v)=0 :=by
  let _:=positiveChartedSpace m hm
  let _:=positive_isManifold m hm
  intro v
  have hz:=positiveCarrier_level_derivative_zero m hm _
    (DoubleTwistSeifertNegativeBowl.bowlLevel_smooth m hm) w
    (bowlLevel_native_eventually_zero_off_axes m hm w hb ho) v
  rw [DoubleTwistSeifertNegativeBowl.bowlLevel_fderiv_apply] at hz
  have hd : dot3 (DoubleTwistSeifertNegativeBowl.bowlNormalAmbient m hm w.val)
      (mvfderiv (𝓡∂ 2) (fun u : PositiveCarrier m hm=>u.val) w v)=0:=by
    simpa only [dot3,Fin.sum_univ_three,DoubleTwistSeifertNegativeBowl.bowlNormalDot,add_assoc] using hz
  rw [positiveUnitNormal,positiveUnitNormalAmbient_eq_bowl m hm w.val hb]
  apply normalized3_dot_zero
  rw [DoubleTwistSeifertNegativeBowl.bowlOrientedNormalAmbient,bowlGeneratedOrientationSign_eq_one,one_smul]
  exact hd

/-- Actual band-away native germ is the SAME final band through its genuine ambient inverse. -/
theorem finalBand_native_eventually_inclusion_off_axes (m : ℕ) (hm : 0<m) (p : Fin 2)
    (w : PositiveCarrier m hm) (hp : w.val∈bandImage m hm p) (ho : w.val∉attachingAxes m hm) :
    (fun u : PositiveCarrier m hm=>finalBand m hm p (bandAmbientSource m hm p u.val))=ᶠ[𝓝 w]
      (fun u=>u.val) :=by
  obtain ⟨x,hx,hxw⟩:=hp
  have hW : w.val∈bandWorldOpen m hm p:=by
    rw [←hxw]
    exact bandWorldOpen_mem m hm p x hx (by rwa [hxw])
  have hU:=((bandWorldOpen_isOpen m hm p).preimage continuous_subtype_val).mem_nhds hW
  filter_upwards [hU] with u hu
  have hn:=((band_whole_world_iff m hm p u.val hu).mp u.property).1
  exact finalBand_bandAmbientSource_of_normal_zero m hm p u.val hn

/-- Actual native tangent orthogonality at all nonincident band points, including both free edges. -/
theorem positiveUnitNormal_native_orthogonal_band_off_axes (m : ℕ) (hm : 0<m) (p : Fin 2)
    (w : PositiveCarrier m hm) (hp : w.val∈bandImage m hm p) (ho : w.val∉attachingAxes m hm) :
    letI:=positiveChartedSpace m hm
    letI:=positive_isManifold m hm
    ∀v : TangentSpace (𝓡∂ 2) w,dot3 (positiveUnitNormal m hm w)
      (mvfderiv (𝓡∂ 2) (fun u : PositiveCarrier m hm=>u.val) w v)=0 :=by
  let _:=positiveChartedSpace m hm
  let _:=positive_isManifold m hm
  intro v
  let g : PositiveCarrier m hm→E2:=fun u=>bandAmbientSource m hm p u.val
  have hg : ContMDiff (𝓡∂ 2) 𝓘(ℝ,E2) ∞ g:=
    (bandAmbientSource_contDiff m hm p).contMDiff.comp (positiveInclusion_contMDiff m hm)
  have hc:=mvfderiv_comp_apply w
    ((finalBand_contDiff m hm p).contMDiff.mdifferentiableAt (by simp))
    (hg.mdifferentiableAt (by simp)) v
  have he:=positiveCarrier_mvfderiv_congr m hm _ _ w
    (finalBand_native_eventually_inclusion_off_axes m hm p w hp ho)
  have ht : mvfderiv (𝓡∂ 2) (fun u : PositiveCarrier m hm=>u.val) w v=
      (fderiv ℝ (finalBand m hm p) (bandAmbientSource m hm p w.val))
        (mvfderiv (𝓡∂ 2) g w v):=by
    rw [←he]
    rw [mvfderiv_eq_fderiv] at hc
    exact hc
  rw [positiveUnitNormal,positiveUnitNormalAmbient_eq_band m hm p w.val hp,bandUnitNormalAmbient,ht]
  exact bandUnitNormal_orthogonal m hm p _ _

/-- The literal port X curve has the genuine end-clock formula, hence its real derivative. -/
theorem portX_hasDerivAt_endClock (m : ℕ) (hm : 0<m) (a : Fin 4) (y : ℝ) :
    HasDerivAt (DoubleTwistSeifertGlobalPortSources.portX m hm a)
      (deriv (endClock m hm a) y) y :=by
  have he : DoubleTwistSeifertGlobalPortSources.portX m hm a=
      (fun t=>physicalTranslation m (endBox m hm a) 0+endClock m hm a t):=by
    funext t
    have h:=congrFun (portGraph_fold_axis m hm a t) (0 : Fin 3)
    simpa [DoubleTwistSeifertGlobalPortSources.portGraph] using h
  rw [he]
  exact (((endClock_smooth m hm a).differentiable (by simp) y).hasDerivAt).const_add _

theorem graphNormal_contDiff (m : ℕ) (hm : 0<m) (a : Fin 4) : ContDiff ℝ ∞ (graphNormal m hm a) :=
  ((contDiff_apply ℝ ℝ (1 : Fin 3)).comp
    (DoubleTwistSeifertGlobalPortSources.frameInverse_smooth m hm a (attachingSides a))).sub
      (contDiff_const.mul ((contDiff_apply ℝ ℝ (2 : Fin 3)).pow 2))

/-- The actual graph-level covector on every entire axis is the genuine end-clock covector. -/
theorem graphNormal_fderiv_portGraph (m : ℕ) (hm : 0<m) (a : Fin 4) (y : ℝ) (v : Space) :
    fderiv ℝ (graphNormal m hm a) (DoubleTwistSeifertGlobalPortSources.portGraph m hm a y) v=
      strandSign (attachingSides a)*(v 0-deriv (endClock m hm a) y*v 1) :=by
  let w:=DoubleTwistSeifertGlobalPortSources.portGraph m hm a y
  let π0 : Space→L[ℝ]ℝ:=ContinuousLinearMap.proj (0 : Fin 3)
  let π1 : Space→L[ℝ]ℝ:=ContinuousLinearMap.proj (1 : Fin 3)
  let π2 : Space→L[ℝ]ℝ:=ContinuousLinearMap.proj (2 : Fin 3)
  have hu:=(π1.hasFDerivAt (x:=w)).sub_const (DoubleTwistSeifertGlobalPortSources.portY m hm a)
  have harg : y=w 1-DoubleTwistSeifertGlobalPortSources.portY m hm a:=by
    simp [w,DoubleTwistSeifertGlobalPortSources.portGraph]
  have hx:=(portX_hasDerivAt_endClock m hm a y).comp_hasFDerivAt_of_eq w hu harg
  have h:=((π0.hasFDerivAt.sub hx).const_mul (strandSign (attachingSides a))).sub
    ((π2.hasFDerivAt.pow 2).const_mul (DoubleTwistSeifertOuterPlanarCarrier.insideSign a))
  have hf:=congrArg (fun A : Space→L[ℝ]ℝ=>A v) h.fderiv
  have he : (fun u : Space=>strandSign (attachingSides a)*(u 0-
      DoubleTwistSeifertGlobalPortSources.portX m hm a
        (u 1-DoubleTwistSeifertGlobalPortSources.portY m hm a))-
      DoubleTwistSeifertOuterPlanarCarrier.insideSign a*(u 2)^2)=graphNormal m hm a:=by
    funext u
    norm_num [graphNormal,DoubleTwistSeifertGlobalPortSources.frameInverse]
  have hcalc : fderiv ℝ (fun u : Space=>strandSign (attachingSides a)*(u 0-
      DoubleTwistSeifertGlobalPortSources.portX m hm a
        (u 1-DoubleTwistSeifertGlobalPortSources.portY m hm a))-
      DoubleTwistSeifertOuterPlanarCarrier.insideSign a*(u 2)^2) w v=
      strandSign (attachingSides a)*(v 0-deriv (endClock m hm a) y*v 1):=by
    have hη : ((fun u : Space=>strandSign (attachingSides a)*(u 0-
        DoubleTwistSeifertGlobalPortSources.portX m hm a
          (u 1-DoubleTwistSeifertGlobalPortSources.portY m hm a)))-
        (fun u : Space=>DoubleTwistSeifertOuterPlanarCarrier.insideSign a*(u 2)^2))=
        (fun u : Space=>strandSign (attachingSides a)*(u 0-
          DoubleTwistSeifertGlobalPortSources.portX m hm a
            (u 1-DoubleTwistSeifertGlobalPortSources.portY m hm a))-
          DoubleTwistSeifertOuterPlanarCarrier.insideSign a*(u 2)^2):=by
      funext u
      rfl
    simp only [π0,π1,π2,ContinuousLinearMap.proj_apply,Pi.sub_apply,Function.comp_apply] at hf
    rw [hη] at hf
    simpa [ContinuousLinearMap.comp_apply,sub_apply,smul_apply,
      smul_eq_mul,w,DoubleTwistSeifertGlobalPortSources.portGraph] using hf
  rw [he] at hcalc
  exact hcalc

/-- All actual axis germs make the genuine graph level locally zero on the SAME native carrier. -/
theorem graphNormal_native_eventually_zero_axis (m : ℕ) (hm : 0<m) (a : Fin 4) (y : ℝ)
    (hy : |y|≤endRadius m hm a) (w : PositiveCarrier m hm)
    (hw : w.val=DoubleTwistSeifertGlobalPortSources.portGraph m hm a y) :
    (fun u : PositiveCarrier m hm=>graphNormal m hm a u.val)=ᶠ[𝓝 w] (fun _=>0) :=by
  obtain ⟨W,hW,hWy,_,hWorld⟩:=exists_cap_world_germ m hm a y hy
  have hU : {u : PositiveCarrier m hm | u.val∈W}∈𝓝 w:=
    (hW.preimage (continuous_subtype_val : Continuous (fun u : PositiveCarrier m hm=>u.val))).mem_nhds
      (by change w.val∈W; rw [hw]; exact hWy)
  filter_upwards [hU] with u hu
  exact ((hWorld u.val hu).mp u.property).1

/-- Actual native tangent orthogonality at EVERY retained closed axis and all8 endpoints. -/
theorem positiveUnitNormal_native_orthogonal_axis (m : ℕ) (hm : 0<m) (a : Fin 4) (y : ℝ)
    (hy : |y|≤endRadius m hm a) (w : PositiveCarrier m hm)
    (hw : w.val=DoubleTwistSeifertGlobalPortSources.portGraph m hm a y) :
    letI:=positiveChartedSpace m hm
    letI:=positive_isManifold m hm
    ∀v : TangentSpace (𝓡∂ 2) w,dot3 (positiveUnitNormal m hm w)
      (mvfderiv (𝓡∂ 2) (fun u : PositiveCarrier m hm=>u.val) w v)=0 :=by
  let _:=positiveChartedSpace m hm
  let _:=positive_isManifold m hm
  intro v
  have hz:=positiveCarrier_level_derivative_zero m hm _ (graphNormal_contDiff m hm a) w
    (graphNormal_native_eventually_zero_axis m hm a y hy w hw) v
  rw [hw,graphNormal_fderiv_portGraph] at hz
  have hb : w.val∈DoubleTwistSeifertNegativeBowl.negativeBowlSet m hm:=by
    rw [hw]
    exact portGraph_mem_bowl m hm a y hy
  have hfull : y∈Icc (-3*endRadius m hm a/2) (3*endRadius m hm a/2):=
    ⟨by linarith [(abs_le.mp hy).1,endRadius_pos m hm a],
      by linarith [(abs_le.mp hy).2,endRadius_pos m hm a]⟩
  rw [positiveUnitNormal,positiveUnitNormalAmbient_eq_bowl m hm w.val hb]
  apply normalized3_dot_zero
  rw [hw,portGraph_fold_axis,DoubleTwistSeifertNegativeBowl.bowlOrientedNormalAmbient,
    bowlGeneratedOrientationSign_eq_one,one_smul,
    DoubleTwistSeifertNegativeBowl.bowlNormalAmbient_port_axis m hm a y hfull]
  simp only [dot3,Fin.sum_univ_three]
  change (DoubleTwistSeifertOuterPlanarCarrier.insideSign a*strandSign (attachingSides a))*
    (mvfderiv (𝓡∂ 2) (fun u : PositiveCarrier m hm=>u.val) w v) 0+
    (-(DoubleTwistSeifertOuterPlanarCarrier.insideSign a*strandSign (attachingSides a))*
      deriv (endClock m hm a) y)*(mvfderiv (𝓡∂ 2) (fun u : PositiveCarrier m hm=>u.val) w v) 1+
    0*(mvfderiv (𝓡∂ 2) (fun u : PositiveCarrier m hm=>u.val) w v) 2=0
  calc _ =DoubleTwistSeifertOuterPlanarCarrier.insideSign a*
        (strandSign (attachingSides a)*((mvfderiv (𝓡∂ 2) (fun u : PositiveCarrier m hm=>u.val) w v) 0-
          deriv (endClock m hm a) y*(mvfderiv (𝓡∂ 2) (fun u : PositiveCarrier m hm=>u.val) w v) 1)):=by ring
       _ =0:=by rw [hz,mul_zero]

/-- Actual global native tangent orthogonality, including EVERY true boundary point. -/
theorem positiveUnitNormal_native_orthogonal (m : ℕ) (hm : 0<m) (w : PositiveCarrier m hm) :
    letI:=positiveChartedSpace m hm
    letI:=positive_isManifold m hm
    ∀v : TangentSpace (𝓡∂ 2) w,dot3 (positiveUnitNormal m hm w)
      (mvfderiv (𝓡∂ 2) (fun u : PositiveCarrier m hm=>u.val) w v)=0 :=by
  let _:=positiveChartedSpace m hm
  let _:=positive_isManifold m hm
  by_cases ho : w.val∈attachingAxes m hm
  · obtain ⟨a,ha⟩:=Set.mem_iUnion.mp ho
    obtain ⟨y,hy,hyw⟩:=ha
    exact positiveUnitNormal_native_orthogonal_axis m hm a y (abs_le.mpr hy) w hyw.symm
  · rcases w.property with hb|hp
    · exact positiveUnitNormal_native_orthogonal_bowl_off_axes m hm w hb ho
    · obtain ⟨p,hp⟩:=Set.mem_iUnion.mp hp
      exact positiveUnitNormal_native_orthogonal_band_off_axes m hm p w hp ho

/-- Receiving public contract uses the literal raw Pi3 dotProduct, not its infinity norm. -/
theorem positiveUnitNormal_native_dotProduct_orthogonal (m : ℕ) (hm : 0<m) (w : PositiveCarrier m hm) :
    letI:=positiveChartedSpace m hm
    letI:=positive_isManifold m hm
    ∀v : TangentSpace (𝓡∂ 2) w,dotProduct (positiveUnitNormal m hm w)
      (mvfderiv (𝓡∂ 2) (fun u : PositiveCarrier m hm=>u.val) w v)=0 :=
  positiveUnitNormal_native_orthogonal m hm w

/-- Signed graph coordinates on the actual, positively cooriented root window. -/
def endGraphChi (m : ℕ) (hm : 0<m) (a : Fin 4) (q : Pair) : E2 :=
  endCoordinates m hm a (q.1,-q.2)

def endGraphCosine (m : ℕ) (hm : 0<m) (a : Fin 4) (q : Pair) : ℝ :=
  cosineCoordinate m (endPhaseParameter m hm a (q.1,-q.2))

def endGraphWindow (m : ℕ) (hm : 0<m) (a : Fin 4) : Set Pair :=
  {q | (q.1,-q.2)∈endChartWindow m hm a ∧0<endGraphCosine m hm a q}

def pairBasis : Fin 2→Pair := ![(1,0),(0,1)]

def endGraphJacobian (m : ℕ) (hm : 0<m) (a : Fin 4) (q : Pair) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j=>fderiv ℝ (endGraphChi m hm a) q (pairBasis j) i

theorem endGraphWindow_isOpen (m : ℕ) (hm : 0<m) (a : Fin 4) :
    IsOpen (endGraphWindow m hm a) :=by
  have hc : Continuous (endGraphCosine m hm a):=
    ((cosineCoordinate_smooth m).comp
      ((endPhaseParameter_smooth m hm a).comp reflectSecond.contDiff)).continuous
  exact ((endChartWindow_isOpen m hm a).preimage reflectSecond.continuous).inter
    (isOpen_lt continuous_const hc)

/-- Smoothness uses the genuine root chart at every point of the full open window. -/
theorem endCoordinates_differentiableAt_window (m : ℕ) (hm : 0<m) (a : Fin 4) (q : Pair)
    (hq : q∈endChartWindow m hm a) : DifferentiableAt ℝ (endCoordinates m hm a) q :=by
  let D:=rootEndCoordinateChart m hm a
  have hq' : q∈D.source:=by rw [rootEndCoordinateChart_source];exact hq
  exact (D.contMDiffOn_toFun.contDiffOn.contDiffAt
    (D.open_source.mem_nhds hq')).differentiableAt (by simp)

theorem endGraphChi_differentiableAt (m : ℕ) (hm : 0<m) (a : Fin 4) (q : Pair)
    (hq : q∈endGraphWindow m hm a) : DifferentiableAt ℝ (endGraphChi m hm a) q :=by
  exact (endCoordinates_differentiableAt_window m hm a (reflectSecond q) hq.1).comp q
    ((reflectSecond.contDiff : ContDiff ℝ ∞ (reflectSecond : Pair→Pair)).differentiable (by simp) q)

theorem endGraphChi_formula (m : ℕ) (hm : 0<m) (a : Fin 4) (q : Pair) :
    endGraphChi m hm a q=WithLp.toLp 2
      ![endPhaseParameter m hm a (q.1,-q.2),q.1/endGraphCosine m hm a q] :=by
  exact endCoordinates_formula m hm a (q.1,-q.2)

/-- Four actual scalar derivatives, with nonzero cosine discharged by the actual window. -/
theorem endGraphChi_coordinate_derivatives (m : ℕ) (hm : 0<m) (a : Fin 4) (q : Pair)
    (hq : q∈endGraphWindow m hm a) :
    (fderiv ℝ (endGraphChi m hm a) q (1,0)) 0=deriv (endClock m hm a) q.1 ∧
    (fderiv ℝ (endGraphChi m hm a) q (0,1)) 0=-strandSign (attachingSides a) ∧
    (fderiv ℝ (endGraphChi m hm a) q (1,0)) 1=
      (endGraphCosine m hm a q-q.1*
        deriv (cosineCoordinate m) (endPhaseParameter m hm a (q.1,-q.2))*
        deriv (endClock m hm a) q.1)/(endGraphCosine m hm a q)^2 ∧
    (fderiv ℝ (endGraphChi m hm a) q (0,1)) 1=
      (q.1*deriv (cosineCoordinate m) (endPhaseParameter m hm a (q.1,-q.2))*
        strandSign (attachingSides a))/(endGraphCosine m hm a q)^2 :=by
  have hE:=endGraphChi_differentiableAt m hm a q hq
  have hc : endGraphCosine m hm a q≠0:=ne_of_gt hq.2
  have hA:=(endClock_smooth m hm a).differentiable (by simp) q.1
  have hC:=(cosineCoordinate_smooth m).differentiable (by simp)
    (endPhaseParameter m hm a (q.1,-q.2))
  have hyS : HasDerivAt (fun y=>endPhaseParameter m hm a (y,-q.2))
      (deriv (endClock m hm a) q.1) q.1:=by
    simpa only [endPhaseParameter,Pi.add_apply,add_zero] using
      hA.hasDerivAt.fun_add (hasDerivAt_const q.1 (strandSign (attachingSides a)*(-q.2)))
  have hzS : HasDerivAt (fun z=>endPhaseParameter m hm a (q.1,-z))
      (-strandSign (attachingSides a)) q.2:=by
    simpa only [endPhaseParameter,Pi.add_apply,Pi.mul_apply,Pi.neg_apply,id_eq,
      zero_mul,mul_one,one_mul,mul_neg,neg_mul,neg_zero,add_zero,zero_add] using
      (hasDerivAt_const q.2 (endClock m hm a q.1)).fun_add
        ((hasDerivAt_const q.2 (strandSign (attachingSides a))).fun_mul (hasDerivAt_id q.2).neg)
  have hyC:=hC.hasDerivAt.comp q.1 hyS
  have hzC:=hC.hasDerivAt.comp q.2 hzS
  have hyU:=(hasDerivAt_id q.1).fun_div hyC hc
  have hzU:=(hasDerivAt_const q.2 q.1).fun_div hzC hc
  rw [fderiv_pair_coordinate_y _ _ _ hE,fderiv_pair_coordinate_r _ _ _ hE,
    fderiv_pair_coordinate_y _ _ _ hE,fderiv_pair_coordinate_r _ _ _ hE]
  constructor
  · simpa only [endGraphChi_formula,PiLp.toLp_apply,Matrix.cons_val_zero] using hyS.deriv
  constructor
  · simpa only [endGraphChi_formula,PiLp.toLp_apply,Matrix.cons_val_zero] using hzS.deriv
  constructor
  · simpa only [endGraphChi_formula,PiLp.toLp_apply,Matrix.cons_val_one,Matrix.cons_val_zero,Pi.div_apply,Function.comp_apply,id_eq,one_mul,
      endGraphCosine,mul_assoc] using hyU.deriv
  · simpa only [endGraphChi_formula,PiLp.toLp_apply,Matrix.cons_val_one,Matrix.cons_val_zero,Pi.div_apply,Function.comp_apply,id_eq,zero_mul,
      zero_sub,mul_neg,neg_mul,neg_neg,endGraphCosine,mul_assoc] using hzU.deriv

/-- Whole-window DENSITY is epsilon/cosine; it is not the normal VECTOR coefficient. -/
theorem endGraphJacobian_det (m : ℕ) (hm : 0<m) (a : Fin 4) (q : Pair)
    (hq : q∈endGraphWindow m hm a) :
    (endGraphJacobian m hm a q).det=
      strandSign (attachingSides a)/endGraphCosine m hm a q :=by
  rcases endGraphChi_coordinate_derivatives m hm a q hq with ⟨hy0,hz0,hy1,hz1⟩
  rw [Matrix.det_fin_two]
  change (fderiv ℝ (endGraphChi m hm a) q (1,0)) 0*
    (fderiv ℝ (endGraphChi m hm a) q (0,1)) 1-
    (fderiv ℝ (endGraphChi m hm a) q (0,1)) 0*
    (fderiv ℝ (endGraphChi m hm a) q (1,0)) 1=_
  rw [hy0,hz0,hy1,hz1]
  have hc:=ne_of_gt hq.2
  field_simp [hc]
  ring

/-- Inverting the actual coordinate density gives the whole-window VECTOR epsilon*cosine. -/
theorem endGraph_cross_coordinate_change (m : ℕ) (hm : 0<m) (a : Fin 4) (q : Pair)
    (hq : q∈endGraphWindow m hm a) (L : E2→L[ℝ]Space) :
    cross3 (L (EuclideanSpace.single 0 1)) (L (EuclideanSpace.single 1 1))=
      (strandSign (attachingSides a)*endGraphCosine m hm a q) •
        cross3 (L (fderiv ℝ (endGraphChi m hm a) q (1,0)))
          (L (fderiv ℝ (endGraphChi m hm a) q (0,1))) :=by
  have hD:=endGraphJacobian_det m hm a q hq
  rw [Matrix.det_fin_two] at hD
  have hcross:=cross3_linear_coordinate_change L
    (fderiv ℝ (endGraphChi m hm a) q (1,0))
    (fderiv ℝ (endGraphChi m hm a) q (0,1))
  change (fderiv ℝ (endGraphChi m hm a) q (1,0)) 0*
    (fderiv ℝ (endGraphChi m hm a) q (0,1)) 1-
    (fderiv ℝ (endGraphChi m hm a) q (0,1)) 0*
    (fderiv ℝ (endGraphChi m hm a) q (1,0)) 1=_ at hD
  rw [mul_comm (fderiv ℝ (endGraphChi m hm a) q (1,0) 1)
    (fderiv ℝ (endGraphChi m hm a) q (0,1) 0),hD] at hcross
  have hε : strandSign (attachingSides a)^2=1:=by
    have hsign : ∀p : Fin 2,strandSign p^2=1:=by
      intro p
      fin_cases p <;>norm_num [strandSign]
    exact hsign (attachingSides a)
  have hc:=ne_of_gt hq.2
  have hcoef : (strandSign (attachingSides a)*endGraphCosine m hm a q)*
      (strandSign (attachingSides a)/endGraphCosine m hm a q)=1:=by
    calc _=strandSign (attachingSides a)^2:=by field_simp [hc]
         _=1:=hε
  rw [hcross,smul_smul,hcoef,one_smul]
  simp only [EuclideanSpace.basisFun_apply]

theorem preBand_endGraph_vector (m : ℕ) (hm : 0<m) (a : Fin 4) (q : Pair)
    (hq : q∈endGraphWindow m hm a) :
    bandOrientationSign (endBox m hm a) •
      cross3 (fderiv ℝ (preBand m hm (endBox m hm a)) (endGraphChi m hm a q)
        (EuclideanSpace.single 0 1))
        (fderiv ℝ (preBand m hm (endBox m hm a)) (endGraphChi m hm a q)
          (EuclideanSpace.single 1 1))=
      (bandOrientationSign (endBox m hm a)*strandSign (attachingSides a)*
        endGraphCosine m hm a q) •
        cross3 (fderiv ℝ (preBand m hm (endBox m hm a)∘endGraphChi m hm a) q (1,0))
          (fderiv ℝ (preBand m hm (endBox m hm a)∘endGraphChi m hm a) q (0,1)) :=by
  rw [endGraph_cross_coordinate_change m hm a q hq,smul_smul,mul_assoc]
  rw [fderiv_comp q ((preBand_contDiff m hm _).differentiable (by simp) _)
    (endGraphChi_differentiableAt m hm a q hq)]
  rfl

theorem finalBand_endGraph_vector (m : ℕ) (hm : 0<m) (a : Fin 4) (q : Pair)
    (hq : q∈endGraphWindow m hm a) :
    bandOrientationSign (endBox m hm a) •
      cross3 (fderiv ℝ (finalBand m hm (endBox m hm a)) (endGraphChi m hm a q)
        (EuclideanSpace.single 0 1))
        (fderiv ℝ (finalBand m hm (endBox m hm a)) (endGraphChi m hm a q)
          (EuclideanSpace.single 1 1))=
      (bandOrientationSign (endBox m hm a)*strandSign (attachingSides a)*
        endGraphCosine m hm a q) •
        cross3 (fderiv ℝ (finalBand m hm (endBox m hm a)∘endGraphChi m hm a) q (1,0))
          (fderiv ℝ (finalBand m hm (endBox m hm a)∘endGraphChi m hm a) q (0,1)) :=by
  rw [endGraph_cross_coordinate_change m hm a q hq,smul_smul,mul_assoc]
  rw [fderiv_comp q ((finalBand_contDiff m hm _).differentiable (by simp) _)
    (endGraphChi_differentiableAt m hm a q hq)]
  rfl


/-- The already generated endpoint guard lies in the genuine positive root window. -/
theorem endpointPairGuard_subset_endGraphWindow (m : ℕ) (hm : 0<m) (a : Fin 4) :
    endpointPairGuard m hm a⊆endGraphWindow m hm a :=by
  intro q hq
  have hY:=(fullEndWindow_spec m hm a).1
  have hR:=(fullEndWindow_spec m hm a).2.2.1
  have hW:=(DoubleTwistSeifertPositivePortMotion.commonFoldWidth_spec m hm).2.2.2 a
  have hy : |q.1|<3*endRadius m hm a/2+fullEndYPad m hm a:=by linarith [hq.1]
  have hr : |-q.2|<fullEndRWidth m hm a:=by
    rw [abs_neg]
    linarith [hq.2.1,hW.2]
  have hactual:=(fullEndWindow_spec m hm a).2.2.2.2 q.1 (-q.2) hy hr
  refine ⟨hactual.1,?_⟩
  change 0<cosineCoordinate m (endPhaseParameter m hm a (q.1,-q.2))
  linarith [hactual.2.1,DoubleTwistSeifertLensFilling.footprintGap_pos m hm]

theorem endGraphWindow_anchor (m : ℕ) (hm : 0<m) (a : Fin 4) (eta : Fin 2) :
    endpointAnchor m hm a eta∈endGraphWindow m hm a :=
  endpointPairGuard_subset_endGraphWindow m hm a (endpointAnchor_mem_pairGuard m hm a eta)

/-- Positivity is proved for EVERY actual endpoint-chart source point. -/
theorem endpointPairChart_source_subset_endGraphWindow (m : ℕ) (hm : 0<m) (a : Fin 4)
    (eta : Fin 2) :
    (endpointPairChart m hm a eta).source⊆endGraphWindow m hm a :=by
  intro q hq
  have hg:=endpointPairChart_source_guard m hm a eta q hq
  exact endpointPairGuard_subset_endGraphWindow m hm a
    ⟨hg.2.1,hg.2.2.1,hg.2.2.2⟩

theorem finalBand_endGraphChi_eq_worldGraph (m : ℕ) (hm : 0<m) (a : Fin 4)
    (eta : Fin 2) (q : Pair) (hq : q∈(endpointPairChart m hm a eta).source) :
    finalBand m hm (endBox m hm a) (endGraphChi m hm a q)=worldGraph m hm a q :=by
  have hg:=endpointPairChart_source_guard m hm a eta q hq
  exact finalBand_full_signed_cap m hm a q.1 q.2 hg.2.1.le hg.2.2.1.le

theorem finalBand_endGraphChi_eventuallyEq_worldGraph (m : ℕ) (hm : 0<m) (a : Fin 4)
    (q : Pair) (hq : q∈endpointPairGuard m hm a) :
    finalBand m hm (endBox m hm a)∘endGraphChi m hm a=ᶠ[𝓝 q]worldGraph m hm a :=by
  filter_upwards [(endpointPairGuard_isOpen m hm a).eventually_mem hq] with v hv
  exact finalBand_full_signed_cap m hm a v.1 v.2 hv.1.le hv.2.1.le

/-- Both true coordinate derivatives agree on the actual open full-cap germ. -/
theorem finalBand_endGraphChi_fderiv_eq_worldGraph (m : ℕ) (hm : 0<m) (a : Fin 4)
    (q : Pair) (hq : q∈endpointPairGuard m hm a) :
    fderiv ℝ (finalBand m hm (endBox m hm a)∘endGraphChi m hm a) q=
      fderiv ℝ (worldGraph m hm a) q :=
  (finalBand_endGraphChi_eventuallyEq_worldGraph m hm a q hq).fderiv_eq


/-- Genuine smooth normalization at a nonzero point, using Euclidean dotProduct. -/
theorem normalized3_contDiffAt {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (f : X→Space) (x : X) (hf : ContDiffAt ℝ ∞ f x) (hn : f x≠0) :
    ContDiffAt ℝ ∞ (fun y=>normalized3 (f y)) x :=by
  have hd : ContDiffAt ℝ ∞ (fun y=>dot3 (f y) (f y)) x:=by
    unfold dot3
    apply ContDiffAt.sum
    intro i hi
    exact ((contDiffAt_apply ℝ ℝ i (f x)).comp x hf).mul
      ((contDiffAt_apply ℝ ℝ i (f x)).comp x hf)
  have hp:=dot3_self_pos_of_ne_zero (f x) hn
  have hs : Real.sqrt (dot3 (f x) (f x))≠0:=ne_of_gt (Real.sqrt_pos.mpr hp)
  exact ((hd.sqrt (ne_of_gt hp)).inv hs).smul hf

theorem normalized3_contDiff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (f : X→Space) (hf : ContDiff ℝ ∞ f) (hn : ∀x,f x≠0) :
    ContDiff ℝ ∞ (fun x=>normalized3 (f x)) :=
  contDiff_iff_contDiffAt.mpr fun x=>normalized3_contDiffAt f x hf.contDiffAt (hn x)

theorem cross3_contDiff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (f g : X→Space) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun x=>cross3 (f x) (g x)) :=by
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · change ContDiff ℝ ∞ (fun x=>f x 1*g x 2-f x 2*g x 1)
    exact (((contDiff_pi.mp hf) 1).mul ((contDiff_pi.mp hg) 2)).sub
      (((contDiff_pi.mp hf) 2).mul ((contDiff_pi.mp hg) 1))
  · change ContDiff ℝ ∞ (fun x=>f x 2*g x 0-f x 0*g x 2)
    exact (((contDiff_pi.mp hf) 2).mul ((contDiff_pi.mp hg) 0)).sub
      (((contDiff_pi.mp hf) 0).mul ((contDiff_pi.mp hg) 2))
  · change ContDiff ℝ ∞ (fun x=>f x 0*g x 1-f x 1*g x 0)
    exact (((contDiff_pi.mp hf) 0).mul ((contDiff_pi.mp hg) 1)).sub
      (((contDiff_pi.mp hf) 1).mul ((contDiff_pi.mp hg) 0))

/-- The actual derivative fields of the actual strong band embedding are smooth. -/
theorem bandTangentCross_contDiff (m : ℕ) (hm : 0<m) (p : Fin 2) :
    ContDiff ℝ ∞ (bandTangentCross m hm p) :=by
  have hD:=(contDiff_infty_iff_fderiv.mp (finalBand_contDiff m hm p)).2
  exact cross3_contDiff _ _ (hD.clm_apply contDiff_const) (hD.clm_apply contDiff_const)

theorem bandOrientedNormal_contDiff (m : ℕ) (hm : 0<m) (p : Fin 2) :
    ContDiff ℝ ∞ (bandOrientedNormal m hm p) :=
  (contDiff_const (c:=bandOrientationSign p)).smul (bandTangentCross_contDiff m hm p)

theorem bandUnitNormal_contDiff (m : ℕ) (hm : 0<m) (p : Fin 2) :
    ContDiff ℝ ∞ (bandUnitNormal m hm p) :=
  normalized3_contDiff _ (bandOrientedNormal_contDiff m hm p)
    (bandOrientedNormal_ne_zero m hm p)

theorem bandUnitNormalAmbient_contDiff (m : ℕ) (hm : 0<m) (p : Fin 2) :
    ContDiff ℝ ∞ (bandUnitNormalAmbient m hm p) :=
  (bandUnitNormal_contDiff m hm p).comp (bandAmbientSource_contDiff m hm p)

/-- A real Bowl point supplies the actual nonzero gradient required for ambient normalization. -/
theorem bowlUnitNormalAmbient_contDiffAt (m : ℕ) (hm : 0<m)
    (w : DoubleTwistSeifertNegativeBowl.Bowl m hm) :
    ContDiffAt ℝ ∞ (fun x : Space=>normalized3
      (DoubleTwistSeifertNegativeBowl.bowlOrientedNormalAmbient m hm x)) (w : Space) :=
  normalized3_contDiffAt _ _ (DoubleTwistSeifertNegativeBowl.bowlOrientedNormalAmbient_smooth m hm).contDiffAt
    (DoubleTwistSeifertNegativeBowl.bowlOrientedNormalAmbient_ne_zero m hm w)


/-- Actual second-coordinate derivative on the whole signed cap, including nonzero heights. -/
theorem worldGraph_z_hasDerivAt (m : ℕ) (hm : 0<m) (a : Fin 4) (y z : ℝ) :
    HasDerivAt (fun t=>worldGraph m hm a (y,t))
      ![2*strandSign (attachingSides a)*DoubleTwistSeifertOuterPlanarCarrier.insideSign a*z,0,1] z :=by
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · change HasDerivAt (fun t=>DoubleTwistSeifertNegativeBowl.portFoldAmbient m hm a (y,-t) 0)
      (2*strandSign (attachingSides a)*DoubleTwistSeifertOuterPlanarCarrier.insideSign a*z) z
    have he : (fun t=>DoubleTwistSeifertNegativeBowl.portFoldAmbient m hm a (y,-t) 0)=
        (fun t=>physicalTranslation m (endBox m hm a) 0+endClock m hm a y+
          strandSign (attachingSides a)*(DoubleTwistSeifertOuterPlanarCarrier.insideSign a*t^2)):=by
      funext t
      rw [DoubleTwistSeifertNegativeBowl.portFoldAmbient_x]
      ring
    rw [he]
    convert! (((hasDerivAt_id z).pow 2).const_mul
      (DoubleTwistSeifertOuterPlanarCarrier.insideSign a)).const_mul
        (strandSign (attachingSides a)) |>.const_add
          (physicalTranslation m (endBox m hm a) 0+endClock m hm a y) using 1
    norm_num
    ring
  · change HasDerivAt (fun t=>DoubleTwistSeifertNegativeBowl.portFoldAmbient m hm a (y,-t) 1)
      (0 : ℝ) z
    simpa only [DoubleTwistSeifertNegativeBowl.portFoldAmbient_y] using
      hasDerivAt_const z (physicalTranslation m (endBox m hm a) 1+y)
  · change HasDerivAt (fun t=>DoubleTwistSeifertNegativeBowl.portFoldAmbient m hm a (y,-t) 2)
      (1 : ℝ) z
    have hi : (fun t : ℝ=>DoubleTwistSeifertNegativeBowl.portFoldAmbient m hm a (y,-t) 2)=
        (id : ℝ→ℝ):=by
      funext t
      rw [DoubleTwistSeifertNegativeBowl.portFoldAmbient_height]
      simp only [neg_neg,id_eq]
    rw [hi]
    exact hasDerivAt_id z

theorem worldGraph_fderiv_y (m : ℕ) (hm : 0<m) (a : Fin 4) (q : Pair) :
    fderiv ℝ (worldGraph m hm a) q (1,0)=![deriv (endClock m hm a) q.1,1,0] :=by
  have h:=((worldGraph_contDiff m hm a).differentiable (by simp) q).hasFDerivAt.comp_hasDerivAt q.1
    ((hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2))
  exact h.unique (DoubleTwistSeifertNegativeBowl.portFold_y_hasDerivAt m hm a q.1 (-q.2))

theorem worldGraph_fderiv_z (m : ℕ) (hm : 0<m) (a : Fin 4) (q : Pair) :
    fderiv ℝ (worldGraph m hm a) q (0,1)=
      ![2*strandSign (attachingSides a)*DoubleTwistSeifertOuterPlanarCarrier.insideSign a*q.2,0,1] :=by
  have h:=((worldGraph_contDiff m hm a).differentiable (by simp) q).hasFDerivAt.comp_hasDerivAt q.2
    ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2))
  exact h.unique (worldGraph_z_hasDerivAt m hm a q.1 q.2)

/-- The selected defining function's real open priority germ fixes its actual jets. -/
theorem bowlOrientedNormal_worldGraph_priority (m : ℕ) (hm : 0<m) (a : Fin 4) (q : Pair)
    (hp : PlanarLift.projection (worldGraph m hm a q)∈
      DoubleTwistSeifertNegativeBowl.bowlPortPriorityOpen m hm a) :
    DoubleTwistSeifertNegativeBowl.bowlOrientedNormalAmbient m hm (worldGraph m hm a q)=
      ![DoubleTwistSeifertOuterPlanarCarrier.insideSign a*strandSign (attachingSides a),
        -(DoubleTwistSeifertOuterPlanarCarrier.insideSign a*strandSign (attachingSides a))*
          deriv (endClock m hm a) q.1,-2*q.2] :=by
  let p:=PlanarLift.projection (worldGraph m hm a q)
  have he : DoubleTwistSeifertNegativeBowl.definingFunction m hm=ᶠ[𝓝 p]
      DoubleTwistSeifertNegativeBowl.portSignedNormal m hm a:=by
    filter_upwards [(DoubleTwistSeifertNegativeBowl.bowlPortPriorityOpen_spec m hm a).1.eventually_mem hp]
      with v hv
    exact (DoubleTwistSeifertNegativeBowl.bowlPortPriorityOpen_spec m hm a).2.2.2 hv
  have hy : p 1-physicalTranslation m (endBox m hm a) 1=q.1:=by
    change worldGraph m hm a q 1-physicalTranslation m (endBox m hm a) 1=q.1
    rw [worldGraph,DoubleTwistSeifertNegativeBowl.portFoldAmbient_y]
    ring
  have hx : DoubleTwistSeifertNegativeBowl.definingGradientX m hm p=
      DoubleTwistSeifertOuterPlanarCarrier.insideSign a*strandSign (attachingSides a):=by
    rw [DoubleTwistSeifertNegativeBowl.definingGradientX,he.fderiv_eq,
      DoubleTwistSeifertNegativeBowl.portSignedNormal_fderiv_apply]
    norm_num [DoubleTwistSeifertNegativeBowl.planeXUnit]
  have hY : DoubleTwistSeifertNegativeBowl.definingGradientY m hm p=
      -(DoubleTwistSeifertOuterPlanarCarrier.insideSign a*strandSign (attachingSides a))*
        deriv (endClock m hm a) q.1:=by
    rw [DoubleTwistSeifertNegativeBowl.definingGradientY,he.fderiv_eq,
      DoubleTwistSeifertNegativeBowl.portSignedNormal_fderiv_apply,hy]
    norm_num [DoubleTwistSeifertNegativeBowl.planeYUnit]
  rw [DoubleTwistSeifertNegativeBowl.bowlOrientedNormalAmbient,bowlGeneratedOrientationSign_eq_one,one_smul]
  ext i
  fin_cases i
  · exact hx
  · exact hY
  · change -2*worldGraph m hm a q 2=-2*q.2
    rw [worldGraph,DoubleTwistSeifertNegativeBowl.portFoldAmbient_height]
    ring

theorem worldGraph_cross_eq_bowlNormal (m : ℕ) (hm : 0<m) (a : Fin 4) (q : Pair)
    (hp : PlanarLift.projection (worldGraph m hm a q)∈
      DoubleTwistSeifertNegativeBowl.bowlPortPriorityOpen m hm a) :
    (DoubleTwistSeifertOuterPlanarCarrier.insideSign a*strandSign (attachingSides a)) •
      cross3 (fderiv ℝ (worldGraph m hm a) q (1,0))
        (fderiv ℝ (worldGraph m hm a) q (0,1))=
      DoubleTwistSeifertNegativeBowl.bowlOrientedNormalAmbient m hm (worldGraph m hm a q) :=by
  rw [worldGraph_fderiv_y,worldGraph_fderiv_z,bowlOrientedNormal_worldGraph_priority m hm a q hp]
  have hs : ∀b : Fin 4,
      (DoubleTwistSeifertOuterPlanarCarrier.insideSign b*strandSign (attachingSides b))^2=1:=by
    intro b
    fin_cases b <;>norm_num [DoubleTwistSeifertOuterPlanarCarrier.insideSign,attachingSides,strandSign]
  ext i
  fin_cases i
  · change (DoubleTwistSeifertOuterPlanarCarrier.insideSign a*strandSign (attachingSides a))*
      (1*1-0*0)=DoubleTwistSeifertOuterPlanarCarrier.insideSign a*strandSign (attachingSides a)
    ring
  · change (DoubleTwistSeifertOuterPlanarCarrier.insideSign a*strandSign (attachingSides a))*
      (0*(2*strandSign (attachingSides a)*DoubleTwistSeifertOuterPlanarCarrier.insideSign a*q.2)-
        deriv (endClock m hm a) q.1*1)=
      -(DoubleTwistSeifertOuterPlanarCarrier.insideSign a*strandSign (attachingSides a))*
        deriv (endClock m hm a) q.1
    ring
  · change (DoubleTwistSeifertOuterPlanarCarrier.insideSign a*strandSign (attachingSides a))*
      (deriv (endClock m hm a) q.1*0-
        1*(2*strandSign (attachingSides a)*DoubleTwistSeifertOuterPlanarCarrier.insideSign a*q.2))=
      -2*q.2
    calc _=-2*(DoubleTwistSeifertOuterPlanarCarrier.insideSign a*strandSign (attachingSides a))^2*q.2:=by ring
         _=-2*q.2:=by rw [hs a];ring

/-- Genuine open-cap VECTOR gluing, beyond the closed-axis equality. -/
theorem bandOrientedNormal_endGraph_eq_cosine_bowlNormal (m : ℕ) (hm : 0<m) (a : Fin 4)
    (q : Pair) (hq : q∈endpointPairGuard m hm a) :
    bandOrientedNormal m hm (endBox m hm a) (endGraphChi m hm a q)=
      endGraphCosine m hm a q •DoubleTwistSeifertNegativeBowl.bowlOrientedNormalAmbient m hm
        (worldGraph m hm a q) :=by
  have hwin:=endpointPairGuard_subset_endGraphWindow m hm a hq
  have hv:=finalBand_endGraph_vector m hm a q hwin
  simp only [←EuclideanSpace.basisFun_apply] at hv
  change bandOrientedNormal m hm (endBox m hm a) (endGraphChi m hm a q)=_ at hv
  rw [finalBand_endGraphChi_fderiv_eq_worldGraph m hm a q hq,bandOrientationSign_endBox] at hv
  calc bandOrientedNormal m hm (endBox m hm a) (endGraphChi m hm a q)=
        (DoubleTwistSeifertOuterPlanarCarrier.insideSign a*strandSign (attachingSides a)*
          endGraphCosine m hm a q) •cross3 (fderiv ℝ (worldGraph m hm a) q (1,0))
            (fderiv ℝ (worldGraph m hm a) q (0,1)):=hv
       _=endGraphCosine m hm a q •
          ((DoubleTwistSeifertOuterPlanarCarrier.insideSign a*strandSign (attachingSides a)) •
            cross3 (fderiv ℝ (worldGraph m hm a) q (1,0))
              (fderiv ℝ (worldGraph m hm a) q (0,1))):=by rw [smul_smul];congr 1;ring
       _=_:=by rw [worldGraph_cross_eq_bowlNormal m hm a q hq.2.2]

theorem bowlOrientedNormal_worldGraph_guard_ne_zero (m : ℕ) (hm : 0<m) (a : Fin 4)
    (q : Pair) (hq : q∈endpointPairGuard m hm a) :
    DoubleTwistSeifertNegativeBowl.bowlOrientedNormalAmbient m hm (worldGraph m hm a q)≠0 :=by
  intro hz
  have hN:=bandOrientedNormal_ne_zero m hm (endBox m hm a) (endGraphChi m hm a q)
  apply hN
  rw [bandOrientedNormal_endGraph_eq_cosine_bowlNormal m hm a q hq,hz,smul_zero]

theorem bandUnitNormal_endGraph_eq_bowlUnitNormal (m : ℕ) (hm : 0<m) (a : Fin 4)
    (q : Pair) (hq : q∈endpointPairGuard m hm a) :
    bandUnitNormal m hm (endBox m hm a) (endGraphChi m hm a q)=
      normalized3 (DoubleTwistSeifertNegativeBowl.bowlOrientedNormalAmbient m hm (worldGraph m hm a q)) :=by
  rw [bandUnitNormal,bandOrientedNormal_endGraph_eq_cosine_bowlNormal m hm a q hq]
  exact normalized3_positive_smul _ (endpointPairGuard_subset_endGraphWindow m hm a hq).2 _
    (bowlOrientedNormal_worldGraph_guard_ne_zero m hm a q hq)


theorem axisPoint_mem_endpointPairGuard (m : ℕ) (hm : 0<m) (a : Fin 4) (y : ℝ)
    (hy : |y|≤endRadius m hm a) : (y,0)∈endpointPairGuard m hm a :=by
  have hR:=endRadius_pos m hm a
  refine ⟨by linarith,?_,?_⟩
  · simpa only [abs_zero] using (DoubleTwistSeifertPositivePortMotion.commonFoldWidth_spec m hm).1
  · have hq : (y,0)∈DoubleTwistSeifertNegativeBowl.portFoldClosedWindow m hm a:=by
      refine ⟨⟨by linarith [(abs_le.mp hy).1],by linarith [(abs_le.mp hy).2]⟩,?_⟩
      norm_num
    have hp:=(DoubleTwistSeifertNegativeBowl.bowlPortPriorityOpen_spec m hm a).2.1
      (DoubleTwistSeifertNegativeBowl.portFold_projection_mem_priorityCompact m hm a (y,0) hq)
    simpa only [worldGraph,neg_zero] using hp

/-- SAME native carrier normal agrees with the actual ambient Bowl normal on a full axis germ. -/
theorem positiveUnitNormal_eventually_eq_bowl_axis (m : ℕ) (hm : 0<m)
    (w : PositiveCarrier m hm) (a : Fin 4) (y : ℝ) (hy : |y|≤endRadius m hm a)
    (hw : (w : Space)=DoubleTwistSeifertGlobalPortSources.portGraph m hm a y) :
    positiveUnitNormal m hm=ᶠ[𝓝 w]
      (fun v : PositiveCarrier m hm=>normalized3
        (DoubleTwistSeifertNegativeBowl.bowlOrientedNormalAmbient m hm (v : Space))) :=by
  obtain ⟨W,hW,hWy,hControl,hWorld⟩:=exists_cap_world_germ m hm a y hy
  have hgraph : worldGraph m hm a (y,0)=DoubleTwistSeifertGlobalPortSources.portGraph m hm a y:=by
    simpa only [worldGraph,neg_zero] using (portGraph_fold_axis m hm a y).symm
  have hread : graphInverse m hm a (w : Space)=(y,0):=by
    rw [hw,←hgraph,graphInverse_worldGraph]
  let U : Set (PositiveCarrier m hm):=
    Subtype.val ⁻¹'(W∩graphInverse m hm a ⁻¹'endpointPairGuard m hm a)
  have hU : IsOpen U:=(hW.inter ((endpointPairGuard_isOpen m hm a).preimage
    (graphInverse_contDiff m hm a).continuous)).preimage continuous_subtype_val
  have hwU : w∈U:=by
    refine ⟨by simpa only [hw] using hWy,?_⟩
    change graphInverse m hm a (w : Space)∈endpointPairGuard m hm a
    rw [hread]
    exact axisPoint_mem_endpointPairGuard m hm a y hy
  filter_upwards [hU.eventually_mem hwU] with v hv
  have hq : graphInverse m hm a (v : Space)∈endpointPairGuard m hm a:=hv.2
  have hs:=(hWorld (v : Space) hv.1).mp v.property
  have heG:=worldGraph_graphInverse_of_normal_zero m hm a (v : Space) hs.1
  by_cases hB : (v : Space)∈DoubleTwistSeifertNegativeBowl.negativeBowlSet m hm
  · exact positiveUnitNormalAmbient_eq_bowl m hm (v : Space) hB
  · have hBS : endGraphChi m hm a (graphInverse m hm a (v : Space))∈trimmedBandSource m hm:=by
      rcases hs.2 with hρ|hBS
      · have hB' : worldGraph m hm a (graphInverse m hm a (v : Space))∈
            DoubleTwistSeifertNegativeBowl.negativeBowlSet m hm:=
          (worldGraph_bowl_iff_of_priority m hm a _ hq.2.2).mpr hρ
        exact False.elim (hB (by simpa only [heG] using hB'))
      · exact hBS
    have heF : finalBand m hm (endBox m hm a)
        (endGraphChi m hm a (graphInverse m hm a (v : Space)))=(v : Space):=
      (finalBand_full_signed_cap m hm a _ _ hq.1.le hq.2.1.le).trans heG
    have hband : (v : Space)∈bandImage m hm (endBox m hm a):=⟨_,hBS,heF⟩
    have hinv : bandAmbientSource m hm (endBox m hm a) (v : Space)=
        endGraphChi m hm a (graphInverse m hm a (v : Space)):=by
      calc bandAmbientSource m hm (endBox m hm a) (v : Space)=
            bandAmbientSource m hm (endBox m hm a)
              (finalBand m hm (endBox m hm a) (endGraphChi m hm a (graphInverse m hm a (v : Space)))):=
              congrArg (bandAmbientSource m hm (endBox m hm a)) heF.symm
           _=endGraphChi m hm a (graphInverse m hm a (v : Space)):=
              bandAmbientSource_finalBand m hm (endBox m hm a) _
    change positiveUnitNormalAmbient m hm (v : Space)=_
    rw [positiveUnitNormalAmbient_eq_band m hm (endBox m hm a) (v : Space) hband]
    change bandUnitNormal m hm (endBox m hm a) (bandAmbientSource m hm (endBox m hm a) (v : Space))=_
    rw [hinv]
    simpa only [heG] using bandUnitNormal_endGraph_eq_bowlUnitNormal m hm a _ hq

theorem positiveUnitNormal_eventually_eq_bowl_off_axes (m : ℕ) (hm : 0<m)
    (w : PositiveCarrier m hm) (hB : (w : Space)∈DoubleTwistSeifertNegativeBowl.negativeBowlSet m hm)
    (ho : (w : Space)∉attachingAxes m hm) :
    positiveUnitNormal m hm=ᶠ[𝓝 w]
      (fun v : PositiveCarrier m hm=>normalized3
        (DoubleTwistSeifertNegativeBowl.bowlOrientedNormalAmbient m hm (v : Space))) :=by
  let U : Set (PositiveCarrier m hm):=Subtype.val ⁻¹'bowlAwayOpen m hm
  have hU : IsOpen U:=(bowlAwayOpen_isOpen m hm).preimage continuous_subtype_val
  have hwU : w∈U:=bowlAwayOpen_mem m hm ⟨(w : Space),hB⟩ ho
  filter_upwards [hU.eventually_mem hwU] with v hv
  exact positiveUnitNormalAmbient_eq_bowl m hm (v : Space)
    ((bowlAwayOpen_world_iff m hm (v : Space) hv).mp v.property)

theorem positiveUnitNormal_eventually_eq_band_off_axes (m : ℕ) (hm : 0<m)
    (w : PositiveCarrier m hm) (p : Fin 2) (x : E2) (hx : x∈trimmedBandSource m hm)
    (hw : finalBand m hm p x=(w : Space)) (ho : (w : Space)∉attachingAxes m hm) :
    positiveUnitNormal m hm=ᶠ[𝓝 w]
      (fun v : PositiveCarrier m hm=>bandUnitNormalAmbient m hm p (v : Space)) :=by
  let U : Set (PositiveCarrier m hm):=Subtype.val ⁻¹'bandWorldOpen m hm p
  have hU : IsOpen U:=(bandWorldOpen_isOpen m hm p).preimage continuous_subtype_val
  have hwU : w∈U:=by
    change (w : Space)∈bandWorldOpen m hm p
    rw [←hw]
    exact bandWorldOpen_mem m hm p x hx (by simpa only [hw] using ho)
  filter_upwards [hU.eventually_mem hwU] with v hv
  exact positiveUnitNormalAmbient_eq_band m hm p (v : Space)
    ((bandAwayOpen_world_iff m hm p (v : Space) hv.1).mp v.property)

/-- Actual native smoothness is proved for the whole original carrier, with no local sign field input. -/
theorem positiveUnitNormal_contMDiff (m : ℕ) (hm : 0<m) :
    letI:=positiveChartedSpace m hm
    letI:=positive_isManifold m hm
    ContMDiff (𝓡∂ 2) 𝓘(ℝ,Space) ∞ (positiveUnitNormal m hm) :=by
  let _:=positiveChartedSpace m hm
  let _:=positive_isManifold m hm
  intro w
  have hj:=(positiveInclusion_contMDiff m hm).contMDiffAt (x:=w)
  by_cases hA : (w : Space)∈attachingAxes m hm
  · obtain ⟨a,ha⟩:=mem_iUnion.mp hA
    obtain ⟨y,hy,hw⟩:=ha
    have hy' : |y|≤endRadius m hm a:=abs_le.mpr hy
    have hB : (w : Space)∈DoubleTwistSeifertNegativeBowl.negativeBowlSet m hm:=by
      rw [←hw]
      exact portGraph_mem_bowl m hm a y hy'
    have hn:=bowlUnitNormalAmbient_contDiffAt m hm ⟨(w : Space),hB⟩
    have hcomp : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ,Space) ∞
        (fun v : PositiveCarrier m hm=>normalized3
          (DoubleTwistSeifertNegativeBowl.bowlOrientedNormalAmbient m hm (v : Space))) w:=by
      simpa only [Function.comp_def] using
        hn.comp_contMDiffAt (f:=(Subtype.val : PositiveCarrier m hm→Space)) (x:=w) hj
    exact hcomp.congr_of_eventuallyEq
      (positiveUnitNormal_eventually_eq_bowl_axis m hm w a y hy' hw.symm)
  · rcases w.property with hB|hBands
    · have hn:=bowlUnitNormalAmbient_contDiffAt m hm ⟨(w : Space),hB⟩
      have hcomp : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ,Space) ∞
          (fun v : PositiveCarrier m hm=>normalized3
            (DoubleTwistSeifertNegativeBowl.bowlOrientedNormalAmbient m hm (v : Space))) w:=by
        simpa only [Function.comp_def] using
          hn.comp_contMDiffAt (f:=(Subtype.val : PositiveCarrier m hm→Space)) (x:=w) hj
      exact hcomp.congr_of_eventuallyEq
        (positiveUnitNormal_eventually_eq_bowl_off_axes m hm w hB hA)
    · obtain ⟨p,hp⟩:=mem_iUnion.mp hBands
      obtain ⟨x,hx,hw⟩:=hp
      exact ((bandUnitNormalAmbient_contDiff m hm p).comp_contMDiffAt hj).congr_of_eventuallyEq
        (positiveUnitNormal_eventually_eq_band_off_axes m hm w p x hx hw hA)


/-- The angular parameter is the original Circle multiplication/exp parameter. -/
def boundaryAngularTangent (m : ℕ) (hm : 0<m) (z : Circle) : Space :=
  deriv (fun t : ℝ=>finalBoundary m hm (z*Circle.exp t)) 0


def boundaryAngularChartFamily (m : ℕ) (hm : 0<m) (z : Circle)
    (q : EuclideanSpace ℝ (Fin 1)×ℝ) : Space :=
  finalBoundary m hm ((DoubleTwistSeifertNegativeBowl.bowlCircleChart z).symm q.1*Circle.exp q.2)

theorem boundaryAngularChartFamily_contDiff (m : ℕ) (hm : 0<m) (z : Circle) :
    ContDiff ℝ ∞ (boundaryAngularChartFamily m hm z) :=by
  have hcircle : ContMDiff 𝓘(ℝ,EuclideanSpace ℝ (Fin 1)×ℝ) (𝓡 1) ∞
      (fun q : EuclideanSpace ℝ (Fin 1)×ℝ=>
        (DoubleTwistSeifertNegativeBowl.bowlCircleChart z).symm q.1*Circle.exp q.2):=by
    have hf : ContMDiff 𝓘(ℝ,EuclideanSpace ℝ (Fin 1)×ℝ) (𝓡 1) ∞
        (Prod.fst : EuclideanSpace ℝ (Fin 1)×ℝ→EuclideanSpace ℝ (Fin 1)):=
      contDiff_fst.contMDiff
    have hs : ContMDiff 𝓘(ℝ,EuclideanSpace ℝ (Fin 1)×ℝ) 𝓘(ℝ,ℝ) ∞
        (Prod.snd : EuclideanSpace ℝ (Fin 1)×ℝ→ℝ):=contDiff_snd.contMDiff
    exact (((DoubleTwistSeifertNegativeBowl.bowlCircleChart_symm_contMDiff z).comp hf).mul
      (contMDiff_circleExp.comp hs)).congr (fun q=>rfl)
  exact ((finalBoundary_contMDiff m hm).comp hcircle).contDiff

def boundaryAngularChartJet (m : ℕ) (hm : 0<m) (z : Circle)
    (u : EuclideanSpace ℝ (Fin 1)) : Space :=
  fderiv ℝ (boundaryAngularChartFamily m hm z) (u,0) ((0 : EuclideanSpace ℝ (Fin 1)),1)

theorem boundaryAngularChartJet_contDiff (m : ℕ) (hm : 0<m) (z : Circle) :
    ContDiff ℝ ∞ (boundaryAngularChartJet m hm z) :=
  ((boundaryAngularChartFamily_contDiff m hm z).contDiff_fderiv_apply (by simp)).comp
    ((contDiff_id.prodMk contDiff_const).prodMk contDiff_const)

theorem boundaryAngularChartJet_eq (m : ℕ) (hm : 0<m) (z : Circle)
    (u : EuclideanSpace ℝ (Fin 1)) :
    boundaryAngularChartJet m hm z u=boundaryAngularTangent m hm
      ((DoubleTwistSeifertNegativeBowl.bowlCircleChart z).symm u) :=by
  have h:=((boundaryAngularChartFamily_contDiff m hm z).differentiable (by simp) (u,0)).hasFDerivAt.comp_hasDerivAt 0 ((hasDerivAt_const 0 u).prodMk (hasDerivAt_id 0))
  simpa only [boundaryAngularChartJet,boundaryAngularTangent,boundaryAngularChartFamily,
    Function.comp_def,Function.comp_apply] using h.deriv.symm

set_option maxHeartbeats 600000 in
theorem boundaryAngularTangent_contMDiff (m : ℕ) (hm : 0<m) :
    ContMDiff (𝓡 1) 𝓘(ℝ,Space) ∞ (boundaryAngularTangent m hm) :=by
  intro z
  let c : OpenPartialHomeomorph Circle (EuclideanSpace ℝ (Fin 1)):=
    DoubleTwistSeifertNegativeBowl.bowlCircleChart z
  have hz : z∈c.source:=mem_chart_source (EuclideanSpace ℝ (Fin 1)) z
  have hcOn : ContMDiffOn (𝓡 1) (𝓡 1) ∞ c c.source:=contMDiffOn_chart
  have hc : ContMDiffAt (𝓡 1) (𝓡 1) ∞ c z:=
    (hcOn z hz).contMDiffAt (c.open_source.mem_nhds hz)
  have hj : ContMDiffAt (𝓡 1) 𝓘(ℝ,Space) ∞
      (boundaryAngularChartJet m hm z ∘ c) z:=
    (boundaryAngularChartJet_contDiff m hm z).comp_contMDiffAt (I:=(𝓡 1)) (f:=c) (x:=z) hc
  apply hj.congr_of_eventuallyEq
  filter_upwards [c.open_source.eventually_mem hz] with v hv
  change boundaryAngularTangent m hm v=boundaryAngularChartJet m hm z (c v)
  rw [boundaryAngularChartJet_eq,c.left_inv hv]

/-- A real angular chart and the actual strong original boundary embedding give a nonzero tangent. -/
theorem boundaryAngularTangent_ne_zero (m : ℕ) (hm : 0<m) (z : Circle) :
    boundaryAngularTangent m hm z≠0 :=by
  let γ : ℝ→Circle:=fun t=>z*Circle.exp t
  let D:=DoubleTwistSeifertNegativeBowl.bowlAngularChart z
  have hγlocal : IsLocalDiffeomorphAt 𝓘(ℝ,ℝ) (𝓡 1) ∞ γ 0 :=by
    refine ⟨D.symm,DoubleTwistSeifertNegativeBowl.bowlAngularChart_zero_target z,?_⟩
    intro t ht
    rfl
  have hγinj : Injective (mfderiv 𝓘(ℝ,ℝ) (𝓡 1) γ 0):=
    (hγlocal.mfderivToContinuousLinearEquiv (by simp)).injective
  have hF:=(DoubleTwistSeifertPositivePortMotion.stagedCurve_native_embedding m hm 1)
  have hFinj : Injective (mfderiv (𝓡 1) 𝓘(ℝ,Space) (finalBoundary m hm) (γ 0)):=
    hF.isImmersion.mfderiv_injective (by simp) _
  have hMf : Injective (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,Space) (finalBoundary m hm∘γ) 0):=by
    rw [mfderiv_comp 0 ((finalBoundary_contMDiff m hm).mdifferentiableAt (by simp))
      (hγlocal.mdifferentiableAt (by simp))]
    exact hFinj.comp hγinj

  have hDF : Injective (fderiv ℝ (finalBoundary m hm∘γ) 0):=by
    intro v w hvw
    have he := hMf (show mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,Space) (finalBoundary m hm∘γ) 0
        ((NormedSpace.fromTangentSpace (𝕜:=ℝ) (0 : ℝ)).symm v)=
      mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,Space) (finalBoundary m hm∘γ) 0
        ((NormedSpace.fromTangentSpace (𝕜:=ℝ) (0 : ℝ)).symm w) from by
      rw [mfderiv_eq_fderiv]
      simp only [ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,ContinuousLinearEquiv.apply_symm_apply,hvw])
    exact (NormedSpace.fromTangentSpace (𝕜:=ℝ) (0 : ℝ)).symm.injective he
  have hOne : fderiv ℝ (finalBoundary m hm∘γ) 0 (1 : ℝ)=boundaryAngularTangent m hm z:=by
    rw [fderiv_apply_one_eq_deriv]
    rfl
  intro hzero
  have he : (1 : ℝ)=0:=hDF (by rw [hOne,hzero,map_zero])
  norm_num at he

/-- The actual positive profile is constant on a neighborhood of every closed-core point,
including both end clocks. This concerns the band profile, not the original ambient movie. -/
theorem preBand_eventually_constant_closedHighCore (m : ℕ) (hm : 0<m) (p : Fin 2) (x : E2)
    (hs : x 0∈Icc (firstClock m hm) (lastClock m hm)) :
    preBand m hm p=ᶠ[𝓝 x] constantRibbon m hm p (heightLevel m hm) :=by
  have hleft : leftPlateauClock m hm<x 0:=
    lt_of_lt_of_le (leftPlateauClock_bounds m hm).2 hs.1
  have hright : x 0<rightPlateauClock m hm:=
    lt_of_le_of_lt hs.2 (rightPlateauClock_bounds m hm).1
  have hopen : IsOpen {y : E2 | y 0∈Ioo (leftPlateauClock m hm) (rightPlateauClock m hm)}:=
    isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2=>ℝ) 0)
  filter_upwards [hopen.eventually_mem ⟨hleft,hright⟩] with y hy
  have hh:=positiveHeight_eq_level m hm (y 0) ⟨hy.1.le,hy.2.le⟩
  simp only [preBand,constantRibbon,familyRibbon,SplitTwistRibbon.ribbonMap,hh]

theorem preBand_fderiv_closedHighCore (m : ℕ) (hm : 0<m) (p : Fin 2) (x : E2)
    (hs : x 0∈Icc (firstClock m hm) (lastClock m hm)) :
    fderiv ℝ (preBand m hm p) x=
      fderiv ℝ (constantRibbon m hm p (heightLevel m hm)) x :=
  (preBand_eventually_constant_closedHighCore m hm p x hs).fderiv_eq

theorem finalBand_closedHighCore (m : ℕ) (hm : 0<m) (p : Fin 2) (x : E2)
    (hs : x 0∈Icc (firstClock m hm) (lastClock m hm)) (hu : |x 1|≤1) :
    finalBand m hm p x=constantRibbon m hm p (heightLevel m hm) x :=by
  have hport:=(DoubleTwistSeifertPositivePortMotion.positivePort_highcore_germ m hm 1 p x hs hu).eq_of_nhds
  have hpre:=(preBand_eventually_constant_closedHighCore m hm p x hs).eq_of_nhds
  exact hport.trans hpre

theorem finalBand_fderiv_closedHighCore (m : ℕ) (hm : 0<m) (p : Fin 2) (x : E2)
    (hs : x 0∈Icc (firstClock m hm) (lastClock m hm)) (hu : |x 1|≤1) :
    fderiv ℝ (finalBand m hm p) x=
      fderiv ℝ (constantRibbon m hm p (heightLevel m hm)) x :=by
  have hp : ContDiff ℝ ∞ (fun w : Space=>DoubleTwistSeifertPositivePortMotion.positivePortMap m hm (1,w)):=
    (DoubleTwistSeifertPositivePortMotion.positivePort_joint_smooth m hm).comp
      (contDiff_const.prodMk contDiff_id)
  have hpd : fderiv ℝ (fun w : Space=>DoubleTwistSeifertPositivePortMotion.positivePortMap m hm (1,w))
      (preBand m hm p x)=ContinuousLinearMap.id ℝ Space:=
    DoubleTwistSeifertPositivePortMotion.positivePort_highcore_fderiv m hm 1 p x hs hu
  change fderiv ℝ ((fun w : Space=>DoubleTwistSeifertPositivePortMotion.positivePortMap m hm (1,w))∘preBand m hm p) x=_
  rw [fderiv_comp x (hp.differentiable (by simp) _) ((preBand_contDiff m hm p).differentiable (by simp) x),
    hpd,ContinuousLinearMap.id_comp,preBand_fderiv_closedHighCore m hm p x hs]

/-- Every point of the literal closed high rectangle belongs to the original trimmed source. -/
theorem closedHighCore_mem_trimmedBandSource (m : ℕ) (hm : 0<m) (x : E2)
    (hs : x 0∈Icc (firstClock m hm) (lastClock m hm)) (hu : |x 1|≤1) :
    x∈trimmedBandSource m hm :=by
  have hlow : coarseLower m hm<x 0:=lt_of_lt_of_le (coarseLower_lt_first m hm) hs.1
  have hupp : x 0<coarseUpper m hm:=lt_of_le_of_lt hs.2 (last_lt_coarseUpper m hm)
  refine ⟨⟨⟨⟨?_,hu⟩,?_⟩,Or.inl hs.1⟩,Or.inl hs.2⟩
  · change -1≤x 0 ∧x 0≤width m-1
    dsimp [width]
    constructor
    · linarith [coarseLower_quarter m hm]
    · linarith [coarseUpper_quarter m hm]
  · exact ⟨hlow.le,hupp.le⟩

def closedHighCoreCarrier (m : ℕ) (hm : 0<m) (p : Fin 2) (x : E2)
    (hs : x 0∈Icc (firstClock m hm) (lastClock m hm)) (hu : |x 1|≤1) : PositiveCarrier m hm:=
  ⟨finalBand m hm p x,Or.inr (mem_iUnion.mpr
    ⟨p,⟨x,closedHighCore_mem_trimmedBandSource m hm x hs hu,rfl⟩⟩)⟩

def closedHighCoreNormal (m : ℕ) (hm : 0<m) (p : Fin 2) (x : E2) : Space:=
  normalized3 (bandOrientationSign p •cross3
    ((fderiv ℝ (constantRibbon m hm p (heightLevel m hm)) x) (EuclideanSpace.basisFun (Fin 2) ℝ 0))
    ((fderiv ℝ (constantRibbon m hm p (heightLevel m hm)) x) (EuclideanSpace.basisFun (Fin 2) ℝ 1)))

theorem positiveUnitNormal_closedHighCore (m : ℕ) (hm : 0<m) (p : Fin 2) (x : E2)
    (hs : x 0∈Icc (firstClock m hm) (lastClock m hm)) (hu : |x 1|≤1) :
    positiveUnitNormal m hm (closedHighCoreCarrier m hm p x hs hu)=closedHighCoreNormal m hm p x :=by
  change positiveUnitNormalAmbient m hm (finalBand m hm p x)=_
  rw [positiveUnitNormalAmbient_eq_band m hm p _
    ⟨x,closedHighCore_mem_trimmedBandSource m hm x hs hu,rfl⟩]
  unfold bandUnitNormalAmbient bandAmbientSource
  rw [finalBandAmbientDiffeomorph_inverse_band,SplitTwistRibbon.planeCoordinates_leftInverse x]
  simp only [bandUnitNormal,bandOrientedNormal,bandTangentCross,
    finalBand_fderiv_closedHighCore m hm p x hs hu,closedHighCoreNormal]

def closedHighCoreCircleSource (m : ℕ) (p i : Fin 2) (s : ℝ) : Circle:=
  Circle.exp (2*Real.pi/period m*traversalClock m (physicalBoxTraversal p i) s)

theorem ribbonEdge_closedHighCore_clock (m : ℕ) (hm : 0<m) (i : Fin 2) (s : ℝ)
    (hs : s∈Icc (firstClock m hm) (lastClock m hm)) :
    ribbonEdge i s 0∈Icc (firstClock m hm) (lastClock m hm) :=hs

theorem ribbonEdge_closedHighCore_transverse (i : Fin 2) (s : ℝ) : |ribbonEdge i s 1|≤1 :=by
  fin_cases i <;> norm_num [ribbonEdge,strandSign]

theorem positiveBoundaryCircle_closedHighCore (m : ℕ) (hm : 0<m) (p i : Fin 2) (s : ℝ)
    (hs : s∈Icc (firstClock m hm) (lastClock m hm)) :
    positiveBoundaryCircle m hm (closedHighCoreCircleSource m p i s)=
      closedHighCoreCarrier m hm p (ribbonEdge i s)
        (ribbonEdge_closedHighCore_clock m hm i s hs) (ribbonEdge_closedHighCore_transverse i s) :=by
  apply Subtype.ext
  change finalBoundary m hm (closedHighCoreCircleSource m p i s)=finalBand m hm p (ribbonEdge i s)
  rw [finalBand_closedHighCore m hm p (ribbonEdge i s)
    (ribbonEdge_closedHighCore_clock m hm i s hs) (ribbonEdge_closedHighCore_transverse i s)]
  exact DoubleTwistSeifertPositivePortMotion.stagedCurve_highcore m hm 1 p i s hs

theorem positiveUnitNormal_boundary_closedHighCore (m : ℕ) (hm : 0<m) (p i : Fin 2) (s : ℝ)
    (hs : s∈Icc (firstClock m hm) (lastClock m hm)) :
    positiveUnitNormal m hm (positiveBoundaryCircle m hm (closedHighCoreCircleSource m p i s))=
      closedHighCoreNormal m hm p (ribbonEdge i s) :=by
  rw [positiveBoundaryCircle_closedHighCore m hm p i s hs]
  exact positiveUnitNormal_closedHighCore m hm p (ribbonEdge i s)
    (ribbonEdge_closedHighCore_clock m hm i s hs) (ribbonEdge_closedHighCore_transverse i s)

theorem finalBoundary_circleExp_contDiff (m : ℕ) (hm : 0<m) :
    ContDiff ℝ ∞ (fun u : ℝ=>finalBoundary m hm (Circle.exp u)) :=
by
  simpa only [Function.comp_def] using ((finalBoundary_contMDiff m hm).comp contMDiff_circleExp).contDiff

theorem finalBoundary_circleExp_hasDerivAt (m : ℕ) (hm : 0<m) (u : ℝ) :
    HasDerivAt (fun r : ℝ=>finalBoundary m hm (Circle.exp r))
      (boundaryAngularTangent m hm (Circle.exp u)) u :=by
  have hd:=(finalBoundary_circleExp_contDiff m hm).differentiable (by simp) u
  have hshift:=hd.hasDerivAt.scomp_of_eq 0 ((hasDerivAt_id 0).const_add u) (by simp)
  have he : deriv (fun r : ℝ=>finalBoundary m hm (Circle.exp r)) u=
      boundaryAngularTangent m hm (Circle.exp u) :=by
    have h:=hshift.deriv
    simpa only [Function.comp_def,Function.id_def,add_zero,one_smul,Circle.exp_add,boundaryAngularTangent] using h.symm
  exact he ▸ hd.hasDerivAt

set_option backward.isDefEq.respectTransparency false in
theorem ribbonEdge_hasDerivAt (i : Fin 2) (s : ℝ) :
    HasDerivAt (ribbonEdge i) (EuclideanSpace.basisFun (Fin 2) ℝ 0) s :=by
  have hfun : ribbonEdge i=fun r : ℝ=>r •EuclideanSpace.basisFun (Fin 2) ℝ 0+
      strandSign i •EuclideanSpace.basisFun (Fin 2) ℝ 1 :=by
    funext r
    ext j
    fin_cases j <;> simp [ribbonEdge,EuclideanSpace.basisFun_apply ]
  rw [hfun]
  simpa only [one_smul,Function.id_def] using
    ((hasDerivAt_id s).smul_const (EuclideanSpace.basisFun (Fin 2) ℝ 0)).add_const
      (strandSign i •EuclideanSpace.basisFun (Fin 2) ℝ 1)

def closedHighCoreAngularTangent (m : ℕ) (hm : 0<m) (p i : Fin 2) (s : ℝ) : Space:=
  (period m/(2*Real.pi)*boxOrientation (physicalBoxTraversal p i)) •
    ((fderiv ℝ (constantRibbon m hm p (heightLevel m hm)) (ribbonEdge i s))
      (EuclideanSpace.basisFun (Fin 2) ℝ 0))

/- At the closed endpoints the derivative is identified on the nondegenerate closed clock
interval. No ambient identity germ beyond the original closed-core jet contract is inferred. -/
set_option backward.isDefEq.respectTransparency false in
theorem boundaryAngularTangent_closedHighCore (m : ℕ) (hm : 0<m) (p i : Fin 2) (s : ℝ)
    (hs : s∈Icc (firstClock m hm) (lastClock m hm)) :
    boundaryAngularTangent m hm (closedHighCoreCircleSource m p i s)=
      closedHighCoreAngularTangent m hm p i s :=by
  let a : ℝ:=2*Real.pi/period m*boxOrientation (physicalBoxTraversal p i)
  let b : ℝ:=period m/(2*Real.pi)*boxOrientation (physicalBoxTraversal p i)
  let g : ℝ→Space:=fun r=>finalBoundary m hm (closedHighCoreCircleSource m p i r)
  let h : ℝ→Space:=fun r=>constantRibbon m hm p (heightLevel m hm) (ribbonEdge i r)
  have hg : HasDerivAt g (a •boundaryAngularTangent m hm (closedHighCoreCircleSource m p i s)) s :=by
    simpa only [g,closedHighCoreCircleSource,a,Function.comp_def] using (finalBoundary_circleExp_hasDerivAt m hm
      (2*Real.pi/period m*traversalClock m (physicalBoxTraversal p i) s)).scomp s
        ((DoubleTwistSeifertSourcePieces.traversalClock_hasDerivAt m (physicalBoxTraversal p i) s).const_mul (2*Real.pi/period m))
  have hh : HasDerivAt h
      ((fderiv ℝ (constantRibbon m hm p (heightLevel m hm)) (ribbonEdge i s))
        (EuclideanSpace.basisFun (Fin 2) ℝ 0)) s :=by
    simpa only [h,Function.comp_def] using
      ((constantRibbon_isSmoothEmbedding m hm p (heightLevel m hm)).isImmersion.contMDiff.contDiff.differentiable
        (by simp) (ribbonEdge i s)).hasFDerivAt.comp_hasDerivAt s (ribbonEdge_hasDerivAt i s)
  have heq : ∀r∈Icc (firstClock m hm) (lastClock m hm),g r=h r:=by
    intro r hr
    exact DoubleTwistSeifertPositivePortMotion.stagedCurve_highcore m hm 1 p i r hr
  have huniq : UniqueDiffWithinAt ℝ (Icc (firstClock m hm) (lastClock m hm)) s:=
    (uniqueDiffOn_Icc (firstClock_lt_lastClock m hm)) s hs
  have hjet : a •boundaryAngularTangent m hm (closedHighCoreCircleSource m p i s)=
      (fderiv ℝ (constantRibbon m hm p (heightLevel m hm)) (ribbonEdge i s))
        (EuclideanSpace.basisFun (Fin 2) ℝ 0) :=
    (hg.hasDerivWithinAt.derivWithin huniq).symm.trans
      ((hh.hasDerivWithinAt.congr_of_mem heq hs).derivWithin huniq)
  have hsign : boxOrientation (physicalBoxTraversal p i)^2=1:=by
    fin_cases p <;> fin_cases i <;> norm_num [boxOrientation,physicalBoxTraversal]
  have hba : b*a=1:=by
    dsimp [a,b]
    field_simp [ne_of_gt (period_pos m),ne_of_gt Real.pi_pos]
    nlinarith [hsign]
  have hres:=congrArg (fun v : Space=>b •v) hjet
  unfold closedHighCoreAngularTangent
  change boundaryAngularTangent m hm (closedHighCoreCircleSource m p i s)=b •_
  simpa only [smul_smul,hba,one_smul] using hres

/-- The true inverse-chart normal column, evaluated in the original raw ambient coordinates. -/
def positiveChartInwardColumn (m : ℕ) (hm : 0<m) (a : PositiveAtlasIndex m hm) (w : Space) : Space:=
  (fderiv ℝ (positiveRawInverse m hm a) (positiveRawForward m hm a w))
    (EuclideanSpace.basisFun (Fin 2) ℝ 0)

theorem positiveChartInwardColumn_contDiffAt (m : ℕ) (hm : 0<m) (a : PositiveAtlasIndex m hm)
    (w : PositiveCarrier m hm) (hw : (w : Space)∈positiveWorldOpen m hm a) :
    ContDiffAt ℝ ∞ (positiveChartInwardColumn m hm a) (w : Space) :=by
  let u : E2:=positiveRawForward m hm a w
  have hu : u∈positiveCoordinateOpen m hm a:=positiveRawForward_mem_coordinateOpen m hm a w hw
  have hi : ContDiffAt ℝ ∞ (positiveRawInverse m hm a) u:=
    ((positiveRawInverse_contDiffOn m hm a) u hu).contDiffAt
      ((positiveCoordinateOpen_isOpen m hm a).mem_nhds hu)
  have hf : ContDiffAt ℝ ∞ (positiveRawForward m hm a) (w : Space):=
    ((positiveRawForward_contDiffOn m hm a) w hw).contDiffAt
      ((positiveWorldOpen_isOpen m hm a).mem_nhds hw)
  have hj : ContDiffAt ℝ ∞
      (fun v : E2=>(fderiv ℝ (positiveRawInverse m hm a) v) (EuclideanSpace.basisFun (Fin 2) ℝ 0)) u:=
    (hi.fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const
  unfold positiveChartInwardColumn
  simpa only [Function.comp_def] using hj.comp (w : Space) hf

theorem positiveRawForward_inverse_fderiv (m : ℕ) (hm : 0<m) (a : PositiveAtlasIndex m hm)
    (u : E2) (hu : u∈positiveCoordinateOpen m hm a) :
    (fderiv ℝ (positiveRawForward m hm a) (positiveRawInverse m hm a u)).comp
      (fderiv ℝ (positiveRawInverse m hm a) u)=ContinuousLinearMap.id ℝ E2 :=by
  have hwu:=positiveRawInverse_mem_worldOpen m hm a u hu
  have hi : ContDiffAt ℝ ∞ (positiveRawInverse m hm a) u:=
    ((positiveRawInverse_contDiffOn m hm a) u hu).contDiffAt
      ((positiveCoordinateOpen_isOpen m hm a).mem_nhds hu)
  have hf : ContDiffAt ℝ ∞ (positiveRawForward m hm a) (positiveRawInverse m hm a u):=
    ((positiveRawForward_contDiffOn m hm a) _ hwu).contDiffAt
      ((positiveWorldOpen_isOpen m hm a).mem_nhds hwu)
  have he : (positiveRawForward m hm a∘positiveRawInverse m hm a)=ᶠ[𝓝 u] (fun v : E2=>v):=by
    filter_upwards [(positiveCoordinateOpen_isOpen m hm a).eventually_mem hu] with v hv
    exact positiveRawForward_inverse m hm a v hv
  have hd:=he.fderiv_eq (𝕜:=ℝ)
  rw [fderiv_comp u (hf.differentiableAt (by simp)) (hi.differentiableAt (by simp))] at hd
  change (fderiv ℝ (positiveRawForward m hm a) (positiveRawInverse m hm a u)).comp
    (fderiv ℝ (positiveRawInverse m hm a) u)=fderiv ℝ (id : E2→E2) u at hd
  rw [fderiv_id] at hd
  exact hd

theorem positiveChartInwardColumn_readout (m : ℕ) (hm : 0<m) (a : PositiveAtlasIndex m hm)
    (w : PositiveCarrier m hm) (hw : (w : Space)∈positiveWorldOpen m hm a) :
    (fderiv ℝ (positiveRawForward m hm a) (w : Space)) (positiveChartInwardColumn m hm a w)=
      EuclideanSpace.basisFun (Fin 2) ℝ 0 :=by
  have hu:=positiveRawForward_mem_coordinateOpen m hm a w hw
  have he:=congrArg (fun L : E2→L[ℝ]E2=>L (EuclideanSpace.basisFun (Fin 2) ℝ 0))
    (positiveRawForward_inverse_fderiv m hm a _ hu)
  rw [positiveRawInverse_forward m hm a w hw] at he
  simpa only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,positiveChartInwardColumn] using he

theorem positiveChartInwardColumn_own_normal_positive (m : ℕ) (hm : 0<m) (a : PositiveAtlasIndex m hm)
    (w : PositiveCarrier m hm) (hw : (w : Space)∈positiveWorldOpen m hm a) :
    0<((fderiv ℝ (positiveRawForward m hm a) (w : Space)) (positiveChartInwardColumn m hm a w)) 0 :=by
  rw [positiveChartInwardColumn_readout m hm a w hw]
  norm_num [EuclideanSpace.basisFun_apply]

def positiveBoundaryAtlasOpen (m : ℕ) (hm : 0<m) (a : PositiveAtlasIndex m hm) : Set Circle:=
  positiveBoundaryCircle m hm ⁻¹'(positiveNativeChart m hm a).source

theorem positiveBoundaryAtlasOpen_isOpen (m : ℕ) (hm : 0<m) (a : PositiveAtlasIndex m hm) :
    IsOpen (positiveBoundaryAtlasOpen m hm a) :=
  (positiveNativeChart m hm a).open_source.preimage (positiveBoundaryCircle_continuous m hm)

theorem positiveBoundaryAtlasOpen_cover (m : ℕ) (hm : 0<m) :
    (univ : Set Circle)⊆⋃a : PositiveAtlasIndex m hm,positiveBoundaryAtlasOpen m hm a :=by
  intro z hz
  have hc : positiveBoundaryCircle m hm z∈⋃a : PositiveAtlasIndex m hm,(positiveNativeChart m hm a).source:=by
    rw [positiveNativeChart_source_cover]
    trivial
  rcases mem_iUnion.mp hc with ⟨a,ha⟩
  exact mem_iUnion.mpr ⟨a,ha⟩

theorem positiveBoundaryFiniteCover_exists (m : ℕ) (hm : 0<m) :
    ∃A : Finset (PositiveAtlasIndex m hm),∀z : Circle,∃a∈A,z∈positiveBoundaryAtlasOpen m hm a :=by
  classical
  rcases (isCompact_univ : IsCompact (univ : Set Circle)).elim_finite_subcover
    (positiveBoundaryAtlasOpen m hm) (positiveBoundaryAtlasOpen_isOpen m hm)
      (positiveBoundaryAtlasOpen_cover m hm) with ⟨A,hA⟩
  refine ⟨A,fun z=>?_⟩
  rcases mem_iUnion.mp (hA (mem_univ z)) with ⟨a,ha⟩
  rcases mem_iUnion.mp ha with ⟨hmem,hza⟩
  exact ⟨a,hmem,hza⟩

def positiveBoundaryFiniteCover (m : ℕ) (hm : 0<m) : Finset (PositiveAtlasIndex m hm):=
  Classical.choose (positiveBoundaryFiniteCover_exists m hm)

theorem positiveBoundaryFiniteCover_spec (m : ℕ) (hm : 0<m) (z : Circle) :
    ∃a∈positiveBoundaryFiniteCover m hm,z∈positiveBoundaryAtlasOpen m hm a :=
  Classical.choose_spec (positiveBoundaryFiniteCover_exists m hm) z

abbrev PositiveBoundaryCoverIndex (m : ℕ) (hm : 0<m) :=↥(positiveBoundaryFiniteCover m hm)

set_option maxHeartbeats 600000 in
theorem positiveBoundaryPartition_exists (m : ℕ) (hm : 0<m) :
    ∃ρ : SmoothPartitionOfUnity (PositiveBoundaryCoverIndex m hm) (𝓡 1) Circle univ,
      ρ.IsSubordinate (fun a=>positiveBoundaryAtlasOpen m hm a.val) :=by
  let U : PositiveBoundaryCoverIndex m hm→Set Circle:=fun a=>positiveBoundaryAtlasOpen m hm a.val
  have ho : ∀a,IsOpen (U a):=fun a=>positiveBoundaryAtlasOpen_isOpen m hm a.val
  have hU : (univ : Set Circle)⊆⋃a : PositiveBoundaryCoverIndex m hm,U a:=by
    intro z hz
    rcases positiveBoundaryFiniteCover_spec m hm z with ⟨a,ha,hza⟩
    exact mem_iUnion.mpr ⟨⟨a,ha⟩,hza⟩
  exact SmoothPartitionOfUnity.exists_isSubordinate (I:=(𝓡 1)) isClosed_univ U ho hU

def positiveBoundaryPartition (m : ℕ) (hm : 0<m) :
    SmoothPartitionOfUnity (PositiveBoundaryCoverIndex m hm) (𝓡 1) Circle univ:=
  Classical.choose (positiveBoundaryPartition_exists m hm)

theorem positiveBoundaryPartition_subordinate (m : ℕ) (hm : 0<m) :
    (positiveBoundaryPartition m hm).IsSubordinate (fun a=>positiveBoundaryAtlasOpen m hm a.val) :=
  Classical.choose_spec (positiveBoundaryPartition_exists m hm)

def positiveBoundaryChartInward (m : ℕ) (hm : 0<m) (a : PositiveAtlasIndex m hm) (z : Circle) : Space:=
  positiveChartInwardColumn m hm a (finalBoundary m hm z)

theorem positiveBoundaryChartInward_contMDiffAt (m : ℕ) (hm : 0<m) (a : PositiveAtlasIndex m hm)
    (z : Circle) (hz : z∈positiveBoundaryAtlasOpen m hm a) :
    ContMDiffAt (𝓡 1) 𝓘(ℝ,Space) ∞ (positiveBoundaryChartInward m hm a) z :=by
  have hw : (positiveBoundaryCircle m hm z : Space)∈positiveWorldOpen m hm a:=hz
  have hc:=positiveChartInwardColumn_contDiffAt m hm a (positiveBoundaryCircle m hm z) hw
  unfold positiveBoundaryChartInward
  simpa only [Function.comp_def] using
    hc.comp_contMDiffAt (I:=(𝓡 1)) (f:=finalBoundary m hm) (x:=z) ((finalBoundary_contMDiff m hm) z)

/-- A finite smooth gluing of actual inverse columns. The all-chart positivity and closed-core
priority contracts are proved separately before this candidate is exported as the inward field. -/
def positiveBoundaryInwardCandidate (m : ℕ) (hm : 0<m) (z : Circle) : Space:=
  ∑ᶠ a : PositiveBoundaryCoverIndex m hm,(positiveBoundaryPartition m hm) a z •
    positiveBoundaryChartInward m hm a.val z

theorem positiveBoundaryInwardCandidate_contMDiff (m : ℕ) (hm : 0<m) :
    ContMDiff (𝓡 1) 𝓘(ℝ,Space) ∞ (positiveBoundaryInwardCandidate m hm) :=by
  unfold positiveBoundaryInwardCandidate
  exact (positiveBoundaryPartition m hm).contMDiff_finsum_smul (n:=(⊤ : ℕ∞)) (fun a z hz=>
    positiveBoundaryChartInward_contMDiffAt m hm a.val z
      ((positiveBoundaryPartition_subordinate m hm a) hz))

theorem halfSpace_posTangentCone (u v : E2) (hu : u 0=0) (hv : 0≤v 0) :
    v∈posTangentConeAt (range (𝓡∂ 2)) u :=by
  have hsegment : openSegment ℝ u (u+v)⊆range (𝓡∂ 2):=by
    intro y hy
    rw [openSegment_eq_image_lineMap] at hy
    rcases hy with ⟨t,ht,rfl⟩
    rw [range_modelWithCornersEuclideanHalfSpace]
    change 0≤(AffineMap.lineMap u (u+v) t) 0
    rw [AffineMap.lineMap_apply_module']
    simp only [add_sub_cancel_left,PiLp.add_apply,PiLp.smul_apply,hu,add_zero,smul_eq_mul]
    exact mul_nonneg ht.1.le hv
  have h:=sub_mem_posTangentConeAt_of_openSegment_subset hsegment
  simpa only [add_sub_cancel_left] using h

/-- Actual halfspace preservation and an actual inverse differential force positive normal
Jacobian. No normal sign or oriented-frame output is a hypothesis. -/
theorem halfSpace_fderiv_normal_positive (f : E2→E2) (u : E2)
    (hu : u 0=0) (hf : DifferentiableAt ℝ f u) (hfu : f u 0=0)
    (hinv : (fderiv ℝ f u).IsInvertible)
    (hmap : ∀ᶠv in 𝓝[range (𝓡∂ 2)] u,0≤f v 0) :
    0<(fderiv ℝ f u (EuclideanSpace.basisFun (Fin 2) ℝ 0)) 0 :=by
  let e0 : E2:=EuclideanSpace.basisFun (Fin 2) ℝ 0
  let e1 : E2:=EuclideanSpace.basisFun (Fin 2) ℝ 1
  let P : E2→L[ℝ]ℝ:=PiLp.proj 2 (fun _ : Fin 2=>ℝ) 0
  let L : E2→L[ℝ]ℝ:=P.comp (fderiv ℝ f u)
  have hd : HasFDerivAt (fun v : E2=>f v 0) L u:=
    (P.hasFDerivAt (x:=f u)).comp u hf.hasFDerivAt
  have hmin : IsLocalMinOn (fun v : E2=>f v 0) (range (𝓡∂ 2)) u:=by
    change ∀ᶠv in 𝓝[range (𝓡∂ 2)] u,f u 0≤f v 0
    simpa only [hfu] using hmap
  have he0 : e0∈posTangentConeAt (range (𝓡∂ 2)) u:=
    halfSpace_posTangentCone u e0 hu (by norm_num [e0,EuclideanSpace.basisFun_apply])
  have he1 : e1∈posTangentConeAt (range (𝓡∂ 2)) u:=
    halfSpace_posTangentCone u e1 hu (by norm_num [e1,EuclideanSpace.basisFun_apply])
  have hen1 : -e1∈posTangentConeAt (range (𝓡∂ 2)) u:=
    halfSpace_posTangentCone u (-e1) hu (by norm_num [e1,EuclideanSpace.basisFun_apply])
  have hn : 0≤L e0:=hmin.hasFDerivWithinAt_nonneg hd.hasFDerivWithinAt he0
  have hz1 : L e1=0:=hmin.hasFDerivWithinAt_eq_zero hd.hasFDerivWithinAt he1 hen1
  change 0<L e0
  by_contra hnot
  have hz0 : L e0=0:=le_antisymm (le_of_not_gt hnot) hn
  rcases hinv with ⟨A,hA⟩
  rcases A.surjective e0 with ⟨v,hv⟩
  have hfv : (fderiv ℝ f u) v=e0:=by
    rw [←hA]
    exact hv
  have hvexpand : v=v 0 •e0+v 1 •e1:=by
    ext j
    fin_cases j <;> simp [e0,e1,EuclideanSpace.basisFun_apply]
  have hLv : L v=0:=by
    rw [hvexpand,map_add,map_smul,map_smul,hz0,hz1,smul_zero,smul_zero,add_zero]
  change (fderiv ℝ f u v) 0=0 at hLv
  rw [hfv] at hLv
  norm_num [e0,EuclideanSpace.basisFun_apply] at hLv

def positiveRawTransition (m : ℕ) (hm : 0<m) (a b : PositiveAtlasIndex m hm) : E2→E2:=
  positiveRawForward m hm b∘positiveRawInverse m hm a

theorem positiveRawTransition_contDiffAt (m : ℕ) (hm : 0<m) (a b : PositiveAtlasIndex m hm)
    (w : PositiveCarrier m hm) (ha : (w : Space)∈positiveWorldOpen m hm a)
    (hb : (w : Space)∈positiveWorldOpen m hm b) :
    ContDiffAt ℝ ∞ (positiveRawTransition m hm a b) (positiveRawForward m hm a w) :=by
  have hu:=positiveRawForward_mem_coordinateOpen m hm a w ha
  have hi : ContDiffAt ℝ ∞ (positiveRawInverse m hm a) (positiveRawForward m hm a w):=
    ((positiveRawInverse_contDiffOn m hm a) _ hu).contDiffAt
      ((positiveCoordinateOpen_isOpen m hm a).mem_nhds hu)
  have hf : ContDiffAt ℝ ∞ (positiveRawForward m hm b) (positiveRawInverse m hm a (positiveRawForward m hm a w)):=by
    rw [positiveRawInverse_forward m hm a w ha]
    exact ((positiveRawForward_contDiffOn m hm b) w hb).contDiffAt
      ((positiveWorldOpen_isOpen m hm b).mem_nhds hb)
  unfold positiveRawTransition
  exact hf.comp _ hi

theorem positiveRawTransition_eventually_mem_halfSpace (m : ℕ) (hm : 0<m) (a b : PositiveAtlasIndex m hm)
    (w : PositiveCarrier m hm) (ha : (w : Space)∈positiveWorldOpen m hm a)
    (hb : (w : Space)∈positiveWorldOpen m hm b) :
    ∀ᶠv in 𝓝[range (𝓡∂ 2)] (positiveRawForward m hm a w),
      0≤positiveRawTransition m hm a b v 0 :=by
  let u : E2:=positiveRawForward m hm a w
  have hu : u∈positiveCoordinateOpen m hm a:=positiveRawForward_mem_coordinateOpen m hm a w ha
  have hi : ContDiffAt ℝ ∞ (positiveRawInverse m hm a) u:=
    ((positiveRawInverse_contDiffOn m hm a) u hu).contDiffAt
      ((positiveCoordinateOpen_isOpen m hm a).mem_nhds hu)
  have hbN : ∀ᶠq : Space in 𝓝 (positiveRawInverse m hm a u),q∈positiveWorldOpen m hm b:=by
    rw [positiveRawInverse_forward m hm a w ha]
    exact (positiveWorldOpen_isOpen m hm b).eventually_mem hb
  have hbU:=hi.continuousAt.eventually hbN
  filter_upwards [((positiveCoordinateOpen_isOpen m hm a).eventually_mem hu).filter_mono nhdsWithin_le_nhds,
    hbU.filter_mono nhdsWithin_le_nhds,(self_mem_nhdsWithin : range (𝓡∂ 2)∈𝓝[range (𝓡∂ 2)] u)] with v hca hcb hv
  have h0 : 0≤v 0:=by rwa [range_modelWithCornersEuclideanHalfSpace] at hv
  let q : PositiveCarrier m hm:=⟨positiveRawInverse m hm a v,positiveRawInverse_mem_world m hm a v hca h0⟩
  have hq:=positiveRawForward_mem_model_range m hm b q hcb
  rwa [range_modelWithCornersEuclideanHalfSpace] at hq

theorem positiveBoundaryCircle_rawForward_zero (m : ℕ) (hm : 0<m) (a : PositiveAtlasIndex m hm)
    (z : Circle) (hz : z∈positiveBoundaryAtlasOpen m hm a) :
    positiveRawForward m hm a (finalBoundary m hm z) 0=0 :=by
  let _ :=positiveChartedSpace m hm
  let _ : IsManifold (𝓡∂ 2) ∞ (PositiveCarrier m hm):=positive_isManifold m hm
  have hboundary : (𝓡∂ 2).IsBoundaryPoint (positiveBoundaryCircle m hm z):=by
    change positiveBoundaryCircle m hm z∈(𝓡∂ 2).boundary (PositiveCarrier m hm)
    rw [←positiveBoundaryCircle_range m hm]
    exact mem_range_self z
  have hnormal:=((positiveNativeChart_intrinsic_boundary_iff m hm a (positiveBoundaryCircle m hm z) hz)).mp hboundary
  have hread:=positiveNativeChart_normal_readout m hm a (positiveBoundaryCircle m hm z) hz
  rw [positiveNativeChart_model m hm a (positiveBoundaryCircle m hm z) hz] at hread
  exact hread.trans hnormal

theorem positiveRawTransition_center (m : ℕ) (hm : 0<m) (a b : PositiveAtlasIndex m hm)
    (w : PositiveCarrier m hm) (ha : (w : Space)∈positiveWorldOpen m hm a) :
    positiveRawTransition m hm a b (positiveRawForward m hm a w)=positiveRawForward m hm b w :=by
  unfold positiveRawTransition
  exact congrArg (positiveRawForward m hm b) (positiveRawInverse_forward m hm a w ha)

/-- The mixed inverses agree on a true relative halfspace neighborhood of the actual point. -/
theorem positiveRawTransition_inverse_eventuallyEq (m : ℕ) (hm : 0<m) (a b : PositiveAtlasIndex m hm)
    (w : PositiveCarrier m hm) (ha : (w : Space)∈positiveWorldOpen m hm a)
    (hb : (w : Space)∈positiveWorldOpen m hm b) :
    (positiveRawTransition m hm b a∘positiveRawTransition m hm a b)=ᶠ[𝓝[range (𝓡∂ 2)] (positiveRawForward m hm a w)]
      (id : E2→E2) :=by
  let u : E2:=positiveRawForward m hm a w
  have hu : u∈positiveCoordinateOpen m hm a:=positiveRawForward_mem_coordinateOpen m hm a w ha
  have hi : ContDiffAt ℝ ∞ (positiveRawInverse m hm a) u:=
    ((positiveRawInverse_contDiffOn m hm a) u hu).contDiffAt
      ((positiveCoordinateOpen_isOpen m hm a).mem_nhds hu)
  have hbN : ∀ᶠq : Space in 𝓝 (positiveRawInverse m hm a u),q∈positiveWorldOpen m hm b:=by
    rw [positiveRawInverse_forward m hm a w ha]
    exact (positiveWorldOpen_isOpen m hm b).eventually_mem hb
  have hbU:=hi.continuousAt.eventually hbN
  filter_upwards [((positiveCoordinateOpen_isOpen m hm a).eventually_mem hu).filter_mono nhdsWithin_le_nhds,
    hbU.filter_mono nhdsWithin_le_nhds,(self_mem_nhdsWithin : range (𝓡∂ 2)∈𝓝[range (𝓡∂ 2)] u)] with v hca hcb hv
  have h0 : 0≤v 0:=by rwa [range_modelWithCornersEuclideanHalfSpace] at hv
  let q : PositiveCarrier m hm:=⟨positiveRawInverse m hm a v,positiveRawInverse_mem_world m hm a v hca h0⟩
  have hqi : positiveRawInverse m hm b (positiveRawForward m hm b (positiveRawInverse m hm a v))=
      positiveRawInverse m hm a v:=positiveRawInverse_forward m hm b q hcb
  change positiveRawForward m hm a (positiveRawInverse m hm b (positiveRawForward m hm b (positiveRawInverse m hm a v)))=v
  rw [hqi]
  exact positiveRawForward_inverse m hm a v hca

/-- Unique differentials on the actual model halfspace identify the full ordinary inverse jets,
including boundary points. -/
theorem positiveRawTransition_inverse_fderiv (m : ℕ) (hm : 0<m) (a b : PositiveAtlasIndex m hm)
    (w : PositiveCarrier m hm) (ha : (w : Space)∈positiveWorldOpen m hm a)
    (hb : (w : Space)∈positiveWorldOpen m hm b) :
    (fderiv ℝ (positiveRawTransition m hm b a) (positiveRawForward m hm b w)).comp
      (fderiv ℝ (positiveRawTransition m hm a b) (positiveRawForward m hm a w))=ContinuousLinearMap.id ℝ E2 :=by
  let u : E2:=positiveRawForward m hm a w
  have hi:=positiveRawTransition_contDiffAt m hm a b w ha hb
  have hj : ContDiffAt ℝ ∞ (positiveRawTransition m hm b a) (positiveRawTransition m hm a b u):=by
    rw [positiveRawTransition_center m hm a b w ha]
    exact positiveRawTransition_contDiffAt m hm b a w hb ha
  have hu : u∈range (𝓡∂ 2):=positiveRawForward_mem_model_range m hm a w ha
  have huniq : UniqueDiffWithinAt ℝ (range (𝓡∂ 2)) u:=(𝓡∂ 2).uniqueDiffOn u hu
  have he:=(positiveRawTransition_inverse_eventuallyEq m hm a b w ha hb).fderivWithin_eq_of_mem (𝕜:=ℝ) hu
  rw [fderivWithin_eq_fderiv huniq ((hj.comp u hi).differentiableAt (by simp)),
    fderivWithin_eq_fderiv huniq differentiableAt_id,
    fderiv_comp u (hj.differentiableAt (by simp)) (hi.differentiableAt (by simp)),fderiv_id] at he
  change (fderiv ℝ (positiveRawTransition m hm b a) (positiveRawTransition m hm a b (positiveRawForward m hm a w))).comp
    (fderiv ℝ (positiveRawTransition m hm a b) (positiveRawForward m hm a w))=ContinuousLinearMap.id ℝ E2 at he
  rw [positiveRawTransition_center m hm a b w ha] at he
  exact he

theorem positiveRawTransition_fderiv_isInvertible (m : ℕ) (hm : 0<m) (a b : PositiveAtlasIndex m hm)
    (w : PositiveCarrier m hm) (ha : (w : Space)∈positiveWorldOpen m hm a)
    (hb : (w : Space)∈positiveWorldOpen m hm b) :
    (fderiv ℝ (positiveRawTransition m hm a b) (positiveRawForward m hm a w)).IsInvertible :=
  ContinuousLinearMap.IsInvertible.of_inverse
    (positiveRawTransition_inverse_fderiv m hm b a w hb ha)
    (positiveRawTransition_inverse_fderiv m hm a b w ha hb)

/-- An inverse column from ANY active generated chart has positive normal readout in
EVERY other active generated chart at every original boundary point. -/
theorem positiveBoundaryChartInward_every_normal_positive (m : ℕ) (hm : 0<m)
    (a b : PositiveAtlasIndex m hm) (z : Circle)
    (ha : z∈positiveBoundaryAtlasOpen m hm a) (hb : z∈positiveBoundaryAtlasOpen m hm b) :
    0<((fderiv ℝ (positiveRawForward m hm b) (finalBoundary m hm z))
      (positiveBoundaryChartInward m hm a z)) 0 :=by
  let w : PositiveCarrier m hm:=positiveBoundaryCircle m hm z
  have hwa : (w : Space)∈positiveWorldOpen m hm a:=ha
  have hwb : (w : Space)∈positiveWorldOpen m hm b:=hb
  have hcenter : positiveRawTransition m hm a b (positiveRawForward m hm a w) 0=0:=by
    rw [positiveRawTransition_center m hm a b w hwa]
    exact positiveBoundaryCircle_rawForward_zero m hm b z hb
  have hpos:=halfSpace_fderiv_normal_positive (positiveRawTransition m hm a b) (positiveRawForward m hm a w)
    (positiveBoundaryCircle_rawForward_zero m hm a z ha)
    ((positiveRawTransition_contDiffAt m hm a b w hwa hwb).differentiableAt (by simp)) hcenter
    (positiveRawTransition_fderiv_isInvertible m hm a b w hwa hwb)
    (positiveRawTransition_eventually_mem_halfSpace m hm a b w hwa hwb)
  have hu:=positiveRawForward_mem_coordinateOpen m hm a w hwa
  have hi : ContDiffAt ℝ ∞ (positiveRawInverse m hm a) (positiveRawForward m hm a w):=
    ((positiveRawInverse_contDiffOn m hm a) _ hu).contDiffAt
      ((positiveCoordinateOpen_isOpen m hm a).mem_nhds hu)
  have hf : ContDiffAt ℝ ∞ (positiveRawForward m hm b) (positiveRawInverse m hm a (positiveRawForward m hm a w)):=by
    rw [positiveRawInverse_forward m hm a w hwa]
    exact ((positiveRawForward_contDiffOn m hm b) w hwb).contDiffAt
      ((positiveWorldOpen_isOpen m hm b).mem_nhds hwb)
  have hD : fderiv ℝ (positiveRawTransition m hm a b) (positiveRawForward m hm a w)=
      (fderiv ℝ (positiveRawForward m hm b) (w : Space)).comp
        (fderiv ℝ (positiveRawInverse m hm a) (positiveRawForward m hm a w)) :=by
    unfold positiveRawTransition
    rw [fderiv_comp _ (hf.differentiableAt (by simp)) (hi.differentiableAt (by simp)),
      positiveRawInverse_forward m hm a w hwa]
  rw [hD] at hpos
  simpa only [ContinuousLinearMap.comp_apply,positiveBoundaryChartInward,positiveChartInwardColumn,w,positiveBoundaryCircle] using hpos

theorem positiveBoundaryPartition_active_source (m : ℕ) (hm : 0<m)
    (a : PositiveBoundaryCoverIndex m hm) (z : Circle)
    (ha : (positiveBoundaryPartition m hm) a z≠0) :
    z∈positiveBoundaryAtlasOpen m hm a.val :=by
  have hs : z∈Function.support ((positiveBoundaryPartition m hm) a):=ha
  exact (positiveBoundaryPartition_subordinate m hm a) (subset_closure hs)

/-- The actual finite smooth gluing retains strict inward normal in EVERY active chart,
without a preferred-chart/sign field being supplied as a family hypothesis. -/
theorem positiveBoundaryInwardCandidate_every_normal_positive (m : ℕ) (hm : 0<m)
    (b : PositiveAtlasIndex m hm) (z : Circle) (hb : z∈positiveBoundaryAtlasOpen m hm b) :
    0<((fderiv ℝ (positiveRawForward m hm b) (finalBoundary m hm z))
      (positiveBoundaryInwardCandidate m hm z)) 0 :=by
  classical
  let ρ:=positiveBoundaryPartition m hm
  let P : E2→L[ℝ]ℝ:=PiLp.proj 2 (fun _ : Fin 2=>ℝ) 0
  let L : Space→L[ℝ]ℝ:=P.comp (fderiv ℝ (positiveRawForward m hm b) (finalBoundary m hm z))
  have hlocal : ∀a : PositiveBoundaryCoverIndex m hm,ρ a z≠0→
      0<L (positiveBoundaryChartInward m hm a.val z):=by
    intro a ha
    exact positiveBoundaryChartInward_every_normal_positive m hm a.val b z
      (positiveBoundaryPartition_active_source m hm a z ha) hb
  have hnonneg : ∀a : PositiveBoundaryCoverIndex m hm,
      0≤ρ a z*L (positiveBoundaryChartInward m hm a.val z):=by
    intro a
    by_cases ha : ρ a z=0
    · simp only [ha,zero_mul,le_refl]
    · exact mul_nonneg (ρ.nonneg a z) (hlocal a ha).le
  rcases ρ.exists_pos_of_mem (mem_univ z) with ⟨a,ha⟩
  have hpositive : 0<ρ a z*L (positiveBoundaryChartInward m hm a.val z):=
    mul_pos ha (hlocal a (ne_of_gt ha))
  have hsum : 0<∑i : PositiveBoundaryCoverIndex m hm,
      ρ i z*L (positiveBoundaryChartInward m hm i.val z) :=
    Finset.sum_pos' (fun i hi=>hnonneg i) ⟨a,Finset.mem_univ a,hpositive⟩
  have he : L (positiveBoundaryInwardCandidate m hm z)=
      ∑i : PositiveBoundaryCoverIndex m hm,ρ i z*L (positiveBoundaryChartInward m hm i.val z) :=by
    unfold positiveBoundaryInwardCandidate
    rw [finsum_eq_sum_of_fintype,map_sum]
    simp only [map_smul,smul_eq_mul,ρ]
  change 0<L (positiveBoundaryInwardCandidate m hm z)
  rw [he]
  exact hsum

theorem positiveBoundaryInwardCandidate_ne_zero (m : ℕ) (hm : 0<m) (z : Circle) :
    positiveBoundaryInwardCandidate m hm z≠0 :=by
  rcases positiveBoundaryFiniteCover_spec m hm z with ⟨b,hb,hz⟩
  have hp:=positiveBoundaryInwardCandidate_every_normal_positive m hm b z hz
  intro hv
  simp only [hv,map_zero,PiLp.zero_apply] at hp
  exact (lt_irrefl 0) hp


/-- The ordinary inverse jet is the actual native inverse-chart jet followed by
our SAME inclusion.  The comparison holds on the genuine full half-space germ,
including every boundary point, rather than on an assumed ambient extension. -/
theorem positiveNativeChart_rawInverse_mvfderiv (m : ℕ) (hm : 0<m)
    (a : PositiveAtlasIndex m hm) (u : E2)
    (hu : u∈((positiveNativeChart m hm a).extend (𝓡∂ 2)).target) :
    letI:=positiveChartedSpace m hm
    letI:=positive_isManifold m hm
    (mvfderiv (𝓡∂ 2) (Subtype.val : PositiveCarrier m hm→Space)
      (((positiveNativeChart m hm a).extend (𝓡∂ 2)).symm u)).comp
      (mfderivWithin 𝓘(ℝ,E2) (𝓡∂ 2)
        ((positiveNativeChart m hm a).extend (𝓡∂ 2)).symm (range (𝓡∂ 2)) u)=
      (fderiv ℝ (positiveRawInverse m hm a) u).comp
        ((NormedSpace.fromTangentSpace (𝕜:=ℝ) u).toContinuousLinearMap) :=by
  let _ :=positiveChartedSpace m hm
  let _ :=positive_isManifold m hm
  let e:=positiveNativeChart m hm a
  have he : e∈IsManifold.maximalAtlas (𝓡∂ 2) 1 (PositiveCarrier m hm):=
    IsManifold.subset_maximalAtlas (positiveNativeChart_mem_atlas m hm a)
  have hcoord : u∈positiveCoordinateOpen m hm a:=by
    rw [positiveNativeChart_extended_target] at hu
    exact hu.1
  have hrange : u∈range (𝓡∂ 2):=e.extend_target_subset_range hu
  have hsource : (e.extend (𝓡∂ 2)).symm u∈e.source:=by
    simpa only [OpenPartialHomeomorph.extend_source] using (e.extend (𝓡∂ 2)).map_target hu
  have htarget : (e.extend (𝓡∂ 2)).target∈𝓝[range (𝓡∂ 2)] u:=by
    have h:=e.extend_target_mem_nhdsWithin (I:=(𝓡∂ 2)) hsource
    simpa only [(e.extend (𝓡∂ 2)).right_inv hu] using h
  have hgerm : ((Subtype.val : PositiveCarrier m hm→Space)∘(e.extend (𝓡∂ 2)).symm)
      =ᶠ[𝓝[range (𝓡∂ 2)] u] positiveRawInverse m hm a :=by
    filter_upwards [htarget] with v hv
    exact positiveNativeChart_extended_inverse_ambient m hm a v hv
  have hi : DifferentiableAt ℝ (positiveRawInverse m hm a) u:=
    (((positiveRawInverse_contDiffOn m hm a) u hcoord).contDiffAt
      ((positiveCoordinateOpen_isOpen m hm a).mem_nhds hcoord)).differentiableAt (by simp)
  have hj:=(positiveInclusion_contMDiff m hm).mdifferentiableAt
    (x:=(e.extend (𝓡∂ 2)).symm u) (by simp)
  have hf:=mdifferentiableWithinAt_extend_symm (I:=(𝓡∂ 2)) (e:=e) he hu
  have hU : UniqueMDiffWithinAt 𝓘(ℝ,E2) (range (𝓡∂ 2)) u:=
    (𝓡∂ 2).uniqueMDiffOn u hrange
  have hchain:=mvfderiv_comp_mfderivWithin u hj hf hU
  rw [mvfderivWithin_eq_fderivWithin,
    hgerm.fderivWithin_eq_of_mem hrange,
    hi.fderivWithin ((𝓡∂ 2).uniqueDiffOn u hrange)] at hchain
  exact hchain.symm

/-- Every active raw inverse-column is the image of a genuine tangent vector of
our original carrier, with its named half-space atlas. -/
theorem positiveChartInwardColumn_native_tangent (m : ℕ) (hm : 0<m)
    (a : PositiveAtlasIndex m hm) (w : PositiveCarrier m hm)
    (hw : (w : Space)∈positiveWorldOpen m hm a) :
    letI:=positiveChartedSpace m hm
    letI:=positive_isManifold m hm
    ∃v : TangentSpace (𝓡∂ 2) w,
      mvfderiv (𝓡∂ 2) (Subtype.val : PositiveCarrier m hm→Space) w v=
        positiveChartInwardColumn m hm a w :=by
  let _ :=positiveChartedSpace m hm
  let _ :=positive_isManifold m hm
  let e:=positiveNativeChart m hm a
  let u : E2:=(e.extend (𝓡∂ 2)) w
  have hsource : w∈(e.extend (𝓡∂ 2)).source:=by
    rw [OpenPartialHomeomorph.extend_source]
    change w∈(positiveNativeChart m hm a).source
    rw [positiveNativeChart_source]
    exact hw
  have hu : u∈(e.extend (𝓡∂ 2)).target:=(e.extend (𝓡∂ 2)).map_source hsource
  have hleft : (e.extend (𝓡∂ 2)).symm u=w:=(e.extend (𝓡∂ 2)).left_inv hsource
  have huRaw : u=positiveRawForward m hm a w:=positiveNativeChart_model m hm a w hw
  have hjet:=positiveNativeChart_rawInverse_mvfderiv m hm a u hu
  rw [hleft] at hjet
  let t : TangentSpace 𝓘(ℝ,E2) u:=
    (NormedSpace.fromTangentSpace (𝕜:=ℝ) u).symm (EuclideanSpace.basisFun (Fin 2) ℝ 0)
  refine ⟨(mfderivWithin 𝓘(ℝ,E2) (𝓡∂ 2) (e.extend (𝓡∂ 2)).symm
    (range (𝓡∂ 2)) u) t,?_⟩
  have hvalue:=congrArg (fun L=>L t) hjet
  change (mvfderiv (𝓡∂ 2) (Subtype.val : PositiveCarrier m hm→Space) w)
    ((mfderivWithin 𝓘(ℝ,E2) (𝓡∂ 2) (e.extend (𝓡∂ 2)).symm (range (𝓡∂ 2)) u) t)=
    (fderiv ℝ (positiveRawInverse m hm a) u) ((NormedSpace.fromTangentSpace (𝕜:=ℝ) u) t) at hvalue
  simpa only [t,ContinuousLinearEquiv.coe_coe,ContinuousLinearEquiv.apply_symm_apply,
    huRaw,positiveChartInwardColumn] using hvalue

/-- The ACTUAL finite PoU inward gluing is in the actual native inclusion's
range at every original Circle point, also at all eight endpoint/closed-axis points. -/
theorem positiveBoundaryInwardCandidate_native_tangent (m : ℕ) (hm : 0<m) (z : Circle) :
    letI:=positiveChartedSpace m hm
    letI:=positive_isManifold m hm
    ∃v : TangentSpace (𝓡∂ 2) (positiveBoundaryCircle m hm z),
      mvfderiv (𝓡∂ 2) (Subtype.val : PositiveCarrier m hm→Space)
        (positiveBoundaryCircle m hm z) v=positiveBoundaryInwardCandidate m hm z :=by
  classical
  let _ :=positiveChartedSpace m hm
  let _ :=positive_isManifold m hm
  let w:=positiveBoundaryCircle m hm z
  let ρ:=positiveBoundaryPartition m hm
  let J:=mvfderiv (𝓡∂ 2) (Subtype.val : PositiveCarrier m hm→Space) w
  have hterm : ∀a : PositiveBoundaryCoverIndex m hm,
      ∃v : TangentSpace (𝓡∂ 2) w,J v=ρ a z•positiveBoundaryChartInward m hm a.val z:=by
    intro a
    by_cases ha : ρ a z=0
    · exact ⟨0,by simp only [map_zero,ha,zero_smul]⟩
    · have hsource:=positiveBoundaryPartition_active_source m hm a z ha
      rcases positiveChartInwardColumn_native_tangent m hm a.val w hsource with ⟨v,hv⟩
      refine ⟨ρ a z•v,?_⟩
      rw [map_smul]
      exact congrArg (fun x : Space=>ρ a z•x) hv
  choose v hv using hterm
  refine ⟨∑a : PositiveBoundaryCoverIndex m hm,v a,?_⟩
  change J (∑a : PositiveBoundaryCoverIndex m hm,v a)=_
  rw [map_sum]
  simp_rw [hv]
  simp only [positiveBoundaryInwardCandidate,finsum_eq_sum_of_fintype,ρ]

/-- Native tangent realization discharges orthogonality using the already proved
SAME global normal and its actual native mvfderiv contract. -/
theorem positiveBoundaryInwardCandidate_dotProduct_normal (m : ℕ) (hm : 0<m) (z : Circle) :
    dotProduct (positiveUnitNormal m hm (positiveBoundaryCircle m hm z))
      (positiveBoundaryInwardCandidate m hm z)=0 :=by
  let _ :=positiveChartedSpace m hm
  let _ :=positive_isManifold m hm
  rcases positiveBoundaryInwardCandidate_native_tangent m hm z with ⟨v,hv⟩
  rw [←hv]
  exact positiveUnitNormal_native_dotProduct_orthogonal m hm (positiveBoundaryCircle m hm z) v

/-- Actual native chart differential is read in literal raw ambient coordinates
through our actual inclusion, at ANY source point of that native chart. -/
theorem positiveNativeChart_extended_mvfderiv (m : ℕ) (hm : 0<m)
    (a : PositiveAtlasIndex m hm) (w : PositiveCarrier m hm)
    (hw : w∈(positiveNativeChart m hm a).source) :
    letI:=positiveChartedSpace m hm
    letI:=positive_isManifold m hm
    mvfderiv (𝓡∂ 2) ((positiveNativeChart m hm a).extend (𝓡∂ 2)) w=
      (fderiv ℝ (positiveRawForward m hm a) (w : Space)).comp
        (mvfderiv (𝓡∂ 2) (Subtype.val : PositiveCarrier m hm→Space) w) :=by
  let _ :=positiveChartedSpace m hm
  let _ :=positive_isManifold m hm
  let e:=positiveNativeChart m hm a
  have hgerm : (e.extend (𝓡∂ 2) : PositiveCarrier m hm→E2)
      =ᶠ[𝓝 w] positiveRawForward m hm a∘(Subtype.val : PositiveCarrier m hm→Space) :=by
    filter_upwards [e.open_source.eventually_mem hw] with x hx
    exact positiveNativeChart_model m hm a x hx
  have hD : mfderiv (𝓡∂ 2) 𝓘(ℝ,E2) (e.extend (𝓡∂ 2)) w=
      mfderiv (𝓡∂ 2) 𝓘(ℝ,E2)
        (positiveRawForward m hm a∘(Subtype.val : PositiveCarrier m hm→Space)) w:=by
    have h:=Filter.EventuallyEq.mfderiv_eq (I:=(𝓡∂ 2)) (I':=𝓘(ℝ,E2)) hgerm
    change _=ContinuousLinearMap.id ℝ E2 ∘L _ at h
    ext v
    have hv:=congrArg (fun L=>L v) h
    exact hv
  have hpoint : e.extend (𝓡∂ 2) w=positiveRawForward m hm a w:=
    positiveNativeChart_model m hm a w hw
  have hV : mvfderiv (𝓡∂ 2) (e.extend (𝓡∂ 2)) w=
      mvfderiv (𝓡∂ 2)
        (positiveRawForward m hm a∘(Subtype.val : PositiveCarrier m hm→Space)) w:=by
    unfold mvfderiv
    rw [hD,hpoint]
    rfl
  have hf : MDifferentiableAt 𝓘(ℝ,Space) 𝓘(ℝ,E2) (positiveRawForward m hm a) (w : Space):=
    mdifferentiableAt_iff_differentiableAt.mpr
      ((((positiveRawForward_contDiffOn m hm a) w hw).contDiffAt
        ((positiveWorldOpen_isOpen m hm a).mem_nhds hw)).differentiableAt (by simp))
  have hj:=(positiveInclusion_contMDiff m hm).mdifferentiableAt (x:=w) (by simp)
  rw [hV,mvfderiv_comp w hf hj,mvfderiv_eq_fderiv]
  rfl

/-- Our constructed actual native tangent is inward in EVERY active written
native chart, hence also in the actual named preferred chart at this point. -/
theorem positiveBoundaryInwardCandidate_native_inward (m : ℕ) (hm : 0<m) (z : Circle) :
    letI:=positiveChartedSpace m hm
    letI:=positive_isManifold m hm
    ∃v : TangentSpace (𝓡∂ 2) (positiveBoundaryCircle m hm z),
      mvfderiv (𝓡∂ 2) (Subtype.val : PositiveCarrier m hm→Space)
        (positiveBoundaryCircle m hm z) v=positiveBoundaryInwardCandidate m hm z ∧
      ∀a : PositiveAtlasIndex m hm,z∈positiveBoundaryAtlasOpen m hm a→
        0<(mvfderiv (𝓡∂ 2) ((positiveNativeChart m hm a).extend (𝓡∂ 2))
          (positiveBoundaryCircle m hm z) v) 0 :=by
  let _ :=positiveChartedSpace m hm
  let _ :=positive_isManifold m hm
  rcases positiveBoundaryInwardCandidate_native_tangent m hm z with ⟨v,hv⟩
  refine ⟨v,hv,?_⟩
  intro a ha
  rw [positiveNativeChart_extended_mvfderiv m hm a (positiveBoundaryCircle m hm z) ha,
    ContinuousLinearMap.comp_apply,hv]
  exact positiveBoundaryInwardCandidate_every_normal_positive m hm a z ha

/-- Opaque-manifold version keeps the actual smooth Circle lift and its native
chain rule small before instantiating our large geometric family. -/
theorem circleAngularComposite_native_tangent {M : Type*} [TopologicalSpace M]
    [ChartedSpace NativeHalfSpace M] [IsManifold (𝓡∂ 2) ∞ M]
    (β : Circle→M) (j : M→Space) (hβ : ContMDiff (𝓡 1) (𝓡∂ 2) ∞ β)
    (hj : ContMDiff (𝓡∂ 2) 𝓘(ℝ,Space) ∞ j) (z : Circle) :
    ∃v : TangentSpace (𝓡∂ 2) (β z),mvfderiv (𝓡∂ 2) j (β z) v=
      deriv (fun t : ℝ=>j (β (z*Circle.exp t))) 0 :=by
  let γ : ℝ→Circle:=fun t=>z*Circle.exp t
  have hγ : ContMDiff 𝓘(ℝ,ℝ) (𝓡 1) ∞ γ:=contMDiff_const.mul contMDiff_circleExp
  let τ : ℝ→M:=β∘γ
  have hτ : ContMDiff 𝓘(ℝ,ℝ) (𝓡∂ 2) ∞ τ:=hβ.comp hγ
  have hzero : τ 0=β z:=by simp only [τ,Function.comp_def,γ,Circle.exp_zero,mul_one]
  have hg:=hj.mdifferentiableAt (x:=β z) (by simp)
  have hf:=hτ.mdifferentiableAt (x:=(0 : ℝ)) (by simp)
  let t : TangentSpace 𝓘(ℝ,ℝ) (0 : ℝ):=(NormedSpace.fromTangentSpace (𝕜:=ℝ) (0 : ℝ)).symm 1
  refine ⟨mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 2) τ 0 t,?_⟩
  have hchain:=mvfderiv_comp_apply_of_eq 0 hg hf hzero t
  simpa only [mvfderiv_eq_fderiv,ContinuousLinearMap.comp_apply,t,
    ContinuousLinearEquiv.coe_coe,ContinuousLinearEquiv.apply_symm_apply,
    Function.comp_def,τ,γ,deriv] using hchain.symm

/-- The original angular tangent is the actual native beta derivative, using
our proved family smoothness contracts, without large direct instance unfolding. -/
theorem boundaryAngularTangent_native_tangent (m : ℕ) (hm : 0<m) (z : Circle) :
    letI:=positiveChartedSpace m hm
    letI:=positive_isManifold m hm
    ∃v : TangentSpace (𝓡∂ 2) (positiveBoundaryCircle m hm z),
      mvfderiv (𝓡∂ 2) (Subtype.val : PositiveCarrier m hm→Space)
        (positiveBoundaryCircle m hm z) v=boundaryAngularTangent m hm z :=by
  let _ :=positiveChartedSpace m hm
  let _ :=positive_isManifold m hm
  have h:=circleAngularComposite_native_tangent (positiveBoundaryCircle m hm)
    (Subtype.val : PositiveCarrier m hm→Space) (positiveBoundaryCircle_contMDiff m hm)
    (positiveInclusion_contMDiff m hm) z
  simpa only [boundaryAngularTangent,positiveBoundaryCircle] using h
/-- Orthogonality of the original actual angular tangent reuses the closed
native-normal contract, with its genuine native beta derivative. -/
theorem boundaryAngularTangent_dotProduct_normal (m : ℕ) (hm : 0<m) (z : Circle) :
    dotProduct (positiveUnitNormal m hm (positiveBoundaryCircle m hm z))
      (boundaryAngularTangent m hm z)=0 :=by
  let _ :=positiveChartedSpace m hm
  let _ :=positive_isManifold m hm
  rcases boundaryAngularTangent_native_tangent m hm z with ⟨v,hv⟩
  rw [←hv]
  exact positiveUnitNormal_native_dotProduct_orthogonal m hm (positiveBoundaryCircle m hm z) v


/-- The ACTUAL original angular boundary tangent has zero normal derivative in
EVERY active native chart, using the whole original beta boundary theorem. -/
theorem boundaryAngularTangent_every_normal_zero (m : ℕ) (hm : 0<m)
    (a : PositiveAtlasIndex m hm) (z : Circle) (ha : z∈positiveBoundaryAtlasOpen m hm a) :
    ((fderiv ℝ (positiveRawForward m hm a) (finalBoundary m hm z))
      (boundaryAngularTangent m hm z)) 0=0 :=by
  let γ : ℝ→Circle:=fun t=>z*Circle.exp t
  have hγ : ContMDiff 𝓘(ℝ,ℝ) (𝓡 1) ∞ γ:=contMDiff_const.mul contMDiff_circleExp
  let g : ℝ→Space:=finalBoundary m hm∘γ
  have hG : ContDiff ℝ ∞ g:=((finalBoundary_contMDiff m hm).comp hγ).contDiff
  have hg : HasDerivAt g (boundaryAngularTangent m hm z) 0:=
    (hG.differentiable (by simp) 0).hasDerivAt
  have hγzero : γ 0=z:=by simp only [γ,Circle.exp_zero,mul_one]
  have hnear : ∀ᶠt in 𝓝 (0 : ℝ),γ t∈positiveBoundaryAtlasOpen m hm a:=
    ((positiveBoundaryAtlasOpen_isOpen m hm a).preimage hγ.continuous).eventually_mem
      (by change γ 0∈positiveBoundaryAtlasOpen m hm a
          simpa only [hγzero] using ha)
  have hw : finalBoundary m hm z∈positiveWorldOpen m hm a:=ha
  have hf : DifferentiableAt ℝ (positiveRawForward m hm a) (finalBoundary m hm z):=
    (((positiveRawForward_contDiffOn m hm a) _ hw).contDiffAt
      ((positiveWorldOpen_isOpen m hm a).mem_nhds hw)).differentiableAt (by simp)
  have hf' : HasFDerivAt (positiveRawForward m hm a)
      (fderiv ℝ (positiveRawForward m hm a) (finalBoundary m hm z)) (g 0):=by
    simpa only [g,Function.comp_def,hγzero] using hf.hasFDerivAt
  let P : E2→L[ℝ]ℝ:=PiLp.proj 2 (fun _ : Fin 2=>ℝ) 0
  have hP : HasFDerivAt P P (positiveRawForward m hm a (g 0)):=P.hasFDerivAt
  have hcomp:=hP.comp_hasDerivAt 0 (hf'.comp_hasDerivAt 0 hg)
  have hzero : (P∘(positiveRawForward m hm a∘g))=ᶠ[𝓝 (0 : ℝ)] (fun _ : ℝ=>0) :=by
    filter_upwards [hnear] with t ht
    exact positiveBoundaryCircle_rawForward_zero m hm a (γ t) ht
  have hconst : HasDerivAt (fun _ : ℝ=>(0 : ℝ)) (0 : ℝ) (0 : ℝ):=hasDerivAt_const (0 : ℝ) (0 : ℝ)
  have hcompZero : HasDerivAt (P∘(positiveRawForward m hm a∘g)) 0 (0 : ℝ):=
    hconst.congr_of_eventuallyEq hzero
  exact hcomp.unique hcompZero

/-- Actual strict inward normal and actual zero tangent normal establish
independence; no desired frame or orientation field is an input. -/
theorem positiveBoundaryInward_angular_linearIndependent (m : ℕ) (hm : 0<m) (z : Circle) :
    LinearIndependent ℝ ![positiveBoundaryInwardCandidate m hm z,boundaryAngularTangent m hm z] :=by
  classical
  rcases positiveBoundaryFiniteCover_spec m hm z with ⟨a,ha,hz⟩
  let P : E2→L[ℝ]ℝ:=PiLp.proj 2 (fun _ : Fin 2=>ℝ) 0
  let L : Space→L[ℝ]ℝ:=P.comp (fderiv ℝ (positiveRawForward m hm a) (finalBoundary m hm z))
  have hV : 0<L (positiveBoundaryInwardCandidate m hm z):=
    positiveBoundaryInwardCandidate_every_normal_positive m hm a z hz
  have hT : L (boundaryAngularTangent m hm z)=0:=boundaryAngularTangent_every_normal_zero m hm a z hz
  apply LinearIndependent.pair_iff.mpr
  intro s t h
  have hL:=congrArg L h
  have hs : s*L (positiveBoundaryInwardCandidate m hm z)=0:=by
    simpa only [map_add,map_smul,map_zero,smul_eq_mul,hT,mul_zero,add_zero] using hL
  have hs0 : s=0:=(mul_eq_zero.mp hs).resolve_right (ne_of_gt hV)
  have ht : t•boundaryAngularTangent m hm z=0:=by
    simpa only [hs0,zero_smul,zero_add] using h
  exact ⟨hs0,(smul_eq_zero.mp ht).resolve_right (boundaryAngularTangent_ne_zero m hm z)⟩

/-- Elementary real three-space fact used with our actual unit normal and
actual independent native tangent vectors. -/
theorem normal_tripleProduct_ne_zero (N V T : Space)
    (hNN : dotProduct N N=1) (hNV : dotProduct N V=0) (hNT : dotProduct N T=0)
    (hcross : crossProduct V T≠0) : dotProduct N (crossProduct V T)≠0 :=by
  intro hdet
  have hNcross : crossProduct N (crossProduct V T)=0:=by
    rw [cross_cross_eq_smul_sub_smul',hNT,dotProduct_comm V N,hNV]
    simp only [zero_smul,sub_self]
  have hCcross : crossProduct (crossProduct V T) N=0:=by
    rw [←cross_anticomm,hNcross,neg_zero]
  have h:=cross_cross_eq_smul_sub_smul (crossProduct V T) N N
  simp only [hCcross,map_zero,LinearMap.zero_apply,dotProduct_comm (crossProduct V T) N,
    hdet,hNN,zero_smul,one_smul,zero_sub] at h
  exact hcross (neg_eq_zero.mp h.symm)

/-- The true outward-first determinant, formed from SAME global N, the actual
finite PoU native inward vector, and the ORIGINAL angular tangent. -/
def positiveBoundaryFrameDet (m : ℕ) (hm : 0<m) (z : Circle) : ℝ:=
  dotProduct (positiveUnitNormal m hm (positiveBoundaryCircle m hm z))
    (crossProduct (-positiveBoundaryInwardCandidate m hm z) (boundaryAngularTangent m hm z))

theorem positiveBoundaryFrameDet_ne_zero (m : ℕ) (hm : 0<m) (z : Circle) :
    positiveBoundaryFrameDet m hm z≠0 :=by
  have hc : crossProduct (positiveBoundaryInwardCandidate m hm z) (boundaryAngularTangent m hm z)≠0:=
    crossProduct_ne_zero_iff_linearIndependent.mpr (positiveBoundaryInward_angular_linearIndependent m hm z)
  have hc' : crossProduct (-positiveBoundaryInwardCandidate m hm z) (boundaryAngularTangent m hm z)≠0:=by
    simpa only [map_neg,LinearMap.neg_apply,neg_ne_zero] using hc
  exact normal_tripleProduct_ne_zero _ _ _ (positiveUnitNormal_dotProduct_unit m hm _)
    (by simp only [dotProduct_neg,positiveBoundaryInwardCandidate_dotProduct_normal,neg_zero])
    (boundaryAngularTangent_dotProduct_normal m hm z) hc'


/-- SAME native inclusion tangent, written in actual band coordinates away
from the complete attaching axes; uses the proved genuine native World germ. -/
theorem positiveInclusion_native_band_tangent_coordinates (m : ℕ) (hm : 0<m) (p : Fin 2)
    (w : PositiveCarrier m hm) (hp : w.val∈bandImage m hm p) (ho : w.val∉attachingAxes m hm) :
    letI:=positiveChartedSpace m hm
    letI:=positive_isManifold m hm
    mvfderiv (𝓡∂ 2) (Subtype.val : PositiveCarrier m hm→Space) w=
      (fderiv ℝ (finalBand m hm p) (bandAmbientSource m hm p w.val)).comp
        (mvfderiv (𝓡∂ 2)
          (bandAmbientSource m hm p∘(Subtype.val : PositiveCarrier m hm→Space)) w) :=by
  let _ :=positiveChartedSpace m hm
  let _ :=positive_isManifold m hm
  let A : PositiveCarrier m hm→E2:=bandAmbientSource m hm p∘Subtype.val
  have hgerm : (finalBand m hm p∘A)=ᶠ[𝓝 w] (Subtype.val : PositiveCarrier m hm→Space):=
    finalBand_native_eventually_inclusion_off_axes m hm p w hp ho
  have hpoint : (finalBand m hm p∘A) w=w.val:=by
    change w∈{u : PositiveCarrier m hm | (finalBand m hm p∘A) u=u.val}
    exact mem_of_mem_nhds hgerm
  have hD : mfderiv (𝓡∂ 2) 𝓘(ℝ,Space) (finalBand m hm p∘A) w=
      mfderiv (𝓡∂ 2) 𝓘(ℝ,Space) (Subtype.val : PositiveCarrier m hm→Space) w:=by
    have h:=Filter.EventuallyEq.mfderiv_eq (I:=(𝓡∂ 2)) (I':=𝓘(ℝ,Space)) hgerm
    change _=ContinuousLinearMap.id ℝ Space ∘L _ at h
    ext v
    have hv:=congrArg (fun L=>L v) h
    exact hv
  have hJ : mvfderiv (𝓡∂ 2) (finalBand m hm p∘A) w=
      mvfderiv (𝓡∂ 2) (Subtype.val : PositiveCarrier m hm→Space) w:=by
    unfold mvfderiv
    rw [hD,hpoint]
  have hf : MDifferentiableAt 𝓘(ℝ,E2) 𝓘(ℝ,Space) (finalBand m hm p) (A w):=
    mdifferentiableAt_iff_differentiableAt.mpr ((finalBand_contDiff m hm p).differentiable (by simp) _)
  have hA : ContMDiff (𝓡∂ 2) 𝓘(ℝ,E2) ∞ A:=
    (bandAmbientSource_contDiff m hm p).contMDiff.comp (positiveInclusion_contMDiff m hm)
  have ha:=hA.mdifferentiableAt (x:=w) (by simp)
  rw [←hJ,mvfderiv_comp w hf ha,mvfderiv_eq_fderiv]
  rfl

/-- All literal attaching axes have actual raw height zero. -/
theorem attachingAxes_coordinate_two_zero (m : ℕ) (hm : 0<m) (w : Space)
    (hw : w∈attachingAxes m hm) : w 2=0 :=by
  rcases mem_iUnion.mp hw with ⟨a,ha⟩
  rcases ha with ⟨y,hy,hye⟩
  rw [←hye]
  rfl

/-- Every point of the FULL closed constant-profile rectangle is above height2,
so every first/last closed edge point genuinely lies away from all attaching axes. -/
theorem finalBand_closedHighCore_height_gt_two (m : ℕ) (hm : 0<m) (p : Fin 2) (x : E2)
    (hs : x 0∈Icc (firstClock m hm) (lastClock m hm)) (hu : |x 1|≤1) :
    2<finalBand m hm p x 2 :=by
  have hβ:=splitBeta_mem_Icc m hm (x 0)
  have hβabs : |splitBeta m hm (x 0)|≤1:=abs_le.mpr ⟨by linarith [hβ.1],hβ.2⟩
  have hsin:=Real.abs_sin_le_one (fullPhase m (x 0))
  have hpabs : |splitBeta m hm (x 0)*Real.sin (fullPhase m (x 0))|≤1:=by
    rw [abs_mul]
    calc |splitBeta m hm (x 0)| *|Real.sin (fullPhase m (x 0))|≤1*1:=
      mul_le_mul hβabs hsin (abs_nonneg _) (by norm_num)
      _=1:=one_mul 1
  have habs : |x 1*(splitBeta m hm (x 0)*Real.sin (fullPhase m (x 0)))|≤1:=by
    rw [abs_mul]
    calc |x 1| *|splitBeta m hm (x 0)*Real.sin (fullPhase m (x 0))|≤1*1:=
      mul_le_mul hu hpabs (abs_nonneg _) (by norm_num)
      _=1:=one_mul 1
  have hl : -1≤x 1*(splitBeta m hm (x 0)*Real.sin (fullPhase m (x 0))):=(abs_le.mp habs).1
  rw [finalBand_closedHighCore m hm p x hs hu,constantRibbon,familyRibbon_coordinate_two]
  have hH:=heightLevel_gt_three m hm
  dsimp only
  linarith

theorem finalBand_closedHighCore_not_attachingAxes (m : ℕ) (hm : 0<m) (p : Fin 2) (x : E2)
    (hs : x 0∈Icc (firstClock m hm) (lastClock m hm)) (hu : |x 1|≤1) :
    finalBand m hm p x∉attachingAxes m hm :=by
  intro ha
  have hz:=attachingAxes_coordinate_two_zero m hm (finalBand m hm p x) ha
  have hp:=finalBand_closedHighCore_height_gt_two m hm p x hs hu
  linarith


/-- Pure topological continuity of the literal three-coordinate cross product. -/
theorem cross3_continuous {X : Type*} [TopologicalSpace X] (f g : X→Space)
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun x=>cross3 (f x) (g x)) :=by
  apply continuous_pi
  intro i
  fin_cases i
  · change Continuous (fun x=>f x 1*g x 2-f x 2*g x 1)
    exact (((continuous_apply 1).comp hf).mul ((continuous_apply 2).comp hg)).sub
      (((continuous_apply 2).comp hf).mul ((continuous_apply 1).comp hg))
  · change Continuous (fun x=>f x 2*g x 0-f x 0*g x 2)
    exact (((continuous_apply 2).comp hf).mul ((continuous_apply 0).comp hg)).sub
      (((continuous_apply 0).comp hf).mul ((continuous_apply 2).comp hg))
  · change Continuous (fun x=>f x 0*g x 1-f x 1*g x 0)
    exact (((continuous_apply 0).comp hf).mul ((continuous_apply 1).comp hg)).sub
      (((continuous_apply 1).comp hf).mul ((continuous_apply 0).comp hg))

theorem dot3_continuous {X : Type*} [TopologicalSpace X] (f g : X→Space)
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun x=>dot3 (f x) (g x)) :=by
  unfold dot3
  apply continuous_finsetSum
  intro i hi
  exact ((continuous_apply i).comp hf).mul ((continuous_apply i).comp hg)

theorem positiveBoundaryFrameDet_continuous (m : ℕ) (hm : 0<m) :
    Continuous (positiveBoundaryFrameDet m hm) :=by
  have hN:=(positiveUnitNormal_continuous m hm).comp (positiveBoundaryCircle_continuous m hm)
  have hV:=(positiveBoundaryInwardCandidate_contMDiff m hm).continuous.neg
  have hT:=(boundaryAngularTangent_contMDiff m hm).continuous
  change Continuous (fun z=>dot3 (positiveUnitNormal m hm (positiveBoundaryCircle m hm z))
    (cross3 (-positiveBoundaryInwardCandidate m hm z) (boundaryAngularTangent m hm z)))
  exact dot3_continuous _ _ hN (cross3_continuous _ _ hV hT)

/-- Standard connectedness sign propagation; the actual family caller must
supply a PROVED literal geometric core calibration, rather than an input field. -/
theorem continuous_nonzero_positive_on_connected {X : Type*} [TopologicalSpace X]
    [PreconnectedSpace X] (f : X→ℝ) (hf : Continuous f) (hne : ∀x,f x≠0)
    (a : X) (ha : 0<f a) : ∀x,0<f x :=by
  intro x
  by_contra hx
  have hinterval : (0 : ℝ)∈Icc (f x) (f a):=⟨le_of_not_gt hx,ha.le⟩
  have hzero : (0 : ℝ)∈f ''(univ : Set X):=
    (isPreconnected_univ.intermediate_value (mem_univ x) (mem_univ a) hf.continuousOn) hinterval
  rcases hzero with ⟨y,hy,hye⟩
  exact hne y hye

/-- The retained literal ambient normal equality also retains its ACTUAL
ordinary differential; this is stronger than inferring it from World membership. -/
theorem positiveRawForward_normal_fderiv (m : ℕ) (hm : 0<m) (a : PositiveAtlasIndex m hm)
    (w : Space) (hw : w∈positiveWorldOpen m hm a) (V : Space) :
    ((fderiv ℝ (positiveRawForward m hm a) w) V) 0=
      (fderiv ℝ (positiveRawNormalValue m hm a) w) V :=by
  let P : E2→L[ℝ]ℝ:=PiLp.proj 2 (fun _ : Fin 2=>ℝ) 0
  have hfn : P∘positiveRawForward m hm a=positiveRawNormalValue m hm a:=by
    ext x
    change positiveAmbientChart m hm a x 1=positiveRawNormalValue m hm a x
    exact (positiveAmbientChart_spec m hm a).2.1 x
  have hf : DifferentiableAt ℝ (positiveRawForward m hm a) w:=
    (((positiveRawForward_contDiffOn m hm a) w hw).contDiffAt
      ((positiveWorldOpen_isOpen m hm a).mem_nhds hw)).differentiableAt (by simp)
  have hP : HasFDerivAt P P (positiveRawForward m hm a w):=P.hasFDerivAt
  have h:=hP.comp w hf.hasFDerivAt
  rw [hfn] at h
  have he:=congrArg (fun L=>L V) h.fderiv
  exact he.symm

/-- The actual band chart's normal derivative is the literal signed transverse
band coordinate derivative, without metric orthogonality/unit-column assumptions. -/
theorem bandRawForward_normal_fderiv (m : ℕ) (hm : 0<m) (b : BandOffAxis m hm)
    (w : Space) (hw : w∈positiveWorldOpen m hm (Sum.inr (Sum.inl b))) (V : Space) :
    ((fderiv ℝ (positiveRawForward m hm (Sum.inr (Sum.inl b))) w) V) 0=
      bandCoordinateSlope b.2.val*((fderiv ℝ (bandAmbientSource m hm b.1) w) V) 1 :=by
  rw [positiveRawForward_normal_fderiv m hm (Sum.inr (Sum.inl b)) w hw V]
  let Q : E2→L[ℝ]ℝ:=PiLp.proj 2 (fun _ : Fin 2=>ℝ) 1
  have hA:=(bandAmbientSource_contDiff m hm b.1).differentiable (by simp) w
  have hQ : HasFDerivAt Q Q (bandAmbientSource m hm b.1 w):=Q.hasFDerivAt
  have hscalar:=(hQ.comp w hA.hasFDerivAt).const_mul (bandCoordinateSlope b.2.val)
  have hwhole:=hscalar.const_add (bandCoordinateShift b.2.val)
  have h : HasFDerivAt (positiveRawNormalValue m hm (Sum.inr (Sum.inl b)))
      (bandCoordinateSlope b.2.val•Q.comp (fderiv ℝ (bandAmbientSource m hm b.1) w)) w:=hwhole
  rw [h.fderiv]
  rfl


/-- Exact physical box/strand orientation identity from the actual finite dictionary. -/
theorem boundaryPhysicalOrientation_identity (p i : Fin 2) :
    boxOrientation (physicalBoxTraversal p i)= -bandOrientationSign p*strandSign i :=by
  fin_cases p <;>fin_cases i <;>
    norm_num [physicalBoxTraversal,boxOrientation,bandOrientationSign,strandSign]

theorem bandCoordinateSlope_ribbonEdge (i : Fin 2) (s : ℝ) :
    bandCoordinateSlope (ribbonEdge i s)= -strandSign i :=by
  fin_cases i <;>norm_num [bandCoordinateSlope,ribbonEdge,strandSign]

theorem bandOrientationSign_sq (p : Fin 2) : (bandOrientationSign p)^2=1 :=by
  fin_cases p <;>norm_num [bandOrientationSign,strandSign]

theorem bandAmbientSource_finalBand_fderiv (m : ℕ) (hm : 0<m) (p : Fin 2) (x : E2) :
    (fderiv ℝ (bandAmbientSource m hm p) (finalBand m hm p x)).comp
      (fderiv ℝ (finalBand m hm p) x)=ContinuousLinearMap.id ℝ E2 :=by
  have hfn : bandAmbientSource m hm p∘finalBand m hm p=(id : E2→E2):=
    funext (bandAmbientSource_finalBand m hm p)
  have hA:=(bandAmbientSource_contDiff m hm p).differentiable (by simp) (finalBand m hm p x)
  have hF:=(finalBand_contDiff m hm p).differentiable (by simp) x
  have h:=fderiv_comp x hA hF
  rw [hfn,fderiv_id] at h
  exact h.symm

/-- Actual closed-core band point with the proved trim and full-axis guards. -/
def closedHighCoreBandOffAxis (m : ℕ) (hm : 0<m) (p i : Fin 2) (s : ℝ)
    (hs : s∈Icc (firstClock m hm) (lastClock m hm)) : BandOffAxis m hm:=
  ⟨p,⟨ribbonEdge i s,
    closedHighCore_mem_trimmedBandSource m hm _ (ribbonEdge_closedHighCore_clock m hm i s hs)
      (ribbonEdge_closedHighCore_transverse i s),
    finalBand_closedHighCore_not_attachingAxes m hm p _ (ribbonEdge_closedHighCore_clock m hm i s hs)
      (ribbonEdge_closedHighCore_transverse i s)⟩⟩

def closedHighCoreBandAtlasIndex (m : ℕ) (hm : 0<m) (p i : Fin 2) (s : ℝ)
    (hs : s∈Icc (firstClock m hm) (lastClock m hm)) : PositiveAtlasIndex m hm:=
  Sum.inr (Sum.inl (closedHighCoreBandOffAxis m hm p i s hs))

theorem closedHighCoreBandAtlasIndex_source (m : ℕ) (hm : 0<m) (p i : Fin 2) (s : ℝ)
    (hs : s∈Icc (firstClock m hm) (lastClock m hm)) :
    closedHighCoreCircleSource m p i s∈positiveBoundaryAtlasOpen m hm
      (closedHighCoreBandAtlasIndex m hm p i s hs) :=by
  let a:=closedHighCoreBandAtlasIndex m hm p i s hs
  have he : positiveAtlasPoint m hm a=
      positiveBoundaryCircle m hm (closedHighCoreCircleSource m p i s):=by
    apply Subtype.ext
    change finalBand m hm p (ribbonEdge i s)=finalBoundary m hm (closedHighCoreCircleSource m p i s)
    have h:=congrArg (fun w : PositiveCarrier m hm=>w.val) (positiveBoundaryCircle_closedHighCore m hm p i s hs)
    exact h.symm
  change positiveBoundaryCircle m hm (closedHighCoreCircleSource m p i s)∈(positiveNativeChart m hm a).source
  rw [←he]
  exact positiveNativeChart_mem_source m hm a

/-- The ACTUAL inward candidate on the FULL closed core has real constant-ribbon
coordinate representation, with its actual signed transverse coefficient positive.
All coefficients are computed from our genuine ambient inverse; none is an input. -/
theorem positiveBoundaryInwardCandidate_closedHighCore_coordinates (m : ℕ) (hm : 0<m)
    (p i : Fin 2) (s : ℝ) (hs : s∈Icc (firstClock m hm) (lastClock m hm)) :
    let z:=closedHighCoreCircleSource m p i s
    let x:=ribbonEdge i s
    let q:=(fderiv ℝ (bandAmbientSource m hm p) (finalBand m hm p x))
      (positiveBoundaryInwardCandidate m hm z)
    positiveBoundaryInwardCandidate m hm z=
      (fderiv ℝ (constantRibbon m hm p (heightLevel m hm)) x) q ∧
      0<(-strandSign i)*q 1 :=by
  let _ :=positiveChartedSpace m hm
  let _ :=positive_isManifold m hm
  let z:=closedHighCoreCircleSource m p i s
  let x:=ribbonEdge i s
  let w : PositiveCarrier m hm:=positiveBoundaryCircle m hm z
  let b:=closedHighCoreBandOffAxis m hm p i s hs
  let a:=closedHighCoreBandAtlasIndex m hm p i s hs
  have hx : x 0∈Icc (firstClock m hm) (lastClock m hm):=ribbonEdge_closedHighCore_clock m hm i s hs
  have hu : |x 1|≤1:=ribbonEdge_closedHighCore_transverse i s
  have hW : w.val=finalBand m hm p x:=
    congrArg (fun u : PositiveCarrier m hm=>u.val) (positiveBoundaryCircle_closedHighCore m hm p i s hs)
  have hp : w.val∈bandImage m hm p:=by
    rw [hW]
    exact mem_image_of_mem _ (closedHighCore_mem_trimmedBandSource m hm x hx hu)
  have ho : w.val∉attachingAxes m hm:=by
    rw [hW]
    exact finalBand_closedHighCore_not_attachingAxes m hm p x hx hu
  rcases positiveBoundaryInwardCandidate_native_tangent m hm z with ⟨v,hv⟩
  let qN : E2:=mvfderiv (𝓡∂ 2)
    (bandAmbientSource m hm p∘(Subtype.val : PositiveCarrier m hm→Space)) w v
  have hJ:=congrArg (fun L=>L v) (positiveInclusion_native_band_tangent_coordinates m hm p w hp ho)
  change mvfderiv (𝓡∂ 2) (Subtype.val : PositiveCarrier m hm→Space) w v=
    (fderiv ℝ (finalBand m hm p) (bandAmbientSource m hm p w.val)) qN at hJ
  rw [hv,hW,bandAmbientSource_finalBand] at hJ
  have hInv:=congrArg (fun L=>L qN) (bandAmbientSource_finalBand_fderiv m hm p x)
  change (fderiv ℝ (bandAmbientSource m hm p) (finalBand m hm p x))
    ((fderiv ℝ (finalBand m hm p) x) qN)=qN at hInv
  rw [←hJ] at hInv
  have hRep:=hJ
  rw [←hInv,finalBand_fderiv_closedHighCore m hm p x hx hu] at hRep
  refine ⟨hRep,?_⟩
  have hz : z∈positiveBoundaryAtlasOpen m hm a:=closedHighCoreBandAtlasIndex_source m hm p i s hs
  have hw : w.val∈positiveWorldOpen m hm a:=by
    change w∈(positiveNativeChart m hm a).source at hz
    rw [positiveNativeChart_source] at hz
    exact hz
  have hnormal:=bandRawForward_normal_fderiv m hm b w.val hw (positiveBoundaryInwardCandidate m hm z)
  have hpos:=positiveBoundaryInwardCandidate_every_normal_positive m hm a z hz
  change ((fderiv ℝ (positiveRawForward m hm a) w.val) (positiveBoundaryInwardCandidate m hm z)) 0=
    bandCoordinateSlope (ribbonEdge i s)*
      ((fderiv ℝ (bandAmbientSource m hm p) w.val) (positiveBoundaryInwardCandidate m hm z)) 1 at hnormal
  change 0<((fderiv ℝ (positiveRawForward m hm a) w.val) (positiveBoundaryInwardCandidate m hm z)) 0 at hpos
  rw [hnormal,bandCoordinateSlope_ribbonEdge,hW] at hpos
  exact hpos

/-- Exact ordered-frame algebra for the true ribbon columns; no metric
orthogonality or unit-length column is assumed. -/
theorem orderedRibbonFrame_formula (U W : Space) (κ a b c : ℝ) :
    dot3 (normalized3 (κ•cross3 U W)) (cross3 (-(a•U+b•W)) (c•U))=
      (Real.sqrt (dot3 (κ•cross3 U W) (κ•cross3 U W)))⁻¹*
        κ*b*c*dot3 (cross3 U W) (cross3 U W) :=by
  simp [normalized3,dot3,cross3,Fin.sum_univ_succ]
  ring

/-- Generic algebraic positivity applied later to PROVED actual native band
coefficients.  The actual geometric family theorem has only m/hm/closed-clock inputs. -/
theorem orderedRibbonFrame_positive (U W : Space) (κ a b c : ℝ)
    (hC : cross3 U W≠0) (hκ : κ≠0) (hcoef : 0<κ*b*c) :
    0<dot3 (normalized3 (κ•cross3 U W)) (cross3 (-(a•U+b•W)) (c•U)) :=by
  have hDot:=dot3_self_pos_of_ne_zero (cross3 U W) hC
  have hκC : κ•cross3 U W≠0:=(smul_ne_zero hκ hC)
  have hNorm:=Real.sqrt_pos.mpr (dot3_self_pos_of_ne_zero (κ•cross3 U W) hκC)
  have hp:=mul_pos (inv_pos.mpr hNorm) hcoef
  have hfull:=mul_pos hp hDot
  rw [orderedRibbonFrame_formula]
  simpa only [mul_assoc] using hfull


/-- Actual two-coordinate basis expansion, used with the actual inverse coefficient q. -/
theorem E2_basisExpansion (q : E2) : q=
    q 0•EuclideanSpace.basisFun (Fin 2) ℝ 0+q 1•EuclideanSpace.basisFun (Fin 2) ℝ 1 :=by
  ext i
  fin_cases i <;>simp [EuclideanSpace.basisFun_apply]

/-- The actual physical original-clock dictionary calibrates the true outward-first
frame on the ENTIRE closed high core, including every first/last clock endpoint. -/
theorem positiveBoundaryFrameDet_closedHighCore_pos (m : ℕ) (hm : 0<m) (p i : Fin 2) (s : ℝ)
    (hs : s∈Icc (firstClock m hm) (lastClock m hm)) :
    0<positiveBoundaryFrameDet m hm (closedHighCoreCircleSource m p i s) :=by
  let z:=closedHighCoreCircleSource m p i s
  let x:=ribbonEdge i s
  let U : Space:=(fderiv ℝ (constantRibbon m hm p (heightLevel m hm)) x) (EuclideanSpace.basisFun (Fin 2) ℝ 0)
  let W : Space:=(fderiv ℝ (constantRibbon m hm p (heightLevel m hm)) x) (EuclideanSpace.basisFun (Fin 2) ℝ 1)
  let κ:=bandOrientationSign p
  let d : ℝ:=period m/(2*Real.pi)
  let c : ℝ:=d*boxOrientation (physicalBoxTraversal p i)
  let q : E2:=(fderiv ℝ (bandAmbientSource m hm p) (finalBand m hm p x))
    (positiveBoundaryInwardCandidate m hm z)
  have hc:=positiveBoundaryInwardCandidate_closedHighCore_coordinates m hm p i s hs
  change positiveBoundaryInwardCandidate m hm z=
    (fderiv ℝ (constantRibbon m hm p (heightLevel m hm)) x) q ∧0<(-strandSign i)*q 1 at hc
  have hRep : positiveBoundaryInwardCandidate m hm z=q 0•U+q 1•W:=by
    calc positiveBoundaryInwardCandidate m hm z=
        (fderiv ℝ (constantRibbon m hm p (heightLevel m hm)) x) q:=hc.1
      _= (fderiv ℝ (constantRibbon m hm p (heightLevel m hm)) x)
          (q 0•EuclideanSpace.basisFun (Fin 2) ℝ 0+
           q 1•EuclideanSpace.basisFun (Fin 2) ℝ 1) :=
        congrArg (fderiv ℝ (constantRibbon m hm p (heightLevel m hm)) x)
          (E2_basisExpansion q)
      _=q 0•U+q 1•W:=by rw [map_add,map_smul,map_smul]
  have hN : positiveUnitNormal m hm (positiveBoundaryCircle m hm z)=normalized3 (κ•cross3 U W):=
    positiveUnitNormal_boundary_closedHighCore m hm p i s hs
  have hT : boundaryAngularTangent m hm z=c•U:=boundaryAngularTangent_closedHighCore m hm p i s hs
  have hx:=ribbonEdge_closedHighCore_clock m hm i s hs
  have hu:=ribbonEdge_closedHighCore_transverse i s
  have hC : cross3 U W≠0:=by
    have h:=bandTangentCross_ne_zero m hm p x
    unfold bandTangentCross at h
    rw [finalBand_fderiv_closedHighCore m hm p x hx hu] at h
    exact h
  have hd : 0<d:=div_pos (period_pos m) (mul_pos (by norm_num) Real.pi_pos)
  have hκ2 : κ^2=1:=bandOrientationSign_sq p
  have hcoef : 0<κ*q 1*c:=by
    have he : κ*q 1*c=d*((-strandSign i)*q 1):=by
      calc
        κ*q 1*c=d*κ^2*((-strandSign i)*q 1):=by
          dsimp only [c,κ]
          rw [boundaryPhysicalOrientation_identity]
          ring
        _=d*((-strandSign i)*q 1):=by rw [hκ2,mul_one]
    rw [he]
    exact mul_pos hd hc.2
  change 0<dot3 (positiveUnitNormal m hm (positiveBoundaryCircle m hm z))
    (cross3 (-positiveBoundaryInwardCandidate m hm z) (boundaryAngularTangent m hm z))
  rw [hN,hRep,hT]
  exact orderedRibbonFrame_positive U W κ (q 0) (q 1) c hC (bandOrientationSign_ne_zero p) hcoef

/-- Actual every-z positive outward-first frame of the ORIGINAL Circle.  Its
sign follows from a genuine closed-core calibration and connectedness, not a supplied field. -/
theorem positiveBoundaryFrameDet_pos (m : ℕ) (hm : 0<m) (z : Circle) :
    0<positiveBoundaryFrameDet m hm z :=by
  have hs : firstClock m hm∈Icc (firstClock m hm) (lastClock m hm):=
    ⟨le_refl _,firstClock_le_lastClock m hm⟩
  exact continuous_nonzero_positive_on_connected (positiveBoundaryFrameDet m hm)
    (positiveBoundaryFrameDet_continuous m hm) (positiveBoundaryFrameDet_ne_zero m hm)
    (closedHighCoreCircleSource m 0 0 (firstClock m hm))
    (positiveBoundaryFrameDet_closedHighCore_pos m hm 0 0 (firstClock m hm) hs) z

/-- The actual tangent-bundle fiber coordinate is the actual differential of
its preferred extended chart, without replacing the native fiber by a raw alias. -/
theorem nativeHalfSpace_trivialization_snd {M : Type*} [TopologicalSpace M]
    [ChartedSpace NativeHalfSpace M] [IsManifold (𝓡∂ 2) ∞ M]
    (x y : M) (v : TangentSpace (𝓡∂ 2) y) (hy : y∈(chartAt NativeHalfSpace x).source) :
    (trivializationAt E2 (TangentSpace (𝓡∂ 2)) x ⟨y,v⟩).2=
      mvfderiv (𝓡∂ 2) (extChartAt (𝓡∂ 2) x) y v :=by
  have hd : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ,E2) (extChartAt (𝓡∂ 2) x) y:=
    mdifferentiableAt_extChartAt hy
  rw [TangentBundle.trivializationAt_apply]
  have h:=(congrArg (fun L=>L v) hd.mvfderiv).symm
  simp only [writtenInExtChartAt,mfld_simps] at h ⊢
  convert! h using 1

/-- The witness is selected from the proved actual inclusion-image equation.
Its smoothness is subsequently proved in actual tangent-bundle charts. -/
def positiveBoundaryInwardNative (m : ℕ) (hm : 0<m) (z : Circle) :
    letI:=positiveChartedSpace m hm
    TangentSpace (𝓡∂ 2) (positiveBoundaryCircle m hm z) :=by
  let _:=positiveChartedSpace m hm
  let _:=positive_isManifold m hm
  exact Classical.choose (positiveBoundaryInwardCandidate_native_tangent m hm z)

theorem positiveBoundaryInwardNative_image (m : ℕ) (hm : 0<m) (z : Circle) :
    letI:=positiveChartedSpace m hm
    letI:=positive_isManifold m hm
    mvfderiv (𝓡∂ 2) (Subtype.val : PositiveCarrier m hm→Space)
      (positiveBoundaryCircle m hm z) (positiveBoundaryInwardNative m hm z)=
        positiveBoundaryInwardCandidate m hm z :=by
  let _:=positiveChartedSpace m hm
  let _:=positive_isManifold m hm
  exact Classical.choose_spec (positiveBoundaryInwardCandidate_native_tangent m hm z)

def positiveBoundaryInwardNativeSection (m : ℕ) (hm : 0<m) (z : Circle) :
    letI:=positiveChartedSpace m hm
    TangentBundle (𝓡∂ 2) (PositiveCarrier m hm) :=by
  let _:=positiveChartedSpace m hm
  exact ⟨positiveBoundaryCircle m hm z,positiveBoundaryInwardNative m hm z⟩

/-- Every written native chart computes the selected actual inward fiber by
its genuine raw forward Jacobian and the SAME actual ambient candidate. -/
theorem positiveBoundaryInwardNative_chart_coordinate (m : ℕ) (hm : 0<m)
    (a : PositiveAtlasIndex m hm) (z : Circle) (hz : z∈positiveBoundaryAtlasOpen m hm a) :
    letI:=positiveChartedSpace m hm
    letI:=positive_isManifold m hm
    mvfderiv (𝓡∂ 2) ((positiveNativeChart m hm a).extend (𝓡∂ 2))
      (positiveBoundaryCircle m hm z) (positiveBoundaryInwardNative m hm z)=
        (fderiv ℝ (positiveRawForward m hm a) (positiveBoundaryCircle m hm z : Space))
          (positiveBoundaryInwardCandidate m hm z) :=by
  let _:=positiveChartedSpace m hm
  let _:=positive_isManifold m hm
  rw [positiveNativeChart_extended_mvfderiv m hm a (positiveBoundaryCircle m hm z) hz,
    ContinuousLinearMap.comp_apply,positiveBoundaryInwardNative_image]

/-- The actual PoU vector is a genuine smooth tangent-bundle field ALONG the
original boundary parametrization, including all closed-axis endpoints. -/
theorem positiveBoundaryInwardNativeSection_contMDiff (m : ℕ) (hm : 0<m) :
    letI:=positiveChartedSpace m hm
    letI:=positive_isManifold m hm
    ContMDiff (𝓡 1) ((𝓡∂ 2).prod 𝓘(ℝ,E2)) ∞
      (positiveBoundaryInwardNativeSection m hm) :=by
  let _:=positiveChartedSpace m hm
  let _:=positive_isManifold m hm
  intro z₀
  let w₀:=positiveBoundaryCircle m hm z₀
  let a:=positiveSelectedIndex m hm w₀
  have ha : z₀∈positiveBoundaryAtlasOpen m hm a:=positiveSelectedIndex_mem_source m hm w₀
  have hU : IsOpen (positiveBoundaryAtlasOpen m hm a):=positiveBoundaryAtlasOpen_isOpen m hm a
  have hr : (w₀ : Space)∈positiveWorldOpen m hm a:=by
    exact ha
  have hDf : ContDiffAt ℝ ∞ (fderiv ℝ (positiveRawForward m hm a)) (w₀ : Space):=
    ((positiveRawForward_contDiffOn m hm a).fderiv_of_isOpen
      (positiveWorldOpen_isOpen m hm a) (by simp)).contDiffAt
        ((positiveWorldOpen_isOpen m hm a).mem_nhds hr)
  have hβraw : ContMDiff (𝓡 1) 𝓘(ℝ,Space) ∞
      (fun z : Circle=>(positiveBoundaryCircle m hm z : Space)):=
    (positiveInclusion_contMDiff m hm).comp (positiveBoundaryCircle_contMDiff m hm)
  have hcoord : ContMDiffAt (𝓡 1) 𝓘(ℝ,E2) ∞
      (fun z : Circle=>(fderiv ℝ (positiveRawForward m hm a)
        (positiveBoundaryCircle m hm z : Space)) (positiveBoundaryInwardCandidate m hm z)) z₀:=
    (hDf.comp_contMDiffAt (f:=fun z : Circle=>(positiveBoundaryCircle m hm z : Space))
      (x:=z₀) (hβraw.contMDiffAt (x:=z₀))).clm_apply
      (positiveBoundaryInwardCandidate_contMDiff m hm).contMDiffAt
  apply Bundle.contMDiffAt_totalSpace.mpr
  refine ⟨(positiveBoundaryCircle_contMDiff m hm).contMDiffAt,?_⟩
  apply hcoord.congr_of_eventuallyEq
  filter_upwards [hU.mem_nhds ha] with z hz
  have hs : positiveBoundaryCircle m hm z∈(chartAt NativeHalfSpace w₀).source:=hz
  change (trivializationAt E2 (TangentSpace (𝓡∂ 2)) w₀
    ⟨positiveBoundaryCircle m hm z,positiveBoundaryInwardNative m hm z⟩).2=_
  rw [nativeHalfSpace_trivialization_snd w₀ (positiveBoundaryCircle m hm z)
    (positiveBoundaryInwardNative m hm z) hs]
  exact positiveBoundaryInwardNative_chart_coordinate m hm a z hz

theorem positiveBoundaryInwardNative_every_normal_positive (m : ℕ) (hm : 0<m)
    (a : PositiveAtlasIndex m hm) (z : Circle) (hz : z∈positiveBoundaryAtlasOpen m hm a) :
    letI:=positiveChartedSpace m hm
    letI:=positive_isManifold m hm
    0<(mvfderiv (𝓡∂ 2) ((positiveNativeChart m hm a).extend (𝓡∂ 2))
      (positiveBoundaryCircle m hm z) (positiveBoundaryInwardNative m hm z)) 0 :=by
  let _:=positiveChartedSpace m hm
  let _:=positive_isManifold m hm
  rw [positiveBoundaryInwardNative_chart_coordinate m hm a z hz]
  exact positiveBoundaryInwardCandidate_every_normal_positive m hm a z hz

abbrev PositiveCoreIndex:=Fin 2×Fin 2

def positiveClosedCoreSet (m : ℕ) (hm : 0<m) (k : PositiveCoreIndex) : Set Circle:=
  closedHighCoreCircleSource m k.1 k.2 ''Icc (firstClock m hm) (lastClock m hm)

theorem closedHighCoreCircleSource_continuous (m : ℕ) (p i : Fin 2) :
    Continuous (closedHighCoreCircleSource m p i) :=by
  have hs : ContDiff ℝ ∞ (fun s : ℝ=>2*Real.pi/period m*traversalClock m (physicalBoxTraversal p i) s):=
    contDiff_const.mul (DoubleTwistSeifertSourcePieces.traversalClock_smooth m (physicalBoxTraversal p i))
  exact (contMDiff_circleExp.comp hs.contMDiff).continuous

theorem positiveClosedCoreSet_isCompact (m : ℕ) (hm : 0<m) (k : PositiveCoreIndex) :
    IsCompact (positiveClosedCoreSet m hm k):=
  isCompact_Icc.image (closedHighCoreCircleSource_continuous m k.1 k.2)

theorem positiveClosedCoreSet_isClosed (m : ℕ) (hm : 0<m) (k : PositiveCoreIndex) :
    IsClosed (positiveClosedCoreSet m hm k):=(positiveClosedCoreSet_isCompact m hm k).isClosed

theorem positiveClosedCoreSet_band (m : ℕ) (hm : 0<m) (k : PositiveCoreIndex) (z : Circle)
    (hz : z∈positiveClosedCoreSet m hm k) :
    (positiveBoundaryCircle m hm z : Space)∈bandImage m hm k.1 ∧
      (positiveBoundaryCircle m hm z : Space)∉attachingAxes m hm ∧
      2<(positiveBoundaryCircle m hm z : Space) 2 :=by
  rcases hz with ⟨s,hs,rfl⟩
  rw [positiveBoundaryCircle_closedHighCore m hm k.1 k.2 s hs]
  have hx:=ribbonEdge_closedHighCore_clock m hm k.2 s hs
  have hu:=ribbonEdge_closedHighCore_transverse k.2 s
  exact ⟨⟨ribbonEdge k.2 s,closedHighCore_mem_trimmedBandSource m hm _ hx hu,rfl⟩,
    finalBand_closedHighCore_not_attachingAxes m hm k.1 _ hx hu,
    finalBand_closedHighCore_height_gt_two m hm k.1 _ hx hu⟩

theorem positiveClosedCoreSet_pairwise_disjoint (m : ℕ) (hm : 0<m) :
    Pairwise (fun k l : PositiveCoreIndex=>Disjoint (positiveClosedCoreSet m hm k) (positiveClosedCoreSet m hm l)) :=by
  intro k l hkl
  apply Set.disjoint_left.mpr
  intro z hk hl
  by_cases hp : k.1=l.1
  · rcases hk with ⟨s,hs,hsz⟩
    rcases hl with ⟨t,ht,htz⟩
    have hw : positiveBoundaryCircle m hm (closedHighCoreCircleSource m k.1 k.2 s)=
        positiveBoundaryCircle m hm (closedHighCoreCircleSource m l.1 l.2 t):=by rw [hsz,htz]
    rw [positiveBoundaryCircle_closedHighCore m hm k.1 k.2 s hs,
      positiveBoundaryCircle_closedHighCore m hm l.1 l.2 t ht] at hw
    have hraw:=congrArg (fun w : PositiveCarrier m hm=>w.val) hw
    change finalBand m hm k.1 (ribbonEdge k.2 s)=finalBand m hm l.1 (ribbonEdge l.2 t) at hraw
    rw [←hp] at hraw
    have he:=(finalBand_injective m hm k.1) hraw
    have hi : strandSign k.2=strandSign l.2:=congrArg (fun x : E2=>x 1) he
    exact hkl (Prod.ext hp (strandSign_injective hi))
  · exact Set.disjoint_left.mp (bandImages_pairwise_disjoint m hm hp)
      (positiveClosedCoreSet_band m hm k z hk).1 (positiveClosedCoreSet_band m hm l z hl).1

/-- Actual native core-edge charts, additionally restricted by the proved whole
band exclusion and actual positive height. This retains the guards forgotten by
an arbitrary normal-form choice, and includes the FULL closed clock interval. -/
def positiveCoreEdgeOpen (m : ℕ) (hm : 0<m) (k : PositiveCoreIndex) : Set Circle:=
  (⋃s : ↥(Icc (firstClock m hm) (lastClock m hm)),positiveBoundaryAtlasOpen m hm
    (closedHighCoreBandAtlasIndex m hm k.1 k.2 s.val s.property)) ∩
    (fun z : Circle=>(positiveBoundaryCircle m hm z : Space)) ⁻¹'bandAwayOpen m hm k.1 ∩
    {z : Circle | 1<(positiveBoundaryCircle m hm z : Space) 2}

theorem positiveCoreEdgeOpen_isOpen (m : ℕ) (hm : 0<m) (k : PositiveCoreIndex) :
    IsOpen (positiveCoreEdgeOpen m hm k) :=by
  have hβ : Continuous (fun z : Circle=>(positiveBoundaryCircle m hm z : Space)):=
    continuous_subtype_val.comp (positiveBoundaryCircle_continuous m hm)
  exact ((isOpen_iUnion fun s=>positiveBoundaryAtlasOpen_isOpen m hm _).inter
    ((bandAwayOpen_isOpen m hm k.1).preimage hβ)).inter
      (isOpen_lt continuous_const ((continuous_apply 2).comp hβ))

theorem positiveClosedCoreSet_subset_open (m : ℕ) (hm : 0<m) (k : PositiveCoreIndex) :
    positiveClosedCoreSet m hm k⊆positiveCoreEdgeOpen m hm k :=by
  intro z hz
  have hband:=positiveClosedCoreSet_band m hm k z hz
  rcases hz with ⟨s,hs,rfl⟩
  refine ⟨⟨mem_iUnion.mpr ⟨⟨s,hs⟩,closedHighCoreBandAtlasIndex_source m hm k.1 k.2 s hs⟩,?_⟩,?_⟩
  · change (positiveBoundaryCircle m hm (closedHighCoreCircleSource m k.1 k.2 s) : Space)∈bandAwayOpen m hm k.1
    rw [positiveBoundaryCircle_closedHighCore m hm k.1 k.2 s hs]
    exact bandAwayOpen_mem m hm k.1 _
      (closedHighCore_mem_trimmedBandSource m hm _ (ribbonEdge_closedHighCore_clock m hm k.2 s hs)
        (ribbonEdge_closedHighCore_transverse k.2 s))
      (finalBand_closedHighCore_not_attachingAxes m hm k.1 _ (ribbonEdge_closedHighCore_clock m hm k.2 s hs)
        (ribbonEdge_closedHighCore_transverse k.2 s))
  · exact lt_trans (by norm_num) hband.2.2

/-- Genuine whole World membership and the actual endpoint-safe axis exclusion. -/
theorem positiveCoreEdgeOpen_geometry (m : ℕ) (hm : 0<m) (k : PositiveCoreIndex) (z : Circle)
    (hz : z∈positiveCoreEdgeOpen m hm k) :
    (positiveBoundaryCircle m hm z : Space)∈bandImage m hm k.1 ∧
      (positiveBoundaryCircle m hm z : Space)∉attachingAxes m hm :=by
  refine ⟨(bandAwayOpen_world_iff m hm k.1 _ hz.1.2).mp (positiveBoundaryCircle m hm z).property,?_⟩
  intro haxis
  have hzero:=attachingAxes_coordinate_two_zero m hm _ haxis
  have hh : 1<(positiveBoundaryCircle m hm z : Space) 2:=hz.2
  linarith

theorem bandCoordinateShift_ribbonEdge (i : Fin 2) (s : ℝ) :
    bandCoordinateShift (ribbonEdge i s)=1 :=by
  fin_cases i <;>norm_num [bandCoordinateShift,ribbonEdge,strandSign]

/-- Original intrinsic-boundary membership forces the SAME actual band edge
coordinate on the entire guarded open patch, beyond the closed clock endpoints. -/
theorem positiveCoreEdgeOpen_coordinate (m : ℕ) (hm : 0<m) (k : PositiveCoreIndex) (z : Circle)
    (hz : z∈positiveCoreEdgeOpen m hm k) :
    (bandAmbientSource m hm k.1 (positiveBoundaryCircle m hm z : Space)) 1=strandSign k.2 :=by
  rcases mem_iUnion.mp hz.1.1 with ⟨s,hs⟩
  let a:=closedHighCoreBandAtlasIndex m hm k.1 k.2 s.val s.property
  have hzero:=positiveBoundaryCircle_rawForward_zero m hm a z hs
  have hread : positiveRawForward m hm a (finalBoundary m hm z) 0=
      bandCoordinateShift (ribbonEdge k.2 s.val)+bandCoordinateSlope (ribbonEdge k.2 s.val)*
        (bandAmbientSource m hm k.1 (finalBoundary m hm z)) 1 :=
    (positiveAmbientChart_spec m hm a).2.1 _
  rw [hzero,bandCoordinateShift_ribbonEdge,bandCoordinateSlope_ribbonEdge] at hread
  change (bandAmbientSource m hm k.1 (finalBoundary m hm z)) 1=strandSign k.2
  rcases k with ⟨p,i⟩
  fin_cases i <;>norm_num [strandSign] at hread ⊢ <;>linarith

theorem positiveCoreEdgeOpen_pairwise_disjoint (m : ℕ) (hm : 0<m) :
    Pairwise (fun k l : PositiveCoreIndex=>Disjoint (positiveCoreEdgeOpen m hm k) (positiveCoreEdgeOpen m hm l)) :=by
  intro k l hkl
  apply Set.disjoint_left.mpr
  intro z hk hl
  by_cases hp : k.1=l.1
  · have hkc:=positiveCoreEdgeOpen_coordinate m hm k z hk
    have hlc:=positiveCoreEdgeOpen_coordinate m hm l z hl
    rw [←hp] at hlc
    have hi : strandSign k.2=strandSign l.2:=hkc.symm.trans hlc
    exact hkl (Prod.ext hp (strandSign_injective hi))
  · exact Set.disjoint_left.mp (bandImages_pairwise_disjoint m hm hp)
      (positiveCoreEdgeOpen_geometry m hm k z hk).1 (positiveCoreEdgeOpen_geometry m hm l z hl).1
/-- Actual globally smooth signed transverse-column field. Its native
realization and the gluing to the global inward field are proved separately. -/
def positiveCoreTransverseRaw (m : ℕ) (hm : 0<m) (k : PositiveCoreIndex) (z : Circle) : Space:=
  (-strandSign k.2)•((fderiv ℝ (finalBand m hm k.1))
    (bandAmbientSource m hm k.1 (positiveBoundaryCircle m hm z : Space)))
      (EuclideanSpace.basisFun (Fin 2) ℝ 1)

theorem positiveCoreTransverseRaw_contMDiff (m : ℕ) (hm : 0<m) (k : PositiveCoreIndex) :
    letI:=positiveChartedSpace m hm
    letI:=positive_isManifold m hm
    ContMDiff (𝓡 1) 𝓘(ℝ,Space) ∞ (positiveCoreTransverseRaw m hm k) :=by
  let _:=positiveChartedSpace m hm
  let _:=positive_isManifold m hm
  have hβraw : ContMDiff (𝓡 1) 𝓘(ℝ,Space) ∞
      (fun z : Circle=>(positiveBoundaryCircle m hm z : Space)):=
    (positiveInclusion_contMDiff m hm).comp (positiveBoundaryCircle_contMDiff m hm)
  have hA:=((bandAmbientSource_contDiff m hm k.1).contMDiff.comp hβraw)
  have hD : ContDiff ℝ ∞ (fderiv ℝ (finalBand m hm k.1)):=
    (contDiff_infty_iff_fderiv.mp (finalBand_contDiff m hm k.1)).2
  have hB : ContMDiff (𝓡 1) 𝓘(ℝ,Space) ∞
      (fun z : Circle=>(fderiv ℝ (finalBand m hm k.1)
        (bandAmbientSource m hm k.1 (positiveBoundaryCircle m hm z : Space)))
          (EuclideanSpace.basisFun (Fin 2) ℝ 1)) :=
    (hD.contMDiff.comp hA).clm_apply (show ContMDiff (𝓡 1) 𝓘(ℝ,E2) ∞
      (fun _ : Circle=>EuclideanSpace.basisFun (Fin 2) ℝ 1) from contMDiff_const)
  have hσ : ContMDiff (𝓡 1) 𝓘(ℝ,ℝ) ∞ (fun _ : Circle=>-strandSign k.2):=contMDiff_const
  exact hσ.smul hB

theorem positiveCoreTransverseRaw_closedHighCore (m : ℕ) (hm : 0<m) (p i : Fin 2) (s : ℝ)
    (hs : s∈Icc (firstClock m hm) (lastClock m hm)) :
    positiveCoreTransverseRaw m hm (p,i) (closedHighCoreCircleSource m p i s)=
      (-strandSign i)•(fderiv ℝ (constantRibbon m hm p (heightLevel m hm)) (ribbonEdge i s))
        (EuclideanSpace.basisFun (Fin 2) ℝ 1) :=by
  unfold positiveCoreTransverseRaw
  rw [positiveBoundaryCircle_closedHighCore m hm p i s hs]
  change (-strandSign i)•(fderiv ℝ (finalBand m hm p)
    (bandAmbientSource m hm p (finalBand m hm p (ribbonEdge i s))))
      (EuclideanSpace.basisFun (Fin 2) ℝ 1)=_
  rw [bandAmbientSource_finalBand,finalBand_fderiv_closedHighCore m hm p (ribbonEdge i s)
      (ribbonEdge_closedHighCore_clock m hm i s hs) (ribbonEdge_closedHighCore_transverse i s)]

/-- A true band differential column is realized in the SAME native tangent
space. The already proved strong inclusion supplies injectivity; only the
actual band inverse coordinate map is then converted to its model endomorphism. -/
theorem positiveInclusion_band_fderiv_native_tangent (m : ℕ) (hm : 0<m) (p : Fin 2)
    (w : PositiveCarrier m hm) (hp : w.val∈bandImage m hm p) (ho : w.val∉attachingAxes m hm)
    (q : E2) :
    letI:=positiveChartedSpace m hm
    letI:=positive_isManifold m hm
    ∃v : TangentSpace (𝓡∂ 2) w,mvfderiv (𝓡∂ 2) (Subtype.val : PositiveCarrier m hm→Space) w v=
      (fderiv ℝ (finalBand m hm p) (bandAmbientSource m hm p w.val)) q :=by
  let _:=positiveChartedSpace m hm
  let _:=positive_isManifold m hm
  let J:=mvfderiv (𝓡∂ 2) (Subtype.val : PositiveCarrier m hm→Space) w
  let A:=mvfderiv (𝓡∂ 2) (bandAmbientSource m hm p∘(Subtype.val : PositiveCarrier m hm→Space)) w
  have hJ:=positiveInclusion_native_band_tangent_coordinates m hm p w hp ho
  have hji : Injective J:=by
    have hi:=(positiveInclusion_isImmersionOfComplement m hm).mfderiv_injective (by simp) w
    intro v v' h
    apply hi
    apply (NormedSpace.fromTangentSpace (𝕜:=ℝ) (w : Space)).injective
    exact h
  have hAi : Injective A:=by
    intro v v' h
    apply hji
    change mvfderiv (𝓡∂ 2) (Subtype.val : PositiveCarrier m hm→Space) w v=
      mvfderiv (𝓡∂ 2) (Subtype.val : PositiveCarrier m hm→Space) w v'
    rw [hJ]
    exact congrArg (fderiv ℝ (finalBand m hm p) (bandAmbientSource m hm p w.val)) h
  have hc : w∈(extChartAt (𝓡∂ 2) w).source:=by simp
  rcases isInvertible_mfderiv_extChartAt hc with ⟨P,_hP⟩
  let K : TangentSpace (𝓡∂ 2) w≃L[ℝ]E2:=
    P.trans (NormedSpace.fromTangentSpace (𝕜:=ℝ) (extChartAt (𝓡∂ 2) w w))
  let B : E2→L[ℝ]E2:=A.comp K.symm.toContinuousLinearMap
  have hBi : Injective B:=hAi.comp K.symm.injective
  have hBs : Surjective B:=LinearMap.surjective_of_injective (f:=B.toLinearMap) hBi
  rcases hBs q with ⟨u,hu⟩
  refine ⟨K.symm u,?_⟩
  change J (K.symm u)=_
  have hAq : A (K.symm u)=q:=hu
  change mvfderiv (𝓡∂ 2) (Subtype.val : PositiveCarrier m hm→Space) w (K.symm u)=_
  rw [hJ]
  exact congrArg (fderiv ℝ (finalBand m hm p) (bandAmbientSource m hm p w.val)) hAq

theorem positiveCoreTransverseRaw_native_tangent (m : ℕ) (hm : 0<m) (k : PositiveCoreIndex)
    (z : Circle) (hz : z∈positiveCoreEdgeOpen m hm k) :
    letI:=positiveChartedSpace m hm
    letI:=positive_isManifold m hm
    ∃v : TangentSpace (𝓡∂ 2) (positiveBoundaryCircle m hm z),
      mvfderiv (𝓡∂ 2) (Subtype.val : PositiveCarrier m hm→Space) (positiveBoundaryCircle m hm z) v=
        positiveCoreTransverseRaw m hm k z :=by
  let _:=positiveChartedSpace m hm
  let _:=positive_isManifold m hm
  have hg:=positiveCoreEdgeOpen_geometry m hm k z hz
  rcases positiveInclusion_band_fderiv_native_tangent m hm k.1 (positiveBoundaryCircle m hm z)
    hg.1 hg.2 ((-strandSign k.2)•EuclideanSpace.basisFun (Fin 2) ℝ 1) with ⟨v,hv⟩
  refine ⟨v,?_⟩
  rw [map_smul] at hv
  exact hv

/-- Exact actual raw first-normal calibration on its guarded native core-edge
patch. The vector is the real signed transverse column, not a metric surrogate. -/
theorem positiveCoreTransverseRaw_own_normal_one (m : ℕ) (hm : 0<m) (k : PositiveCoreIndex)
    (z : Circle) (hz : z∈positiveCoreEdgeOpen m hm k) :
    ∃s : ↥(Icc (firstClock m hm) (lastClock m hm)),
      z∈positiveBoundaryAtlasOpen m hm (closedHighCoreBandAtlasIndex m hm k.1 k.2 s.val s.property) ∧
      ((fderiv ℝ (positiveRawForward m hm (closedHighCoreBandAtlasIndex m hm k.1 k.2 s.val s.property))
        (positiveBoundaryCircle m hm z : Space)) (positiveCoreTransverseRaw m hm k z)) 0=1 :=by
  rcases mem_iUnion.mp hz.1.1 with ⟨s,hs⟩
  refine ⟨s,hs,?_⟩
  let w:=positiveBoundaryCircle m hm z
  let x:=bandAmbientSource m hm k.1 (w : Space)
  have hp:=(positiveCoreEdgeOpen_geometry m hm k z hz).1
  have hFx : finalBand m hm k.1 x=w.val:=by
    rcases hp with ⟨y,hy,hyw⟩
    dsimp [x]
    rw [←hyw,bandAmbientSource_finalBand]
  have hInv:=congrArg (fun L=>L ((-strandSign k.2)•EuclideanSpace.basisFun (Fin 2) ℝ 1))
    (bandAmbientSource_finalBand_fderiv m hm k.1 x)
  rw [hFx] at hInv
  have hV : (fderiv ℝ (bandAmbientSource m hm k.1) (w : Space)) (positiveCoreTransverseRaw m hm k z)=
      (-strandSign k.2)•EuclideanSpace.basisFun (Fin 2) ℝ 1:=by
    change (fderiv ℝ (bandAmbientSource m hm k.1) w.val)
      ((-strandSign k.2)•(fderiv ℝ (finalBand m hm k.1) x) (EuclideanSpace.basisFun (Fin 2) ℝ 1))=_
    rw [←map_smul]
    exact hInv
  change ((fderiv ℝ (positiveRawForward m hm
    (Sum.inr (Sum.inl (closedHighCoreBandOffAxis m hm k.1 k.2 s.val s.property))))
      (w : Space)) (positiveCoreTransverseRaw m hm k z)) 0=1
  rw [bandRawForward_normal_fderiv m hm (closedHighCoreBandOffAxis m hm k.1 k.2 s.val s.property)
    (w : Space) hs (positiveCoreTransverseRaw m hm k z)]
  change bandCoordinateSlope (ribbonEdge k.2 s.val)*
    ((fderiv ℝ (bandAmbientSource m hm k.1) (w : Space)) (positiveCoreTransverseRaw m hm k z)) 1=1
  rw [bandCoordinateSlope_ribbonEdge,hV]
  have hσ : (-strandSign k.2)*(-strandSign k.2)=1:=by nlinarith [strandSign_sq k.2]
  simpa [EuclideanSpace.basisFun_apply] using hσ

/-- Actual native inward positivity is independent of the active written chart.
The real inward/angular pair is a basis in each genuine chart differential;
no desired mixed-transition sign is supplied as an input. -/
theorem positiveBoundary_native_inward_decomposition (m : ℕ) (hm : 0<m)
    (a : PositiveAtlasIndex m hm) (z : Circle) (ha : z∈positiveBoundaryAtlasOpen m hm a) :
    letI:=positiveChartedSpace m hm
    letI:=positive_isManifold m hm
    ∀v : TangentSpace (𝓡∂ 2) (positiveBoundaryCircle m hm z),
      0<(mvfderiv (𝓡∂ 2) ((positiveNativeChart m hm a).extend (𝓡∂ 2)) (positiveBoundaryCircle m hm z) v) 0→
      ∃α δ : ℝ,0<α ∧mvfderiv (𝓡∂ 2) (Subtype.val : PositiveCarrier m hm→Space)
        (positiveBoundaryCircle m hm z) v=α•positiveBoundaryInwardCandidate m hm z+δ•boundaryAngularTangent m hm z :=by
  let _:=positiveChartedSpace m hm
  let _:=positive_isManifold m hm
  intro v hv
  let w:=positiveBoundaryCircle m hm z
  let e:=positiveNativeChart m hm a
  let V:=positiveBoundaryInwardNative m hm z
  rcases boundaryAngularTangent_native_tangent m hm z with ⟨τ,hτ⟩
  have he : e∈IsManifold.maximalAtlas (𝓡∂ 2) 1 (PositiveCarrier m hm):=
    IsManifold.subset_maximalAtlas (positiveNativeChart_mem_atlas m hm a)
  rcases isInvertible_mfderiv_extend he ha with ⟨L,hL⟩
  let K : TangentSpace (𝓡∂ 2) w≃L[ℝ]E2:=
    L.trans (NormedSpace.fromTangentSpace (𝕜:=ℝ) (e.extend (𝓡∂ 2) w))
  have hK : K.toContinuousLinearMap=mvfderiv (𝓡∂ 2) (e.extend (𝓡∂ 2)) w:=by
    change (NormedSpace.fromTangentSpace (𝕜:=ℝ) (e.extend (𝓡∂ 2) w)).toContinuousLinearMap.comp L.toContinuousLinearMap=
      (NormedSpace.fromTangentSpace (𝕜:=ℝ) (e.extend (𝓡∂ 2) w)).toContinuousLinearMap.comp
        (mfderiv (𝓡∂ 2) 𝓘(ℝ,E2) (e.extend (𝓡∂ 2)) w)
    rw [hL]
  have hV0 : 0<(K V) 0:=by
    change 0<(K.toContinuousLinearMap V) 0
    rw [hK]
    exact positiveBoundaryInwardNative_every_normal_positive m hm a z ha
  have hv0 : 0<(K v) 0:=by
    change 0<(K.toContinuousLinearMap v) 0
    rw [hK]
    exact hv
  have hτnormal : ∀c : PositiveAtlasIndex m hm,z∈positiveBoundaryAtlasOpen m hm c→
      (mvfderiv (𝓡∂ 2) ((positiveNativeChart m hm c).extend (𝓡∂ 2)) w τ) 0=0:=by
    intro c hc
    rw [positiveNativeChart_extended_mvfderiv m hm c w hc,ContinuousLinearMap.comp_apply,hτ]
    exact boundaryAngularTangent_every_normal_zero m hm c z hc
  have hτ0 : (K τ) 0=0:=by
    change (K.toContinuousLinearMap τ) 0=0
    rw [hK]
    exact hτnormal a ha
  have hτ1 : (K τ) 1≠0:=by
    intro hzero
    have hKt : K τ=0:=by
      ext j
      fin_cases j
      · change (K τ) 0=0
        exact hτ0
      · change (K τ) 1=0
        exact hzero
    have ht : τ=0:=K.injective (hKt.trans K.map_zero.symm)
    have hT : boundaryAngularTangent m hm z=0:=by rw [←hτ,ht,map_zero]
    exact boundaryAngularTangent_ne_zero m hm z hT
  let α : ℝ:=(K v) 0/(K V) 0
  let δ : ℝ:=((K v) 1-α*(K V) 1)/(K τ) 1
  have hα : 0<α:=div_pos hv0 hV0
  have hαmul : α*(K V) 0=(K v) 0:=div_mul_cancel₀ _ hV0.ne'
  have hδmul : δ*(K τ) 1=(K v) 1-α*(K V) 1:=div_mul_cancel₀ _ hτ1
  have hrep : v=α•V+δ•τ:=by
    apply K.injective
    rw [map_add,map_smul,map_smul]
    ext j
    fin_cases j
    · change (K v) 0=α*(K V) 0+δ*(K τ) 0
      rw [hτ0,mul_zero,add_zero,hαmul]
    · change (K v) 1=α*(K V) 1+δ*(K τ) 1
      rw [hδmul]
      ring
  refine ⟨α,δ,hα,?_⟩
  rw [hrep,map_add,map_smul,map_smul]
  change α•(mvfderiv (𝓡∂ 2) (Subtype.val : PositiveCarrier m hm→Space) w
    (positiveBoundaryInwardNative m hm z))+
      δ•(mvfderiv (𝓡∂ 2) (Subtype.val : PositiveCarrier m hm→Space) w τ)=_
  rw [positiveBoundaryInwardNative_image,hτ]

theorem positiveBoundary_native_inward_transfer (m : ℕ) (hm : 0<m)
    (a b : PositiveAtlasIndex m hm) (z : Circle)
    (ha : z∈positiveBoundaryAtlasOpen m hm a) (hb : z∈positiveBoundaryAtlasOpen m hm b) :
    letI:=positiveChartedSpace m hm
    letI:=positive_isManifold m hm
    ∀v : TangentSpace (𝓡∂ 2) (positiveBoundaryCircle m hm z),
      0<(mvfderiv (𝓡∂ 2) ((positiveNativeChart m hm a).extend (𝓡∂ 2)) (positiveBoundaryCircle m hm z) v) 0→
      0<(mvfderiv (𝓡∂ 2) ((positiveNativeChart m hm b).extend (𝓡∂ 2)) (positiveBoundaryCircle m hm z) v) 0 :=by
  let _:=positiveChartedSpace m hm
  let _:=positive_isManifold m hm
  intro v hv
  rcases positiveBoundary_native_inward_decomposition m hm a z ha v hv with ⟨α,δ,hα,hrep⟩
  rw [positiveNativeChart_extended_mvfderiv m hm b (positiveBoundaryCircle m hm z) hb,
    ContinuousLinearMap.comp_apply,hrep,map_add,map_smul,map_smul]
  change 0<α*((fderiv ℝ (positiveRawForward m hm b) (finalBoundary m hm z))
    (positiveBoundaryInwardCandidate m hm z)) 0+
      δ*((fderiv ℝ (positiveRawForward m hm b) (finalBoundary m hm z))
        (boundaryAngularTangent m hm z)) 0
  rw [boundaryAngularTangent_every_normal_zero m hm b z hb,mul_zero,add_zero]
  exact mul_pos hα (positiveBoundaryInwardCandidate_every_normal_positive m hm b z hb)

/-- Adding any tangential angular component preserves the real outward-first
frame calibration, with the actual inward coefficient as the density. -/
theorem outwardFirstFrame_signedCombination (N V T : Space) (α δ : ℝ) :
    dotProduct N (crossProduct (-(α•V+δ•T)) T)=α*dotProduct N (crossProduct (-V) T) :=by
  simp [dotProduct,Fin.sum_univ_three,cross_apply]
  ring

theorem positiveBoundary_native_inward_frame_pos (m : ℕ) (hm : 0<m)
    (a : PositiveAtlasIndex m hm) (z : Circle) (ha : z∈positiveBoundaryAtlasOpen m hm a) :
    letI:=positiveChartedSpace m hm
    letI:=positive_isManifold m hm
    ∀v : TangentSpace (𝓡∂ 2) (positiveBoundaryCircle m hm z),
      0<(mvfderiv (𝓡∂ 2) ((positiveNativeChart m hm a).extend (𝓡∂ 2)) (positiveBoundaryCircle m hm z) v) 0→
      0<dotProduct (positiveUnitNormal m hm (positiveBoundaryCircle m hm z))
        (crossProduct (-(mvfderiv (𝓡∂ 2) (Subtype.val : PositiveCarrier m hm→Space)
          (positiveBoundaryCircle m hm z) v)) (boundaryAngularTangent m hm z)) :=by
  let _:=positiveChartedSpace m hm
  let _:=positive_isManifold m hm
  intro v hv
  rcases positiveBoundary_native_inward_decomposition m hm a z ha v hv with ⟨α,δ,hα,hrep⟩
  rw [hrep,outwardFirstFrame_signedCombination]
  exact mul_pos hα (positiveBoundaryFrameDet_pos m hm z)

/-- The actual signed transverse field is native-inward in EVERY active chart
on its guarded open patch; ownnormal1 is proved from the real inverse column. -/
theorem positiveCoreTransverseRaw_every_normal_positive (m : ℕ) (hm : 0<m)
    (k : PositiveCoreIndex) (z : Circle) (hz : z∈positiveCoreEdgeOpen m hm k)
    (b : PositiveAtlasIndex m hm) (hb : z∈positiveBoundaryAtlasOpen m hm b) :
    0<((fderiv ℝ (positiveRawForward m hm b) (positiveBoundaryCircle m hm z : Space))
      (positiveCoreTransverseRaw m hm k z)) 0 :=by
  let _:=positiveChartedSpace m hm
  let _:=positive_isManifold m hm
  rcases positiveCoreTransverseRaw_native_tangent m hm k z hz with ⟨v,hv⟩
  rcases positiveCoreTransverseRaw_own_normal_one m hm k z hz with ⟨s,hs,h1⟩
  let a:=closedHighCoreBandAtlasIndex m hm k.1 k.2 s.val s.property
  have ha : 0<(mvfderiv (𝓡∂ 2) ((positiveNativeChart m hm a).extend (𝓡∂ 2))
      (positiveBoundaryCircle m hm z) v) 0:=by
    rw [positiveNativeChart_extended_mvfderiv m hm a (positiveBoundaryCircle m hm z) hs,
      ContinuousLinearMap.comp_apply,hv,h1]
    norm_num
  have ht:=positiveBoundary_native_inward_transfer m hm a b z hs hb v ha
  rw [positiveNativeChart_extended_mvfderiv m hm b (positiveBoundaryCircle m hm z) hb,
    ContinuousLinearMap.comp_apply,hv] at ht
  exact ht

def positiveCoreGluingOpen (m : ℕ) (hm : 0<m) : Option PositiveCoreIndex→Set Circle
  | none=>(⋃k : PositiveCoreIndex,positiveClosedCoreSet m hm k)ᶜ
  | some k=>positiveCoreEdgeOpen m hm k

theorem positiveCoreGluingOpen_isOpen (m : ℕ) (hm : 0<m) (o : Option PositiveCoreIndex) :
    IsOpen (positiveCoreGluingOpen m hm o) :=by
  cases o with
  | none=>exact (isCompact_iUnion (positiveClosedCoreSet_isCompact m hm)).isClosed.isOpen_compl
  | some k=>exact positiveCoreEdgeOpen_isOpen m hm k

theorem positiveCoreGluingOpen_cover (m : ℕ) (hm : 0<m) :
    (univ : Set Circle)⊆⋃o : Option PositiveCoreIndex,positiveCoreGluingOpen m hm o :=by
  intro z hz
  by_cases hc : z∈⋃k : PositiveCoreIndex,positiveClosedCoreSet m hm k
  · rcases mem_iUnion.mp hc with ⟨k,hk⟩
    exact mem_iUnion.mpr ⟨some k,positiveClosedCoreSet_subset_open m hm k hk⟩
  · exact mem_iUnion.mpr ⟨none,hc⟩

theorem positiveCoreGluingPartition_exists (m : ℕ) (hm : 0<m) :
    ∃ρ : SmoothPartitionOfUnity (Option PositiveCoreIndex) (𝓡 1) Circle univ,
      ρ.IsSubordinate (positiveCoreGluingOpen m hm) :=
  SmoothPartitionOfUnity.exists_isSubordinate (𝓡 1) isClosed_univ
    (positiveCoreGluingOpen m hm) (positiveCoreGluingOpen_isOpen m hm) (positiveCoreGluingOpen_cover m hm)

def positiveCoreGluingPartition (m : ℕ) (hm : 0<m) :
    SmoothPartitionOfUnity (Option PositiveCoreIndex) (𝓡 1) Circle univ:=
  Classical.choose (positiveCoreGluingPartition_exists m hm)

theorem positiveCoreGluingPartition_subordinate (m : ℕ) (hm : 0<m) :
    (positiveCoreGluingPartition m hm).IsSubordinate (positiveCoreGluingOpen m hm):=
  Classical.choose_spec (positiveCoreGluingPartition_exists m hm)

def positivePriorityInwardComponent (m : ℕ) (hm : 0<m) : Option PositiveCoreIndex→Circle→Space
  | none=>positiveBoundaryInwardCandidate m hm
  | some k=>positiveCoreTransverseRaw m hm k

theorem positivePriorityInwardComponent_contMDiff (m : ℕ) (hm : 0<m) (o : Option PositiveCoreIndex) :
    letI:=positiveChartedSpace m hm
    letI:=positive_isManifold m hm
    ContMDiff (𝓡 1) 𝓘(ℝ,Space) ∞ (positivePriorityInwardComponent m hm o) :=by
  let _:=positiveChartedSpace m hm
  let _:=positive_isManifold m hm
  cases o with
  | none=>exact positiveBoundaryInwardCandidate_contMDiff m hm
  | some k=>exact positiveCoreTransverseRaw_contMDiff m hm k

def positivePriorityInwardRaw (m : ℕ) (hm : 0<m) (z : Circle) : Space:=
  ∑ᶠo : Option PositiveCoreIndex,positiveCoreGluingPartition m hm o z•positivePriorityInwardComponent m hm o z

theorem positivePriorityInwardRaw_contMDiff (m : ℕ) (hm : 0<m) :
    letI:=positiveChartedSpace m hm
    letI:=positive_isManifold m hm
    ContMDiff (𝓡 1) 𝓘(ℝ,Space) ∞ (positivePriorityInwardRaw m hm) :=by
  let _:=positiveChartedSpace m hm
  let _:=positive_isManifold m hm
  exact (positiveCoreGluingPartition m hm).contMDiff_finsum_smul (n:=(⊤ : ℕ∞))
    (fun o z _=>(positivePriorityInwardComponent_contMDiff m hm o).contMDiffAt)

/-- On each ENTIRE original closed core only its own actual patch can be active.
The outside component vanishes, hence the weighted field equals the real column. -/
theorem positivePriorityInwardRaw_eq_core (m : ℕ) (hm : 0<m) (k : PositiveCoreIndex)
    (z : Circle) (hz : z∈positiveClosedCoreSet m hm k) :
    positivePriorityInwardRaw m hm z=positiveCoreTransverseRaw m hm k z :=by
  classical
  let ρ:=positiveCoreGluingPartition m hm
  have hzero : ∀o : Option PositiveCoreIndex,o≠some k→ρ o z=0:=by
    intro o hneq
    by_contra hne
    have ho:=positiveCoreGluingPartition_subordinate m hm o
      (subset_closure (show z∈Function.support (ρ o) from hne))
    cases o with
    | none=>exact ho (mem_iUnion.mpr ⟨k,hz⟩)
    | some l=>
        have hlk : l≠k:=fun h=>hneq (congrArg some h)
        exact Set.disjoint_left.mp (positiveCoreEdgeOpen_pairwise_disjoint m hm hlk) ho
          (positiveClosedCoreSet_subset_open m hm k hz)
  have hsum : ∑o : Option PositiveCoreIndex,ρ o z=1:=by
    simpa only [finsum_eq_sum_of_fintype] using ρ.sum_eq_one (mem_univ z)
  have hone : ρ (some k) z=1:=by
    rw [Finset.sum_eq_single (some k)] at hsum
    · exact hsum
    · intro o ho hneq
      exact hzero o hneq
    · intro hmiss
      exact (hmiss (Finset.mem_univ _)).elim
  unfold positivePriorityInwardRaw
  change (∑ᶠo : Option PositiveCoreIndex,ρ o z•positivePriorityInwardComponent m hm o z)=_
  rw [finsum_eq_sum_of_fintype,Finset.sum_eq_single (some k)]
  · rw [hone,one_smul]
    rfl
  · intro o ho hneq
    rw [hzero o hneq,zero_smul]
  · intro hmiss
    exact (hmiss (Finset.mem_univ _)).elim

theorem positivePriorityInwardRaw_closedHighCore (m : ℕ) (hm : 0<m) (p i : Fin 2) (s : ℝ)
    (hs : s∈Icc (firstClock m hm) (lastClock m hm)) :
    positivePriorityInwardRaw m hm (closedHighCoreCircleSource m p i s)=
      (-strandSign i)•(fderiv ℝ (constantRibbon m hm p (heightLevel m hm)) (ribbonEdge i s))
        (EuclideanSpace.basisFun (Fin 2) ℝ 1) :=by
  rw [positivePriorityInwardRaw_eq_core m hm (p,i) _ ⟨s,hs,rfl⟩]
  exact positiveCoreTransverseRaw_closedHighCore m hm p i s hs

theorem positivePriorityInwardComponent_native_tangent (m : ℕ) (hm : 0<m)
    (o : Option PositiveCoreIndex) (z : Circle) (hz : z∈positiveCoreGluingOpen m hm o) :
    letI:=positiveChartedSpace m hm
    letI:=positive_isManifold m hm
    ∃v : TangentSpace (𝓡∂ 2) (positiveBoundaryCircle m hm z),
      mvfderiv (𝓡∂ 2) (Subtype.val : PositiveCarrier m hm→Space) (positiveBoundaryCircle m hm z) v=
        positivePriorityInwardComponent m hm o z :=by
  let _:=positiveChartedSpace m hm
  let _:=positive_isManifold m hm
  cases o with
  | none=>exact positiveBoundaryInwardCandidate_native_tangent m hm z
  | some k=>exact positiveCoreTransverseRaw_native_tangent m hm k z hz

theorem positivePriorityInwardRaw_native_tangent (m : ℕ) (hm : 0<m) (z : Circle) :
    letI:=positiveChartedSpace m hm
    letI:=positive_isManifold m hm
    ∃v : TangentSpace (𝓡∂ 2) (positiveBoundaryCircle m hm z),
      mvfderiv (𝓡∂ 2) (Subtype.val : PositiveCarrier m hm→Space) (positiveBoundaryCircle m hm z) v=
        positivePriorityInwardRaw m hm z :=by
  classical
  let _:=positiveChartedSpace m hm
  let _:=positive_isManifold m hm
  let J:=mvfderiv (𝓡∂ 2) (Subtype.val : PositiveCarrier m hm→Space) (positiveBoundaryCircle m hm z)
  let ρ:=positiveCoreGluingPartition m hm
  have hterm : ∀o : Option PositiveCoreIndex,∃v : TangentSpace (𝓡∂ 2) (positiveBoundaryCircle m hm z),
      J v=ρ o z•positivePriorityInwardComponent m hm o z:=by
    intro o
    by_cases ho : ρ o z=0
    · exact ⟨0,by simp only [map_zero,ho,zero_smul]⟩
    · have hz:=positiveCoreGluingPartition_subordinate m hm o
        (subset_closure (show z∈Function.support (ρ o) from ho))
      rcases positivePriorityInwardComponent_native_tangent m hm o z hz with ⟨v,hv⟩
      refine ⟨ρ o z•v,?_⟩
      rw [map_smul]
      exact congrArg (fun X : Space=>ρ o z•X) hv
  choose v hv using hterm
  refine ⟨∑o : Option PositiveCoreIndex,v o,?_⟩
  change J (∑o : Option PositiveCoreIndex,v o)=_
  rw [map_sum]
  simp_rw [hv]
  simp only [positivePriorityInwardRaw,finsum_eq_sum_of_fintype,ρ]

theorem positivePriorityInwardComponent_every_normal_positive (m : ℕ) (hm : 0<m)
    (o : Option PositiveCoreIndex) (z : Circle) (hz : z∈positiveCoreGluingOpen m hm o)
    (b : PositiveAtlasIndex m hm) (hb : z∈positiveBoundaryAtlasOpen m hm b) :
    0<((fderiv ℝ (positiveRawForward m hm b) (positiveBoundaryCircle m hm z : Space))
      (positivePriorityInwardComponent m hm o z)) 0 :=by
  cases o with
  | none=>exact positiveBoundaryInwardCandidate_every_normal_positive m hm b z hb
  | some k=>exact positiveCoreTransverseRaw_every_normal_positive m hm k z hz b hb

theorem positivePriorityInwardRaw_every_normal_positive (m : ℕ) (hm : 0<m)
    (b : PositiveAtlasIndex m hm) (z : Circle) (hb : z∈positiveBoundaryAtlasOpen m hm b) :
    0<((fderiv ℝ (positiveRawForward m hm b) (positiveBoundaryCircle m hm z : Space))
      (positivePriorityInwardRaw m hm z)) 0 :=by
  classical
  let ρ:=positiveCoreGluingPartition m hm
  let L : Space→L[ℝ]ℝ:=(PiLp.proj 2 (fun _ : Fin 2=>ℝ) 0).comp
    (fderiv ℝ (positiveRawForward m hm b) (positiveBoundaryCircle m hm z : Space))
  have hactive : ∀o : Option PositiveCoreIndex,ρ o z≠0→0<L (positivePriorityInwardComponent m hm o z):=by
    intro o ho
    have hz:=positiveCoreGluingPartition_subordinate m hm o
      (subset_closure (show z∈Function.support (ρ o) from ho))
    exact positivePriorityInwardComponent_every_normal_positive m hm o z hz b hb
  change 0<L (positivePriorityInwardRaw m hm z)
  unfold positivePriorityInwardRaw
  rw [finsum_eq_sum_of_fintype,map_sum]
  simp only [map_smul,smul_eq_mul]
  apply Finset.sum_pos'
  · intro o ho
    by_cases hρ : ρ o z=0
    · change 0≤ρ o z*L (positivePriorityInwardComponent m hm o z)
      simpa only [hρ,zero_mul] using (le_refl (0 : ℝ))
    · exact mul_nonneg (ρ.nonneg o z) (hactive o hρ).le
  · rcases ρ.exists_pos_of_mem (mem_univ z) with ⟨o,ho⟩
    exact ⟨o,Finset.mem_univ _,mul_pos ho (hactive o ho.ne')⟩

def positivePriorityInwardNative (m : ℕ) (hm : 0<m) (z : Circle) :
    letI:=positiveChartedSpace m hm
    TangentSpace (𝓡∂ 2) (positiveBoundaryCircle m hm z) :=by
  let _:=positiveChartedSpace m hm
  let _:=positive_isManifold m hm
  exact Classical.choose (positivePriorityInwardRaw_native_tangent m hm z)

theorem positivePriorityInwardNative_image (m : ℕ) (hm : 0<m) (z : Circle) :
    letI:=positiveChartedSpace m hm
    letI:=positive_isManifold m hm
    mvfderiv (𝓡∂ 2) (Subtype.val : PositiveCarrier m hm→Space)
      (positiveBoundaryCircle m hm z) (positivePriorityInwardNative m hm z)=positivePriorityInwardRaw m hm z :=by
  let _:=positiveChartedSpace m hm
  let _:=positive_isManifold m hm
  exact Classical.choose_spec (positivePriorityInwardRaw_native_tangent m hm z)

def positivePriorityInwardNativeSection (m : ℕ) (hm : 0<m) (z : Circle) :
    letI:=positiveChartedSpace m hm
    TangentBundle (𝓡∂ 2) (PositiveCarrier m hm) :=by
  let _:=positiveChartedSpace m hm
  exact ⟨positiveBoundaryCircle m hm z,positivePriorityInwardNative m hm z⟩

theorem positivePriorityInwardNative_chart_coordinate (m : ℕ) (hm : 0<m)
    (a : PositiveAtlasIndex m hm) (z : Circle) (hz : z∈positiveBoundaryAtlasOpen m hm a) :
    letI:=positiveChartedSpace m hm
    letI:=positive_isManifold m hm
    mvfderiv (𝓡∂ 2) ((positiveNativeChart m hm a).extend (𝓡∂ 2))
      (positiveBoundaryCircle m hm z) (positivePriorityInwardNative m hm z)=
        (fderiv ℝ (positiveRawForward m hm a) (positiveBoundaryCircle m hm z : Space))
          (positivePriorityInwardRaw m hm z) :=by
  let _:=positiveChartedSpace m hm
  let _:=positive_isManifold m hm
  rw [positiveNativeChart_extended_mvfderiv m hm a (positiveBoundaryCircle m hm z) hz,
    ContinuousLinearMap.comp_apply,positivePriorityInwardNative_image]

/-- The true full-closed-core-priority field is smooth in the genuine native
TangentBundle, by its actual preferred trivialization and real Jacobian. -/
theorem positivePriorityInwardNativeSection_contMDiff (m : ℕ) (hm : 0<m) :
    letI:=positiveChartedSpace m hm
    letI:=positive_isManifold m hm
    ContMDiff (𝓡 1) ((𝓡∂ 2).prod 𝓘(ℝ,E2)) ∞ (positivePriorityInwardNativeSection m hm) :=by
  let _:=positiveChartedSpace m hm
  let _:=positive_isManifold m hm
  intro z₀
  let w₀:=positiveBoundaryCircle m hm z₀
  let a:=positiveSelectedIndex m hm w₀
  have ha : z₀∈positiveBoundaryAtlasOpen m hm a:=positiveSelectedIndex_mem_source m hm w₀
  have hU : IsOpen (positiveBoundaryAtlasOpen m hm a):=positiveBoundaryAtlasOpen_isOpen m hm a
  have hr : (w₀ : Space)∈positiveWorldOpen m hm a:=ha
  have hDf : ContDiffAt ℝ ∞ (fderiv ℝ (positiveRawForward m hm a)) (w₀ : Space):=
    ((positiveRawForward_contDiffOn m hm a).fderiv_of_isOpen
      (positiveWorldOpen_isOpen m hm a) (by simp)).contDiffAt
        ((positiveWorldOpen_isOpen m hm a).mem_nhds hr)
  have hβraw : ContMDiff (𝓡 1) 𝓘(ℝ,Space) ∞
      (fun z : Circle=>(positiveBoundaryCircle m hm z : Space)):=
    (positiveInclusion_contMDiff m hm).comp (positiveBoundaryCircle_contMDiff m hm)
  have hcoord : ContMDiffAt (𝓡 1) 𝓘(ℝ,E2) ∞
      (fun z : Circle=>(fderiv ℝ (positiveRawForward m hm a)
        (positiveBoundaryCircle m hm z : Space)) (positivePriorityInwardRaw m hm z)) z₀:=
    (hDf.comp_contMDiffAt (f:=fun z : Circle=>(positiveBoundaryCircle m hm z : Space))
      (x:=z₀) (hβraw.contMDiffAt (x:=z₀))).clm_apply
        (positivePriorityInwardRaw_contMDiff m hm).contMDiffAt
  apply Bundle.contMDiffAt_totalSpace.mpr
  refine ⟨(positiveBoundaryCircle_contMDiff m hm).contMDiffAt,?_⟩
  apply hcoord.congr_of_eventuallyEq
  filter_upwards [hU.mem_nhds ha] with z hz
  have hs : positiveBoundaryCircle m hm z∈(chartAt NativeHalfSpace w₀).source:=hz
  change (trivializationAt E2 (TangentSpace (𝓡∂ 2)) w₀
    ⟨positiveBoundaryCircle m hm z,positivePriorityInwardNative m hm z⟩).2=_
  rw [nativeHalfSpace_trivialization_snd w₀ (positiveBoundaryCircle m hm z)
    (positivePriorityInwardNative m hm z) hs]
  exact positivePriorityInwardNative_chart_coordinate m hm a z hz

theorem positivePriorityInwardNative_every_normal_positive (m : ℕ) (hm : 0<m)
    (a : PositiveAtlasIndex m hm) (z : Circle) (hz : z∈positiveBoundaryAtlasOpen m hm a) :
    letI:=positiveChartedSpace m hm
    letI:=positive_isManifold m hm
    0<(mvfderiv (𝓡∂ 2) ((positiveNativeChart m hm a).extend (𝓡∂ 2))
      (positiveBoundaryCircle m hm z) (positivePriorityInwardNative m hm z)) 0 :=by
  let _:=positiveChartedSpace m hm
  let _:=positive_isManifold m hm
  rw [positivePriorityInwardNative_chart_coordinate m hm a z hz]
  exact positivePriorityInwardRaw_every_normal_positive m hm a z hz

theorem positivePriorityInwardNative_outwardFirstFrame (m : ℕ) (hm : 0<m) (z : Circle) :
    letI:=positiveChartedSpace m hm
    letI:=positive_isManifold m hm
    0<dotProduct (positiveUnitNormal m hm (positiveBoundaryCircle m hm z))
      (crossProduct (-(mvfderiv (𝓡∂ 2) (Subtype.val : PositiveCarrier m hm→Space)
        (positiveBoundaryCircle m hm z) (positivePriorityInwardNative m hm z))) (boundaryAngularTangent m hm z)) :=by
  let _:=positiveChartedSpace m hm
  let _:=positive_isManifold m hm
  let a:=positiveSelectedIndex m hm (positiveBoundaryCircle m hm z)
  have ha : z∈positiveBoundaryAtlasOpen m hm a:=positiveSelectedIndex_mem_source m hm _
  exact positiveBoundary_native_inward_frame_pos m hm a z ha (positivePriorityInwardNative m hm z)
    (positivePriorityInwardNative_every_normal_positive m hm a z ha)

theorem positivePriorityInwardNative_closedHighCore (m : ℕ) (hm : 0<m) (p i : Fin 2) (s : ℝ)
    (hs : s∈Icc (firstClock m hm) (lastClock m hm)) :
    letI:=positiveChartedSpace m hm
    letI:=positive_isManifold m hm
    mvfderiv (𝓡∂ 2) (Subtype.val : PositiveCarrier m hm→Space)
      (positiveBoundaryCircle m hm (closedHighCoreCircleSource m p i s))
        (positivePriorityInwardNative m hm (closedHighCoreCircleSource m p i s))=
      (-strandSign i)•(fderiv ℝ (constantRibbon m hm p (heightLevel m hm)) (ribbonEdge i s))
        (EuclideanSpace.basisFun (Fin 2) ℝ 1) :=by
  let _:=positiveChartedSpace m hm
  let _:=positive_isManifold m hm
  rw [positivePriorityInwardNative_image,positivePriorityInwardRaw_closedHighCore m hm p i s hs]

/-- Injectivity of the ACTUAL extended chart's vector-valued differential,
obtained from its actual native manifold inverse, including boundary points. -/
theorem nativeHalfSpace_extended_mvfderiv_injective {M : Type*} [TopologicalSpace M]
    [ChartedSpace NativeHalfSpace M] [IsManifold (𝓡∂ 2) ∞ M]
    (e : OpenPartialHomeomorph M NativeHalfSpace)
    (he : e∈IsManifold.maximalAtlas (𝓡∂ 2) 1 M) (w : M) (hw : w∈e.source) :
    Injective (mvfderiv (𝓡∂ 2) (e.extend (𝓡∂ 2)) w) :=by
  rcases isInvertible_mfderiv_extend he hw with ⟨L,hL⟩
  intro v v' h
  apply L.injective
  apply (NormedSpace.fromTangentSpace (𝕜:=ℝ) (e.extend (𝓡∂ 2) w)).injective
  change ((NormedSpace.fromTangentSpace (𝕜:=ℝ) (e.extend (𝓡∂ 2) w)).toContinuousLinearMap.comp L.toContinuousLinearMap) v=
    ((NormedSpace.fromTangentSpace (𝕜:=ℝ) (e.extend (𝓡∂ 2) w)).toContinuousLinearMap.comp L.toContinuousLinearMap) v'
  rw [hL]
  exact h

/-- The real original angular derivative has nonzero written tangential
coordinate in EVERY active genuine native chart, not just on band interiors. -/
theorem boundaryAngularTangent_written_tangent_ne_zero (m : ℕ) (hm : 0<m)
    (a : PositiveAtlasIndex m hm) (z : Circle) (ha : z∈positiveBoundaryAtlasOpen m hm a) :
    ((fderiv ℝ (positiveRawForward m hm a) (finalBoundary m hm z))
      (boundaryAngularTangent m hm z)) 1≠0 :=by
  let _:=positiveChartedSpace m hm
  let _:=positive_isManifold m hm
  rcases boundaryAngularTangent_native_tangent m hm z with ⟨τ,hτ⟩
  let w:=positiveBoundaryCircle m hm z
  let e:=positiveNativeChart m hm a
  have he : e∈IsManifold.maximalAtlas (𝓡∂ 2) 1 (PositiveCarrier m hm):=
    IsManifold.subset_maximalAtlas (positiveNativeChart_mem_atlas m hm a)
  have hP : mvfderiv (𝓡∂ 2) (e.extend (𝓡∂ 2)) w τ=
      (fderiv ℝ (positiveRawForward m hm a) (finalBoundary m hm z)) (boundaryAngularTangent m hm z):=by
    have h:=congrArg (fun L=>L τ) (positiveNativeChart_extended_mvfderiv m hm a w ha)
    change mvfderiv (𝓡∂ 2) (e.extend (𝓡∂ 2)) w τ=
      (fderiv ℝ (positiveRawForward m hm a) (w : Space))
        (mvfderiv (𝓡∂ 2) (Subtype.val : PositiveCarrier m hm→Space) w τ) at h
    rw [hτ] at h
    exact h
  intro hd
  have hzero : mvfderiv (𝓡∂ 2) (e.extend (𝓡∂ 2)) w τ=0:=by
    rw [hP]
    ext j
    fin_cases j
    · change ((fderiv ℝ (positiveRawForward m hm a) (finalBoundary m hm z)) (boundaryAngularTangent m hm z)) 0=0
      exact boundaryAngularTangent_every_normal_zero m hm a z ha
    · change ((fderiv ℝ (positiveRawForward m hm a) (finalBoundary m hm z)) (boundaryAngularTangent m hm z)) 1=0
      exact hd
  have hτzero : τ=0:=nativeHalfSpace_extended_mvfderiv_injective e he w ha
    (hzero.trans (map_zero _).symm)
  have hT : boundaryAngularTangent m hm z=0:=by rw [←hτ,hτzero,map_zero]
  exact boundaryAngularTangent_ne_zero m hm z hT

def positiveBoundaryLocalClockDomain (m : ℕ) (hm : 0<m) (a : PositiveAtlasIndex m hm)
    (z : Circle) : Set ℝ:=(fun t : ℝ=>z*Circle.exp t) ⁻¹'positiveBoundaryAtlasOpen m hm a

def positiveBoundaryLocalClock (m : ℕ) (hm : 0<m) (a : PositiveAtlasIndex m hm)
    (z : Circle) (t : ℝ) : ℝ:=
  (positiveRawForward m hm a (finalBoundary m hm (z*Circle.exp t))) 1

def positiveBoundaryLocalClockDensity (m : ℕ) (hm : 0<m) (a : PositiveAtlasIndex m hm)
    (z : Circle) : ℝ:=
  ((fderiv ℝ (positiveRawForward m hm a) (finalBoundary m hm z)) (boundaryAngularTangent m hm z)) 1

theorem positiveBoundaryLocalClockDomain_isOpen (m : ℕ) (hm : 0<m) (a : PositiveAtlasIndex m hm)
    (z : Circle) : IsOpen (positiveBoundaryLocalClockDomain m hm a z):=
  (positiveBoundaryAtlasOpen_isOpen m hm a).preimage
    (show ContMDiff 𝓘(ℝ,ℝ) (𝓡 1) ∞ (fun t : ℝ=>z*Circle.exp t) from contMDiff_const.mul contMDiff_circleExp).continuous

theorem positiveBoundaryLocalClockDomain_zero_mem (m : ℕ) (hm : 0<m) (a : PositiveAtlasIndex m hm)
    (z : Circle) (ha : z∈positiveBoundaryAtlasOpen m hm a) : 0∈positiveBoundaryLocalClockDomain m hm a z:=by
  simpa only [positiveBoundaryLocalClockDomain,mem_preimage,Circle.exp_zero,mul_one] using ha

theorem positiveBoundaryLocalClock_contDiffOn (m : ℕ) (hm : 0<m) (a : PositiveAtlasIndex m hm)
    (z : Circle) : ContDiffOn ℝ ∞ (positiveBoundaryLocalClock m hm a z) (positiveBoundaryLocalClockDomain m hm a z) :=by
  have hγ : ContMDiff 𝓘(ℝ,ℝ) (𝓡 1) ∞ (fun t : ℝ=>z*Circle.exp t):=contMDiff_const.mul contMDiff_circleExp
  have hF : ContDiff ℝ ∞ (fun t : ℝ=>finalBoundary m hm (z*Circle.exp t)):=
    ((finalBoundary_contMDiff m hm).comp hγ).contDiff
  have hmaps : ∀t∈positiveBoundaryLocalClockDomain m hm a z,
      finalBoundary m hm (z*Circle.exp t)∈positiveWorldOpen m hm a:=by
    intro t ht
    exact ht
  have hr:=(positiveRawForward_contDiffOn m hm a).comp hF.contDiffOn hmaps
  exact (PiLp.proj 2 (fun _ : Fin 2=>ℝ) 1 : E2→L[ℝ]ℝ).contDiff.comp_contDiffOn hr

theorem positiveBoundaryLocalClock_hasDerivAt (m : ℕ) (hm : 0<m) (a : PositiveAtlasIndex m hm)
    (z : Circle) (ha : z∈positiveBoundaryAtlasOpen m hm a) :
    HasDerivAt (positiveBoundaryLocalClock m hm a z) (positiveBoundaryLocalClockDensity m hm a z) 0 :=by
  have hγ : ContMDiff 𝓘(ℝ,ℝ) (𝓡 1) ∞ (fun t : ℝ=>z*Circle.exp t):=contMDiff_const.mul contMDiff_circleExp
  have hF : ContDiff ℝ ∞ (fun t : ℝ=>finalBoundary m hm (z*Circle.exp t)):=
    ((finalBoundary_contMDiff m hm).comp hγ).contDiff
  have hcurve : HasDerivAt (fun t : ℝ=>finalBoundary m hm (z*Circle.exp t)) (boundaryAngularTangent m hm z) 0:=
    (hF.differentiable (by simp) 0).hasDerivAt
  have hr : ContDiffAt ℝ ∞ (positiveRawForward m hm a) (finalBoundary m hm z):=
    ((positiveRawForward_contDiffOn m hm a) _ ha).contDiffAt ((positiveWorldOpen_isOpen m hm a).mem_nhds ha)
  have hr0 : HasFDerivAt (positiveRawForward m hm a)
      (fderiv ℝ (positiveRawForward m hm a) (finalBoundary m hm z))
        (finalBoundary m hm (z*Circle.exp 0)):=by
    simpa only [Circle.exp_zero,mul_one] using (hr.differentiableAt (by simp)).hasFDerivAt
  have hc:=hr0.comp_hasDerivAt 0 hcurve
  have hproj:=(PiLp.proj 2 (fun _ : Fin 2=>ℝ) 1 : E2→L[ℝ]ℝ).hasFDerivAt.comp_hasDerivAt 0 hc
  exact hproj

theorem positiveBoundaryLocalClockDensity_ne_zero (m : ℕ) (hm : 0<m) (a : PositiveAtlasIndex m hm)
    (z : Circle) (ha : z∈positiveBoundaryAtlasOpen m hm a) : positiveBoundaryLocalClockDensity m hm a z≠0:=
  boundaryAngularTangent_written_tangent_ne_zero m hm a z ha

/-- Normalized REAL original clock. The denominator is its ACTUAL proved
nonzero derivative, so its derivative along the original angular path is +1. -/
def positiveBoundaryPositiveClock (m : ℕ) (hm : 0<m) (a : PositiveAtlasIndex m hm)
    (z : Circle) (t : ℝ) : ℝ:=
  (positiveBoundaryLocalClock m hm a z t-positiveBoundaryLocalClock m hm a z 0)/
    positiveBoundaryLocalClockDensity m hm a z

theorem positiveBoundaryPositiveClock_contDiffOn (m : ℕ) (hm : 0<m) (a : PositiveAtlasIndex m hm)
    (z : Circle) : ContDiffOn ℝ ∞ (positiveBoundaryPositiveClock m hm a z) (positiveBoundaryLocalClockDomain m hm a z) :=
  ((positiveBoundaryLocalClock_contDiffOn m hm a z).sub contDiffOn_const).div_const _

theorem positiveBoundaryPositiveClock_hasDerivAt_one (m : ℕ) (hm : 0<m) (a : PositiveAtlasIndex m hm)
    (z : Circle) (ha : z∈positiveBoundaryAtlasOpen m hm a) :
    HasDerivAt (positiveBoundaryPositiveClock m hm a z) 1 0 :=by
  have h:=((positiveBoundaryLocalClock_hasDerivAt m hm a z ha).sub_const
    (positiveBoundaryLocalClock m hm a z 0)).div_const (positiveBoundaryLocalClockDensity m hm a z)
  convert! h using 1; simp [div_self (positiveBoundaryLocalClockDensity_ne_zero m hm a z ha)]

/-- A genuine scalar local inverse for a function smooth on its REAL open
clock domain. The cut-off agrees with the entire original function on an
open neighborhood; no global smoothness is asserted for the original map. -/
theorem actualScalarClock_exists_localInverse {f : ℝ→ℝ} {U : Set ℝ}
    (hU : IsOpen U) (h0 : 0∈U) (hf : ContDiffOn ℝ ∞ f U)
    (hd : HasDerivAt f 1 0) :
    ∃ Φ : PartialDiffeomorph 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ℝ ℝ ∞,
      0∈Φ.source ∧ Φ.source⊆U ∧ EqOn f Φ Φ.source :=by
  obtain ⟨r,hr,hrU⟩:=Metric.mem_nhds_iff.mp (hU.mem_nhds h0)
  let b : ContDiffBump (0 : ℝ):={rIn:=r/4,rOut:=r/2,rIn_pos:=by linarith,rIn_lt_rOut:=by linarith}
  let G : ℝ→ℝ:=fun t=>b t*f t
  have hsupport : tsupport (b : ℝ→ℝ)⊆U:=by
    rw [b.tsupport_eq]
    exact (Metric.closedBall_subset_ball (by change r/2<r;linarith)).trans hrU
  have hG : ContDiff ℝ ∞ G:=by
    have hGM : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ∞ G:=by
      refine contMDiff_of_tsupport fun t ht=>?_
      have htU : t∈U:=hsupport (tsupport_mul_subset_left ht)
      exact ((b.contDiffAt).mul ((hf t htU).contDiffAt (hU.mem_nhds htU))).contMDiffAt
    exact hGM.contDiff
  have hGerm : G=ᶠ[𝓝 (0 : ℝ)] f:=by
    filter_upwards [b.eventuallyEq_one] with t ht
    change b t*f t=f t
    simp only [Pi.one_apply] at ht
    rw [ht,one_mul]
  have hD : HasFDerivAt G (ContinuousLinearEquiv.refl ℝ ℝ : ℝ→L[ℝ]ℝ) 0:=by
    convert! (hd.congr_of_eventuallyEq hGerm).hasFDerivAt using 1
    ext
    simp
  obtain ⟨e0,he0,h0e0,he0s,he0t⟩:=exists_smooth_inverse_chart hG (ContinuousLinearEquiv.refl ℝ ℝ) hD
  let V : Set ℝ:=Metric.ball 0 b.rIn∩U
  have hV : IsOpen V:=Metric.isOpen_ball.inter hU
  let e:=e0.restrOpen V hV
  have h0e : (0 : ℝ)∈e.source:=⟨h0e0,Metric.mem_ball_self b.rIn_pos,h0⟩
  have heU : e.source⊆U:=fun t ht=>ht.2.2
  have hEq : EqOn f e e.source:=by
    intro t ht
    change f t=e0 t
    rw [he0 t]
    change f t=b t*f t
    rw [b.one_of_mem_closedBall (Metric.ball_subset_closedBall ht.2.1),one_mul]
  let Φ : PartialDiffeomorph 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ℝ ℝ ∞:={
    toPartialEquiv:=e.toPartialEquiv
    open_source:=e.open_source
    open_target:=e.open_target
    contMDiffOn_toFun:=(he0s.mono inter_subset_left).contMDiffOn
    contMDiffOn_invFun:=(he0t.mono inter_subset_left).contMDiffOn}
  exact ⟨Φ,h0e,heU,hEq⟩

/-- The actual normalized original angular clock has a true smooth local
inverse with its source INSIDE the actual active written chart domain. -/
theorem positiveBoundaryPositiveClock_exists_localInverse (m : ℕ) (hm : 0<m)
    (a : PositiveAtlasIndex m hm) (z : Circle) (ha : z∈positiveBoundaryAtlasOpen m hm a) :
    ∃ Φ : PartialDiffeomorph 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ℝ ℝ ∞,
      0∈Φ.source ∧ Φ.source⊆positiveBoundaryLocalClockDomain m hm a z ∧
      EqOn (positiveBoundaryPositiveClock m hm a z) Φ Φ.source :=
  actualScalarClock_exists_localInverse (positiveBoundaryLocalClockDomain_isOpen m hm a z)
    (positiveBoundaryLocalClockDomain_zero_mem m hm a z ha)
    (positiveBoundaryPositiveClock_contDiffOn m hm a z)
    (positiveBoundaryPositiveClock_hasDerivAt_one m hm a z ha)

theorem positiveBoundaryPositiveClock_isLocalDiffeomorphAt (m : ℕ) (hm : 0<m)
    (a : PositiveAtlasIndex m hm) (z : Circle) (ha : z∈positiveBoundaryAtlasOpen m hm a) :
    IsLocalDiffeomorphAt 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ∞ (positiveBoundaryPositiveClock m hm a z) 0:=by
  obtain ⟨Φ,h0,_,hEq⟩:=positiveBoundaryPositiveClock_exists_localInverse m hm a z ha
  exact ⟨Φ,h0,hEq⟩

/-- Actual scalar affine diffeomorphism used only to undo the proved positive
normalization of the original boundary clock. -/
def actualScalarAffineDiffeomorph (d : ℝ) (hd : d≠0) (c : ℝ) :
    Diffeomorph 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ℝ ℝ ∞ where
  toEquiv:={
    toFun:=fun t=>d*t+c
    invFun:=fun t=>(t-c)/d
    left_inv:=by intro t;field_simp [hd];ring
    right_inv:=by intro t;field_simp [hd];ring}
  contMDiff_toFun:=((contDiff_const.mul contDiff_id).add contDiff_const).contMDiff
  contMDiff_invFun:=((contDiff_id.sub contDiff_const).div_const d).contMDiff

theorem positiveBoundaryPositiveClock_unnormalize (m : ℕ) (hm : 0<m)
    (a : PositiveAtlasIndex m hm) (z : Circle) (ha : z∈positiveBoundaryAtlasOpen m hm a) (t : ℝ) :
    positiveBoundaryLocalClockDensity m hm a z*positiveBoundaryPositiveClock m hm a z t+
      positiveBoundaryLocalClock m hm a z 0=positiveBoundaryLocalClock m hm a z t:=by
  dsimp only [positiveBoundaryPositiveClock]
  field_simp [positiveBoundaryLocalClockDensity_ne_zero m hm a z ha]
  ring

/-- A genuine source chart for the SAME original Circle, built from the real
angular inverse and the ACTUAL original clock local inverse. The codomain is
Euc1 through its actual continuous linear equivalence, not a model alias. -/
theorem exists_positiveBoundaryCircle_sourceChart (m : ℕ) (hm : 0<m)
    (a : PositiveAtlasIndex m hm) (z : Circle) (ha : z∈positiveBoundaryAtlasOpen m hm a) :
    letI:=positiveChartedSpace m hm
    ∃ d : OpenPartialHomeomorph Circle (EuclideanSpace ℝ (Fin 1)),
      z∈d.source ∧d∈IsManifold.maximalAtlas (𝓡 1) ∞ Circle ∧
      MapsTo (positiveBoundaryCircle m hm) d.source (positiveNativeChart m hm a).source ∧
      ∀v∈d.source,(positiveNativeChart m hm a).extend (𝓡∂ 2) (positiveBoundaryCircle m hm v)=
        DoubleTwistSeifertNegativeBowl.bowlBoundaryCircleNormalEquiv (d v,0) :=by
  let _:=positiveChartedSpace m hm
  let _:=positive_isManifold m hm
  obtain ⟨Φ,h0Φ,hΦU,hΦeq⟩:=positiveBoundaryPositiveClock_exists_localInverse m hm a z ha
  let c:=DoubleTwistSeifertNegativeBowl.bowlAngularChart z
  let A:=actualScalarAffineDiffeomorph (positiveBoundaryLocalClockDensity m hm a z)
    (positiveBoundaryLocalClockDensity_ne_zero m hm a z ha) (positiveBoundaryLocalClock m hm a z 0)
  let B : PartialDiffeomorph 𝓘(ℝ,ℝ) (𝓡 1) ℝ (EuclideanSpace ℝ (Fin 1)) ∞:=
    DoubleTwistSeifertNegativeBowl.bowlOneCoordinate.symm.toDiffeomorph.toPartialDiffeomorph
  let θ:=A.toPartialDiffeomorph.trans B
  let p:=(c.trans Φ).trans θ
  let d:=p.toOpenPartialHomeomorph
  have hc0 : c.symm 0=z:=by
    change z*Circle.exp 0=z
    simp only [Circle.exp_zero,mul_one]
  have hcz : c z=0:=by
    have h:=c.toPartialEquiv.right_inv
      (DoubleTwistSeifertNegativeBowl.bowlAngularChart_zero_target z)
    change c (c.symm 0)=0 at h
    rw [hc0] at h
    exact h
  have hzC : z∈c.source:=by
    have h:=c.toPartialEquiv.map_target
      (DoubleTwistSeifertNegativeBowl.bowlAngularChart_zero_target z)
    change c.symm 0∈c.source at h
    rw [hc0] at h
    exact h
  have hzD : z∈d.source:=by
    refine ⟨⟨hzC,?_⟩,?_⟩
    · change c z∈Φ.source
      rw [hcz];exact h0Φ
    · exact ⟨mem_univ _,mem_univ _⟩
  have hd : d∈IsManifold.maximalAtlas (𝓡 1) ∞ Circle:=
    (IsManifold.mem_maximalAtlas_iff_contMDiffOn d).mpr ⟨p.contMDiffOn,p.symm.contMDiffOn⟩
  have hmap : MapsTo (positiveBoundaryCircle m hm) d.source (positiveNativeChart m hm a).source:=by
    intro v hv
    have ht:=hΦU hv.1.2
    change positiveBoundaryCircle m hm (c.symm (c v))∈(positiveNativeChart m hm a).source at ht
    have hleft : c.symm (c v)=v:=c.toPartialEquiv.left_inv hv.1.1
    rw [hleft] at ht
    exact ht
  refine ⟨d,hzD,hd,hmap,?_⟩
  intro v hv
  have hclock : DoubleTwistSeifertNegativeBowl.bowlOneCoordinate (d v)=
      positiveRawForward m hm a (finalBoundary m hm v) 1:=by
    change DoubleTwistSeifertNegativeBowl.bowlOneCoordinate
      (DoubleTwistSeifertNegativeBowl.bowlOneCoordinate.symm
        (positiveBoundaryLocalClockDensity m hm a z*Φ (c v)+positiveBoundaryLocalClock m hm a z 0))=_
    have hvΦ : c v∈Φ.source:=hv.1.2
    have hclockEq : positiveBoundaryPositiveClock m hm a z (c v)=Φ (c v):=hΦeq hvΦ
    rw [DoubleTwistSeifertNegativeBowl.bowlOneCoordinate.apply_symm_apply,
      ←hclockEq,positiveBoundaryPositiveClock_unnormalize m hm a z ha]
    change positiveRawForward m hm a (finalBoundary m hm (c.symm (c v))) 1=_
    have hleft : c.symm (c v)=v:=c.toPartialEquiv.left_inv hv.1.1
    rw [hleft]
  change (𝓡∂ 2) (positiveNativeChart m hm a (positiveBoundaryCircle m hm v))=_
  rw [positiveNativeChart_model m hm a _ (hmap hv),
    DoubleTwistSeifertNegativeBowl.bowlBoundaryCircleNormalEquiv_axis]
  ext j
  fin_cases j
  · change positiveRawForward m hm a (finalBoundary m hm v) 0=0
    exact positiveBoundaryCircle_rawForward_zero m hm a v (hmap hv)
  · change positiveRawForward m hm a (finalBoundary m hm v) 1=
      DoubleTwistSeifertNegativeBowl.bowlOneCoordinate (d v)
    exact hclock.symm

/-- Direct scalar-complement normal form in genuine native source/target
charts, valid at EVERY original Circle point including all eight endpoints. -/
theorem positiveBoundaryCircle_isImmersionAtOfComplement (m : ℕ) (hm : 0<m) (z : Circle) :
    letI:=positiveChartedSpace m hm
    IsImmersionAtOfComplement ℝ (𝓡 1) (𝓡∂ 2) ∞ (positiveBoundaryCircle m hm) z :=by
  let _:=positiveChartedSpace m hm
  let _:=positive_isManifold m hm
  let a:=positiveSelectedIndex m hm (positiveBoundaryCircle m hm z)
  have ha : z∈positiveBoundaryAtlasOpen m hm a:=positiveSelectedIndex_mem_worldOpen m hm _
  obtain ⟨d,hzD,hd,hmap,hnormal⟩:=exists_positiveBoundaryCircle_sourceChart m hm a z ha
  have he : positiveNativeChart m hm a∈IsManifold.maximalAtlas (𝓡∂ 2) ∞ (PositiveCarrier m hm):=
    IsManifold.subset_maximalAtlas (positiveNativeChart_mem_atlas m hm a)
  apply IsImmersionAtOfComplement.mk_of_charts
    DoubleTwistSeifertNegativeBowl.bowlBoundaryCircleNormalEquiv d (positiveNativeChart m hm a)
    hzD (hmap hzD) hd he hmap
  intro u hu
  have huD : u∈d.target:=by
    have hu' : (𝓡 1).symm u∈d.target ∧u∈range (𝓡 1):=by
      simpa only [OpenPartialHomeomorph.extend_target,mem_inter_iff,mem_preimage] using hu
    exact hu'.1
  have hvD:=d.map_target huD
  have h:=hnormal _ hvD
  rw [d.right_inv huD] at h
  exact h

theorem positiveBoundaryCircle_isImmersionOfComplement (m : ℕ) (hm : 0<m) :
    letI:=positiveChartedSpace m hm
    IsImmersionOfComplement ℝ (𝓡 1) (𝓡∂ 2) ∞ (positiveBoundaryCircle m hm):=
  positiveBoundaryCircle_isImmersionAtOfComplement m hm

theorem positiveBoundaryCircle_isSmoothEmbedding (m : ℕ) (hm : 0<m) :
    letI:=positiveChartedSpace m hm
    IsSmoothEmbedding (𝓡 1) (𝓡∂ 2) ∞ (positiveBoundaryCircle m hm):=by
  let _:=positiveChartedSpace m hm
  exact ⟨(positiveBoundaryCircle_isImmersionOfComplement m hm).isImmersion,
    ((positiveBoundaryCircle_continuous m hm).isClosedEmbedding (positiveBoundaryCircle_injective m hm)).isEmbedding⟩

/-- Bundled actual strong inclusion of the SAME literal carrier. -/
def positiveNativeInclusion (m : ℕ) (hm : 0<m) :
    letI:=positiveChartedSpace m hm
    TauCeti.SmoothEmbedding (𝓡∂ 2) 𝓘(ℝ,Space) ∞ (PositiveCarrier m hm) Space:=by
  let _:=positiveChartedSpace m hm
  exact ⟨⟨Subtype.val,positiveInclusion_contMDiff m hm⟩,positiveInclusion_isSmoothEmbedding m hm⟩

/-- The genuine generated oriented atlas of the entire SAME surface. All
fields are derived by the verified geometric factory from actual strong j,
actual dotProduct-unit N, and EVERY actual native tangent orthogonality. -/
def positiveCoorientedAtlas (m : ℕ) (hm : 0<m) :
    letI:=positiveChartedSpace m hm
    SurfaceLocalGeometry.OrientedAtlas (PositiveCarrier m hm):=by
  let _:=positiveChartedSpace m hm
  let _:=positive_isManifold m hm
  exact PositiveSurfaceSphereBridge.coorientedAtlas (positiveNativeInclusion m hm)
    (positiveUnitNormal m hm) (positiveUnitNormal_continuous m hm)
    (positiveUnitNormal_dotProduct_unit m hm) (positiveUnitNormal_native_dotProduct_orthogonal m hm)

theorem positiveCoorientedAtlas_covers (m : ℕ) (hm : 0<m) (w : PositiveCarrier m hm) :
    letI:=positiveChartedSpace m hm
    ∃ e∈(positiveCoorientedAtlas m hm).charts,w∈e.source:=by
  let _:=positiveChartedSpace m hm
  exact (positiveCoorientedAtlas m hm).covers w

theorem positiveCoorientedAtlas_density_pos (m : ℕ) (hm : 0<m)
    (e : OpenPartialHomeomorph (PositiveCarrier m hm) NativeHalfSpace)
    (w : PositiveCarrier m hm) :
    letI:=positiveChartedSpace m hm
    letI:=positive_isManifold m hm
    e∈(positiveCoorientedAtlas m hm).charts→w∈e.source→
      0<PositiveSurfaceSphereBridge.nativeChartDensity (positiveNativeInclusion m hm)
        (positiveUnitNormal m hm) e w:=by
  let _:=positiveChartedSpace m hm
  let _:=positive_isManifold m hm
  intro he hp
  exact PositiveSurfaceSphereBridge.coorientedAtlas_density_pos (positiveNativeInclusion m hm)
    (positiveUnitNormal m hm) (positiveUnitNormal_continuous m hm)
    (positiveUnitNormal_dotProduct_unit m hm) (positiveUnitNormal_native_dotProduct_orthogonal m hm) e he w hp

/-- Literal row determinant equals the Euclidean dot/cross frame scalar. -/
theorem actualThreeRows_det_dot_cross (N V T : Space) :
    Matrix.det ![N,V,T]=dotProduct N (crossProduct V T):=
  (triple_product_eq_det N V T).symm

/-- Inwardness is supplied in ACTUAL preferred chart coordinates. Its
identification with the technical tangent-model cast follows the proved
preferred-chart differential, not an unproved geometric model alias. -/
theorem positivePriorityInwardNative_preferred_normal_pos (m : ℕ) (hm : 0<m) (z : Circle) :
    letI:=positiveChartedSpace m hm
    letI:=positive_isManifold m hm
    0<(tangentSpaceCastModel (𝓡∂ 2) (positiveBoundaryCircle m hm z)
      (positivePriorityInwardNative m hm z)) 0:=by
  let _:=positiveChartedSpace m hm
  let _:=positive_isManifold m hm
  let w:=positiveBoundaryCircle m hm z
  let a:=positiveSelectedIndex m hm w
  have ha : z∈positiveBoundaryAtlasOpen m hm a:=positiveSelectedIndex_mem_worldOpen m hm w
  have h:=positivePriorityInwardNative_every_normal_positive m hm a z ha
  change 0<(mvfderiv (𝓡∂ 2) (extChartAt (𝓡∂ 2) w) w (positivePriorityInwardNative m hm z)) 0 at h
  rw [SurfaceBoundaryDefiningFunction.preferredChart_mvfderiv] at h
  exact h

/-- Every generated positively cooriented chart has a NEGATIVE actual
original-angular tangent coordinate. The actual normal, inward and tangent
frame is the one generated from m/hm, including all closedcore endpoints. -/
theorem positiveCoorientedAtlas_originalAngular_negative (m : ℕ) (hm : 0<m)
    (e : OpenPartialHomeomorph (PositiveCarrier m hm) NativeHalfSpace) (z : Circle) :
    letI:=positiveChartedSpace m hm
    letI:=positive_isManifold m hm
    e∈(positiveCoorientedAtlas m hm).charts→positiveBoundaryCircle m hm z∈e.source→
      ∃τ : TangentSpace (𝓡∂ 2) (positiveBoundaryCircle m hm z),
        mvfderiv (𝓡∂ 2) (Subtype.val : PositiveCarrier m hm→Space) (positiveBoundaryCircle m hm z) τ=
          boundaryAngularTangent m hm z ∧
        (mvfderiv (𝓡∂ 2) (e.extend (𝓡∂ 2)) (positiveBoundaryCircle m hm z) τ) 1<0:=by
  let _:=positiveChartedSpace m hm
  let _:=positive_isManifold m hm
  intro he hp
  let w:=positiveBoundaryCircle m hm z
  let a:=positiveSelectedIndex m hm w
  have ha : z∈positiveBoundaryAtlasOpen m hm a:=positiveSelectedIndex_mem_worldOpen m hm w
  obtain ⟨τ,hτ⟩:=boundaryAngularTangent_native_tangent m hm z
  have hT : (tangentSpaceCastModel (𝓡∂ 2) w τ) 0=0:=by
    have heq : mvfderiv (𝓡∂ 2) (extChartAt (𝓡∂ 2) w) w=
        (tangentSpaceCastModel (𝓡∂ 2) w).toContinuousLinearMap:=
      SurfaceBoundaryDefiningFunction.preferredChart_mvfderiv w
    have hcoord : (mvfderiv (𝓡∂ 2) (extChartAt (𝓡∂ 2) w) w τ) 0=
        (tangentSpaceCastModel (𝓡∂ 2) w τ) 0:=congrArg (fun L=>(L τ) 0) heq
    rw [←hcoord]
    change (mvfderiv (𝓡∂ 2) ((positiveNativeChart m hm a).extend (𝓡∂ 2)) w τ) 0=0
    rw [positiveNativeChart_extended_mvfderiv m hm a w ha]
    change ((fderiv ℝ (positiveRawForward m hm a) (finalBoundary m hm z))
      (mvfderiv (𝓡∂ 2) (Subtype.val : PositiveCarrier m hm→Space) w τ)) 0=0
    rw [hτ]
    exact boundaryAngularTangent_every_normal_zero m hm a z ha
  have hb : (𝓡∂ 2).IsBoundaryPoint w:=by
    change w∈(𝓡∂ 2).boundary (PositiveCarrier m hm)
    rw [←positiveBoundaryCircle_range m hm]
    exact mem_range_self z
  have hF : 0<Matrix.det ![positiveUnitNormal m hm w,
      -(mvfderiv (𝓡∂ 2) (Subtype.val : PositiveCarrier m hm→Space) w (positivePriorityInwardNative m hm z)),
      mvfderiv (𝓡∂ 2) (Subtype.val : PositiveCarrier m hm→Space) w τ]:=by
    rw [actualThreeRows_det_dot_cross,hτ]
    exact positivePriorityInwardNative_outwardFirstFrame m hm z
  refine ⟨τ,hτ,?_⟩
  exact PositiveSurfaceSphereBridge.coorientedAtlas_native_boundary_tangent_negative
    (positiveNativeInclusion m hm) (positiveUnitNormal m hm) (positiveUnitNormal_continuous m hm)
    (positiveUnitNormal_dotProduct_unit m hm) (positiveUnitNormal_native_dotProduct_orthogonal m hm)
    e he w hp hb (positivePriorityInwardNative m hm z) τ
    (positivePriorityInwardNative_preferred_normal_pos m hm z) hT hF

/-- A positive scalar inverse clock on its ENTIRE actual source, obtained by
restricting the genuine IFT chart to the open positive-derivative locus.
Positivity is computed from the actual original derivative, not an input field. -/
theorem actualScalarClock_exists_positive_localInverse {f : ℝ→ℝ} {U : Set ℝ}
    (hU : IsOpen U) (h0 : 0∈U) (hf : ContDiffOn ℝ ∞ f U)
    (hd : HasDerivAt f 1 0) :
    ∃ Ψ : PartialDiffeomorph 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ℝ ℝ ∞,
      0∈Ψ.source ∧Ψ.source⊆U ∧EqOn f Ψ Ψ.source ∧
      ∀t∈Ψ.source,0<deriv f t:=by
  obtain ⟨Φ,h0Φ,hΦU,hEq⟩:=actualScalarClock_exists_localInverse hU h0 hf hd
  have hΦ : ContDiffOn ℝ ∞ Φ Φ.source:=Φ.contMDiffOn.contDiffOn
  have hΦd : ContinuousOn (deriv Φ) Φ.source:=
    hΦ.continuousOn_deriv_of_isOpen Φ.open_source (by simp)
  let W : Set ℝ:=Φ.source∩(deriv Φ) ⁻¹'Ioi 0
  have hW : IsOpen W:=hΦd.isOpen_inter_preimage Φ.open_source isOpen_Ioi
  have hd0 : HasDerivAt Φ 1 0:=
    hd.congr_of_eventuallyEq (hEq.eventuallyEq_of_mem (Φ.open_source.mem_nhds h0Φ)).symm
  have h0W : (0 : ℝ)∈W:=⟨h0Φ,by change 0<deriv Φ 0;rw [hd0.deriv];norm_num⟩
  let e:=Φ.toOpenPartialHomeomorph.restrOpen W hW
  let Ψ : PartialDiffeomorph 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ℝ ℝ ∞:={
    toPartialEquiv:=e.toPartialEquiv
    open_source:=e.open_source
    open_target:=e.open_target
    contMDiffOn_toFun:=Φ.contMDiffOn.mono inter_subset_left
    contMDiffOn_invFun:=Φ.symm.contMDiffOn.mono inter_subset_left}
  refine ⟨Ψ,⟨h0Φ,h0W⟩,(fun _ ht=>hΦU ht.1),(fun _ ht=>hEq ht.1),?_⟩
  intro t ht
  have hdΦ : HasDerivAt Φ (deriv Φ t) t:=
    ((hΦ t ht.1).contDiffAt (Φ.open_source.mem_nhds ht.1)).differentiableAt (by simp) |>.hasDerivAt
  have hdf : HasDerivAt f (deriv Φ t) t:=
    hdΦ.congr_of_eventuallyEq (hEq.eventuallyEq_of_mem (Φ.open_source.mem_nhds ht.1))
  rw [hdf.deriv]
  exact ht.2.2

theorem positiveBoundaryPositiveClock_exists_whole_positive_localInverse (m : ℕ) (hm : 0<m)
    (a : PositiveAtlasIndex m hm) (z : Circle) (ha : z∈positiveBoundaryAtlasOpen m hm a) :
    ∃ Ψ : PartialDiffeomorph 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ℝ ℝ ∞,
      0∈Ψ.source ∧Ψ.source⊆positiveBoundaryLocalClockDomain m hm a z ∧
      EqOn (positiveBoundaryPositiveClock m hm a z) Ψ Ψ.source ∧
      ∀t∈Ψ.source,0<deriv (positiveBoundaryPositiveClock m hm a z) t:=
  actualScalarClock_exists_positive_localInverse (positiveBoundaryLocalClockDomain_isOpen m hm a z)
    (positiveBoundaryLocalClockDomain_zero_mem m hm a z ha)
    (positiveBoundaryPositiveClock_contDiffOn m hm a z)
    (positiveBoundaryPositiveClock_hasDerivAt_one m hm a z ha)

/-- The ACTUAL forward/inverse spatial derivatives of the all-real prepared
motion. These are the frozen stage2 functions, not a derivative certificate. -/
def preparedForwardDerivative (m : ℕ) (hm : 0<m) (tau : ℝ) (x : Space) : Space→L[ℝ]Space:=
  fderiv ℝ (fun w=>DoubleTwistSeifertPositivePortMotion.stagedMap m hm (tau,w)) x

def preparedInverseDerivative (m : ℕ) (hm : 0<m) (tau : ℝ) (x : Space) : Space→L[ℝ]Space:=
  fderiv ℝ (fun w=>DoubleTwistSeifertPositivePortMotion.stagedInverse m hm (tau,w)) x

theorem preparedForwardDerivative_joint_smooth (m : ℕ) (hm : 0<m) :
    ContDiff ℝ ∞ (fun q : ℝ×Space=>preparedForwardDerivative m hm q.1 q.2):=by
  have h : ContDiff ℝ ∞ (fun q : (ℝ×Space)×Space=>
      DoubleTwistSeifertPositivePortMotion.stagedMap m hm (q.1.1,q.2)):=
    (DoubleTwistSeifertPositivePortMotion.staged_joint_smooth m hm).comp
      (contDiff_fst.fst.prodMk contDiff_snd)
  exact h.fderiv contDiff_snd (by simp)

theorem preparedInverseDerivative_joint_smooth (m : ℕ) (hm : 0<m) :
    ContDiff ℝ ∞ (fun q : ℝ×Space=>preparedInverseDerivative m hm q.1 q.2):=by
  have h : ContDiff ℝ ∞ (fun q : (ℝ×Space)×Space=>
      DoubleTwistSeifertPositivePortMotion.stagedInverse m hm (q.1.1,q.2)):=
    (DoubleTwistSeifertPositivePortMotion.stagedInverse_joint_smooth m hm).comp
      (contDiff_fst.fst.prodMk contDiff_snd)
  exact h.fderiv contDiff_snd (by simp)

/-- The actual product model adapter uses the proved model equality. -/
theorem preparedForwardDerivative_joint_contMDiff (m : ℕ) (hm : 0<m) :
    ContMDiff (𝓘(ℝ,ℝ).prod 𝓘(ℝ,Space)) 𝓘(ℝ,Space→L[ℝ]Space) ∞
      (fun q : ℝ×Space=>preparedForwardDerivative m hm q.1 q.2):=by
  rw [←modelWithCornersSelf_prod,chartedSpaceSelf_prod]
  exact (preparedForwardDerivative_joint_smooth m hm).contMDiff

theorem preparedInverseDerivative_joint_contMDiff (m : ℕ) (hm : 0<m) :
    ContMDiff (𝓘(ℝ,ℝ).prod 𝓘(ℝ,Space)) 𝓘(ℝ,Space→L[ℝ]Space) ∞
      (fun q : ℝ×Space=>preparedInverseDerivative m hm q.1 q.2):=by
  rw [←modelWithCornersSelf_prod,chartedSpaceSelf_prod]
  exact (preparedInverseDerivative_joint_smooth m hm).contMDiff

theorem preparedDerivative_inverse_left (m : ℕ) (hm : 0<m) (tau : ℝ) (x : Space) :
    (preparedInverseDerivative m hm tau
      (DoubleTwistSeifertPositivePortMotion.stagedMap m hm (tau,x))).comp
        (preparedForwardDerivative m hm tau x)=ContinuousLinearMap.id ℝ Space:=by
  have hF : Differentiable ℝ (fun w=>DoubleTwistSeifertPositivePortMotion.stagedMap m hm (tau,w)):=
    ((DoubleTwistSeifertPositivePortMotion.staged_joint_smooth m hm).comp
      (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
  have hR : Differentiable ℝ (fun w=>DoubleTwistSeifertPositivePortMotion.stagedInverse m hm (tau,w)):=
    ((DoubleTwistSeifertPositivePortMotion.stagedInverse_joint_smooth m hm).comp
      (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
  have h:=((hR _).hasFDerivAt).comp x ((hF x).hasFDerivAt)
  have hid : HasFDerivAt
      (fun w=>DoubleTwistSeifertPositivePortMotion.stagedInverse m hm
        (tau,DoubleTwistSeifertPositivePortMotion.stagedMap m hm (tau,w)))
      (ContinuousLinearMap.id ℝ Space) x:=by
    convert! (hasFDerivAt_id (𝕜:=ℝ) x) using 1
    funext w
    exact DoubleTwistSeifertPositivePortMotion.staged_inverse_left m hm tau w
  exact h.unique hid

theorem preparedDerivative_inverse_right (m : ℕ) (hm : 0<m) (tau : ℝ) (x : Space) :
    (preparedForwardDerivative m hm tau
      (DoubleTwistSeifertPositivePortMotion.stagedInverse m hm (tau,x))).comp
        (preparedInverseDerivative m hm tau x)=ContinuousLinearMap.id ℝ Space:=by
  have hF : Differentiable ℝ (fun w=>DoubleTwistSeifertPositivePortMotion.stagedMap m hm (tau,w)):=
    ((DoubleTwistSeifertPositivePortMotion.staged_joint_smooth m hm).comp
      (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
  have hR : Differentiable ℝ (fun w=>DoubleTwistSeifertPositivePortMotion.stagedInverse m hm (tau,w)):=
    ((DoubleTwistSeifertPositivePortMotion.stagedInverse_joint_smooth m hm).comp
      (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
  have h:=((hF _).hasFDerivAt).comp x ((hR x).hasFDerivAt)
  have hid : HasFDerivAt
      (fun w=>DoubleTwistSeifertPositivePortMotion.stagedMap m hm
        (tau,DoubleTwistSeifertPositivePortMotion.stagedInverse m hm (tau,w)))
      (ContinuousLinearMap.id ℝ Space) x:=by
    convert! (hasFDerivAt_id (𝕜:=ℝ) x) using 1
    funext w
    exact DoubleTwistSeifertPositivePortMotion.staged_inverse_right m hm tau w
  exact h.unique hid

/-- Canonical finite Euclidean-coordinate transpose, not the raw Pi3 adjoint. -/
def transposeRaw3 (A : Space→L[ℝ]Space) (n : Space) : Space:=
  fun i=>∑j : Fin 3,(A (Pi.single i 1)) j*n j

theorem transposeRaw3_dotProduct (A : Space→L[ℝ]Space) (n v : Space) :
    dotProduct (transposeRaw3 A n) v=dotProduct n (A v):=by
  have hv : v=v 0•Pi.single (0 : Fin 3) 1+v 1•Pi.single (1 : Fin 3) 1+v 2•Pi.single (2 : Fin 3) 1:=by
    ext i
    fin_cases i <;>simp
  have hA:=congrArg (fun w : Space=>A w) hv
  simp only [map_add,map_smul] at hA
  rw [hA]
  simp [transposeRaw3,dotProduct,Fin.sum_univ_three,Pi.smul_apply,smul_eq_mul]
  ring

def preparedBoundaryPoint (m : ℕ) (hm : 0<m) (z : Circle) : Space:=
  DoubleTwistSeifertBoundaryHeightTrack.boundaryTrack m hm (1,z)

def preparedInitialInward (m : ℕ) (hm : 0<m) (z : Circle) : Space:=
  preparedInverseDerivative m hm 1 (finalBoundary m hm z) (positivePriorityInwardRaw m hm z)

def preparedInitialNormal (m : ℕ) (hm : 0<m) (z : Circle) : Space:=
  transposeRaw3 (preparedForwardDerivative m hm 1 (preparedBoundaryPoint m hm z))
    (positiveUnitNormal m hm (positiveBoundaryCircle m hm z))

def preparedInitialTangent (m : ℕ) (hm : 0<m) (z : Circle) : Space:=
  deriv (fun t : ℝ=>preparedBoundaryPoint m hm (z*Circle.exp t)) 0

def preparedInwardTrack (m : ℕ) (hm : 0<m) (q : ℝ×Circle) : Space:=
  preparedForwardDerivative m hm q.1 (preparedBoundaryPoint m hm q.2) (preparedInitialInward m hm q.2)

def preparedTangentTrack (m : ℕ) (hm : 0<m) (q : ℝ×Circle) : Space:=
  preparedForwardDerivative m hm q.1 (preparedBoundaryPoint m hm q.2) (preparedInitialTangent m hm q.2)

def preparedNormalTrack (m : ℕ) (hm : 0<m) (q : ℝ×Circle) : Space:=
  transposeRaw3 (preparedInverseDerivative m hm q.1
    (DoubleTwistSeifertPositivePortMotion.stagedCurve m hm q)) (preparedInitialNormal m hm q.2)

/-- Nondegenerate ACTUAL Euclidean-coordinate dot product gives the canonical
transpose composition law with the correct reversed order. -/
theorem transposeRaw3_comp (A B : Space→L[ℝ]Space) (n : Space) :
    transposeRaw3 A (transposeRaw3 B n)=transposeRaw3 (B.comp A) n:=by
  apply dotProduct_eq
  intro v
  rw [transposeRaw3_dotProduct,transposeRaw3_dotProduct,transposeRaw3_dotProduct]
  rfl

@[simp] theorem transposeRaw3_id (n : Space) : transposeRaw3 (ContinuousLinearMap.id ℝ Space) n=n:=by
  apply dotProduct_eq
  intro v
  rw [transposeRaw3_dotProduct]
  rfl

theorem transposeRaw3_joint_smooth :
    ContDiff ℝ ∞ (fun q : (Space→L[ℝ]Space)×Space=>transposeRaw3 q.1 q.2):=by
  apply contDiff_pi.mpr
  intro i
  change ContDiff ℝ ∞ (fun q : (Space→L[ℝ]Space)×Space=>∑j : Fin 3,(q.1 (Pi.single i 1)) j*q.2 j)
  fun_prop

theorem transposeRaw3_joint_contMDiff :
    ContMDiff (𝓘(ℝ,Space→L[ℝ]Space).prod 𝓘(ℝ,Space)) 𝓘(ℝ,Space) ∞
      (fun q : (Space→L[ℝ]Space)×Space=>transposeRaw3 q.1 q.2):=by
  rw [←modelWithCornersSelf_prod,chartedSpaceSelf_prod]
  exact transposeRaw3_joint_smooth.contMDiff

theorem preparedBoundaryPoint_contMDiff (m : ℕ) (hm : 0<m) :
    ContMDiff (𝓡 1) 𝓘(ℝ,Space) ∞ (preparedBoundaryPoint m hm):=
  DoubleTwistSeifertBoundaryHeightTrack.boundaryTrack_slice_smooth m hm 1

theorem preparedInitialInward_contMDiff (m : ℕ) (hm : 0<m) :
    ContMDiff (𝓡 1) 𝓘(ℝ,Space) ∞ (preparedInitialInward m hm):=by
  let _:=positiveChartedSpace m hm
  let _:=positive_isManifold m hm
  have hD : ContMDiff (𝓡 1) 𝓘(ℝ,Space→L[ℝ]Space) ∞
      (fun z : Circle=>preparedInverseDerivative m hm 1 (finalBoundary m hm z)):=by
    have hp : ContMDiff (𝓡 1) (𝓘(ℝ,ℝ).prod 𝓘(ℝ,Space)) ∞
        (fun z : Circle=>( (1 : ℝ),finalBoundary m hm z)):=contMDiff_const.prodMk (finalBoundary_contMDiff m hm)
    have hc:=(preparedInverseDerivative_joint_contMDiff m hm).comp hp
    simpa only [Function.comp_def] using hc
  exact hD.clm_apply (positivePriorityInwardRaw_contMDiff m hm)

theorem preparedInitialNormal_contMDiff (m : ℕ) (hm : 0<m) :
    ContMDiff (𝓡 1) 𝓘(ℝ,Space) ∞ (preparedInitialNormal m hm):=by
  let _:=positiveChartedSpace m hm
  let _:=positive_isManifold m hm
  have hD : ContMDiff (𝓡 1) 𝓘(ℝ,Space→L[ℝ]Space) ∞
      (fun z : Circle=>preparedForwardDerivative m hm 1 (preparedBoundaryPoint m hm z)):=by
    have hp : ContMDiff (𝓡 1) (𝓘(ℝ,ℝ).prod 𝓘(ℝ,Space)) ∞
        (fun z : Circle=>( (1 : ℝ),preparedBoundaryPoint m hm z)):=contMDiff_const.prodMk (preparedBoundaryPoint_contMDiff m hm)
    have hc:=(preparedForwardDerivative_joint_contMDiff m hm).comp hp
    simpa only [Function.comp_def] using hc
  have hN : ContMDiff (𝓡 1) 𝓘(ℝ,Space) ∞
      (fun z : Circle=>positiveUnitNormal m hm (positiveBoundaryCircle m hm z)):=
    (positiveUnitNormal_contMDiff m hm).comp (positiveBoundaryCircle_contMDiff m hm)
  exact transposeRaw3_joint_contMDiff.comp (hD.prodMk hN)

theorem preparedInitialTangent_eq_actualInverseDerivative (m : ℕ) (hm : 0<m) (z : Circle) :
    preparedInitialTangent m hm z=
      preparedInverseDerivative m hm 1 (finalBoundary m hm z) (boundaryAngularTangent m hm z):=by
  have hR : ContDiff ℝ ∞ (fun w=>DoubleTwistSeifertPositivePortMotion.stagedInverse m hm (1,w)):=
    (DoubleTwistSeifertPositivePortMotion.stagedInverse_joint_smooth m hm).comp (contDiff_const.prodMk contDiff_id)
  have hγ : ContMDiff 𝓘(ℝ,ℝ) (𝓡 1) ∞ (fun t : ℝ=>z*Circle.exp t):=contMDiff_const.mul contMDiff_circleExp
  have hF : ContDiff ℝ ∞ (fun t : ℝ=>finalBoundary m hm (z*Circle.exp t)):=
    ((finalBoundary_contMDiff m hm).comp hγ).contDiff
  have hcurve : HasDerivAt (fun t : ℝ=>finalBoundary m hm (z*Circle.exp t)) (boundaryAngularTangent m hm z) 0:=
    (hF.differentiable (by simp) 0).hasDerivAt
  have hjet:=((hR.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt 0 hcurve
  have heq : (fun t : ℝ=>DoubleTwistSeifertPositivePortMotion.stagedInverse m hm
      (1,finalBoundary m hm (z*Circle.exp t)))=(fun t=>preparedBoundaryPoint m hm (z*Circle.exp t)):=by
    funext t
    exact DoubleTwistSeifertPositivePortMotion.staged_inverse_left m hm 1 _
  dsimp only [Function.comp_def] at hjet
  rw [heq] at hjet
  simpa only [preparedInitialTangent,preparedInverseDerivative,Circle.exp_zero,mul_one] using hjet.deriv

theorem preparedInitialTangent_contMDiff (m : ℕ) (hm : 0<m) :
    ContMDiff (𝓡 1) 𝓘(ℝ,Space) ∞ (preparedInitialTangent m hm):=by
  have hD : ContMDiff (𝓡 1) 𝓘(ℝ,Space→L[ℝ]Space) ∞
      (fun z : Circle=>preparedInverseDerivative m hm 1 (finalBoundary m hm z)):=by
    have hp : ContMDiff (𝓡 1) (𝓘(ℝ,ℝ).prod 𝓘(ℝ,Space)) ∞
        (fun z : Circle=>( (1 : ℝ),finalBoundary m hm z)):=contMDiff_const.prodMk (finalBoundary_contMDiff m hm)
    have hc:=(preparedInverseDerivative_joint_contMDiff m hm).comp hp
    simpa only [Function.comp_def] using hc
  have h:=hD.clm_apply (boundaryAngularTangent_contMDiff m hm)
  simpa only [←preparedInitialTangent_eq_actualInverseDerivative] using h

theorem preparedInwardTrack_contMDiff (m : ℕ) (hm : 0<m) :
    ContMDiff (𝓘(ℝ,ℝ).prod (𝓡 1)) 𝓘(ℝ,Space) ∞ (preparedInwardTrack m hm):=by
  have hD : ContMDiff (𝓘(ℝ,ℝ).prod (𝓡 1)) 𝓘(ℝ,Space→L[ℝ]Space) ∞
      (fun q : ℝ×Circle=>preparedForwardDerivative m hm q.1 (preparedBoundaryPoint m hm q.2)):=by
    have hp : ContMDiff (𝓘(ℝ,ℝ).prod (𝓡 1)) (𝓘(ℝ,ℝ).prod 𝓘(ℝ,Space)) ∞
        (fun q : ℝ×Circle=>(q.1,preparedBoundaryPoint m hm q.2)):=
      contMDiff_fst.prodMk ((preparedBoundaryPoint_contMDiff m hm).comp contMDiff_snd)
    have hc:=(preparedForwardDerivative_joint_contMDiff m hm).comp hp
    simpa only [Function.comp_def] using hc
  exact hD.clm_apply ((preparedInitialInward_contMDiff m hm).comp contMDiff_snd)

theorem preparedTangentTrack_contMDiff (m : ℕ) (hm : 0<m) :
    ContMDiff (𝓘(ℝ,ℝ).prod (𝓡 1)) 𝓘(ℝ,Space) ∞ (preparedTangentTrack m hm):=by
  have hD : ContMDiff (𝓘(ℝ,ℝ).prod (𝓡 1)) 𝓘(ℝ,Space→L[ℝ]Space) ∞
      (fun q : ℝ×Circle=>preparedForwardDerivative m hm q.1 (preparedBoundaryPoint m hm q.2)):=by
    have hp : ContMDiff (𝓘(ℝ,ℝ).prod (𝓡 1)) (𝓘(ℝ,ℝ).prod 𝓘(ℝ,Space)) ∞
        (fun q : ℝ×Circle=>(q.1,preparedBoundaryPoint m hm q.2)):=
      contMDiff_fst.prodMk ((preparedBoundaryPoint_contMDiff m hm).comp contMDiff_snd)
    have hc:=(preparedForwardDerivative_joint_contMDiff m hm).comp hp
    simpa only [Function.comp_def] using hc
  exact hD.clm_apply ((preparedInitialTangent_contMDiff m hm).comp contMDiff_snd)

theorem preparedNormalTrack_contMDiff (m : ℕ) (hm : 0<m) :
    ContMDiff (𝓘(ℝ,ℝ).prod (𝓡 1)) 𝓘(ℝ,Space) ∞ (preparedNormalTrack m hm):=by
  have hD : ContMDiff (𝓘(ℝ,ℝ).prod (𝓡 1)) 𝓘(ℝ,Space→L[ℝ]Space) ∞
      (fun q : ℝ×Circle=>preparedInverseDerivative m hm q.1
        (DoubleTwistSeifertPositivePortMotion.stagedCurve m hm q)):=by
    have hp : ContMDiff (𝓘(ℝ,ℝ).prod (𝓡 1)) (𝓘(ℝ,ℝ).prod 𝓘(ℝ,Space)) ∞
        (fun q : ℝ×Circle=>(q.1,DoubleTwistSeifertPositivePortMotion.stagedCurve m hm q)):=
      contMDiff_fst.prodMk (DoubleTwistSeifertPositivePortMotion.stagedCurve_joint_smooth m hm)
    have hc:=(preparedInverseDerivative_joint_contMDiff m hm).comp hp
    simpa only [Function.comp_def] using hc
  exact transposeRaw3_joint_contMDiff.comp
    (hD.prodMk ((preparedInitialNormal_contMDiff m hm).comp contMDiff_snd))

theorem prepared_tracks_final (m : ℕ) (hm : 0<m) (z : Circle) :
    preparedNormalTrack m hm (1,z)=positiveUnitNormal m hm (positiveBoundaryCircle m hm z) ∧
      preparedInwardTrack m hm (1,z)=positivePriorityInwardRaw m hm z ∧
      preparedTangentTrack m hm (1,z)=boundaryAngularTangent m hm z:=by
  have hpoint : DoubleTwistSeifertPositivePortMotion.stagedMap m hm (1,preparedBoundaryPoint m hm z)=
      finalBoundary m hm z:=rfl
  have hback : DoubleTwistSeifertPositivePortMotion.stagedInverse m hm (1,finalBoundary m hm z)=
      preparedBoundaryPoint m hm z:=DoubleTwistSeifertPositivePortMotion.staged_inverse_left m hm 1 _
  have hL:=preparedDerivative_inverse_left m hm 1 (preparedBoundaryPoint m hm z)
  rw [hpoint] at hL
  have hR:=preparedDerivative_inverse_right m hm 1 (finalBoundary m hm z)
  rw [hback] at hR
  constructor
  · change transposeRaw3 (preparedInverseDerivative m hm 1 (finalBoundary m hm z))
      (transposeRaw3 (preparedForwardDerivative m hm 1 (preparedBoundaryPoint m hm z))
        (positiveUnitNormal m hm (positiveBoundaryCircle m hm z)))=_
    rw [transposeRaw3_comp,hR,transposeRaw3_id]
  constructor
  · exact congrArg (fun L : Space→L[ℝ]Space=>L (positivePriorityInwardRaw m hm z)) hR
  · unfold preparedTangentTrack
    rw [preparedInitialTangent_eq_actualInverseDerivative]
    exact congrArg (fun L : Space→L[ℝ]Space=>L (boundaryAngularTangent m hm z)) hR

/-- Literal three-coordinate Gram identity. No raw Pi Banach adjoint or norm
is used in this Euclidean dot/cross computation. -/
theorem actualThreeFrame_gram (N V T : Space) :
    (dotProduct N (crossProduct V T))^2=
      dotProduct N N*dotProduct (crossProduct V T) (crossProduct V T)-
        (dotProduct N V)^2*dotProduct T T-(dotProduct N T)^2*dotProduct V V+
        2*dotProduct N V*dotProduct N T*dotProduct V T:=by
  simp [dotProduct,Fin.sum_univ_three,cross_apply]
  ring

/-- Actual inverse-transpose normal and forward tangent transport retain a
nondegenerate frame. The family below supplies all hypotheses from its own
proved normal and actual mutually inverse derivatives. -/
theorem actualInverseTransposeFrame_ne_zero (L K : Space→L[ℝ]Space)
    (hKL : K.comp L=ContinuousLinearMap.id ℝ Space) (N V T : Space)
    (hN : N≠0) (hNV : dotProduct N V=0) (hNT : dotProduct N T=0)
    (hF : dotProduct N (crossProduct V T)≠0) :
    dotProduct (transposeRaw3 K N) (crossProduct (L V) (L T))≠0:=by
  have hLi : Function.Injective L:=by
    intro v w h
    have hh:=congrArg (fun x=>K x) h
    have hklv:=congrArg (fun A : Space→L[ℝ]Space=>A v) hKL
    have hklw:=congrArg (fun A : Space→L[ℝ]Space=>A w) hKL
    change K (L v)=v at hklv
    change K (L w)=w at hklw
    rwa [hklv,hklw] at hh
  have hcross : crossProduct V T≠0:=by
    intro h
    apply hF
    rw [h]
    simp
  have hpair:=crossProduct_ne_zero_iff_linearIndependent.mp hcross
  have hpairL:=hpair.map' L.toLinearMap (LinearMap.ker_eq_bot.mpr hLi)
  have hcrossL : crossProduct (L V) (L T)≠0:=by
    apply crossProduct_ne_zero_iff_linearIndependent.mpr
    convert hpairL using 1
    ext i
    fin_cases i <;>rfl
  have hnormal : transposeRaw3 K N≠0:=by
    intro h
    have hh:=congrArg (fun n=>transposeRaw3 L n) h
    rw [transposeRaw3_comp,hKL,transposeRaw3_id] at hh
    apply hN
    have hz : transposeRaw3 L (0 : Space)=0:=by ext i;simp [transposeRaw3]
    rw [hz] at hh
    exact hh
  have hpos (v : Space) (hv : v≠0) : 0<dotProduct v v:=by
    have hnonneg : 0≤dotProduct v v:=Finset.sum_nonneg (fun i _=>mul_self_nonneg (v i))
    have hne : dotProduct v v≠0:=fun h=>hv (dotProduct_self_eq_zero.mp h)
    exact lt_of_le_of_ne hnonneg (Ne.symm hne)
  have hNVL : dotProduct (transposeRaw3 K N) (L V)=0:=by
    rw [transposeRaw3_dotProduct]
    have h:=congrArg (fun A : Space→L[ℝ]Space=>A V) hKL
    change K (L V)=V at h
    rw [h]
    exact hNV
  have hNTL : dotProduct (transposeRaw3 K N) (L T)=0:=by
    rw [transposeRaw3_dotProduct]
    have h:=congrArg (fun A : Space→L[ℝ]Space=>A T) hKL
    change K (L T)=T at h
    rw [h]
    exact hNT
  have hg:=actualThreeFrame_gram (transposeRaw3 K N) (L V) (L T)
  rw [hNVL,hNTL] at hg
  have hp:=mul_pos (hpos _ hnormal) (hpos _ hcrossL)
  intro hzero
  rw [hzero] at hg
  nlinarith

def preparedRawFrameDensity (m : ℕ) (hm : 0<m) (q : ℝ×Circle) : ℝ:=
  dotProduct (preparedNormalTrack m hm q)
    (crossProduct (-(preparedInwardTrack m hm q)) (preparedTangentTrack m hm q))

theorem preparedRawFrameDensity_ne_zero (m : ℕ) (hm : 0<m) (tau : ℝ) (z : Circle) :
    preparedRawFrameDensity m hm (tau,z)≠0:=by
  let _:=positiveChartedSpace m hm
  let _:=positive_isManifold m hm
  let b:=preparedBoundaryPoint m hm z
  let y:=finalBoundary m hm z
  let A:=preparedForwardDerivative m hm tau b
  let B:=preparedInverseDerivative m hm tau (DoubleTwistSeifertPositivePortMotion.stagedCurve m hm (tau,z))
  let C:=preparedForwardDerivative m hm 1 b
  let D:=preparedInverseDerivative m hm 1 y
  let L:=A.comp D
  let K:=C.comp B
  have hBA : B.comp A=ContinuousLinearMap.id ℝ Space:=preparedDerivative_inverse_left m hm tau b
  have hCD : C.comp D=ContinuousLinearMap.id ℝ Space:=by
    have h:=preparedDerivative_inverse_right m hm 1 y
    have hb : DoubleTwistSeifertPositivePortMotion.stagedInverse m hm (1,y)=b:=
      DoubleTwistSeifertPositivePortMotion.staged_inverse_left m hm 1 b
    rw [hb] at h
    exact h
  have hKL : K.comp L=ContinuousLinearMap.id ℝ Space:=by
    calc
      K.comp L=(C.comp (B.comp A)).comp D:=by ext v;rfl
      _=C.comp D:=by rw [hBA];simp
      _=ContinuousLinearMap.id ℝ Space:=hCD
  let N:=positiveUnitNormal m hm (positiveBoundaryCircle m hm z)
  let V:=positivePriorityInwardRaw m hm z
  let T:=boundaryAngularTangent m hm z
  have hN : N≠0:=by
    intro h
    have hu:=positiveUnitNormal_dotProduct_unit m hm (positiveBoundaryCircle m hm z)
    change dotProduct N N=1 at hu
    rw [h] at hu
    simp at hu
  have hV : dotProduct N V=0:=by
    change dotProduct (positiveUnitNormal m hm (positiveBoundaryCircle m hm z))
      (positivePriorityInwardRaw m hm z)=0
    rw [←positivePriorityInwardNative_image m hm z]
    exact positiveUnitNormal_native_dotProduct_orthogonal m hm _ (positivePriorityInwardNative m hm z)
  have hT : dotProduct N T=0:=boundaryAngularTangent_dotProduct_normal m hm z
  have hF : dotProduct N (crossProduct (-V) T)≠0:=by
    have h:=positivePriorityInwardNative_outwardFirstFrame m hm z
    rw [positivePriorityInwardNative_image m hm z] at h
    exact ne_of_gt h
  have h:=actualInverseTransposeFrame_ne_zero L K hKL N (-V) T hN (by simpa using hV) hT hF
  convert h using 1
  unfold preparedRawFrameDensity preparedNormalTrack preparedInwardTrack preparedTangentTrack
    preparedInitialNormal preparedInitialInward
  rw [preparedInitialTangent_eq_actualInverseDerivative,transposeRaw3_comp]
  simp only [L,K,A,B,C,D,N,V,T,b,y,ContinuousLinearMap.comp_apply,map_neg]

theorem preparedRawFrameDensity_continuous (m : ℕ) (hm : 0<m) (z : Circle) :
    Continuous (fun tau : ℝ=>preparedRawFrameDensity m hm (tau,z)):=by
  have hN : Continuous (fun tau : ℝ=>preparedNormalTrack m hm (tau,z)):= (preparedNormalTrack_contMDiff m hm).continuous.comp (continuous_id.prodMk continuous_const)
  have hV : Continuous (fun tau : ℝ=>preparedInwardTrack m hm (tau,z)):= (preparedInwardTrack_contMDiff m hm).continuous.comp (continuous_id.prodMk continuous_const)
  have hT : Continuous (fun tau : ℝ=>preparedTangentTrack m hm (tau,z)):= (preparedTangentTrack_contMDiff m hm).continuous.comp (continuous_id.prodMk continuous_const)
  unfold preparedRawFrameDensity
  unfold dotProduct
  fun_prop

theorem preparedRawFrameDensity_pos (m : ℕ) (hm : 0<m) (tau : ℝ) (z : Circle) :
    0<preparedRawFrameDensity m hm (tau,z):=by
  let _:=positiveChartedSpace m hm
  let _:=positive_isManifold m hm
  have hfinal:=prepared_tracks_final m hm z
  have h1 : 0<preparedRawFrameDensity m hm (1,z):=by
    unfold preparedRawFrameDensity
    rw [hfinal.1,hfinal.2.1,hfinal.2.2]
    have h:=positivePriorityInwardNative_outwardFirstFrame m hm z
    rw [positivePriorityInwardNative_image m hm z] at h
    exact h
  exact continuous_nonzero_positive_on_connected (fun t : ℝ=>preparedRawFrameDensity m hm (t,z))
    (preparedRawFrameDensity_continuous m hm z) (fun t=>preparedRawFrameDensity_ne_zero m hm t z) 1 h1 tau

/-- Actual all-real angular derivative of the SAME prepared curve. -/
theorem preparedTangentTrack_actualAngular (m : ℕ) (hm : 0<m) (tau : ℝ) (z : Circle) :
    preparedTangentTrack m hm (tau,z)=
      deriv (fun t : ℝ=>DoubleTwistSeifertPositivePortMotion.stagedCurve m hm (tau,z*Circle.exp t)) 0:=by
  have hγ : ContMDiff 𝓘(ℝ,ℝ) (𝓡 1) ∞ (fun t : ℝ=>z*Circle.exp t):=
    contMDiff_const.mul contMDiff_circleExp
  have hbase : ContDiff ℝ ∞ (fun t : ℝ=>preparedBoundaryPoint m hm (z*Circle.exp t)):=
    ((preparedBoundaryPoint_contMDiff m hm).comp hγ).contDiff
  have hb : HasDerivAt (fun t : ℝ=>preparedBoundaryPoint m hm (z*Circle.exp t))
      (preparedInitialTangent m hm z) 0:=(hbase.differentiable (by simp) 0).hasDerivAt
  have hF : ContDiff ℝ ∞ (fun w=>DoubleTwistSeifertPositivePortMotion.stagedMap m hm (tau,w)):=
    (DoubleTwistSeifertPositivePortMotion.staged_joint_smooth m hm).comp (contDiff_const.prodMk contDiff_id)
  have h:=((hF.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt 0 hb
  have hd:=h.deriv
  dsimp only [Function.comp_def] at hd
  simpa only [preparedTangentTrack,preparedForwardDerivative,DoubleTwistSeifertPositivePortMotion.stagedCurve,preparedBoundaryPoint,Circle.exp_zero,mul_one] using hd.symm

/-- Canonical all-real pairing identity uses BOTH actual derivative inverse
identities, retaining the original final vector as an arbitrary test vector. -/
theorem preparedNormalTrack_final_pairing (m : ℕ) (hm : 0<m) (tau : ℝ) (z : Circle) (v : Space) :
    dotProduct (preparedNormalTrack m hm (tau,z))
      (preparedForwardDerivative m hm tau (preparedBoundaryPoint m hm z)
        (preparedInverseDerivative m hm 1 (finalBoundary m hm z) v))=
      dotProduct (positiveUnitNormal m hm (positiveBoundaryCircle m hm z)) v:=by
  let b:=preparedBoundaryPoint m hm z
  let y:=finalBoundary m hm z
  have hL:=preparedDerivative_inverse_left m hm tau b
  have hR:=preparedDerivative_inverse_right m hm 1 y
  have hb : DoubleTwistSeifertPositivePortMotion.stagedInverse m hm (1,y)=b:=
    DoubleTwistSeifertPositivePortMotion.staged_inverse_left m hm 1 b
  rw [hb] at hR
  unfold preparedNormalTrack
  rw [transposeRaw3_dotProduct]
  have hLv:=congrArg (fun A : Space→L[ℝ]Space=>A (preparedInverseDerivative m hm 1 y v)) hL
  change preparedInverseDerivative m hm tau (DoubleTwistSeifertPositivePortMotion.stagedCurve m hm (tau,z))
    (preparedForwardDerivative m hm tau b (preparedInverseDerivative m hm 1 y v))=
      preparedInverseDerivative m hm 1 y v at hLv
  change dotProduct (preparedInitialNormal m hm z)
    (preparedInverseDerivative m hm tau (DoubleTwistSeifertPositivePortMotion.stagedCurve m hm (tau,z))
      (preparedForwardDerivative m hm tau b (preparedInverseDerivative m hm 1 y v)))=_
  rw [hLv]
  unfold preparedInitialNormal
  rw [transposeRaw3_dotProduct]
  change dotProduct (positiveUnitNormal m hm (positiveBoundaryCircle m hm z))
    (preparedForwardDerivative m hm 1 b (preparedInverseDerivative m hm 1 y v))=_
  have hRv:=congrArg (fun A : Space→L[ℝ]Space=>A v) hR
  change preparedForwardDerivative m hm 1 b (preparedInverseDerivative m hm 1 y v)=v at hRv
  rw [hRv]

theorem preparedNormalTrack_dotProduct_inward (m : ℕ) (hm : 0<m) (tau : ℝ) (z : Circle) :
    dotProduct (preparedNormalTrack m hm (tau,z)) (preparedInwardTrack m hm (tau,z))=0:=by
  let _:=positiveChartedSpace m hm
  let _:=positive_isManifold m hm
  unfold preparedInwardTrack preparedInitialInward
  rw [preparedNormalTrack_final_pairing,←positivePriorityInwardNative_image m hm z]
  exact positiveUnitNormal_native_dotProduct_orthogonal m hm _ (positivePriorityInwardNative m hm z)

theorem preparedNormalTrack_dotProduct_tangent (m : ℕ) (hm : 0<m) (tau : ℝ) (z : Circle) :
    dotProduct (preparedNormalTrack m hm (tau,z)) (preparedTangentTrack m hm (tau,z))=0:=by
  unfold preparedTangentTrack
  rw [preparedInitialTangent_eq_actualInverseDerivative,preparedNormalTrack_final_pairing]
  exact boundaryAngularTangent_dotProduct_normal m hm z

theorem preparedNormalTrack_ne_zero (m : ℕ) (hm : 0<m) (q : ℝ×Circle) : preparedNormalTrack m hm q≠0:=by
  intro h
  have hn:=preparedRawFrameDensity_ne_zero m hm q.1 q.2
  change preparedRawFrameDensity m hm q≠0 at hn
  apply hn
  unfold preparedRawFrameDensity
  rw [h]
  simp

/-- Euclidean normalization of the ACTUAL inverse-transpose normal. -/
def preparedUnitNormalTrack (m : ℕ) (hm : 0<m) (q : ℝ×Circle) : Space:=
  normalized3 (preparedNormalTrack m hm q)

theorem preparedUnitNormalTrack_contMDiff (m : ℕ) (hm : 0<m) :
    ContMDiff (𝓘(ℝ,ℝ).prod (𝓡 1)) 𝓘(ℝ,Space) ∞ (preparedUnitNormalTrack m hm):=by
  intro q
  have hg:=normalized3_contDiffAt (fun v : Space=>v) (preparedNormalTrack m hm q)
    contDiffAt_id (preparedNormalTrack_ne_zero m hm q)
  exact hg.comp_contMDiffAt ((preparedNormalTrack_contMDiff m hm) q)

theorem preparedUnitNormalTrack_dotProduct_unit (m : ℕ) (hm : 0<m) (q : ℝ×Circle) :
    dotProduct (preparedUnitNormalTrack m hm q) (preparedUnitNormalTrack m hm q)=1:=
  normalized3_dot_self _ (preparedNormalTrack_ne_zero m hm q)

theorem preparedUnitNormalTrack_orthogonal (m : ℕ) (hm : 0<m) (q : ℝ×Circle) :
    dotProduct (preparedUnitNormalTrack m hm q) (preparedInwardTrack m hm q)=0 ∧
      dotProduct (preparedUnitNormalTrack m hm q) (preparedTangentTrack m hm q)=0:=by
  exact ⟨normalized3_dot_zero _ _ (preparedNormalTrack_dotProduct_inward m hm q.1 q.2),
    normalized3_dot_zero _ _ (preparedNormalTrack_dotProduct_tangent m hm q.1 q.2)⟩

theorem preparedUnitNormalTrack_final (m : ℕ) (hm : 0<m) (z : Circle) :
    preparedUnitNormalTrack m hm (1,z)=positiveUnitNormal m hm (positiveBoundaryCircle m hm z):=by
  unfold preparedUnitNormalTrack
  rw [(prepared_tracks_final m hm z).1]
  have hu : dot3 (positiveUnitNormal m hm (positiveBoundaryCircle m hm z))
      (positiveUnitNormal m hm (positiveBoundaryCircle m hm z))=1:=
    positiveUnitNormal_dotProduct_unit m hm _
  simp [normalized3,hu]

theorem preparedUnitFrameDensity_pos (m : ℕ) (hm : 0<m) (q : ℝ×Circle) :
    0<dotProduct (preparedUnitNormalTrack m hm q)
      (crossProduct (-(preparedInwardTrack m hm q)) (preparedTangentTrack m hm q)):=by
  unfold preparedUnitNormalTrack normalized3
  change 0<dot3 ((Real.sqrt (dot3 (preparedNormalTrack m hm q) (preparedNormalTrack m hm q)))⁻¹•
    preparedNormalTrack m hm q) (crossProduct (-(preparedInwardTrack m hm q)) (preparedTangentTrack m hm q))
  rw [dot3_smul_left]
  exact mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr
    (dot3_self_pos_of_ne_zero _ (preparedNormalTrack_ne_zero m hm q))))
    (preparedRawFrameDensity_pos m hm q.1 q.2)

/-- The actual original prepared point on EVERY full closed core, including
first/last, is the SAME frozen constant-ribbon point. -/
theorem preparedBoundaryPoint_closedHighCore (m : ℕ) (hm : 0<m) (p i : Fin 2) (s : ℝ)
    (hs : s∈Icc (firstClock m hm) (lastClock m hm)) :
    preparedBoundaryPoint m hm (closedHighCoreCircleSource m p i s)=
      constantRibbon m hm p (heightLevel m hm) (ribbonEdge i s):=by
  have h:=DoubleTwistSeifertPositivePortMotion.stagedCurve_highcore m hm 0 p i s hs
  rw [DoubleTwistSeifertPositivePortMotion.stagedCurve_zero] at h
  exact h

/-- Only the frozen true FULL closed-core ambient derivative theorem is used;
a fixed point is never promoted to an identity derivative. -/
theorem preparedForwardDerivative_closedHighCore (m : ℕ) (hm : 0<m) (tau : ℝ) (p i : Fin 2) (s : ℝ)
    (hs : s∈Icc (firstClock m hm) (lastClock m hm)) :
    preparedForwardDerivative m hm tau (preparedBoundaryPoint m hm (closedHighCoreCircleSource m p i s))=
      ContinuousLinearMap.id ℝ Space:=by
  have hc : familyRibbon m hm p (carrierHeight m hm (heightLevel m hm)) (ribbonEdge i s)=
      constantRibbon m hm p (heightLevel m hm) (ribbonEdge i s):=by
    ext j
    fin_cases j <;>simp [familyRibbon,constantRibbon,SplitTwistRibbon.ribbonMap,ribbonEdge,
      carrierHeight_eq_H m hm (heightLevel m hm) s hs]
  have h:=DoubleTwistSeifertPositivePortMotion.staged_highcore_fderiv m hm tau p (ribbonEdge i s)
    (ribbonEdge_closedHighCore_clock m hm i s hs) (ribbonEdge_closedHighCore_transverse i s)
  rw [hc] at h
  unfold preparedForwardDerivative
  rw [preparedBoundaryPoint_closedHighCore m hm p i s hs]
  exact h

theorem preparedInverseDerivative_closedHighCore (m : ℕ) (hm : 0<m) (tau : ℝ) (p i : Fin 2) (s : ℝ)
    (hs : s∈Icc (firstClock m hm) (lastClock m hm)) :
    preparedInverseDerivative m hm tau
      (DoubleTwistSeifertPositivePortMotion.stagedCurve m hm (tau,closedHighCoreCircleSource m p i s))=
      ContinuousLinearMap.id ℝ Space:=by
  have h:=preparedDerivative_inverse_left m hm tau (preparedBoundaryPoint m hm (closedHighCoreCircleSource m p i s))
  rw [preparedForwardDerivative_closedHighCore m hm tau p i s hs] at h
  simpa only [ContinuousLinearMap.comp_id,DoubleTwistSeifertPositivePortMotion.stagedCurve,preparedBoundaryPoint] using h

/-- Actual all-real prepared NVT retains the SAME exact full closed-core
priority columns and normal/angular calibration, including all eight ends. -/
theorem prepared_tracks_closedHighCore (m : ℕ) (hm : 0<m) (tau : ℝ) (p i : Fin 2) (s : ℝ)
    (hs : s∈Icc (firstClock m hm) (lastClock m hm)) :
    preparedUnitNormalTrack m hm (tau,closedHighCoreCircleSource m p i s)=
      closedHighCoreNormal m hm p (ribbonEdge i s) ∧
    preparedInwardTrack m hm (tau,closedHighCoreCircleSource m p i s)=
      (-strandSign i)•(fderiv ℝ (constantRibbon m hm p (heightLevel m hm)) (ribbonEdge i s))
        (EuclideanSpace.basisFun (Fin 2) ℝ 1) ∧
    preparedTangentTrack m hm (tau,closedHighCoreCircleSource m p i s)=
      closedHighCoreAngularTangent m hm p i s:=by
  let z:=closedHighCoreCircleSource m p i s
  have hA : preparedForwardDerivative m hm tau (preparedBoundaryPoint m hm z)=ContinuousLinearMap.id ℝ Space:=
    preparedForwardDerivative_closedHighCore m hm tau p i s hs
  have hC : preparedForwardDerivative m hm 1 (preparedBoundaryPoint m hm z)=ContinuousLinearMap.id ℝ Space:=
    preparedForwardDerivative_closedHighCore m hm 1 p i s hs
  have hB : preparedInverseDerivative m hm tau (DoubleTwistSeifertPositivePortMotion.stagedCurve m hm (tau,z))=
      ContinuousLinearMap.id ℝ Space:=preparedInverseDerivative_closedHighCore m hm tau p i s hs
  have hD : preparedInverseDerivative m hm 1 (finalBoundary m hm z)=ContinuousLinearMap.id ℝ Space:=
    preparedInverseDerivative_closedHighCore m hm 1 p i s hs
  have hN : preparedNormalTrack m hm (tau,z)=positiveUnitNormal m hm (positiveBoundaryCircle m hm z):=by
    change transposeRaw3
      (preparedInverseDerivative m hm tau (DoubleTwistSeifertPositivePortMotion.stagedCurve m hm (tau,z)))
      (transposeRaw3 (preparedForwardDerivative m hm 1 (preparedBoundaryPoint m hm z))
        (positiveUnitNormal m hm (positiveBoundaryCircle m hm z)))=_
    rw [hB,hC,transposeRaw3_id,transposeRaw3_id]
  have hV : preparedInwardTrack m hm (tau,z)=positivePriorityInwardRaw m hm z:=by
    change (preparedForwardDerivative m hm tau (preparedBoundaryPoint m hm z))
      (preparedInverseDerivative m hm 1 (finalBoundary m hm z) (positivePriorityInwardRaw m hm z))=_
    rw [hA,hD]
    rfl
  have hT : preparedTangentTrack m hm (tau,z)=boundaryAngularTangent m hm z:=by
    unfold preparedTangentTrack
    rw [preparedInitialTangent_eq_actualInverseDerivative]
    change (preparedForwardDerivative m hm tau (preparedBoundaryPoint m hm z))
      (preparedInverseDerivative m hm 1 (finalBoundary m hm z) (boundaryAngularTangent m hm z))=_
    rw [hA,hD]
    rfl
  constructor
  · unfold preparedUnitNormalTrack
    rw [hN]
    have hu : dot3 (positiveUnitNormal m hm (positiveBoundaryCircle m hm z))
        (positiveUnitNormal m hm (positiveBoundaryCircle m hm z))=1:=positiveUnitNormal_dotProduct_unit m hm _
    simp only [normalized3,hu,Real.sqrt_one,inv_one,one_smul]
    exact positiveUnitNormal_boundary_closedHighCore m hm p i s hs
  constructor
  · rw [hV]
    exact positivePriorityInwardRaw_closedHighCore m hm p i s hs
  · rw [hT]
    exact boundaryAngularTangent_closedHighCore m hm p i s hs

/-- Actual native smooth transition into the genuine unit interval. -/
def unitTransition (s : ℝ) : unitInterval:=
  ⟨Real.smoothTransition s,Real.smoothTransition.nonneg s,Real.smoothTransition.le_one s⟩

theorem unitTransition_contMDiff : ContMDiff 𝓘(ℝ,ℝ) (𝓡∂ 1) ∞ unitTransition:=by
  apply contMDiff_iff_comp_subtypeVal_Icc.mpr
  exact ⟨Real.smoothTransition.continuous.subtype_mk _,Real.smoothTransition.contDiff.contMDiff⟩

def originalAlpha (t : unitInterval) : unitInterval:=unitTransition (2*(t : ℝ))
def originalBeta (t : unitInterval) : unitInterval:=unitTransition (2*(t : ℝ)-1)

theorem originalAlpha_contMDiff : ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ originalAlpha:=
  unitTransition_contMDiff.comp (contMDiff_const.mul contMDiff_subtypeVal_Icc)

theorem originalBeta_contMDiff : ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ originalBeta:=
  unitTransition_contMDiff.comp ((contMDiff_const.mul contMDiff_subtypeVal_Icc).sub contMDiff_const)

@[simp] theorem originalAlpha_zero : originalAlpha 0=0:=by
  apply Subtype.ext
  simp [originalAlpha,unitTransition]

@[simp] theorem originalBeta_zero : originalBeta 0=0:=by
  apply Subtype.ext
  change Real.smoothTransition (2*(0 : ℝ)-1)=0
  exact Real.smoothTransition.zero_of_nonpos (by norm_num)

@[simp] theorem originalAlpha_one : originalAlpha 1=1:=by
  apply Subtype.ext
  change Real.smoothTransition (2*(1 : ℝ))=1
  exact Real.smoothTransition.one_of_one_le (by norm_num)

@[simp] theorem originalBeta_one : originalBeta 1=1:=by
  apply Subtype.ext
  change Real.smoothTransition (2*(1 : ℝ)-1)=1
  exact Real.smoothTransition.one_of_one_le (by norm_num)

/-- Reparametrize the genuine backend while retaining its ACTUAL forward
and inverse at each chosen time. The parameter has the native Icc model. -/
def actualSphereMotionReparam (Φ : TauCeti.Diffeotopy (𝓡 3) ∞ KnotType.S3)
    (f : unitInterval→unitInterval) (hf : ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ f) (h0 : f 0=0) :
    TauCeti.Diffeotopy (𝓡 3) ∞ KnotType.S3 where
  toDiffeomorph:={
    toEquiv:={
      toFun:=fun q=>(q.1,Φ (f q.1,q.2))
      invFun:=fun q=>(q.1,(Φ.toDiffeomorph.symm (f q.1,q.2)).2)
      left_inv:=by
        intro q
        apply Prod.ext
        · rfl
        · exact Φ.symm_apply_apply (f q.1,q.2)
      right_inv:=by
        intro q
        apply Prod.ext
        · rfl
        · exact Φ.apply_symm_apply (f q.1,q.2)}
    contMDiff_toFun:=contMDiff_fst.prodMk (Φ.contMDiff.comp ((hf.comp contMDiff_fst).prodMk contMDiff_snd))
    contMDiff_invFun:=contMDiff_fst.prodMk
      (Φ.toDiffeomorph.symm.contMDiff.snd.comp ((hf.comp contMDiff_fst).prodMk contMDiff_snd))}
  fst_apply:=fun _=>rfl
  snd_apply_zero':=by intro w;change Φ (f 0,w)=w;rw [h0];exact Φ.apply_zero w

/-- The selected EXISTING endpoint-only backend. Its own actual motion is
retained; no equality with the formal height track is asserted at intermediate times. -/
def chosenHeightSphereMotion (m : ℕ) (hm : 0<m) : TauCeti.Diffeotopy (𝓡 3) ∞ KnotType.S3:=
  (DoubleTwistSeifertBoundaryHeightTrack.exists_boundaryHeight_v2_motion m hm).choose

theorem chosenHeightSphereMotion_final (m : ℕ) (hm : 0<m) (z : Circle) :
    (chosenHeightSphereMotion m hm).final (OrientedDoubleTwistEmbedding.actualRepresentative m z)=
      DoubleTwistSeifertBoundaryHeightTrack.finalV2Representative m hm z:=
  (DoubleTwistSeifertBoundaryHeightTrack.exists_boundaryHeight_v2_motion m hm).choose_spec z

/-- Genuine original whole-sphere motion: chosen actual HT first, then the
SAME prepared movie, with their actual smooth plateau parameters. -/
def originalSphereMotion (m : ℕ) (hm : 0<m) : TauCeti.Diffeotopy (𝓡 3) ∞ KnotType.S3:=
  (actualSphereMotionReparam (chosenHeightSphereMotion m hm) originalAlpha originalAlpha_contMDiff originalAlpha_zero).trans
    (actualSphereMotionReparam (DoubleTwistSeifertPositivePortMotion.stagedSphereMotion m hm)
      originalBeta originalBeta_contMDiff originalBeta_zero)

theorem originalSphereMotion_formula (m : ℕ) (hm : 0<m) (t : unitInterval) (w : KnotType.S3) :
    originalSphereMotion m hm (t,w)=DoubleTwistSeifertPositivePortMotion.stagedSphereMotion m hm
      (originalBeta t,chosenHeightSphereMotion m hm (originalAlpha t,w)):=by
  rw [originalSphereMotion,TauCeti.Diffeotopy.trans_apply]
  rfl

def originalSphereCurve (m : ℕ) (hm : 0<m) (q : unitInterval×Circle) : KnotType.S3:=
  originalSphereMotion m hm (q.1,OrientedDoubleTwistEmbedding.actualRepresentative m q.2)

@[simp] theorem originalSphereCurve_zero (m : ℕ) (hm : 0<m) (z : Circle) :
    originalSphereCurve m hm (0,z)=OrientedDoubleTwistEmbedding.actualRepresentative m z:=
  (originalSphereMotion m hm).apply_zero _

theorem originalSphereCurve_contMDiff (m : ℕ) (hm : 0<m) :
    ContMDiff ((𝓡∂ 1).prod (𝓡 1)) (𝓡 3) ∞ (originalSphereCurve m hm):=
  (originalSphereMotion m hm).contMDiff.comp
    (contMDiff_fst.prodMk ((OrientedDoubleTwistEmbedding.actualRepresentative m).contMDiff.comp contMDiff_snd))

/-- EVERY original point returns through the chosen backend and SAME staged
sphere movie to the embedding of the SAME final literal boundary. -/
theorem originalSphereMotion_final_boundary (m : ℕ) (hm : 0<m) (z : Circle) :
    (originalSphereMotion m hm).final (OrientedDoubleTwistEmbedding.actualRepresentative m z)=
      OrientedSphereChart.embedding (finalBoundary m hm z):=by
  change originalSphereMotion m hm (1,OrientedDoubleTwistEmbedding.actualRepresentative m z)=_
  rw [originalSphereMotion_formula,originalAlpha_one,originalBeta_one]
  change DoubleTwistSeifertPositivePortMotion.stagedSphereMotion m hm
    (1,(chosenHeightSphereMotion m hm).final (OrientedDoubleTwistEmbedding.actualRepresentative m z))=_
  rw [chosenHeightSphereMotion_final,DoubleTwistSeifertPositivePortMotion.stagedSphereMotion_whole_track,
    DoubleTwistSeifertPositivePortMotion.stagedV2Representative_coordinates]
  rfl

theorem originalSphereCurve_one (m : ℕ) (hm : 0<m) (z : Circle) :
    originalSphereCurve m hm (1,z)=OrientedSphereChart.embedding (finalBoundary m hm z):=
  originalSphereMotion_final_boundary m hm z
/-- Actual coordinate decomposition, used only with genuine linear maps. -/
theorem actualRaw3_basis_decomposition (v : Space) :
    v=v 0•Pi.single (0 : Fin 3) 1+v 1•Pi.single (1 : Fin 3) 1+v 2•Pi.single (2 : Fin 3) 1:=by
  ext i
  fin_cases i <;>simp

theorem actualRaw3_E4_linear_apply (A : Space→L[ℝ]OrientedSphereChart.E4) (v : Space) (j : Fin 4) :
    (A v) j=v 0*(A (Pi.single (0 : Fin 3) 1)) j+
      v 1*(A (Pi.single (1 : Fin 3) 1)) j+v 2*(A (Pi.single (2 : Fin 3) 1)) j:=by
  have h:=congrArg (fun w : Space=>(A w) j) (actualRaw3_basis_decomposition v)
  simpa only [map_add,map_smul,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul] using h

def actualFourRowCoefficient (N V T : Space) : Matrix (Fin 4) (Fin 4) ℝ:=
  fun i j=>(![![1,0,0,0],![0,N 0,N 1,N 2],![0,V 0,V 1,V 2],![0,T 0,T 1,T 2]] i) j

set_option backward.isDefEq.respectTransparency false in
theorem actualFourRowCoefficient_det (N V T : Space) :
    (actualFourRowCoefficient N V T).det=dotProduct N (crossProduct V T):=by
  rw [Matrix.det_succ_row_zero]
  simp [actualFourRowCoefficient,Fin.sum_univ_succ,Matrix.submatrix_apply,Fin.succAbove,
    Matrix.det_fin_three,dotProduct,cross_apply]
  ring

def actualSphereRows (x N V T : Space) : Matrix (Fin 4) (Fin 4) ℝ:=
  fun i j=>![OrientedSphereChart.ambientMap x j,OrientedSphereChart.ambientDerivative x N j,
    OrientedSphereChart.ambientDerivative x V j,OrientedSphereChart.ambientDerivative x T j] i

theorem actualSphereRows_eq_mul (x N V T : Space) :
    actualSphereRows x N V T=actualFourRowCoefficient N V T*OrientedSphereChart.outwardFirstFrame x:=by
  have hD : fderiv ℝ OrientedSphereChart.ambientMap x=OrientedSphereChart.ambientDerivative x:=
    (OrientedSphereChart.hasFDerivAt_ambientMap x).fderiv
  ext i j
  fin_cases i
  · simp [actualSphereRows,actualFourRowCoefficient,Matrix.mul_apply,Fin.sum_univ_succ,
      OrientedSphereChart.outwardFirstFrame]
  · have h:=actualRaw3_E4_linear_apply (OrientedSphereChart.ambientDerivative x) N j
    simpa [actualSphereRows,actualFourRowCoefficient,Matrix.mul_apply,Fin.sum_univ_succ,
      OrientedSphereChart.outwardFirstFrame,hD,add_assoc] using h
  · have h:=actualRaw3_E4_linear_apply (OrientedSphereChart.ambientDerivative x) V j
    simpa [actualSphereRows,actualFourRowCoefficient,Matrix.mul_apply,Fin.sum_univ_succ,
      OrientedSphereChart.outwardFirstFrame,hD,add_assoc] using h
  · have h:=actualRaw3_E4_linear_apply (OrientedSphereChart.ambientDerivative x) T j
    simpa [actualSphereRows,actualFourRowCoefficient,Matrix.mul_apply,Fin.sum_univ_succ,
      OrientedSphereChart.outwardFirstFrame,hD,add_assoc] using h

theorem actualSphereRows_det_factor (x N V T : Space) :
    (actualSphereRows x N V T).det=
      (4/(OrientedSphereChart.squaredRadius x+4))^3*dotProduct N (crossProduct V T):=by
  rw [actualSphereRows_eq_mul,Matrix.det_mul,actualFourRowCoefficient_det,OrientedSphereChart.outwardFirstFrame_det]
  ring

theorem actualAmbientDerivative_joint_contDiff :
    ContDiff ℝ ∞ (fun q : Space×Space=>OrientedSphereChart.ambientDerivative q.1 q.2):=by
  have h : ContDiff ℝ ∞ (fun q : Space×Space=>OrientedSphereChart.ambientMap q.2):=
    OrientedSphereChart.ambientMap_contDiff.comp contDiff_snd
  have hd : ContDiff ℝ ∞ (fun x : Space=>fderiv ℝ OrientedSphereChart.ambientMap x):=
    h.fderiv contDiff_id (by simp)
  have happly:= (hd.comp contDiff_fst).clm_apply contDiff_snd
  have heq : (fun q : Space×Space=>fderiv ℝ OrientedSphereChart.ambientMap q.1 q.2)=
      (fun q : Space×Space=>OrientedSphereChart.ambientDerivative q.1 q.2):=by
    funext q
    rw [(OrientedSphereChart.hasFDerivAt_ambientMap q.1).fderiv]
  dsimp only [Function.comp_def] at happly
  rwa [heq] at happly

/-- The ACTUAL embedding derivative is conformal for Euclidean coordinate
dot products; the raw Pi supremum norm is never substituted. -/
theorem actualAmbientDerivative_conformal (x v w : Space) :
    dotProduct (fun j=>OrientedSphereChart.ambientDerivative x v j)
      (fun j=>OrientedSphereChart.ambientDerivative x w j)=
      (4/(OrientedSphereChart.squaredRadius x+4))^2*dotProduct v w:=by
  have hd:=(OrientedSphereChart.denominator_pos x).ne'
  simp [dotProduct,Fin.sum_univ_succ,OrientedSphereChart.ambientDerivative_apply,
    OrientedSphereChart.radiusDerivative,PiLp.toLp_apply]
  field_simp [hd]
  dsimp [OrientedSphereChart.squaredRadius]
  ring

/-- The genuine source tangent vector in the ordinary raw normed model. -/
def actualRawTangentLift (x v : Space) : TangentBundle 𝓘(ℝ,Space) Space:=
  ⟨x,(NormedSpace.fromTangentSpace x).symm v⟩

theorem actualRawTangentLift_contMDiff {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
    (x v : M→Space) (hx : ContMDiff I 𝓘(ℝ,Space) ∞ x) (hv : ContMDiff I 𝓘(ℝ,Space) ∞ v) :
    ContMDiff I (𝓘(ℝ,Space).tangent) ∞ (fun p=>actualRawTangentLift (x p) (v p)):=by
  intro p
  rw [Bundle.contMDiffAt_totalSpace]
  constructor
  · exact hx p
  · have heq : (fun q=>
        (trivializationAt Space (TangentSpace 𝓘(ℝ,Space)) (x p) (actualRawTangentLift (x q) (v q))).2)=v:=by
      funext q
      rw [trivializationAt_model_space_apply]
      rfl
    change ContMDiffAt I 𝓘(ℝ,Space) ∞ (fun q=>
      (trivializationAt Space (TangentSpace 𝓘(ℝ,Space)) (x p) (actualRawTangentLift (x q) (v q))).2) p
    rw [heq]
    exact hv p

local instance : Fact (Module.finrank ℝ OrientedSphereChart.E4=3+1):=⟨finrank_euclideanSpace_fin⟩

/-- Native sphere differential followed by the ACTUAL ambient inclusion
is precisely the written embedding derivative. This chainrule is the
geometric adapter; no technical tangent-model alias replaces it. -/
theorem actualSphereNative_ambient_image (x v : Space) :
    mvfderiv (𝓡 3) (Subtype.val : KnotType.S3→OrientedSphereChart.E4) (OrientedSphereChart.embedding x)
      (mfderiv 𝓘(ℝ,Space) (𝓡 3) OrientedSphereChart.embedding x
        ((NormedSpace.fromTangentSpace x).symm v))=OrientedSphereChart.ambientDerivative x v:=by
  have hC : MDifferentiable (𝓡 3) 𝓘(ℝ,OrientedSphereChart.E4)
      (Subtype.val : KnotType.S3→OrientedSphereChart.E4):=
    (contMDiff_coe_sphere (m:=∞)).mdifferentiable (by simp)
  have hJ : MDifferentiable 𝓘(ℝ,Space) (𝓡 3) OrientedSphereChart.embedding:=
    OrientedSphereChart.embedding.contMDiff.mdifferentiable (by simp)
  have h:=mvfderiv_comp_apply x (hC _) (hJ x) ((NormedSpace.fromTangentSpace x).symm v)
  change mvfderiv 𝓘(ℝ,Space) OrientedSphereChart.ambientMap x
      ((NormedSpace.fromTangentSpace x).symm v)=_ at h
  rw [mvfderiv_eq_fderiv,(OrientedSphereChart.hasFDerivAt_ambientMap x).fderiv] at h
  simpa only [ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,ContinuousLinearEquiv.apply_symm_apply] using h.symm

def actualSphereNativeTangentLift (x v : Space) : TangentBundle (𝓡 3) KnotType.S3:=
  tangentMap 𝓘(ℝ,Space) (𝓡 3) OrientedSphereChart.embedding (actualRawTangentLift x v)

theorem actualSphereNativeTangentLift_contMDiff {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
    (x v : M→Space) (hx : ContMDiff I 𝓘(ℝ,Space) ∞ x) (hv : ContMDiff I 𝓘(ℝ,Space) ∞ v) :
    ContMDiff I ((𝓡 3).tangent) ∞ (fun p=>actualSphereNativeTangentLift (x p) (v p)):=by
  have hT:=OrientedSphereChart.embedding.contMDiff.contMDiff_tangentMap (m:=∞) (by simp)
  have h:=hT.comp (actualRawTangentLift_contMDiff I x v hx hv)
  exact h

/-- The reciprocal stereographic length scale, for the actual chart. -/
def actualSphereNormalScale (x : Space) : ℝ:=
  (OrientedSphereChart.squaredRadius x+4)/4

theorem actualSphereNormalScale_pos (x : Space) : 0<actualSphereNormalScale x:=
  div_pos (OrientedSphereChart.denominator_pos x) (by norm_num)

theorem actualSphereNormalScale_contDiff : ContDiff ℝ ∞ actualSphereNormalScale:=by
  unfold actualSphereNormalScale OrientedSphereChart.squaredRadius
  fun_prop

def preparedSpherePoint (m : ℕ) (hm : 0<m) (q : ℝ×Circle) : KnotType.S3:=
  OrientedSphereChart.embedding (DoubleTwistSeifertPositivePortMotion.stagedCurve m hm q)

def preparedSphereNativeNormal (m : ℕ) (hm : 0<m) (q : ℝ×Circle) : TangentBundle (𝓡 3) KnotType.S3:=
  actualSphereNativeTangentLift (DoubleTwistSeifertPositivePortMotion.stagedCurve m hm q)
    (actualSphereNormalScale (DoubleTwistSeifertPositivePortMotion.stagedCurve m hm q)•preparedUnitNormalTrack m hm q)

def preparedSphereNativeInward (m : ℕ) (hm : 0<m) (q : ℝ×Circle) : TangentBundle (𝓡 3) KnotType.S3:=
  actualSphereNativeTangentLift (DoubleTwistSeifertPositivePortMotion.stagedCurve m hm q) (preparedInwardTrack m hm q)

def preparedSphereNativeTangent (m : ℕ) (hm : 0<m) (q : ℝ×Circle) : TangentBundle (𝓡 3) KnotType.S3:=
  actualSphereNativeTangentLift (DoubleTwistSeifertPositivePortMotion.stagedCurve m hm q) (preparedTangentTrack m hm q)

theorem preparedSpherePoint_contMDiff (m : ℕ) (hm : 0<m) :
    ContMDiff (𝓘(ℝ,ℝ).prod (𝓡 1)) (𝓡 3) ∞ (preparedSpherePoint m hm):=
  OrientedSphereChart.embedding.contMDiff.comp (DoubleTwistSeifertPositivePortMotion.stagedCurve_joint_smooth m hm)

/-- Genuine native tangent-bundle smoothness for all real preparation times. -/
theorem preparedSphereNativeNVT_contMDiff (m : ℕ) (hm : 0<m) :
    ContMDiff (𝓘(ℝ,ℝ).prod (𝓡 1)) ((𝓡 3).tangent) ∞ (preparedSphereNativeNormal m hm) ∧
    ContMDiff (𝓘(ℝ,ℝ).prod (𝓡 1)) ((𝓡 3).tangent) ∞ (preparedSphereNativeInward m hm) ∧
    ContMDiff (𝓘(ℝ,ℝ).prod (𝓡 1)) ((𝓡 3).tangent) ∞ (preparedSphereNativeTangent m hm):=by
  have hp:=DoubleTwistSeifertPositivePortMotion.stagedCurve_joint_smooth m hm
  have hs:=actualSphereNormalScale_contDiff.contMDiff.comp hp
  exact ⟨actualSphereNativeTangentLift_contMDiff _ _ _ hp (hs.smul (preparedUnitNormalTrack_contMDiff m hm)),
    actualSphereNativeTangentLift_contMDiff _ _ _ hp (preparedInwardTrack_contMDiff m hm),
    actualSphereNativeTangentLift_contMDiff _ _ _ hp (preparedTangentTrack_contMDiff m hm)⟩

def preparedSphereAmbientNormal (m : ℕ) (hm : 0<m) (q : ℝ×Circle) : OrientedSphereChart.E4:=
  mvfderiv (𝓡 3) (Subtype.val : KnotType.S3→OrientedSphereChart.E4) (preparedSpherePoint m hm q)
    (preparedSphereNativeNormal m hm q).2

def preparedSphereAmbientInward (m : ℕ) (hm : 0<m) (q : ℝ×Circle) : OrientedSphereChart.E4:=
  mvfderiv (𝓡 3) (Subtype.val : KnotType.S3→OrientedSphereChart.E4) (preparedSpherePoint m hm q)
    (preparedSphereNativeInward m hm q).2

def preparedSphereAmbientTangent (m : ℕ) (hm : 0<m) (q : ℝ×Circle) : OrientedSphereChart.E4:=
  mvfderiv (𝓡 3) (Subtype.val : KnotType.S3→OrientedSphereChart.E4) (preparedSpherePoint m hm q)
    (preparedSphereNativeTangent m hm q).2

theorem preparedSphereAmbientNVT_formula (m : ℕ) (hm : 0<m) (q : ℝ×Circle) :
    preparedSphereAmbientNormal m hm q=
      OrientedSphereChart.ambientDerivative (DoubleTwistSeifertPositivePortMotion.stagedCurve m hm q)
        (actualSphereNormalScale (DoubleTwistSeifertPositivePortMotion.stagedCurve m hm q)•preparedUnitNormalTrack m hm q) ∧
    preparedSphereAmbientInward m hm q=
      OrientedSphereChart.ambientDerivative (DoubleTwistSeifertPositivePortMotion.stagedCurve m hm q) (preparedInwardTrack m hm q) ∧
    preparedSphereAmbientTangent m hm q=
      OrientedSphereChart.ambientDerivative (DoubleTwistSeifertPositivePortMotion.stagedCurve m hm q) (preparedTangentTrack m hm q):=
  ⟨actualSphereNative_ambient_image _ _,actualSphereNative_ambient_image _ _,actualSphereNative_ambient_image _ _⟩

/-- Unit means Euclidean dot product in the actual sphere ambient space. -/
theorem preparedSphereNativeNormal_unit (m : ℕ) (hm : 0<m) (q : ℝ×Circle) :
    dotProduct (fun j=>preparedSphereAmbientNormal m hm q j) (fun j=>preparedSphereAmbientNormal m hm q j)=1:=by
  rw [(preparedSphereAmbientNVT_formula m hm q).1,actualAmbientDerivative_conformal]
  have hu:=preparedUnitNormalTrack_dotProduct_unit m hm q
  have hs (a : ℝ) (v : Space) : dotProduct (a•v) (a•v)=a^2*dotProduct v v:=by
    simp only [dotProduct,Pi.smul_apply,smul_eq_mul,Fin.sum_univ_three]
    ring
  rw [hs,hu]
  have hd:=(OrientedSphereChart.denominator_pos (DoubleTwistSeifertPositivePortMotion.stagedCurve m hm q)).ne'
  unfold actualSphereNormalScale
  field_simp [hd]

theorem preparedSphereNativeNormal_orthogonal (m : ℕ) (hm : 0<m) (q : ℝ×Circle) :
    dotProduct (fun j=>preparedSphereAmbientNormal m hm q j) (fun j=>preparedSphereAmbientInward m hm q j)=0 ∧
    dotProduct (fun j=>preparedSphereAmbientNormal m hm q j) (fun j=>preparedSphereAmbientTangent m hm q j)=0:=by
  have hN:=(preparedSphereAmbientNVT_formula m hm q).1
  have hV:=(preparedSphereAmbientNVT_formula m hm q).2.1
  have hT:=(preparedSphereAmbientNVT_formula m hm q).2.2
  have horth:=preparedUnitNormalTrack_orthogonal m hm q
  change dot3 (preparedUnitNormalTrack m hm q) (preparedInwardTrack m hm q)=0 ∧
    dot3 (preparedUnitNormalTrack m hm q) (preparedTangentTrack m hm q)=0 at horth
  constructor
  · rw [hN,hV,actualAmbientDerivative_conformal]
    change _*dot3 (_•preparedUnitNormalTrack m hm q) (preparedInwardTrack m hm q)=0
    rw [dot3_smul_left,horth.1,mul_zero,mul_zero]
  · rw [hN,hT,actualAmbientDerivative_conformal]
    change _*dot3 (_•preparedUnitNormalTrack m hm q) (preparedTangentTrack m hm q)=0
    rw [dot3_smul_left,horth.2,mul_zero,mul_zero]

def preparedSphereOutwardFirstFrame (m : ℕ) (hm : 0<m) (q : ℝ×Circle) : Matrix (Fin 4) (Fin 4) ℝ:=
  fun i j=>![OrientedSphereChart.ambientMap (DoubleTwistSeifertPositivePortMotion.stagedCurve m hm q) j,
    preparedSphereAmbientNormal m hm q j,-preparedSphereAmbientInward m hm q j,preparedSphereAmbientTangent m hm q j] i

theorem preparedSphereOutwardFirstFrame_eq (m : ℕ) (hm : 0<m) (q : ℝ×Circle) :
    preparedSphereOutwardFirstFrame m hm q=
      actualSphereRows (DoubleTwistSeifertPositivePortMotion.stagedCurve m hm q)
        (actualSphereNormalScale (DoubleTwistSeifertPositivePortMotion.stagedCurve m hm q)•preparedUnitNormalTrack m hm q)
        (-(preparedInwardTrack m hm q)) (preparedTangentTrack m hm q):=by
  have h:=preparedSphereAmbientNVT_formula m hm q
  ext i j
  fin_cases i <;>simp [preparedSphereOutwardFirstFrame,actualSphereRows,h.1,h.2.1,h.2.2,PiLp.neg_apply]

/-- Strict positivity of the physical sphere outward-first frame is proved
from the actual chart derivative and the actual raw prepared calibration. -/
theorem preparedSphereOutwardFirstFrame_pos (m : ℕ) (hm : 0<m) (q : ℝ×Circle) :
    0<(preparedSphereOutwardFirstFrame m hm q).det:=by
  rw [preparedSphereOutwardFirstFrame_eq,actualSphereRows_det_factor]
  change 0<(4/(OrientedSphereChart.squaredRadius (DoubleTwistSeifertPositivePortMotion.stagedCurve m hm q)+4))^3*
    dot3 (actualSphereNormalScale (DoubleTwistSeifertPositivePortMotion.stagedCurve m hm q)•preparedUnitNormalTrack m hm q)
      (crossProduct (-(preparedInwardTrack m hm q)) (preparedTangentTrack m hm q))
  rw [dot3_smul_left]
  exact mul_pos (pow_pos (div_pos (by norm_num) (OrientedSphereChart.denominator_pos _)) 3)
    (mul_pos (actualSphereNormalScale_pos _) (preparedUnitFrameDensity_pos m hm q))

/-- The same native sphere fields retain every full closed high-core
calibration at all real times, including all eight endpoints. -/
theorem preparedSphereNativeNVT_closedHighCore (m : ℕ) (hm : 0<m) (tau : ℝ) (p i : Fin 2) (s : ℝ)
    (hs : s∈Icc (firstClock m hm) (lastClock m hm)) :
    preparedSphereNativeNormal m hm (tau,closedHighCoreCircleSource m p i s)=
      actualSphereNativeTangentLift (constantRibbon m hm p (heightLevel m hm) (ribbonEdge i s))
        (actualSphereNormalScale (constantRibbon m hm p (heightLevel m hm) (ribbonEdge i s))•
          closedHighCoreNormal m hm p (ribbonEdge i s)) ∧
    preparedSphereNativeInward m hm (tau,closedHighCoreCircleSource m p i s)=
      actualSphereNativeTangentLift (constantRibbon m hm p (heightLevel m hm) (ribbonEdge i s))
        ((-strandSign i)•(fderiv ℝ (constantRibbon m hm p (heightLevel m hm)) (ribbonEdge i s))
          (EuclideanSpace.basisFun (Fin 2) ℝ 1)) ∧
    preparedSphereNativeTangent m hm (tau,closedHighCoreCircleSource m p i s)=
      actualSphereNativeTangentLift (constantRibbon m hm p (heightLevel m hm) (ribbonEdge i s))
        (closedHighCoreAngularTangent m hm p i s):=by
  have hP : DoubleTwistSeifertPositivePortMotion.stagedCurve m hm (tau,closedHighCoreCircleSource m p i s)=
      constantRibbon m hm p (heightLevel m hm) (ribbonEdge i s):=by
    simpa only [closedHighCoreCircleSource] using
      DoubleTwistSeifertPositivePortMotion.stagedCurve_highcore m hm tau p i s hs
  have h:=prepared_tracks_closedHighCore m hm tau p i s hs
  simp only [preparedSphereNativeNormal,preparedSphereNativeInward,preparedSphereNativeTangent,hP,h.1,h.2.1,h.2.2,and_self]

/-- The genuine spatial tangent map of a whole-sphere diffeotopy, obtained
from its native joint tangent map with zero native time component. -/
def actualMotionTangentApply (Φ : TauCeti.Diffeotopy (𝓡 3) ∞ KnotType.S3)
    (q : unitInterval×TangentBundle (𝓡 3) KnotType.S3) : TangentBundle (𝓡 3) KnotType.S3:=
  tangentMap ((𝓡∂ 1).prod (𝓡 3)) (𝓡 3) Φ
    ((equivTangentBundleProd (𝓡∂ 1) unitInterval (𝓡 3) KnotType.S3).symm
      (Bundle.zeroSection (EuclideanSpace ℝ (Fin 1)) (fun t : unitInterval=>TangentSpace (𝓡∂ 1) t) q.1,q.2))

theorem actualMotionTangentApply_contMDiff (Φ : TauCeti.Diffeotopy (𝓡 3) ∞ KnotType.S3) :
    ContMDiff ((𝓡∂ 1).prod ((𝓡 3).tangent)) ((𝓡 3).tangent) ∞ (actualMotionTangentApply Φ):=by
  have hZ : ContMDiff (𝓡∂ 1) ((𝓡∂ 1).tangent) ∞
      (Bundle.zeroSection (EuclideanSpace ℝ (Fin 1)) (fun t : unitInterval=>TangentSpace (𝓡∂ 1) t)):=
    Bundle.contMDiff_zeroSection ℝ (fun t : unitInterval=>TangentSpace (𝓡∂ 1) t)
  have hP : ContMDiff ((𝓡∂ 1).prod ((𝓡 3).tangent))
      (((𝓡∂ 1).tangent).prod ((𝓡 3).tangent)) ∞
      (fun q : unitInterval×TangentBundle (𝓡 3) KnotType.S3=>
        (Bundle.zeroSection (EuclideanSpace ℝ (Fin 1)) (fun t : unitInterval=>TangentSpace (𝓡∂ 1) t) q.1,q.2)):=
    (hZ.comp contMDiff_fst).prodMk contMDiff_snd
  have hE : ContMDiff (((𝓡∂ 1).tangent).prod ((𝓡 3).tangent))
      (((𝓡∂ 1).prod (𝓡 3)).tangent) ∞
      (equivTangentBundleProd (𝓡∂ 1) unitInterval (𝓡 3) KnotType.S3).symm:=
    contMDiff_equivTangentBundleProd_symm
  have hT:=Φ.contMDiff.contMDiff_tangentMap (m:=∞) (by simp)
  have h:=hT.comp (hE.comp hP)
  change ContMDiff ((𝓡∂ 1).prod ((𝓡 3).tangent)) ((𝓡 3).tangent) ∞
    (fun q : unitInterval×TangentBundle (𝓡 3) KnotType.S3=>actualMotionTangentApply Φ q)
  simpa only [actualMotionTangentApply,Function.comp_def] using h

theorem actualMotionTangentApply_eq_slice (Φ : TauCeti.Diffeotopy (𝓡 3) ∞ KnotType.S3)
    (t : unitInterval) (p : TangentBundle (𝓡 3) KnotType.S3) :
    actualMotionTangentApply Φ (t,p)=tangentMap (𝓡 3) (𝓡 3) (Φ.timeSlice t) p:=by
  have hδ : MDifferentiable (𝓡 3) ((𝓡∂ 1).prod (𝓡 3)) (fun w : KnotType.S3=>(t,w)):=
    mdifferentiable_const.prodMk mdifferentiable_id
  have hΦ:=Φ.contMDiff.mdifferentiable (by simp)
  have h:=tangentMap_comp_at p (hΦ (t,p.1)) (hδ p.1)
  have hP : tangentMap (𝓡 3) ((𝓡∂ 1).prod (𝓡 3)) (fun w : KnotType.S3=>(t,w)) p=
      (equivTangentBundleProd (𝓡∂ 1) unitInterval (𝓡 3) KnotType.S3).symm
        (Bundle.zeroSection (EuclideanSpace ℝ (Fin 1)) (fun t : unitInterval=>TangentSpace (𝓡∂ 1) t) t,p):=by
    exact tangentMap_prod_right
  rw [hP] at h
  exact h.symm

theorem actualDiffeomorphTangent_inverse_right
    (D : Diffeomorph (𝓡 3) (𝓡 3) KnotType.S3 KnotType.S3 ∞)
    (p : TangentBundle (𝓡 3) KnotType.S3) :
    tangentMap (𝓡 3) (𝓡 3) D (tangentMap (𝓡 3) (𝓡 3) D.symm p)=p:=by
  have h:=tangentMap_comp_at p (D.contMDiff.mdifferentiable (by simp) _)
    (D.symm.contMDiff.mdifferentiable (by simp) p.1)
  have heq : ((D : KnotType.S3→KnotType.S3)∘D.symm)=id:=by
    funext w
    exact D.apply_symm_apply w
  rw [heq,tangentMap_id] at h
  exact h.symm

theorem actualMotionTangentApply_final_inverse_right
    (Φ : TauCeti.Diffeotopy (𝓡 3) ∞ KnotType.S3) (p : TangentBundle (𝓡 3) KnotType.S3) :
    actualMotionTangentApply Φ (1,tangentMap (𝓡 3) (𝓡 3) Φ.final.symm p)=p:=by
  rw [actualMotionTangentApply_eq_slice]
  exact actualDiffeomorphTangent_inverse_right Φ.final p

/-- Initial fields are pulled back by the ACTUAL final inverse of the chosen
original motion; later fields use its SAME-time spatial differential. -/
def originalNativeInitialNormal (m : ℕ) (hm : 0<m) (z : Circle) : TangentBundle (𝓡 3) KnotType.S3:=
  tangentMap (𝓡 3) (𝓡 3) (originalSphereMotion m hm).final.symm (preparedSphereNativeNormal m hm (1,z))

def originalNativeInitialInward (m : ℕ) (hm : 0<m) (z : Circle) : TangentBundle (𝓡 3) KnotType.S3:=
  tangentMap (𝓡 3) (𝓡 3) (originalSphereMotion m hm).final.symm (preparedSphereNativeInward m hm (1,z))

def originalNativeInitialTangent (m : ℕ) (hm : 0<m) (z : Circle) : TangentBundle (𝓡 3) KnotType.S3:=
  tangentMap (𝓡 3) (𝓡 3) (originalSphereMotion m hm).final.symm (preparedSphereNativeTangent m hm (1,z))

def originalNativePreNormal (m : ℕ) (hm : 0<m) (q : unitInterval×Circle) : TangentBundle (𝓡 3) KnotType.S3:=
  actualMotionTangentApply (originalSphereMotion m hm) (q.1,originalNativeInitialNormal m hm q.2)

def originalNativeInward (m : ℕ) (hm : 0<m) (q : unitInterval×Circle) : TangentBundle (𝓡 3) KnotType.S3:=
  actualMotionTangentApply (originalSphereMotion m hm) (q.1,originalNativeInitialInward m hm q.2)

def originalNativeTangent (m : ℕ) (hm : 0<m) (q : unitInterval×Circle) : TangentBundle (𝓡 3) KnotType.S3:=
  actualMotionTangentApply (originalSphereMotion m hm) (q.1,originalNativeInitialTangent m hm q.2)

theorem originalNativeInitialNVT_proj (m : ℕ) (hm : 0<m) (z : Circle) :
    (originalNativeInitialNormal m hm z).proj=OrientedDoubleTwistEmbedding.actualRepresentative m z ∧
    (originalNativeInitialInward m hm z).proj=OrientedDoubleTwistEmbedding.actualRepresentative m z ∧
    (originalNativeInitialTangent m hm z).proj=OrientedDoubleTwistEmbedding.actualRepresentative m z:=by
  have h : (originalSphereMotion m hm).final.symm (OrientedSphereChart.embedding (finalBoundary m hm z))=
      OrientedDoubleTwistEmbedding.actualRepresentative m z:=by
    rw [←originalSphereMotion_final_boundary m hm z]
    exact (originalSphereMotion m hm).final.symm_apply_apply _
  exact ⟨h,h,h⟩

theorem originalNativePreNVT_proj (m : ℕ) (hm : 0<m) (q : unitInterval×Circle) :
    (originalNativePreNormal m hm q).proj=originalSphereCurve m hm q ∧
    (originalNativeInward m hm q).proj=originalSphereCurve m hm q ∧
    (originalNativeTangent m hm q).proj=originalSphereCurve m hm q:=by
  have h:=originalNativeInitialNVT_proj m hm q.2
  change originalSphereMotion m hm (q.1,(originalNativeInitialNormal m hm q.2).proj)=_ ∧
    originalSphereMotion m hm (q.1,(originalNativeInitialInward m hm q.2).proj)=_ ∧
    originalSphereMotion m hm (q.1,(originalNativeInitialTangent m hm q.2).proj)=_
  rw [h.1,h.2.1,h.2.2]
  exact ⟨rfl,rfl,rfl⟩

theorem originalNativePreNVT_contMDiff (m : ℕ) (hm : 0<m) :
    ContMDiff ((𝓡∂ 1).prod (𝓡 1)) ((𝓡 3).tangent) ∞ (originalNativePreNormal m hm) ∧
    ContMDiff ((𝓡∂ 1).prod (𝓡 1)) ((𝓡 3).tangent) ∞ (originalNativeInward m hm) ∧
    ContMDiff ((𝓡∂ 1).prod (𝓡 1)) ((𝓡 3).tangent) ∞ (originalNativeTangent m hm):=by
  have hfin:=preparedSphereNativeNVT_contMDiff m hm
  have hp : ContMDiff (𝓡 1) (𝓘(ℝ,ℝ).prod (𝓡 1)) ∞ (fun z : Circle=>((1 : ℝ),z)):=
    contMDiff_const.prodMk contMDiff_id
  have hD:=(originalSphereMotion m hm).final.symm.contMDiff.contMDiff_tangentMap (m:=∞) (by simp)
  have hN:=hD.comp (hfin.1.comp hp)
  have hV:=hD.comp (hfin.2.1.comp hp)
  have hT:=hD.comp (hfin.2.2.comp hp)
  have hA:=actualMotionTangentApply_contMDiff (originalSphereMotion m hm)
  have hn:=hA.comp (contMDiff_fst.prodMk (hN.comp contMDiff_snd))
  have hv:=hA.comp (contMDiff_fst.prodMk (hV.comp contMDiff_snd))
  have ht:=hA.comp (contMDiff_fst.prodMk (hT.comp contMDiff_snd))
  exact ⟨hn,hv,ht⟩

/-- Actual native SAME-time derivative return of all three fields. The
pre-normal is still projected/normalized later; this is the true inverse-DF identity. -/
theorem originalNativePreNVT_final (m : ℕ) (hm : 0<m) (z : Circle) :
    originalNativePreNormal m hm (1,z)=preparedSphereNativeNormal m hm (1,z) ∧
    originalNativeInward m hm (1,z)=preparedSphereNativeInward m hm (1,z) ∧
    originalNativeTangent m hm (1,z)=preparedSphereNativeTangent m hm (1,z):=
  ⟨actualMotionTangentApply_final_inverse_right _ _,actualMotionTangentApply_final_inverse_right _ _,
    actualMotionTangentApply_final_inverse_right _ _⟩

/-- Actual angular derivative of the prepared sphere curve, in its genuine
native tangent bundle. The vector is derived from the original exp clock. -/
theorem actualRawRealTangentMap_hasDerivAt (f : ℝ→Space) (r : ℝ) (v : Space) (hd : HasDerivAt f v r) :
    tangentMap 𝓘(ℝ,ℝ) 𝓘(ℝ,Space) f (⟨r,(NormedSpace.fromTangentSpace r).symm 1⟩)=
      actualRawTangentLift (f r) v:=by
  simp only [tangentMap,mfderiv_eq_fderiv,hd.hasFDerivAt.fderiv,ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe,ContinuousLinearEquiv.apply_symm_apply,
    ContinuousLinearMap.toSpanSingleton_apply_one]
  rfl
theorem preparedSphereNativeTangent_actualAngular (m : ℕ) (hm : 0<m) (tau : ℝ) (z : Circle) :
    tangentMap 𝓘(ℝ,ℝ) (𝓡 3) (fun r : ℝ=>preparedSpherePoint m hm (tau,z*Circle.exp r))
      (⟨0,(NormedSpace.fromTangentSpace (0 : ℝ)).symm 1⟩)=preparedSphereNativeTangent m hm (tau,z):=by
  let f : ℝ→Space:=fun r=>DoubleTwistSeifertPositivePortMotion.stagedCurve m hm (tau,z*Circle.exp r)
  have hg : ContMDiff 𝓘(ℝ,ℝ) (𝓡 1) ∞ (fun r : ℝ=>z*Circle.exp r):=
    contMDiff_const.mul contMDiff_circleExp
  have hq : ContMDiff 𝓘(ℝ,ℝ) (𝓘(ℝ,ℝ).prod (𝓡 1)) ∞ (fun r : ℝ=>(tau,z*Circle.exp r)):=
    contMDiff_const.prodMk hg
  have hf : ContDiff ℝ ∞ f:=
    ((DoubleTwistSeifertPositivePortMotion.stagedCurve_joint_smooth m hm).comp hq).contDiff
  have hd : HasDerivAt f (preparedTangentTrack m hm (tau,z)) 0:=by
    rw [preparedTangentTrack_actualAngular]
    exact (hf.differentiable (by simp) 0).hasDerivAt
  have hraw : tangentMap 𝓘(ℝ,ℝ) 𝓘(ℝ,Space) f
      (⟨0,(NormedSpace.fromTangentSpace (0 : ℝ)).symm 1⟩)=
      actualRawTangentLift (DoubleTwistSeifertPositivePortMotion.stagedCurve m hm (tau,z)) (preparedTangentTrack m hm (tau,z)):=by
    have h0:=actualRawRealTangentMap_hasDerivAt f 0 (preparedTangentTrack m hm (tau,z)) hd
    have hf0 : f 0=DoubleTwistSeifertPositivePortMotion.stagedCurve m hm (tau,z):=by
      simp only [f,Circle.exp_zero,mul_one]
    exact h0.trans (congrArg (fun x : Space=>actualRawTangentLift x (preparedTangentTrack m hm (tau,z))) hf0)
  have hJ : MDifferentiable 𝓘(ℝ,Space) (𝓡 3) OrientedSphereChart.embedding:=
    OrientedSphereChart.embedding.contMDiff.mdifferentiable (by simp)
  have h:=tangentMap_comp_at (⟨0,(NormedSpace.fromTangentSpace (0 : ℝ)).symm 1⟩ : TangentBundle 𝓘(ℝ,ℝ) ℝ)
    (hJ (f 0)) (hf.contMDiff.mdifferentiable (by simp) 0)
  rw [hraw] at h
  exact h

/-- The pulled-back final tangent is the actual angular derivative of the
EVERY-point original representative, using the chosen motion's actual inverse. -/
theorem originalNativeInitialTangent_actualAngular (m : ℕ) (hm : 0<m) (z : Circle) :
    originalNativeInitialTangent m hm z=
      tangentMap 𝓘(ℝ,ℝ) (𝓡 3) (fun r : ℝ=>OrientedDoubleTwistEmbedding.actualRepresentative m (z*Circle.exp r))
        (⟨0,(NormedSpace.fromTangentSpace (0 : ℝ)).symm 1⟩):=by
  let g : ℝ→KnotType.S3:=fun r=>preparedSpherePoint m hm (1,z*Circle.exp r)
  have hg : ContMDiff 𝓘(ℝ,ℝ) (𝓡 3) ∞ g:=
    (preparedSpherePoint_contMDiff m hm).comp
      (contMDiff_const.prodMk (contMDiff_const.mul contMDiff_circleExp))
  have hD : MDifferentiable (𝓡 3) (𝓡 3) (originalSphereMotion m hm).final.symm:=
    (originalSphereMotion m hm).final.symm.contMDiff.mdifferentiable (by simp)
  have h:=tangentMap_comp_at (⟨0,(NormedSpace.fromTangentSpace (0 : ℝ)).symm 1⟩ : TangentBundle 𝓘(ℝ,ℝ) ℝ)
    (hD (g 0)) (hg.mdifferentiable (by simp) 0)
  have heq : ((originalSphereMotion m hm).final.symm∘g)=
      (fun r : ℝ=>OrientedDoubleTwistEmbedding.actualRepresentative m (z*Circle.exp r)):=by
    funext r
    change (originalSphereMotion m hm).final.symm (OrientedSphereChart.embedding (finalBoundary m hm (z*Circle.exp r)))=_
    rw [←originalSphereMotion_final_boundary m hm (z*Circle.exp r)]
    exact (originalSphereMotion m hm).final.symm_apply_apply _
  rw [heq] at h
  have hT:=preparedSphereNativeTangent_actualAngular m hm 1 z
  change tangentMap 𝓘(ℝ,ℝ) (𝓡 3) g _=preparedSphereNativeTangent m hm (1,z) at hT
  rw [hT] at h
  exact h.symm

/-- SAME-time actual native derivative of the genuine chosen original
sphere motion, not a derivative of the formal height track. -/
theorem originalNativeTangent_actualAngular (m : ℕ) (hm : 0<m) (t : unitInterval) (z : Circle) :
    originalNativeTangent m hm (t,z)=
      tangentMap 𝓘(ℝ,ℝ) (𝓡 3) (fun r : ℝ=>originalSphereCurve m hm (t,z*Circle.exp r))
        (⟨0,(NormedSpace.fromTangentSpace (0 : ℝ)).symm 1⟩):=by
  let g : ℝ→KnotType.S3:=fun r=>OrientedDoubleTwistEmbedding.actualRepresentative m (z*Circle.exp r)
  have hg : ContMDiff 𝓘(ℝ,ℝ) (𝓡 3) ∞ g:=
    (OrientedDoubleTwistEmbedding.actualRepresentative m).contMDiff.comp (contMDiff_const.mul contMDiff_circleExp)
  have hD : MDifferentiable (𝓡 3) (𝓡 3) ((originalSphereMotion m hm).timeSlice t):=
    ((originalSphereMotion m hm).timeSlice t).contMDiff.mdifferentiable (by simp)
  have h:=tangentMap_comp_at (⟨0,(NormedSpace.fromTangentSpace (0 : ℝ)).symm 1⟩ : TangentBundle 𝓘(ℝ,ℝ) ℝ)
    (hD (g 0)) (hg.mdifferentiable (by simp) 0)
  change tangentMap 𝓘(ℝ,ℝ) (𝓡 3) (fun r : ℝ=>originalSphereCurve m hm (t,z*Circle.exp r)) _=
    tangentMap (𝓡 3) (𝓡 3) ((originalSphereMotion m hm).timeSlice t)
      (tangentMap 𝓘(ℝ,ℝ) (𝓡 3) g _) at h
  unfold originalNativeTangent
  rw [actualMotionTangentApply_eq_slice,originalNativeInitialTangent_actualAngular]
  exact h.symm

/-- Actual ambient realization of a native sphere tangent vector. -/
def actualNativeSphereAmbient (p : TangentBundle (𝓡 3) KnotType.S3) : OrientedSphereChart.E4:=
  mvfderiv (𝓡 3) (Subtype.val : KnotType.S3→OrientedSphereChart.E4) p.proj p.2

theorem actualNativeSphereAmbient_contMDiff :
    ContMDiff ((𝓡 3).tangent) 𝓘(ℝ,OrientedSphereChart.E4) ∞ actualNativeSphereAmbient:=by
  have hT : ContMDiff ((𝓡 3).tangent) (𝓘(ℝ,OrientedSphereChart.E4).tangent) ∞
      (tangentMap (𝓡 3) 𝓘(ℝ,OrientedSphereChart.E4) (Subtype.val : KnotType.S3→OrientedSphereChart.E4)):=
    (contMDiff_coe_sphere (m:=∞)).contMDiff_tangentMap (m:=∞) (by simp)
  intro p
  have hc:=(Bundle.contMDiffAt_totalSpace.mp (hT p)).2
  have heq : (fun q : TangentBundle (𝓡 3) KnotType.S3=>
      (trivializationAt OrientedSphereChart.E4 (TangentSpace 𝓘(ℝ,OrientedSphereChart.E4))
        (p.proj : OrientedSphereChart.E4)
        (tangentMap (𝓡 3) 𝓘(ℝ,OrientedSphereChart.E4) (Subtype.val : KnotType.S3→OrientedSphereChart.E4) q)).2)=
      actualNativeSphereAmbient:=by
    funext q
    rw [trivializationAt_model_space_apply]
    rfl
  change ContMDiffAt ((𝓡 3).tangent) 𝓘(ℝ,OrientedSphereChart.E4) ∞ (fun q=>
    (trivializationAt OrientedSphereChart.E4 (TangentSpace 𝓘(ℝ,OrientedSphereChart.E4))
      (p.proj : OrientedSphereChart.E4)
      (tangentMap (𝓡 3) 𝓘(ℝ,OrientedSphereChart.E4) (Subtype.val : KnotType.S3→OrientedSphereChart.E4) q)).2) p at hc
  rwa [heq] at hc

/-- Native section operations are proved through the true bundle
trivialization, with its actual linearity on a neighborhood of the basepoint. -/
theorem actualSphereSection_linearCombination_contMDiff
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
    (b : M→KnotType.S3) (w v t : ∀p : M,TangentSpace (𝓡 3) (b p))
    (a c d : M→ℝ) (hb : ContMDiff I (𝓡 3) ∞ b)
    (hw : ContMDiff I ((𝓡 3).tangent) ∞ (fun p=>(⟨b p,w p⟩ : TangentBundle (𝓡 3) KnotType.S3)))
    (hv : ContMDiff I ((𝓡 3).tangent) ∞ (fun p=>(⟨b p,v p⟩ : TangentBundle (𝓡 3) KnotType.S3)))
    (ht : ContMDiff I ((𝓡 3).tangent) ∞ (fun p=>(⟨b p,t p⟩ : TangentBundle (𝓡 3) KnotType.S3)))
    (ha : ContMDiff I 𝓘(ℝ,ℝ) ∞ a) (hc : ContMDiff I 𝓘(ℝ,ℝ) ∞ c) (hd : ContMDiff I 𝓘(ℝ,ℝ) ∞ d) :
    ContMDiff I ((𝓡 3).tangent) ∞ (fun p=>(⟨b p,a p•w p+c p•v p+d p•t p⟩ : TangentBundle (𝓡 3) KnotType.S3)):=by
  intro p
  rw [Bundle.contMDiffAt_totalSpace]
  constructor
  · exact hb p
  · let e:=trivializationAt (EuclideanSpace ℝ (Fin 3)) (TangentSpace (𝓡 3)) (b p)
    have hW:=(Bundle.contMDiffAt_totalSpace.mp (hw p)).2
    have hV:=(Bundle.contMDiffAt_totalSpace.mp (hv p)).2
    have hT:=(Bundle.contMDiffAt_totalSpace.mp (ht p)).2
    have hlin:=((ha p).smul hW).add (((hc p).smul hV).add ((hd p).smul hT))
    have hbase : ∀ᶠq in 𝓝 p,b q∈e.baseSet:=
      (hb p).continuousAt.eventually (e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt _ _ _))
    have heq : (fun q=>(e ⟨b q,a q•w q+c q•v q+d q•t q⟩).2)=ᶠ[𝓝 p]
        (fun q=>a q•(e ⟨b q,w q⟩).2+(c q•(e ⟨b q,v q⟩).2+d q•(e ⟨b q,t q⟩).2)):=by
      filter_upwards [hbase] with q hq
      have he (y : TangentSpace (𝓡 3) (b q)) : e.linearMapAt ℝ (b q) y=(e ⟨b q,y⟩).2:=by
        rw [e.linearMapAt_apply,ite_eq_left hq]
      have hl : e.linearMapAt ℝ (b q) (a q•w q+c q•v q+d q•t q)=
          a q•e.linearMapAt ℝ (b q) (w q)+(c q•e.linearMapAt ℝ (b q) (v q)+d q•e.linearMapAt ℝ (b q) (t q)):=by
        simp only [map_add,map_smul,add_assoc]
      simpa only [he] using hl
    exact hlin.congr_of_eventuallyEq heq

-- Requires Mathlib.Analysis.InnerProductSpace.GramMatrix in this SAME production module.
open scoped InnerProductSpace in
def actualSphereGramDet (V T : OrientedSphereChart.E4) : ℝ:=
  inner ℝ V V*inner ℝ T T-(inner ℝ V T)^2

open scoped InnerProductSpace in
def actualSphereGramAlpha (W V T : OrientedSphereChart.E4) : ℝ:=
  (inner ℝ W V*inner ℝ T T-inner ℝ W T*inner ℝ V T)/actualSphereGramDet V T

open scoped InnerProductSpace in
def actualSphereGramBeta (W V T : OrientedSphereChart.E4) : ℝ:=
  (inner ℝ W T*inner ℝ V V-inner ℝ W V*inner ℝ V T)/actualSphereGramDet V T

def actualSphereGramNormal (W V T : OrientedSphereChart.E4) : OrientedSphereChart.E4:=
  W-actualSphereGramAlpha W V T•V-actualSphereGramBeta W V T•T

set_option backward.isDefEq.respectTransparency false in
theorem actualSphereGramDet_pos (V T : OrientedSphereChart.E4)
    (h : LinearIndependent ℝ (![V,T] : Fin 2→OrientedSphereChart.E4)) : 0<actualSphereGramDet V T:=by
  have hp:=(Matrix.posDef_gram_of_linearIndependent h).det_pos
  simpa [actualSphereGramDet,Matrix.det_fin_two,Matrix.gram,real_inner_comm,pow_two] using hp

theorem actualSphereGramNormal_orthogonal (W V T : OrientedSphereChart.E4)
    (h : actualSphereGramDet V T≠0) :
    inner ℝ (actualSphereGramNormal W V T) V=0 ∧ inner ℝ (actualSphereGramNormal W V T) T=0:=by
  constructor <;>
    simp only [actualSphereGramNormal,inner_sub_left,real_inner_smul_left] <;>
    unfold actualSphereGramAlpha actualSphereGramBeta <;>
    field_simp [h] <;>
    simp only [real_inner_comm T V] <;>
    dsimp [actualSphereGramDet] <;>simp only [real_inner_comm T V] <;>ring

def actualSpherePhysicalRows (q W V T : OrientedSphereChart.E4) : Matrix (Fin 4) (Fin 4) ℝ:=
  fun i j=>![q j,W j,V j,T j] i

/- Multilinearity is used only on the ACTUAL physical ambient rows. -/
set_option backward.isDefEq.respectTransparency false in
theorem actualSpherePhysicalRows_normal_linear (q W V T : OrientedSphereChart.E4) (a b c : ℝ) :
    (actualSpherePhysicalRows q (a•W+b•V+c•T) V T).det=a*(actualSpherePhysicalRows q W V T).det:=by
  simp [actualSpherePhysicalRows,Matrix.det_succ_row_zero,Fin.sum_univ_succ,
    Matrix.submatrix_apply,Fin.succAbove,PiLp.add_apply,PiLp.smul_apply]
  ring

theorem actualSpherePhysicalRows_gramNormal (q W V T : OrientedSphereChart.E4) :
    (actualSpherePhysicalRows q (actualSphereGramNormal W V T) V T).det=
      (actualSpherePhysicalRows q W V T).det:=by
  have h:=actualSpherePhysicalRows_normal_linear q W V T (1 : ℝ)
    (-actualSphereGramAlpha W V T) (-actualSphereGramBeta W V T)
  simpa only [actualSphereGramNormal,one_smul,neg_smul,sub_eq_add_neg,one_mul] using h

theorem actualSphereGramNormal_ne_zero (q W V T : OrientedSphereChart.E4)
    (h : (actualSpherePhysicalRows q W V T).det≠0) : actualSphereGramNormal W V T≠0:=by
  intro hz
  have hd:=actualSpherePhysicalRows_gramNormal q W V T
  have hzero : (actualSpherePhysicalRows q (actualSphereGramNormal W V T) V T).det=0:=
    Matrix.det_eq_zero_of_row_eq_zero (1 : Fin 4) (fun j=>by simp [actualSpherePhysicalRows,hz])
  exact h (hd.symm.trans hzero)

def actualSphereNormalizedGram (W V T : OrientedSphereChart.E4) : OrientedSphereChart.E4:=
  (Real.sqrt (inner ℝ (actualSphereGramNormal W V T) (actualSphereGramNormal W V T)))⁻¹•
    actualSphereGramNormal W V T

/-- Projection along the actual inward/tangent plane preserves the signed
outward-first physical determinant, without a preassigned positivity input. -/
theorem actualSpherePhysicalRows_signed_gramNormal (q W V T : OrientedSphereChart.E4) :
    (actualSpherePhysicalRows q (actualSphereGramNormal W V T) (-V) T).det=
      (actualSpherePhysicalRows q W (-V) T).det:=by
  have h:=actualSpherePhysicalRows_normal_linear q W (-V) T (1 : ℝ)
    (actualSphereGramAlpha W V T) (-actualSphereGramBeta W V T)
  simpa only [actualSphereGramNormal,one_smul,smul_neg,neg_smul,sub_eq_add_neg,one_mul] using h

theorem actualSphereGramNormal_ne_zero_of_signed_det (q W V T : OrientedSphereChart.E4)
    (h : (actualSpherePhysicalRows q W (-V) T).det≠0) : actualSphereGramNormal W V T≠0:=by
  intro hz
  have hd:=actualSpherePhysicalRows_signed_gramNormal q W V T
  have hzero : (actualSpherePhysicalRows q (actualSphereGramNormal W V T) (-V) T).det=0:=
    Matrix.det_eq_zero_of_row_eq_zero (1 : Fin 4) (fun j=>by simp [actualSpherePhysicalRows,hz])
  exact h (hd.symm.trans hzero)

-- Requires Mathlib.LinearAlgebra.Matrix.NonsingularInverse in this SAME production module.
def actualSphereNativeRows (q : KnotType.S3) (v : Fin 3→TangentSpace (𝓡 3) q) : Matrix (Fin 4) (Fin 4) ℝ:=
  actualSpherePhysicalRows (q : OrientedSphereChart.E4)
    (mvfderiv (𝓡 3) (Subtype.val : KnotType.S3→OrientedSphereChart.E4) q (v 0))
    (mvfderiv (𝓡 3) (Subtype.val : KnotType.S3→OrientedSphereChart.E4) q (v 1))
    (mvfderiv (𝓡 3) (Subtype.val : KnotType.S3→OrientedSphereChart.E4) q (v 2))

theorem actualSphereNativeRows_linearIndependent_of_det_ne_zero (q : KnotType.S3)
    (v : Fin 3→TangentSpace (𝓡 3) q) (h : (actualSphereNativeRows q v).det≠0) : LinearIndependent ℝ v:=by
  let J:=mvfderiv (𝓡 3) (Subtype.val : KnotType.S3→OrientedSphereChart.E4) q
  have hrow:=(Matrix.linearIndependent_rows_of_det_ne_zero h).comp Fin.succ (Fin.succ_injective 3)
  let C : (Fin 4→ℝ)≃ₗ[ℝ]OrientedSphereChart.E4:=(WithLp.linearEquiv 2 ℝ (Fin 4→ℝ)).symm
  have he4:=hrow.map' C.toLinearMap (LinearMap.ker_eq_bot.mpr C.injective)
  have hJv : LinearIndependent ℝ (J∘v):=by
    convert he4 using 1
    ext i j
    fin_cases i <;>rfl
  exact (J.toLinearMap.linearIndependent_iff
    (LinearMap.ker_eq_bot.mpr (injective_mvfderiv_subtypeVal_sphere q))).mp hJv

/-- Actual sphere inclusion puts every native tangent vector in the
orthogonal complement of the true ambient radius, including northPole. -/
theorem actualSphereNativeRows_det_ne_zero_of_linearIndependent (q : KnotType.S3)
    (v : Fin 3→TangentSpace (𝓡 3) q) (h : LinearIndependent ℝ v) :
    (actualSphereNativeRows q v).det≠0:=by
  let J:=mvfderiv (𝓡 3) (Subtype.val : KnotType.S3→OrientedSphereChart.E4) q
  have hJ:=(h.map' J.toLinearMap (LinearMap.ker_eq_bot.mpr (injective_mvfderiv_subtypeVal_sphere q)))
  have hspan : Submodule.span ℝ (Set.range (J∘v))≤(ℝ ∙(q : OrientedSphereChart.E4))ᗮ:=by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    rw [←range_mvfderiv_subtypeVal (n:=3) q]
    exact ⟨v i,rfl⟩
  have hqnorm : ‖(q : OrientedSphereChart.E4)‖=1:=by
    simpa only [mem_sphere_zero_iff_norm] using q.property
  have hqinner : inner ℝ (q : OrientedSphereChart.E4) (q : OrientedSphereChart.E4)=1:=
    inner_self_eq_one_of_norm_eq_one hqnorm
  have hfour:=LinearIndependent.finCons' (q : OrientedSphereChart.E4) (J∘v) hJ (by
    intro c y hy hcy
    have hy0:=Submodule.mem_orthogonal_singleton_iff_inner_right.mp (hspan hy)
    have hh:=congrArg (fun w : OrientedSphereChart.E4=>inner ℝ (q : OrientedSphereChart.E4) w) hcy
    simpa only [inner_add_right,real_inner_smul_right,hqinner,hy0,mul_one,add_zero,inner_zero_right] using hh)
  let C : OrientedSphereChart.E4≃ₗ[ℝ](Fin 4→ℝ):=WithLp.linearEquiv 2 ℝ (Fin 4→ℝ)
  have hraw:=hfour.map' C.toLinearMap (LinearMap.ker_eq_bot.mpr C.injective)
  have hrows : LinearIndependent ℝ (actualSphereNativeRows q v).row:=by
    convert hraw using 1
    ext i j
    fin_cases i <;>rfl
  exact ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_rows_iff_isUnit.mp hrows)).ne_zero

/-- Injectivity is supplied by the derivative of the ACTUAL inverse
self-diffeomorphism, rather than by a desired rank hypothesis. -/
theorem actualDiffeomorph_native_mfderiv_injective
    (D : Diffeomorph (𝓡 3) (𝓡 3) KnotType.S3 KnotType.S3 ∞) (q : KnotType.S3) :
    Function.Injective (mfderiv (𝓡 3) (𝓡 3) D q):=by
  have hD:=D.contMDiff.mdifferentiable (by simp)
  have hI:=D.symm.contMDiff.mdifferentiable (by simp)
  have hc:=mfderiv_comp q (hI (D q)) (hD q)
  have heq : ((D.symm : KnotType.S3→KnotType.S3)∘D)=id:=by
    funext w
    exact D.symm_apply_apply w
  rw [heq,mfderiv_id] at hc
  apply Function.LeftInverse.injective (g:=mfderiv (𝓡 3) (𝓡 3) D.symm (D q))
  intro w
  have h:=congrArg (fun A=>A w) hc
  exact h.symm

def preparedSphereSignedNativeTriple (m : ℕ) (hm : 0<m) (q : ℝ×Circle) :
    Fin 3→TangentSpace (𝓡 3) (preparedSpherePoint m hm q):=
  ![(preparedSphereNativeNormal m hm q).2,-(preparedSphereNativeInward m hm q).2,(preparedSphereNativeTangent m hm q).2]

theorem actualNativeSphereAmbient_neg (x : KnotType.S3) (v : TangentSpace (𝓡 3) x) :
    mvfderiv (𝓡 3) (Subtype.val : KnotType.S3→OrientedSphereChart.E4) x (-v)=
      -(mvfderiv (𝓡 3) (Subtype.val : KnotType.S3→OrientedSphereChart.E4) x v):=
  map_neg _ v

theorem actualNativeSphereAmbient_at_same_base
    (p : TangentBundle (𝓡 3) KnotType.S3) (x : KnotType.S3) (h : p.proj=x) :
    actualNativeSphereAmbient p=
      mvfderiv (𝓡 3) (Subtype.val : KnotType.S3→OrientedSphereChart.E4) x (p.2 : TangentSpace (𝓡 3) x):=by
  cases p with
  | mk y v => cases h; rfl

theorem actualNativeSphereAmbient_prepared (m : ℕ) (hm : 0<m) (q : ℝ×Circle) :
    actualNativeSphereAmbient (preparedSphereNativeNormal m hm q)=preparedSphereAmbientNormal m hm q ∧
    actualNativeSphereAmbient (preparedSphereNativeInward m hm q)=preparedSphereAmbientInward m hm q ∧
    actualNativeSphereAmbient (preparedSphereNativeTangent m hm q)=preparedSphereAmbientTangent m hm q:=
  ⟨rfl,rfl,rfl⟩
theorem preparedSphereSignedNativeTriple_linearIndependent (m : ℕ) (hm : 0<m) (q : ℝ×Circle) :
    LinearIndependent ℝ (preparedSphereSignedNativeTriple m hm q):=by
  apply actualSphereNativeRows_linearIndependent_of_det_ne_zero
  have hM : actualSphereNativeRows (preparedSpherePoint m hm q) (preparedSphereSignedNativeTriple m hm q)=
      preparedSphereOutwardFirstFrame m hm q:=by
    ext i j
    fin_cases i
    · rfl
    · rfl
    · exact congrArg (fun x : OrientedSphereChart.E4=>x j)
        (actualNativeSphereAmbient_neg (preparedSpherePoint m hm q) (preparedSphereNativeInward m hm q).2)
    · rfl
  rw [hM]
  exact (preparedSphereOutwardFirstFrame_pos m hm q).ne'

/-- Actual inverse final slice followed by the SAME-time original slice. -/

def actualMotionReturnSlice (Φ : TauCeti.Diffeotopy (𝓡 3) ∞ KnotType.S3) (t : unitInterval) :
    Diffeomorph (𝓡 3) (𝓡 3) KnotType.S3 KnotType.S3 ∞:=
  Φ.final.symm.trans (Φ.timeSlice t)

theorem actualMotionTangentApply_eq_returnSlice
    (Φ : TauCeti.Diffeotopy (𝓡 3) ∞ KnotType.S3) (t : unitInterval)
    (p : TangentBundle (𝓡 3) KnotType.S3) :
    actualMotionTangentApply Φ (t,tangentMap (𝓡 3) (𝓡 3) Φ.final.symm p)=
      tangentMap (𝓡 3) (𝓡 3) (actualMotionReturnSlice Φ t) p:=by
  rw [actualMotionTangentApply_eq_slice]
  have h:=tangentMap_comp_at p
    ((Φ.timeSlice t).contMDiff.mdifferentiable (by simp) (Φ.final.symm p.1))
    (Φ.final.symm.contMDiff.mdifferentiable (by simp) p.1)
  exact h.symm

def originalFrameBase (m : ℕ) (hm : 0<m) (q : unitInterval×Circle) : KnotType.S3:=
  (originalNativePreNormal m hm q).proj

def originalSignedNativeTriple (m : ℕ) (hm : 0<m) (q : unitInterval×Circle) :
    Fin 3→TangentSpace (𝓡 3) (originalFrameBase m hm q):=
  ![(originalNativePreNormal m hm q).2,-(originalNativeInward m hm q).2,(originalNativeTangent m hm q).2]

theorem originalNativePreNVT_eq_returnSlice (m : ℕ) (hm : 0<m) (q : unitInterval×Circle) :
    originalNativePreNormal m hm q=
      tangentMap (𝓡 3) (𝓡 3) (actualMotionReturnSlice (originalSphereMotion m hm) q.1) (preparedSphereNativeNormal m hm (1,q.2)) ∧
    originalNativeInward m hm q=
      tangentMap (𝓡 3) (𝓡 3) (actualMotionReturnSlice (originalSphereMotion m hm) q.1) (preparedSphereNativeInward m hm (1,q.2)) ∧
    originalNativeTangent m hm q=
      tangentMap (𝓡 3) (𝓡 3) (actualMotionReturnSlice (originalSphereMotion m hm) q.1) (preparedSphereNativeTangent m hm (1,q.2)):=
  ⟨actualMotionTangentApply_eq_returnSlice _ _ _,actualMotionTangentApply_eq_returnSlice _ _ _,
    actualMotionTangentApply_eq_returnSlice _ _ _⟩

/-- Independence of the true native original frame is transported by the
actual derivative of the SAME chosen original return slice and its inverse. -/
theorem originalSignedNativeTriple_linearIndependent (m : ℕ) (hm : 0<m) (q : unitInterval×Circle) :
    LinearIndependent ℝ (originalSignedNativeTriple m hm q):=by
  let D:=actualMotionReturnSlice (originalSphereMotion m hm) q.1
  let p:=preparedSpherePoint m hm (1,q.2)
  let L:=mfderiv (𝓡 3) (𝓡 3) D p
  have hLI : LinearIndependent ℝ (fun i : Fin 3=>(L (preparedSphereSignedNativeTriple m hm (1,q.2) i) : EuclideanSpace ℝ (Fin 3))):=
    (preparedSphereSignedNativeTriple_linearIndependent m hm (1,q.2)).map' L.toLinearMap
      (LinearMap.ker_eq_bot.mpr (actualDiffeomorph_native_mfderiv_injective D p))
  have h:=originalNativePreNVT_eq_returnSlice m hm q
  have hN:=congrArg (fun r : TangentBundle (𝓡 3) KnotType.S3=>(r.2 : EuclideanSpace ℝ (Fin 3))) h.1
  have hV:=congrArg (fun r : TangentBundle (𝓡 3) KnotType.S3=>(r.2 : EuclideanSpace ℝ (Fin 3))) h.2.1
  have hT:=congrArg (fun r : TangentBundle (𝓡 3) KnotType.S3=>(r.2 : EuclideanSpace ℝ (Fin 3))) h.2.2
  change LinearIndependent ℝ (originalSignedNativeTriple m hm q : Fin 3→EuclideanSpace ℝ (Fin 3))
  have heq : (originalSignedNativeTriple m hm q : Fin 3→EuclideanSpace ℝ (Fin 3))=
      (fun i : Fin 3=>(L (preparedSphereSignedNativeTriple m hm (1,q.2) i) : EuclideanSpace ℝ (Fin 3))):=by
    funext i
    fin_cases i
    · exact hN
    · change (-(originalNativeInward m hm q).2 : EuclideanSpace ℝ (Fin 3))=
        (L (-((preparedSphereNativeInward m hm (1,q.2)).2 : TangentSpace (𝓡 3) p)) : EuclideanSpace ℝ (Fin 3))
      have hv : ((originalNativeInward m hm q).2 : EuclideanSpace ℝ (Fin 3))=
          (L ((preparedSphereNativeInward m hm (1,q.2)).2 : TangentSpace (𝓡 3) p) : EuclideanSpace ℝ (Fin 3)):=hV
      have hn:=map_neg L ((preparedSphereNativeInward m hm (1,q.2)).2 : TangentSpace (𝓡 3) p)
      exact (congrArg (fun w : EuclideanSpace ℝ (Fin 3)=> -w) hv).trans
        (congrArg (fun w : TangentSpace (𝓡 3) (D p)=>(w : EuclideanSpace ℝ (Fin 3))) hn).symm
    · exact hT
  rw [heq]
  exact hLI

def originalPreOutwardFirstFrame (m : ℕ) (hm : 0<m) (q : unitInterval×Circle) : Matrix (Fin 4) (Fin 4) ℝ:=
  actualSphereNativeRows (originalFrameBase m hm q) (originalSignedNativeTriple m hm q)

/-- Whole original-circle/every actual time nondegeneracy, with no
northPole exclusion or preassigned orientation density hypothesis. -/
theorem originalPreOutwardFirstFrame_ne_zero (m : ℕ) (hm : 0<m) (q : unitInterval×Circle) :
    (originalPreOutwardFirstFrame m hm q).det≠0:=
  actualSphereNativeRows_det_ne_zero_of_linearIndependent _ _ (originalSignedNativeTriple_linearIndependent m hm q)

-- Requires Mathlib.Topology.Instances.Matrix in this SAME production module.
def originalSphereAmbientPreNormal (m : ℕ) (hm : 0<m) (q : unitInterval×Circle) : OrientedSphereChart.E4:=
  actualNativeSphereAmbient (originalNativePreNormal m hm q)

def originalSphereAmbientInward (m : ℕ) (hm : 0<m) (q : unitInterval×Circle) : OrientedSphereChart.E4:=
  actualNativeSphereAmbient (originalNativeInward m hm q)

def originalSphereAmbientTangent (m : ℕ) (hm : 0<m) (q : unitInterval×Circle) : OrientedSphereChart.E4:=
  actualNativeSphereAmbient (originalNativeTangent m hm q)

theorem originalSphereAmbientPreNVT_contMDiff (m : ℕ) (hm : 0<m) :
    ContMDiff ((𝓡∂ 1).prod (𝓡 1)) 𝓘(ℝ,OrientedSphereChart.E4) ∞ (originalSphereAmbientPreNormal m hm) ∧
    ContMDiff ((𝓡∂ 1).prod (𝓡 1)) 𝓘(ℝ,OrientedSphereChart.E4) ∞ (originalSphereAmbientInward m hm) ∧
    ContMDiff ((𝓡∂ 1).prod (𝓡 1)) 𝓘(ℝ,OrientedSphereChart.E4) ∞ (originalSphereAmbientTangent m hm):=by
  have h:=originalNativePreNVT_contMDiff m hm
  exact ⟨actualNativeSphereAmbient_contMDiff.comp h.1,actualNativeSphereAmbient_contMDiff.comp h.2.1,
    actualNativeSphereAmbient_contMDiff.comp h.2.2⟩

theorem originalNativePreNVT_ambient_at_base (m : ℕ) (hm : 0<m) (q : unitInterval×Circle) :
    originalSphereAmbientPreNormal m hm q=
      mvfderiv (𝓡 3) (Subtype.val : KnotType.S3→OrientedSphereChart.E4) (originalFrameBase m hm q) (originalNativePreNormal m hm q).2 ∧
    originalSphereAmbientInward m hm q=
      mvfderiv (𝓡 3) (Subtype.val : KnotType.S3→OrientedSphereChart.E4) (originalFrameBase m hm q) (originalNativeInward m hm q).2 ∧
    originalSphereAmbientTangent m hm q=
      mvfderiv (𝓡 3) (Subtype.val : KnotType.S3→OrientedSphereChart.E4) (originalFrameBase m hm q) (originalNativeTangent m hm q).2:=by
  have hp:=originalNativePreNVT_proj m hm q
  exact ⟨rfl,actualNativeSphereAmbient_at_same_base _ _ (hp.2.1.trans hp.1.symm),
    actualNativeSphereAmbient_at_same_base _ _ (hp.2.2.trans hp.1.symm)⟩

theorem originalPreOutwardFirstFrame_eq_physical (m : ℕ) (hm : 0<m) (q : unitInterval×Circle) :
    originalPreOutwardFirstFrame m hm q=
      actualSpherePhysicalRows (originalSphereCurve m hm q : OrientedSphereChart.E4)
        (originalSphereAmbientPreNormal m hm q) (-(originalSphereAmbientInward m hm q)) (originalSphereAmbientTangent m hm q):=by
  have hp:=originalNativePreNVT_proj m hm q
  have ha:=originalNativePreNVT_ambient_at_base m hm q
  ext i j
  fin_cases i
  · exact congrArg (fun x : KnotType.S3=>(x : OrientedSphereChart.E4) j) hp.1
  · exact congrArg (fun x : OrientedSphereChart.E4=>x j) ha.1.symm
  · have hn:=map_neg (mvfderiv (𝓡 3) (Subtype.val : KnotType.S3→OrientedSphereChart.E4) (originalFrameBase m hm q)) (originalNativeInward m hm q).2
    exact congrArg (fun x : OrientedSphereChart.E4=>x j) (hn.trans (congrArg Neg.neg ha.2.1.symm))
  · exact congrArg (fun x : OrientedSphereChart.E4=>x j) ha.2.2.symm

theorem originalPreOutwardFirstFrame_continuous (m : ℕ) (hm : 0<m) (z : Circle) :
    Continuous (fun t : unitInterval=>(originalPreOutwardFirstFrame m hm (t,z)).det):=by
  have hN:=(originalSphereAmbientPreNVT_contMDiff m hm).1.continuous.comp (continuous_id.prodMk (continuous_const (y:=z)))
  have hV:=(originalSphereAmbientPreNVT_contMDiff m hm).2.1.continuous.comp (continuous_id.prodMk (continuous_const (y:=z)))
  have hT:=(originalSphereAmbientPreNVT_contMDiff m hm).2.2.continuous.comp (continuous_id.prodMk (continuous_const (y:=z)))
  have hQ:=continuous_subtype_val.comp ((originalSphereCurve_contMDiff m hm).continuous.comp
    (continuous_id.prodMk (continuous_const (y:=z))))
  have hM : Continuous (fun t : unitInterval=>actualSpherePhysicalRows
      (originalSphereCurve m hm (t,z) : OrientedSphereChart.E4) (originalSphereAmbientPreNormal m hm (t,z))
      (-(originalSphereAmbientInward m hm (t,z))) (originalSphereAmbientTangent m hm (t,z))):=by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    fin_cases i <;>dsimp [actualSpherePhysicalRows] <;>fun_prop
  have heq : (fun t : unitInterval=>(originalPreOutwardFirstFrame m hm (t,z)).det)=
      (fun t : unitInterval=>(actualSpherePhysicalRows (originalSphereCurve m hm (t,z) : OrientedSphereChart.E4)
        (originalSphereAmbientPreNormal m hm (t,z)) (-(originalSphereAmbientInward m hm (t,z)))
        (originalSphereAmbientTangent m hm (t,z))).det):=by
    funext t
    rw [originalPreOutwardFirstFrame_eq_physical]
  rw [heq]
  exact hM.matrix_det

theorem originalSphereAmbientPreNVT_final (m : ℕ) (hm : 0<m) (z : Circle) :
    originalSphereAmbientPreNormal m hm (1,z)=preparedSphereAmbientNormal m hm (1,z) ∧
    originalSphereAmbientInward m hm (1,z)=preparedSphereAmbientInward m hm (1,z) ∧
    originalSphereAmbientTangent m hm (1,z)=preparedSphereAmbientTangent m hm (1,z):=by
  have h:=originalNativePreNVT_final m hm z
  have hp:=actualNativeSphereAmbient_prepared m hm (1,z)
  have hn:=congrArg actualNativeSphereAmbient h.1
  have hv:=congrArg actualNativeSphereAmbient h.2.1
  have ht:=congrArg actualNativeSphereAmbient h.2.2
  change actualNativeSphereAmbient (originalNativePreNormal m hm (1,z))=preparedSphereAmbientNormal m hm (1,z) ∧
    actualNativeSphereAmbient (originalNativeInward m hm (1,z))=preparedSphereAmbientInward m hm (1,z) ∧
    actualNativeSphereAmbient (originalNativeTangent m hm (1,z))=preparedSphereAmbientTangent m hm (1,z)
  exact ⟨hn.trans hp.1,hv.trans hp.2.1,ht.trans hp.2.2⟩

theorem originalPreOutwardFirstFrame_final (m : ℕ) (hm : 0<m) (z : Circle) :
    originalPreOutwardFirstFrame m hm (1,z)=preparedSphereOutwardFirstFrame m hm (1,z):=by
  have hf:=originalSphereAmbientPreNVT_final m hm z
  have hq : originalSphereCurve m hm (1,z)=preparedSpherePoint m hm (1,z):=
    (originalNativePreNVT_proj m hm (1,z)).1.symm.trans
      (congrArg (fun r : TangentBundle (𝓡 3) KnotType.S3=>r.proj) (originalNativePreNVT_final m hm z).1)
  rw [originalPreOutwardFirstFrame_eq_physical,hq,hf.1,hf.2.1,hf.2.2]
  rfl

/-- Strictly positive physical original frame at every actual time,
proved by true DF nondegeneracy and connectedness from the actual final frame. -/

theorem originalPreOutwardFirstFrame_pos (m : ℕ) (hm : 0<m) (q : unitInterval×Circle) :
    0<(originalPreOutwardFirstFrame m hm q).det:=by
  have hfinal : 0<(originalPreOutwardFirstFrame m hm (1,q.2)).det:=by
    rw [originalPreOutwardFirstFrame_final]
    exact preparedSphereOutwardFirstFrame_pos m hm (1,q.2)
  exact continuous_nonzero_positive_on_connected
    (fun t : unitInterval=>(originalPreOutwardFirstFrame m hm (t,q.2)).det)
    (originalPreOutwardFirstFrame_continuous m hm q.2)
    (fun t=>originalPreOutwardFirstFrame_ne_zero m hm (t,q.2)) 1 hfinal q.1

theorem originalSphereGramDet_pos (m : ℕ) (hm : 0<m) (q : unitInterval×Circle) :
    0<actualSphereGramDet (originalSphereAmbientInward m hm q) (originalSphereAmbientTangent m hm q):=by
  let J:=mvfderiv (𝓡 3) (Subtype.val : KnotType.S3→OrientedSphereChart.E4) (originalFrameBase m hm q)
  have hLI:=(originalSignedNativeTriple_linearIndependent m hm q).map' J.toLinearMap
    (LinearMap.ker_eq_bot.mpr (injective_mvfderiv_subtypeVal_sphere (originalFrameBase m hm q)))
  have hPair:=hLI.comp Fin.succ (Fin.succ_injective 2)
  have ha:=originalNativePreNVT_ambient_at_base m hm q
  have hpair : LinearIndependent ℝ
      (![-(originalSphereAmbientInward m hm q),originalSphereAmbientTangent m hm q] : Fin 2→OrientedSphereChart.E4):=by
    convert hPair using 1
    funext i
    fin_cases i
    · exact (congrArg Neg.neg ha.2.1).trans (map_neg J (originalNativeInward m hm q).2).symm
    · exact ha.2.2
  have hp:=actualSphereGramDet_pos _ _ hpair
  simpa only [actualSphereGramDet,inner_neg_left,inner_neg_right,neg_neg,neg_mul_neg,neg_sq] using hp

theorem actualNativeSphereRebase_eq
    (p : TangentBundle (𝓡 3) KnotType.S3) (x : KnotType.S3) (h : p.proj=x) :
    (⟨x,(p.2 : TangentSpace (𝓡 3) x)⟩ : TangentBundle (𝓡 3) KnotType.S3)=p:=by
  cases p with
  | mk y v => cases h; rfl

theorem actualNativeSphereAmbient_linearCombination (x : KnotType.S3)
    (w v t : TangentSpace (𝓡 3) x) (a b c : ℝ) :
    actualNativeSphereAmbient (⟨x,a•w+b•v+c•t⟩ : TangentBundle (𝓡 3) KnotType.S3)=
      a•mvfderiv (𝓡 3) (Subtype.val : KnotType.S3→OrientedSphereChart.E4) x w+
      b•mvfderiv (𝓡 3) (Subtype.val : KnotType.S3→OrientedSphereChart.E4) x v+
      c•mvfderiv (𝓡 3) (Subtype.val : KnotType.S3→OrientedSphereChart.E4) x t:=by
  change mvfderiv (𝓡 3) (Subtype.val : KnotType.S3→OrientedSphereChart.E4) x (a•w+b•v+c•t)=_
  simp only [map_add,map_smul]
def actualSphereNormalize4 (v : OrientedSphereChart.E4) : OrientedSphereChart.E4:=
  (Real.sqrt (inner ℝ v v))⁻¹•v

theorem actualSphereNormalize4_contDiffAt (v : OrientedSphereChart.E4) (hv : v≠0) :
    ContDiffAt ℝ ∞ actualSphereNormalize4 v:=by
  have hp : 0 < inner ℝ v v:=real_inner_self_pos.mpr hv
  have hi : ContDiffAt ℝ ∞ (fun w : OrientedSphereChart.E4=>inner ℝ w w) v:=contDiffAt_id.inner ℝ contDiffAt_id
  have hs:=(Real.contDiffAt_sqrt hp.ne').comp (f:=fun w : OrientedSphereChart.E4=>inner ℝ w w) v hi
  have hr:=hs.inv (Real.sqrt_pos.mpr hp).ne'
  exact hr.smul contDiffAt_id

theorem actualSphereNormalize4_unit (v : OrientedSphereChart.E4) (hv : v≠0) :
    inner ℝ (actualSphereNormalize4 v) (actualSphereNormalize4 v)=1:=by
  have hp : 0 < inner ℝ v v:=real_inner_self_pos.mpr hv
  have hs : (Real.sqrt (inner ℝ v v))^2=inner ℝ v v:=Real.sq_sqrt hp.le
  simp only [actualSphereNormalize4,real_inner_smul_left,real_inner_smul_right]
  field_simp [(Real.sqrt_pos.mpr hp).ne'];nlinarith [hs]

theorem actualSphereNormalize4_orthogonal (v w : OrientedSphereChart.E4) (h : inner ℝ v w=0) :
    inner ℝ (actualSphereNormalize4 v) w=0:=by
  simp only [actualSphereNormalize4,real_inner_smul_left,h,mul_zero]

/-- Inner products are taken in the true Euclidean sphere ambient space. -/
theorem actualSphereInnerField_contMDiff {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
    (f g : M→OrientedSphereChart.E4)
    (hf : ContMDiff I 𝓘(ℝ,OrientedSphereChart.E4) ∞ f)
    (hg : ContMDiff I 𝓘(ℝ,OrientedSphereChart.E4) ∞ g) :
    ContMDiff I 𝓘(ℝ,ℝ) ∞ (fun p=>inner ℝ (f p) (g p)):=by
  have hinner : ContDiff ℝ ∞ (fun q : OrientedSphereChart.E4×OrientedSphereChart.E4=>inner ℝ q.1 q.2):=contDiff_inner
  have h:=hinner.contMDiff.comp (hf.prodMk_space hg)
  simpa only [Function.comp_def] using h

theorem originalSphereGramCoefficients_contMDiff (m : ℕ) (hm : 0<m) :
    ContMDiff ((𝓡∂ 1).prod (𝓡 1)) 𝓘(ℝ,ℝ) ∞ (fun q=>actualSphereGramAlpha
      (originalSphereAmbientPreNormal m hm q) (originalSphereAmbientInward m hm q) (originalSphereAmbientTangent m hm q)) ∧
    ContMDiff ((𝓡∂ 1).prod (𝓡 1)) 𝓘(ℝ,ℝ) ∞ (fun q=>actualSphereGramBeta
      (originalSphereAmbientPreNormal m hm q) (originalSphereAmbientInward m hm q) (originalSphereAmbientTangent m hm q)):=by
  have h:=originalSphereAmbientPreNVT_contMDiff m hm
  have hVV:=actualSphereInnerField_contMDiff _ _ _ h.2.1 h.2.1
  have hTT:=actualSphereInnerField_contMDiff _ _ _ h.2.2 h.2.2
  have hVT:=actualSphereInnerField_contMDiff _ _ _ h.2.1 h.2.2
  have hWV:=actualSphereInnerField_contMDiff _ _ _ h.1 h.2.1
  have hWT:=actualSphereInnerField_contMDiff _ _ _ h.1 h.2.2
  have hg:=hVV.mul hTT|>.sub (hVT.pow 2)
  have hne (q : unitInterval×Circle) : actualSphereGramDet (originalSphereAmbientInward m hm q)
      (originalSphereAmbientTangent m hm q)≠0:=(originalSphereGramDet_pos m hm q).ne'
  exact ⟨(hWV.mul hTT|>.sub (hWT.mul hVT)).div₀ hg hne,
    (hWT.mul hVV|>.sub (hWV.mul hVT)).div₀ hg hne⟩

def originalSphereGramRawNormal (m : ℕ) (hm : 0<m) (q : unitInterval×Circle) : OrientedSphereChart.E4:=
  actualSphereGramNormal (originalSphereAmbientPreNormal m hm q)
    (originalSphereAmbientInward m hm q) (originalSphereAmbientTangent m hm q)

theorem originalSphereGramRawNormal_contMDiff (m : ℕ) (hm : 0<m) :
    ContMDiff ((𝓡∂ 1).prod (𝓡 1)) 𝓘(ℝ,OrientedSphereChart.E4) ∞ (originalSphereGramRawNormal m hm):=by
  have h:=originalSphereAmbientPreNVT_contMDiff m hm
  have hc:=originalSphereGramCoefficients_contMDiff m hm
  exact h.1.sub (hc.1.smul h.2.1)|>.sub (hc.2.smul h.2.2)

/-- Metric and coordinate dot product agree in the actual Euclidean E4,
with no raw Pi supremum norm substitution. -/
theorem actualSphereE4_inner_eq_dotProduct (v w : OrientedSphereChart.E4) :
    inner ℝ v w=dotProduct (fun j=>v j) (fun j=>w j):=by
  simp only [EuclideanSpace.inner_eq_star_dotProduct,star_trivial]
  exact dotProduct_comm _ _

theorem originalSphereGramRawNormal_ne_zero (m : ℕ) (hm : 0<m) (q : unitInterval×Circle) :
    originalSphereGramRawNormal m hm q≠0:=by
  apply actualSphereGramNormal_ne_zero_of_signed_det
    (originalSphereCurve m hm q : OrientedSphereChart.E4)
  rw [←originalPreOutwardFirstFrame_eq_physical]
  exact originalPreOutwardFirstFrame_ne_zero m hm q

def originalSphereNormalScale (m : ℕ) (hm : 0<m) (q : unitInterval×Circle) : ℝ:=
  (Real.sqrt (inner ℝ (originalSphereGramRawNormal m hm q) (originalSphereGramRawNormal m hm q)))⁻¹

theorem originalSphereNormalScale_pos (m : ℕ) (hm : 0<m) (q : unitInterval×Circle) :
    0<originalSphereNormalScale m hm q:=
  inv_pos.mpr (Real.sqrt_pos.mpr (real_inner_self_pos.mpr (originalSphereGramRawNormal_ne_zero m hm q)))

theorem originalSphereNormalScale_contMDiff (m : ℕ) (hm : 0<m) :
    ContMDiff ((𝓡∂ 1).prod (𝓡 1)) 𝓘(ℝ,ℝ) ∞ (originalSphereNormalScale m hm):=by
  have hH:=originalSphereGramRawNormal_contMDiff m hm
  have hi:=actualSphereInnerField_contMDiff _ _ _ hH hH
  intro q
  have hp : 0 < inner ℝ (originalSphereGramRawNormal m hm q) (originalSphereGramRawNormal m hm q):=
    real_inner_self_pos.mpr (originalSphereGramRawNormal_ne_zero m hm q)
  have hs:=(Real.contDiffAt_sqrt hp.ne').comp_contMDiffAt (f:=fun p : unitInterval×Circle=>inner ℝ (originalSphereGramRawNormal m hm p) (originalSphereGramRawNormal m hm p)) (hi q)
  simpa only [originalSphereNormalScale,Function.comp_def] using! hs.inv₀ (Real.sqrt_pos.mpr hp).ne'

/-- A genuine native tangent section along the original chosen motion.
Projection coefficients and normalization are computed from its ACTUAL
ambient Euclidean metric; no normal/sign/return output is an input. -/
def originalNativeUnitNormal (m : ℕ) (hm : 0<m) (q : unitInterval×Circle) : TangentBundle (𝓡 3) KnotType.S3:=
  let b:=originalFrameBase m hm q
  let W : TangentSpace (𝓡 3) b:=(originalNativePreNormal m hm q).2
  let V : TangentSpace (𝓡 3) b:=(originalNativeInward m hm q).2
  let T : TangentSpace (𝓡 3) b:=(originalNativeTangent m hm q).2
  ⟨b,originalSphereNormalScale m hm q•W+
    (-(originalSphereNormalScale m hm q*actualSphereGramAlpha (originalSphereAmbientPreNormal m hm q)
      (originalSphereAmbientInward m hm q) (originalSphereAmbientTangent m hm q)))•V+
    (-(originalSphereNormalScale m hm q*actualSphereGramBeta (originalSphereAmbientPreNormal m hm q)
      (originalSphereAmbientInward m hm q) (originalSphereAmbientTangent m hm q)))•T⟩
def originalSphereAmbientUnitNormal (m : ℕ) (hm : 0<m) (q : unitInterval×Circle) : OrientedSphereChart.E4:=
  actualNativeSphereAmbient (originalNativeUnitNormal m hm q)

theorem originalNativeUnitNormal_proj (m : ℕ) (hm : 0<m) (q : unitInterval×Circle) :
    (originalNativeUnitNormal m hm q).proj=originalSphereCurve m hm q:=
  (originalNativePreNVT_proj m hm q).1

theorem originalNativeUnitNormal_contMDiff (m : ℕ) (hm : 0<m) :
    ContMDiff ((𝓡∂ 1).prod (𝓡 1)) ((𝓡 3).tangent) ∞ (originalNativeUnitNormal m hm):=by
  have h:=originalNativePreNVT_contMDiff m hm
  have hp:=fun q=>originalNativePreNVT_proj m hm q
  have hb : ContMDiff ((𝓡∂ 1).prod (𝓡 1)) (𝓡 3) ∞ (originalFrameBase m hm):=
    fun q=>(Bundle.contMDiffAt_totalSpace.mp (h.1 q)).1
  have hv : ContMDiff ((𝓡∂ 1).prod (𝓡 1)) ((𝓡 3).tangent) ∞
      (fun q=>(⟨originalFrameBase m hm q,((originalNativeInward m hm q).2 : TangentSpace (𝓡 3) (originalFrameBase m hm q))⟩ : TangentBundle (𝓡 3) KnotType.S3)):=by
    have heq : (fun q : unitInterval×Circle=>(⟨originalFrameBase m hm q,((originalNativeInward m hm q).2 : TangentSpace (𝓡 3) (originalFrameBase m hm q))⟩ : TangentBundle (𝓡 3) KnotType.S3))=originalNativeInward m hm:=by
      funext q
      exact actualNativeSphereRebase_eq _ _ ((hp q).2.1.trans (hp q).1.symm)
    rw [heq]
    exact h.2.1
  have ht : ContMDiff ((𝓡∂ 1).prod (𝓡 1)) ((𝓡 3).tangent) ∞
      (fun q=>(⟨originalFrameBase m hm q,((originalNativeTangent m hm q).2 : TangentSpace (𝓡 3) (originalFrameBase m hm q))⟩ : TangentBundle (𝓡 3) KnotType.S3)):=by
    have heq : (fun q : unitInterval×Circle=>(⟨originalFrameBase m hm q,((originalNativeTangent m hm q).2 : TangentSpace (𝓡 3) (originalFrameBase m hm q))⟩ : TangentBundle (𝓡 3) KnotType.S3))=originalNativeTangent m hm:=by
      funext q
      exact actualNativeSphereRebase_eq _ _ ((hp q).2.2.trans (hp q).1.symm)
    rw [heq]
    exact h.2.2
  have hr:=originalSphereNormalScale_contMDiff m hm
  have hc:=originalSphereGramCoefficients_contMDiff m hm
  exact actualSphereSection_linearCombination_contMDiff _ (originalFrameBase m hm)
    (fun q=>(originalNativePreNormal m hm q).2) (fun q=>((originalNativeInward m hm q).2 : TangentSpace (𝓡 3) (originalFrameBase m hm q)))
    (fun q=>((originalNativeTangent m hm q).2 : TangentSpace (𝓡 3) (originalFrameBase m hm q))) _ _ _ hb h.1 hv ht hr
    (hr.mul hc.1).neg (hr.mul hc.2).neg

theorem originalSphereAmbientUnitNormal_formula (m : ℕ) (hm : 0<m) (q : unitInterval×Circle) :
    originalSphereAmbientUnitNormal m hm q=actualSphereNormalize4 (originalSphereGramRawNormal m hm q):=by
  let b:=originalFrameBase m hm q
  let W : TangentSpace (𝓡 3) b:=(originalNativePreNormal m hm q).2
  let V : TangentSpace (𝓡 3) b:=(originalNativeInward m hm q).2
  let T : TangentSpace (𝓡 3) b:=(originalNativeTangent m hm q).2
  let r:=originalSphereNormalScale m hm q
  let a:=-(r*actualSphereGramAlpha (originalSphereAmbientPreNormal m hm q) (originalSphereAmbientInward m hm q) (originalSphereAmbientTangent m hm q))
  let c:=-(r*actualSphereGramBeta (originalSphereAmbientPreNormal m hm q) (originalSphereAmbientInward m hm q) (originalSphereAmbientTangent m hm q))
  change actualNativeSphereAmbient (⟨b,r•W+a•V+c•T⟩ : TangentBundle (𝓡 3) KnotType.S3)=_
  rw [actualNativeSphereAmbient_linearCombination]
  have ha:=originalNativePreNVT_ambient_at_base m hm q
  have hw : mvfderiv (𝓡 3) (Subtype.val : KnotType.S3→OrientedSphereChart.E4) b W=originalSphereAmbientPreNormal m hm q:=ha.1.symm
  have hv : mvfderiv (𝓡 3) (Subtype.val : KnotType.S3→OrientedSphereChart.E4) b V=originalSphereAmbientInward m hm q:=ha.2.1.symm
  have ht : mvfderiv (𝓡 3) (Subtype.val : KnotType.S3→OrientedSphereChart.E4) b T=originalSphereAmbientTangent m hm q:=ha.2.2.symm
  rw [hw,hv,ht]
  dsimp only [r,a,c]
  simp only [actualSphereNormalize4,originalSphereGramRawNormal,actualSphereGramNormal,
    originalSphereNormalScale,smul_add,smul_neg,smul_smul,neg_smul,sub_eq_add_neg]

theorem originalNativeUnitNormal_unit (m : ℕ) (hm : 0<m) (q : unitInterval×Circle) :
    inner ℝ (originalSphereAmbientUnitNormal m hm q) (originalSphereAmbientUnitNormal m hm q)=1:=by
  rw [originalSphereAmbientUnitNormal_formula]
  exact actualSphereNormalize4_unit _ (originalSphereGramRawNormal_ne_zero m hm q)

theorem originalNativeUnitNormal_dotProduct_unit (m : ℕ) (hm : 0<m) (q : unitInterval×Circle) :
    dotProduct (fun j=>originalSphereAmbientUnitNormal m hm q j)
      (fun j=>originalSphereAmbientUnitNormal m hm q j)=1:=by
  rw [←actualSphereE4_inner_eq_dotProduct]
  exact originalNativeUnitNormal_unit m hm q

theorem originalNativeUnitNormal_orthogonal (m : ℕ) (hm : 0<m) (q : unitInterval×Circle) :
    inner ℝ (originalSphereAmbientUnitNormal m hm q) (originalSphereAmbientInward m hm q)=0 ∧
    inner ℝ (originalSphereAmbientUnitNormal m hm q) (originalSphereAmbientTangent m hm q)=0:=by
  rw [originalSphereAmbientUnitNormal_formula]
  have h:=actualSphereGramNormal_orthogonal (originalSphereAmbientPreNormal m hm q)
    (originalSphereAmbientInward m hm q) (originalSphereAmbientTangent m hm q) (originalSphereGramDet_pos m hm q).ne'
  exact ⟨actualSphereNormalize4_orthogonal _ _ h.1,actualSphereNormalize4_orthogonal _ _ h.2⟩

def originalUnitOutwardFirstFrame (m : ℕ) (hm : 0<m) (q : unitInterval×Circle) : Matrix (Fin 4) (Fin 4) ℝ:=
  actualSpherePhysicalRows (originalSphereCurve m hm q : OrientedSphereChart.E4)
    (originalSphereAmbientUnitNormal m hm q) (-(originalSphereAmbientInward m hm q)) (originalSphereAmbientTangent m hm q)

theorem originalUnitOutwardFirstFrame_det_factor (m : ℕ) (hm : 0<m) (q : unitInterval×Circle) :
    (originalUnitOutwardFirstFrame m hm q).det=originalSphereNormalScale m hm q*(originalPreOutwardFirstFrame m hm q).det:=by
  have hN : originalSphereAmbientUnitNormal m hm q=
      originalSphereNormalScale m hm q•originalSphereAmbientPreNormal m hm q+
        (originalSphereNormalScale m hm q*actualSphereGramAlpha (originalSphereAmbientPreNormal m hm q)
          (originalSphereAmbientInward m hm q) (originalSphereAmbientTangent m hm q))•(-(originalSphereAmbientInward m hm q))+
        (-(originalSphereNormalScale m hm q*actualSphereGramBeta (originalSphereAmbientPreNormal m hm q)
          (originalSphereAmbientInward m hm q) (originalSphereAmbientTangent m hm q)))•originalSphereAmbientTangent m hm q:=by
    rw [originalSphereAmbientUnitNormal_formula]
    simp only [actualSphereNormalize4,originalSphereGramRawNormal,actualSphereGramNormal,originalSphereNormalScale,
      smul_add,smul_smul,smul_neg,neg_smul,sub_eq_add_neg]
  rw [originalUnitOutwardFirstFrame,hN,actualSpherePhysicalRows_normal_linear,←originalPreOutwardFirstFrame_eq_physical]

/-- Actual unit/orthogonal native N, inward V and actual angular T have
positive outward-first physical sphere frame at EVERY original point/time. -/
theorem originalUnitOutwardFirstFrame_pos (m : ℕ) (hm : 0<m) (q : unitInterval×Circle) :
    0<(originalUnitOutwardFirstFrame m hm q).det:=by
  rw [originalUnitOutwardFirstFrame_det_factor]
  exact mul_pos (originalSphereNormalScale_pos m hm q) (originalPreOutwardFirstFrame_pos m hm q)

/-- At the actual final slice the Gram correction vanishes because the
SAME prepared native normal is already unit and perpendicular. -/
theorem originalSphereGramCoefficients_final (m : ℕ) (hm : 0<m) (z : Circle) :
    actualSphereGramAlpha (originalSphereAmbientPreNormal m hm (1,z))
      (originalSphereAmbientInward m hm (1,z)) (originalSphereAmbientTangent m hm (1,z))=0 ∧
    actualSphereGramBeta (originalSphereAmbientPreNormal m hm (1,z))
      (originalSphereAmbientInward m hm (1,z)) (originalSphereAmbientTangent m hm (1,z))=0:=by
  have hf:=originalSphereAmbientPreNVT_final m hm z
  have ho:=preparedSphereNativeNormal_orthogonal m hm (1,z)
  have hv : inner ℝ (preparedSphereAmbientNormal m hm (1,z)) (preparedSphereAmbientInward m hm (1,z))=0:=by
    rw [actualSphereE4_inner_eq_dotProduct]
    exact ho.1
  have ht : inner ℝ (preparedSphereAmbientNormal m hm (1,z)) (preparedSphereAmbientTangent m hm (1,z))=0:=by
    rw [actualSphereE4_inner_eq_dotProduct]
    exact ho.2
  rw [hf.1,hf.2.1,hf.2.2]
  simp only [actualSphereGramAlpha,actualSphereGramBeta,hv,ht,zero_mul,sub_self,zero_div,and_self]

theorem originalSphereGramRawNormal_final (m : ℕ) (hm : 0<m) (z : Circle) :
    originalSphereGramRawNormal m hm (1,z)=preparedSphereAmbientNormal m hm (1,z):=by
  have hc:=originalSphereGramCoefficients_final m hm z
  simp only [originalSphereGramRawNormal,actualSphereGramNormal,hc.1,hc.2,zero_smul,sub_zero]
  exact (originalSphereAmbientPreNVT_final m hm z).1

theorem originalSphereNormalScale_final (m : ℕ) (hm : 0<m) (z : Circle) :
    originalSphereNormalScale m hm (1,z)=1:=by
  have hu : inner ℝ (preparedSphereAmbientNormal m hm (1,z)) (preparedSphereAmbientNormal m hm (1,z))=1:=by
    rw [actualSphereE4_inner_eq_dotProduct]
    exact preparedSphereNativeNormal_unit m hm (1,z)
  rw [originalSphereNormalScale,originalSphereGramRawNormal_final,hu,Real.sqrt_one,inv_one]

/-- Exact native NVT return for EVERY original circle point, including
northPole. The actual Gram and unit normalization leave the prepared frame
unchanged at the genuine final slice of the SAME chosen original motion. -/
theorem originalNativeNVT_final (m : ℕ) (hm : 0<m) (z : Circle) :
    originalNativeUnitNormal m hm (1,z)=preparedSphereNativeNormal m hm (1,z) ∧
    originalNativeInward m hm (1,z)=preparedSphereNativeInward m hm (1,z) ∧
    originalNativeTangent m hm (1,z)=preparedSphereNativeTangent m hm (1,z):=by
  have hc:=originalSphereGramCoefficients_final m hm z
  have hp:=originalNativePreNVT_final m hm z
  refine ⟨?_,hp.2.1,hp.2.2⟩
  let b:=originalFrameBase m hm (1,z)
  let W : TangentSpace (𝓡 3) b:=(originalNativePreNormal m hm (1,z)).2
  let V : TangentSpace (𝓡 3) b:=(originalNativeInward m hm (1,z)).2
  let T : TangentSpace (𝓡 3) b:=(originalNativeTangent m hm (1,z)).2
  have heq : originalNativeUnitNormal m hm (1,z)=
      (⟨b,originalSphereNormalScale m hm (1,z)•W+
        (-(originalSphereNormalScale m hm (1,z)*actualSphereGramAlpha (originalSphereAmbientPreNormal m hm (1,z))
          (originalSphereAmbientInward m hm (1,z)) (originalSphereAmbientTangent m hm (1,z))))•V+
        (-(originalSphereNormalScale m hm (1,z)*actualSphereGramBeta (originalSphereAmbientPreNormal m hm (1,z))
          (originalSphereAmbientInward m hm (1,z)) (originalSphereAmbientTangent m hm (1,z))))•T⟩ : TangentBundle (𝓡 3) KnotType.S3):=rfl
  rw [heq]
  simp only [originalSphereNormalScale_final,hc.1,hc.2,one_smul,mul_zero,neg_zero,zero_smul,add_zero]
  exact (actualNativeSphereRebase_eq (originalNativePreNormal m hm (1,z)) b rfl).trans hp.1

theorem originalUnitOutwardFirstFrame_final (m : ℕ) (hm : 0<m) (z : Circle) :
    originalUnitOutwardFirstFrame m hm (1,z)=preparedSphereOutwardFirstFrame m hm (1,z):=by
  have hn : originalSphereAmbientUnitNormal m hm (1,z)=originalSphereAmbientPreNormal m hm (1,z):=
    congrArg actualNativeSphereAmbient ((originalNativeNVT_final m hm z).1.trans
      (originalNativePreNVT_final m hm z).1.symm)
  rw [originalUnitOutwardFirstFrame,hn,←originalPreOutwardFirstFrame_eq_physical,originalPreOutwardFirstFrame_final]

/-- Full closed-axis priority at the genuine original framed return.
Both ends of every box-side interval are included in the SAME native bundle. -/
theorem originalNativeNVT_final_closedHighCore (m : ℕ) (hm : 0<m) (p i : Fin 2) (s : ℝ)
    (hs : s∈Icc (firstClock m hm) (lastClock m hm)) :
    originalNativeUnitNormal m hm (1,closedHighCoreCircleSource m p i s)=
      actualSphereNativeTangentLift (constantRibbon m hm p (heightLevel m hm) (ribbonEdge i s))
        (actualSphereNormalScale (constantRibbon m hm p (heightLevel m hm) (ribbonEdge i s))•
          closedHighCoreNormal m hm p (ribbonEdge i s)) ∧
    originalNativeInward m hm (1,closedHighCoreCircleSource m p i s)=
      actualSphereNativeTangentLift (constantRibbon m hm p (heightLevel m hm) (ribbonEdge i s))
        ((-strandSign i)•(fderiv ℝ (constantRibbon m hm p (heightLevel m hm)) (ribbonEdge i s))
          (EuclideanSpace.basisFun (Fin 2) ℝ 1)) ∧
    originalNativeTangent m hm (1,closedHighCoreCircleSource m p i s)=
      actualSphereNativeTangentLift (constantRibbon m hm p (heightLevel m hm) (ribbonEdge i s))
        (closedHighCoreAngularTangent m hm p i s):=by
  have hf:=originalNativeNVT_final m hm (closedHighCoreCircleSource m p i s)
  have hc:=preparedSphereNativeNVT_closedHighCore m hm 1 p i s hs
  exact ⟨hf.1.trans hc.1,hf.2.1.trans hc.2.1,hf.2.2.trans hc.2.2⟩

/-- Strong inclusion on the SAME literal World-subtype and named native atlas. -/
def positiveRawStrongEmbedding (m : ℕ) (hm : 0<m) :
    letI:=positiveChartedSpace m hm
    TauCeti.SmoothEmbedding (𝓡∂ 2) 𝓘(ℝ,Space) ∞ (PositiveCarrier m hm) Space:=by
  letI:=positiveChartedSpace m hm
  exact TauCeti.SmoothEmbedding.ofIsSmoothEmbedding Subtype.val (positiveInclusion_isSmoothEmbedding m hm)

/-- Actual final sphere surface; the verified generic factory receives the
actual strong inclusion of this unchanged native carrier. -/
def finalSphereSurfaceEmbedding (m : ℕ) (hm : 0<m) :
    letI:=positiveChartedSpace m hm
    letI:=positive_isManifold m hm
    KnotHolonomy.Geometry.SeifertRadialPushIn.SphereEmbedding (PositiveCarrier m hm):=by
  letI:=positiveChartedSpace m hm
  letI:=positive_isManifold m hm
  exact KnotHolonomy.Geometry.PositiveSurfaceSphereBridge.orientedSphereEmbedding (positiveRawStrongEmbedding m hm)

/-- The actual original carrier at the SAME time of the SAME chosen motion,
formed by its actual final inverse followed by its current slice. -/
def originalSphereSurfaceEmbedding (m : ℕ) (hm : 0<m) (t : unitInterval) :
    letI:=positiveChartedSpace m hm
    letI:=positive_isManifold m hm
    KnotHolonomy.Geometry.SeifertRadialPushIn.SphereEmbedding (PositiveCarrier m hm):=by
  letI:=positiveChartedSpace m hm
  letI:=positive_isManifold m hm
  exact KnotHolonomy.Geometry.PositiveSurfaceSphereBridge.pullbackSphereEmbedding
    (finalSphereSurfaceEmbedding m hm) (actualMotionReturnSlice (originalSphereMotion m hm) t).symm

theorem originalSphereSurfaceEmbedding_apply (m : ℕ) (hm : 0<m) (t : unitInterval) (w : PositiveCarrier m hm) :
    letI:=positiveChartedSpace m hm
    letI:=positive_isManifold m hm
    originalSphereSurfaceEmbedding m hm t w=
      (actualMotionReturnSlice (originalSphereMotion m hm) t) (OrientedSphereChart.embedding (w : Space)):=by
  let _:=positiveChartedSpace m hm
  let _:=positive_isManifold m hm
  simp only [originalSphereSurfaceEmbedding,KnotHolonomy.Geometry.PositiveSurfaceSphereBridge.pullbackSphereEmbedding_apply,
    finalSphereSurfaceEmbedding,KnotHolonomy.Geometry.PositiveSurfaceSphereBridge.orientedSphereEmbedding_apply]
  rfl

/-- EVERY original circle point is the actual boundary point of the pullback
surface, including northPole. This uses the true bundled inverse DF base. -/
theorem originalSphereSurfaceEmbedding_boundary (m : ℕ) (hm : 0<m) (t : unitInterval) (z : Circle) :
    letI:=positiveChartedSpace m hm
    letI:=positive_isManifold m hm
    originalSphereSurfaceEmbedding m hm t (positiveBoundaryCircle m hm z)=originalSphereCurve m hm (t,z):=by
  let _:=positiveChartedSpace m hm
  let _:=positive_isManifold m hm
  rw [originalSphereSurfaceEmbedding_apply]
  have h:=congrArg (fun p : TangentBundle (𝓡 3) KnotType.S3=>p.proj)
    (originalNativePreNVT_eq_returnSlice m hm (t,z)).1
  exact h.symm.trans (originalNativePreNVT_proj m hm (t,z)).1

theorem originalSphereSurfaceEmbedding_whole_boundary (m : ℕ) (hm : 0<m) (t : unitInterval) :
    letI:=positiveChartedSpace m hm
    letI:=positive_isManifold m hm
    (originalSphereSurfaceEmbedding m hm t) '' ((𝓡∂ 2).boundary (PositiveCarrier m hm))=
      range (fun z : Circle=>originalSphereCurve m hm (t,z)):=by
  let _:=positiveChartedSpace m hm
  let _:=positive_isManifold m hm
  rw [←positiveBoundaryCircle_range m hm,←Set.range_comp]
  congr 1
  funext z
  exact originalSphereSurfaceEmbedding_boundary m hm t z

/-- Actual ordinary-target tangent realization uses the genuine canonical
fromTangentSpace equivalence, rather than retyping a native fiber. -/
theorem actualRawTangentLift_mvfderiv {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
    (f : M→Space) (p : TangentBundle I M) :
    actualRawTangentLift (f p.proj) (mvfderiv I f p.proj p.2)=tangentMap I 𝓘(ℝ,Space) f p:=by
  change (⟨f p.proj,(NormedSpace.fromTangentSpace (f p.proj)).symm
    ((NormedSpace.fromTangentSpace (f p.proj)) (mfderiv I 𝓘(ℝ,Space) f p.proj p.2))⟩ :
      TangentBundle 𝓘(ℝ,Space) Space)=⟨f p.proj,mfderiv I 𝓘(ℝ,Space) f p.proj p.2⟩
  rw [ContinuousLinearEquiv.symm_apply_apply]

/-- Actual native sphere lift of the actual raw derivative is the native
chain rule for this very embedding. -/
theorem actualSphereNativeTangentLift_mvfderiv {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
    (f : M→Space) (p : TangentBundle I M) (hf : MDifferentiableAt I 𝓘(ℝ,Space) f p.proj) :
    actualSphereNativeTangentLift (f p.proj) (mvfderiv I f p.proj p.2)=
      tangentMap I (𝓡 3) (OrientedSphereChart.embedding ∘ f) p:=by
  rw [actualSphereNativeTangentLift,actualRawTangentLift_mvfderiv]
  exact (tangentMap_comp_at p (OrientedSphereChart.embedding.contMDiff.mdifferentiable (by simp) _) hf).symm

/-- Realization of a true native surface derivative in E4 is exactly the
actual ambient derivative of the same sphere map. -/
theorem actualNativeSphereAmbient_tangentMap {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
    (f : M→KnotType.S3) (hf : ContMDiff I (𝓡 3) ∞ f) (p : TangentBundle I M) :
    actualNativeSphereAmbient (tangentMap I (𝓡 3) f p)=
      mvfderiv I (fun w=>(f w : OrientedSphereChart.E4)) p.proj p.2:=by
  exact (mvfderiv_comp_apply p.proj
    ((contMDiff_coe_sphere (m:=∞) (n:=3)).mdifferentiable (by simp) (f p.proj))
    (hf.mdifferentiable (by simp) p.proj) p.2).symm

/-- The source angular vector is chosen from the proved actual native angular
lift of the SAME boundary parametrization. -/
def positiveBoundaryAngularNative (m : ℕ) (hm : 0<m) (z : Circle) :
    letI:=positiveChartedSpace m hm
    letI:=positive_isManifold m hm
    TangentSpace (𝓡∂ 2) (positiveBoundaryCircle m hm z):=by
  letI:=positiveChartedSpace m hm
  letI:=positive_isManifold m hm
  exact Classical.choose (boundaryAngularTangent_native_tangent m hm z)

theorem positiveBoundaryAngularNative_image (m : ℕ) (hm : 0<m) (z : Circle) :
    letI:=positiveChartedSpace m hm
    letI:=positive_isManifold m hm
    mvfderiv (𝓡∂ 2) (Subtype.val : PositiveCarrier m hm→Space)
      (positiveBoundaryCircle m hm z) (positiveBoundaryAngularNative m hm z)=boundaryAngularTangent m hm z:=by
  let _:=positiveChartedSpace m hm
  let _:=positive_isManifold m hm
  exact Classical.choose_spec (boundaryAngularTangent_native_tangent m hm z)

/-- Actual final sphere derivative, retaining the true source fiber. -/
theorem finalSphereSurfaceNativeLift (m : ℕ) (hm : 0<m) (p :
    letI:=positiveChartedSpace m hm; TangentBundle (𝓡∂ 2) (PositiveCarrier m hm)) :
    letI:=positiveChartedSpace m hm
    letI:=positive_isManifold m hm
    tangentMap (𝓡∂ 2) (𝓡 3) (finalSphereSurfaceEmbedding m hm) p=
      actualSphereNativeTangentLift (p.proj : Space)
        (mvfderiv (𝓡∂ 2) (Subtype.val : PositiveCarrier m hm→Space) p.proj p.2):=by
  let _:=positiveChartedSpace m hm
  let _:=positive_isManifold m hm
  exact (actualSphereNativeTangentLift_mvfderiv (𝓡∂ 2) Subtype.val p
    (positiveInclusion_contMDiff m hm|>.mdifferentiable (by simp)|>fun h=>h p.proj)).symm

theorem finalSphereSurfaceNativeInward (m : ℕ) (hm : 0<m) (z : Circle) :
    letI:=positiveChartedSpace m hm
    letI:=positive_isManifold m hm
    tangentMap (𝓡∂ 2) (𝓡 3) (finalSphereSurfaceEmbedding m hm)
      ⟨positiveBoundaryCircle m hm z,positivePriorityInwardNative m hm z⟩=preparedSphereNativeInward m hm (1,z):=by
  let _:=positiveChartedSpace m hm
  let _:=positive_isManifold m hm
  rw [finalSphereSurfaceNativeLift,positivePriorityInwardNative_image]
  change actualSphereNativeTangentLift (finalBoundary m hm z) (positivePriorityInwardRaw m hm z)=
    actualSphereNativeTangentLift (finalBoundary m hm z) (preparedInwardTrack m hm (1,z))
  rw [(prepared_tracks_final m hm z).2.1]

theorem finalSphereSurfaceNativeTangent (m : ℕ) (hm : 0<m) (z : Circle) :
    letI:=positiveChartedSpace m hm
    letI:=positive_isManifold m hm
    tangentMap (𝓡∂ 2) (𝓡 3) (finalSphereSurfaceEmbedding m hm)
      ⟨positiveBoundaryCircle m hm z,positiveBoundaryAngularNative m hm z⟩=preparedSphereNativeTangent m hm (1,z):=by
  let _:=positiveChartedSpace m hm
  let _:=positive_isManifold m hm
  rw [finalSphereSurfaceNativeLift,positiveBoundaryAngularNative_image]
  change actualSphereNativeTangentLift (finalBoundary m hm z) (boundaryAngularTangent m hm z)=
    actualSphereNativeTangentLift (finalBoundary m hm z) (preparedTangentTrack m hm (1,z))
  rw [(prepared_tracks_final m hm z).2.2]

/-- True spatial chain rule for the actual transported whole carrier. -/
theorem originalSphereSurfaceNativeTransport (m : ℕ) (hm : 0<m) (t : unitInterval) (p :
    letI:=positiveChartedSpace m hm; TangentBundle (𝓡∂ 2) (PositiveCarrier m hm)) :
    letI:=positiveChartedSpace m hm
    letI:=positive_isManifold m hm
    tangentMap (𝓡∂ 2) (𝓡 3) (originalSphereSurfaceEmbedding m hm t) p=
      tangentMap (𝓡 3) (𝓡 3) (actualMotionReturnSlice (originalSphereMotion m hm) t)
        (tangentMap (𝓡∂ 2) (𝓡 3) (finalSphereSurfaceEmbedding m hm) p):=by
  let _:=positiveChartedSpace m hm
  let _:=positive_isManifold m hm
  have he : (originalSphereSurfaceEmbedding m hm t : PositiveCarrier m hm→KnotType.S3)=
      (actualMotionReturnSlice (originalSphereMotion m hm) t) ∘ finalSphereSurfaceEmbedding m hm:=by
    funext w
    exact originalSphereSurfaceEmbedding_apply m hm t w
  rw [he]
  exact tangentMap_comp_at p
    ((actualMotionReturnSlice (originalSphereMotion m hm) t).contMDiff.mdifferentiable (by simp) _)
    ((finalSphereSurfaceEmbedding m hm).contMDiff.mdifferentiable (by simp) _)

/-- The actual ambient map of this SAME transported strong surface. -/
def originalSphereSurfaceAmbient (m : ℕ) (hm : 0<m) (t : unitInterval) :
    letI:=positiveChartedSpace m hm
    letI:=positive_isManifold m hm
    PositiveCarrier m hm→OrientedSphereChart.E4:=fun w=>originalSphereSurfaceEmbedding m hm t w

theorem originalSphereSurfaceAmbient_inward_image (m : ℕ) (hm : 0<m) (t : unitInterval) (z : Circle) :
    letI:=positiveChartedSpace m hm
    letI:=positive_isManifold m hm
    mvfderiv (𝓡∂ 2) (originalSphereSurfaceAmbient m hm t) (positiveBoundaryCircle m hm z)
      (positivePriorityInwardNative m hm z)=originalSphereAmbientInward m hm (t,z):=by
  let _:=positiveChartedSpace m hm
  let _:=positive_isManifold m hm
  have h : tangentMap (𝓡∂ 2) (𝓡 3) (originalSphereSurfaceEmbedding m hm t)
      ⟨positiveBoundaryCircle m hm z,positivePriorityInwardNative m hm z⟩=originalNativeInward m hm (t,z):=by
    rw [originalSphereSurfaceNativeTransport,finalSphereSurfaceNativeInward]
    exact (originalNativePreNVT_eq_returnSlice m hm (t,z)).2.1.symm
  simpa only [originalSphereSurfaceAmbient,originalSphereAmbientInward] using!
    (actualNativeSphereAmbient_tangentMap (𝓡∂ 2) (originalSphereSurfaceEmbedding m hm t)
      (originalSphereSurfaceEmbedding m hm t).contMDiff
      ⟨positiveBoundaryCircle m hm z,positivePriorityInwardNative m hm z⟩).symm.trans
        (congrArg actualNativeSphereAmbient h)

theorem originalSphereSurfaceAmbient_tangent_image (m : ℕ) (hm : 0<m) (t : unitInterval) (z : Circle) :
    letI:=positiveChartedSpace m hm
    letI:=positive_isManifold m hm
    mvfderiv (𝓡∂ 2) (originalSphereSurfaceAmbient m hm t) (positiveBoundaryCircle m hm z)
      (positiveBoundaryAngularNative m hm z)=originalSphereAmbientTangent m hm (t,z):=by
  let _:=positiveChartedSpace m hm
  let _:=positive_isManifold m hm
  have h : tangentMap (𝓡∂ 2) (𝓡 3) (originalSphereSurfaceEmbedding m hm t)
      ⟨positiveBoundaryCircle m hm z,positiveBoundaryAngularNative m hm z⟩=originalNativeTangent m hm (t,z):=by
    rw [originalSphereSurfaceNativeTransport,finalSphereSurfaceNativeTangent]
    exact (originalNativePreNVT_eq_returnSlice m hm (t,z)).2.2.symm
  simpa only [originalSphereSurfaceAmbient,originalSphereAmbientTangent] using!
    (actualNativeSphereAmbient_tangentMap (𝓡∂ 2) (originalSphereSurfaceEmbedding m hm t)
      (originalSphereSurfaceEmbedding m hm t).contMDiff
      ⟨positiveBoundaryCircle m hm z,positiveBoundaryAngularNative m hm z⟩).symm.trans
        (congrArg actualNativeSphereAmbient h)

/-- Native V,T independence is realized in the actual Euclidean E4 metric. -/
theorem originalSphereAmbientInwardTangent_linearIndependent (m : ℕ) (hm : 0<m) (q : unitInterval×Circle) :
    LinearIndependent ℝ (![originalSphereAmbientInward m hm q,originalSphereAmbientTangent m hm q] :
      Fin 2→OrientedSphereChart.E4):=by
  apply Matrix.linearIndependent_of_det_gram_ne_zero
  have he : (Matrix.gram ℝ (![originalSphereAmbientInward m hm q,originalSphereAmbientTangent m hm q] :
      Fin 2→OrientedSphereChart.E4)).det=
      actualSphereGramDet (originalSphereAmbientInward m hm q) (originalSphereAmbientTangent m hm q):=by
    simp [Matrix.gram,Matrix.det_fin_two,actualSphereGramDet,real_inner_comm,pow_two]
  rw [he]
  exact (originalSphereGramDet_pos m hm q).ne'

/-- A two-dimensional actual derivative whose two actual images are independent
has range exactly their span. This lemma is applied below to the true carrier derivative. -/
theorem actualTwoDimensionalDerivativeRange {F : Type*} [AddCommGroup F] [Module ℝ F]
    [FiniteDimensional ℝ F] (hdim : Module.finrank ℝ F=2) (L : F→ₗ[ℝ] OrientedSphereChart.E4) (v t : F)
    (hLI : LinearIndependent ℝ (![L v,L t] : Fin 2→OrientedSphereChart.E4)) :
    LinearMap.range L=Submodule.span ℝ {L v,L t}:=by
  have hs : LinearIndependent ℝ (![v,t] : Fin 2→F):=by
    apply LinearIndependent.of_comp L
    convert hLI using 1
    funext i
    fin_cases i <;> rfl
  have htop := hs.span_eq_top_of_card_eq_finrank (by simpa using hdim.symm)
  rw [←Submodule.map_top,←htop,Submodule.map_span,←Set.range_comp]
  have he : L ∘ (![v,t] : Fin 2→F)=(![L v,L t] : Fin 2→OrientedSphereChart.E4):=by
    funext i
    fin_cases i <;> rfl
  change Submodule.span ℝ (range (L ∘ (![v,t] : Fin 2→F)))=_
  rw [he,Matrix.range_cons_cons_empty]

/-- Both image equations are actual caller proofs, then range equality follows
from the genuine two-dimensional domain and those actual independent images. -/
theorem actualTwoDimensionalDerivativeRange_of_images {F : Type*} [AddCommGroup F] [Module ℝ F]
    [FiniteDimensional ℝ F] (hdim : Module.finrank ℝ F=2) (L : F→ₗ[ℝ] OrientedSphereChart.E4) (v t : F)
    (V T : OrientedSphereChart.E4) (hv : L v=V) (ht : L t=T)
    (hLI : LinearIndependent ℝ (![V,T] : Fin 2→OrientedSphereChart.E4)) :
    LinearMap.range L=Submodule.span ℝ {V,T}:=by
  have hi : LinearIndependent ℝ (![L v,L t] : Fin 2→OrientedSphereChart.E4):=by
    rw [hv,ht]
    exact hLI
  have h:=actualTwoDimensionalDerivativeRange hdim L v t hi
  simpa only [hv,ht] using h

/-- The SAME actual transported carrier tangent plane is EXACTLY span(V,T),
where V and T are the actual original native motion derivatives. -/
theorem originalSphereSurfaceAmbient_tangentPlane (m : ℕ) (hm : 0<m) (t : unitInterval) (z : Circle) :
    letI:=positiveChartedSpace m hm
    letI:=positive_isManifold m hm
    LinearMap.range (mvfderiv (𝓡∂ 2) (originalSphereSurfaceAmbient m hm t)
      (positiveBoundaryCircle m hm z)).toLinearMap=
        Submodule.span ℝ {originalSphereAmbientInward m hm (t,z),originalSphereAmbientTangent m hm (t,z)}:=by
  let _:=positiveChartedSpace m hm
  let _:=positive_isManifold m hm
  have hdim : Module.finrank ℝ (TangentSpace (𝓡∂ 2) (positiveBoundaryCircle m hm z))=2:=
    (tangentSpaceCastModel (𝓡∂ 2) (positiveBoundaryCircle m hm z)).toLinearEquiv.finrank_eq.trans
      finrank_euclideanSpace_fin
  exact actualTwoDimensionalDerivativeRange_of_images hdim
    (mvfderiv (𝓡∂ 2) (originalSphereSurfaceAmbient m hm t) (positiveBoundaryCircle m hm z)).toLinearMap
    (positivePriorityInwardNative m hm z) (positiveBoundaryAngularNative m hm z)
    (originalSphereAmbientInward m hm (t,z)) (originalSphereAmbientTangent m hm (t,z))
    (originalSphereSurfaceAmbient_inward_image m hm t z)
    (originalSphereSurfaceAmbient_tangent_image m hm t z)
    (originalSphereAmbientInwardTangent_linearIndependent m hm (t,z))
/-- Orthogonality to EVERY actual native carrier tangent follows from the
proved actual tangent plane, rather than being a supplied normal condition. -/
theorem originalSphereSurfaceAmbient_normal_orthogonal (m : ℕ) (hm : 0<m) (t : unitInterval) (z : Circle)
    (v : letI:=positiveChartedSpace m hm; TangentSpace (𝓡∂ 2) (positiveBoundaryCircle m hm z)) :
    letI:=positiveChartedSpace m hm
    letI:=positive_isManifold m hm
    inner ℝ (originalSphereAmbientUnitNormal m hm (t,z))
      (mvfderiv (𝓡∂ 2) (originalSphereSurfaceAmbient m hm t) (positiveBoundaryCircle m hm z) v)=0:=by
  let _:=positiveChartedSpace m hm
  let _:=positive_isManifold m hm
  let Q:=innerSL ℝ (originalSphereAmbientUnitNormal m hm (t,z))
  have hs : Submodule.span ℝ {originalSphereAmbientInward m hm (t,z),originalSphereAmbientTangent m hm (t,z)}≤
      LinearMap.ker Q.toLinearMap:=by
    apply Submodule.span_le.mpr
    intro w hw
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hw
    rcases hw with rfl|rfl
    · exact (originalNativeUnitNormal_orthogonal m hm (t,z)).1
    · exact (originalNativeUnitNormal_orthogonal m hm (t,z)).2
  have hv : mvfderiv (𝓡∂ 2) (originalSphereSurfaceAmbient m hm t) (positiveBoundaryCircle m hm z) v∈
      LinearMap.range (mvfderiv (𝓡∂ 2) (originalSphereSurfaceAmbient m hm t) (positiveBoundaryCircle m hm z)).toLinearMap:=
    ⟨v,rfl⟩
  rw [originalSphereSurfaceAmbient_tangentPlane] at hv
  exact hs hv

/-- On the SAME native carrier, the actual source V has positive inward
coordinate in EVERY written chart and maps to the original physical V.
The actual original normal and angular tangent calibrate its outward-first sign. -/
theorem originalSphereSurfaceBoundary_coorientedInward (m : ℕ) (hm : 0<m) (t : unitInterval)
    (a : PositiveAtlasIndex m hm) (z : Circle) (hz : z∈positiveBoundaryAtlasOpen m hm a) :
    letI:=positiveChartedSpace m hm
    letI:=positive_isManifold m hm
    0<(mvfderiv (𝓡∂ 2) ((positiveNativeChart m hm a).extend (𝓡∂ 2))
      (positiveBoundaryCircle m hm z) (positivePriorityInwardNative m hm z)) 0 ∧
    mvfderiv (𝓡∂ 2) (originalSphereSurfaceAmbient m hm t) (positiveBoundaryCircle m hm z)
      (positivePriorityInwardNative m hm z)=originalSphereAmbientInward m hm (t,z) ∧
    0<(originalUnitOutwardFirstFrame m hm (t,z)).det:=by
  let _:=positiveChartedSpace m hm
  let _:=positive_isManifold m hm
  exact ⟨positivePriorityInwardNative_every_normal_positive m hm a z hz,
    originalSphereSurfaceAmbient_inward_image m hm t z,originalUnitOutwardFirstFrame_pos m hm (t,z)⟩


/-- Actual strong boundary embedding on this SAME native carrier, built from
its proved smooth immersion and whole original boundary injectivity. -/
def positiveBoundaryStrongEmbedding (m : ℕ) (hm : 0<m) :
    letI:=positiveChartedSpace m hm
    letI:=positive_isManifold m hm
    TauCeti.SmoothEmbedding (𝓡 1) (𝓡∂ 2) ∞ Circle (PositiveCarrier m hm):=by
  letI:=positiveChartedSpace m hm
  letI:=positive_isManifold m hm
  exact TauCeti.SmoothEmbedding.ofIsSmoothEmbedding (positiveBoundaryCircle m hm)
    (positiveBoundaryCircle_isSmoothEmbedding m hm)

/-- The actual initial surface is the SAME final inverse pullback on EVERY
carrier point, rather than an asserted equality to another predefined framing. -/
theorem originalSphereSurfaceEmbedding_initial_apply (m : ℕ) (hm : 0<m) (w : PositiveCarrier m hm) :
    letI:=positiveChartedSpace m hm
    letI:=positive_isManifold m hm
    originalSphereSurfaceEmbedding m hm 0 w=
      (originalSphereMotion m hm).final.symm (OrientedSphereChart.embedding (w : Space)):=by
  let _:=positiveChartedSpace m hm
  let _:=positive_isManifold m hm
  rw [originalSphereSurfaceEmbedding_apply]
  exact (originalSphereMotion m hm).apply_zero _

/-- Exact whole-carrier return at the final time of the SAME motion. -/
theorem originalSphereSurfaceEmbedding_final_apply (m : ℕ) (hm : 0<m) (w : PositiveCarrier m hm) :
    letI:=positiveChartedSpace m hm
    letI:=positive_isManifold m hm
    originalSphereSurfaceEmbedding m hm 1 w=finalSphereSurfaceEmbedding m hm w:=by
  let _:=positiveChartedSpace m hm
  let _:=positive_isManifold m hm
  rw [originalSphereSurfaceEmbedding_apply]
  exact (originalSphereMotion m hm).final.apply_symm_apply _

theorem originalSphereSurfaceEmbedding_initial_boundary (m : ℕ) (hm : 0<m) (z : Circle) :
    letI:=positiveChartedSpace m hm
    letI:=positive_isManifold m hm
    originalSphereSurfaceEmbedding m hm 0 (positiveBoundaryCircle m hm z)=
      OrientedDoubleTwistEmbedding.actualRepresentative m z:=by
  let _:=positiveChartedSpace m hm
  let _:=positive_isManifold m hm
  exact (originalSphereSurfaceEmbedding_boundary m hm 0 z).trans (originalSphereCurve_zero m hm z)

theorem originalSphereSurfaceEmbedding_initial_whole_boundary (m : ℕ) (hm : 0<m) :
    letI:=positiveChartedSpace m hm
    letI:=positive_isManifold m hm
    (originalSphereSurfaceEmbedding m hm 0) '' ((𝓡∂ 2).boundary (PositiveCarrier m hm))=
      range (OrientedDoubleTwistEmbedding.actualRepresentative m):=by
  let _:=positiveChartedSpace m hm
  let _:=positive_isManifold m hm
  rw [originalSphereSurfaceEmbedding_whole_boundary]
  congr 1
  funext z
  exact originalSphereCurve_zero m hm z

/-- Genuine JOINT native smoothness in actual time and every carrier point
of the SAME chosen motion applied to its SAME final inverse pullback. -/
theorem originalSphereSurfaceEmbedding_joint_contMDiff (m : ℕ) (hm : 0<m) :
    letI:=positiveChartedSpace m hm
    letI:=positive_isManifold m hm
    ContMDiff ((𝓡∂ 1).prod (𝓡∂ 2)) (𝓡 3) ∞
      (fun q : unitInterval×PositiveCarrier m hm=>originalSphereSurfaceEmbedding m hm q.1 q.2):=by
  let _:=positiveChartedSpace m hm
  let _:=positive_isManifold m hm
  have he : (fun q : unitInterval×PositiveCarrier m hm=>originalSphereSurfaceEmbedding m hm q.1 q.2)=
      (originalSphereMotion m hm) ∘
        (fun q=>(q.1,(originalSphereMotion m hm).final.symm (finalSphereSurfaceEmbedding m hm q.2))):=by
    funext q
    rw [originalSphereSurfaceEmbedding_apply]
    rfl
  rw [he]
  have h : ContMDiff (𝓡∂ 2) (𝓡 3) ∞
      (fun w : PositiveCarrier m hm=>(originalSphereMotion m hm).final.symm (finalSphereSurfaceEmbedding m hm w)):=
    (originalSphereMotion m hm).final.symm.contMDiff.comp (finalSphereSurfaceEmbedding m hm).contMDiff
  exact (originalSphereMotion m hm).contMDiff.comp (contMDiff_fst.prodMk (h.comp contMDiff_snd))

end KnotHolonomy.Family.DoubleTwistSeifertPositiveBandSurface
