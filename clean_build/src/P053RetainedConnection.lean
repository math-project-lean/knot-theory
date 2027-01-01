import P026NativeLCModelRead
import KnotHolonomy.P002I02.OriginalNativeConnection
import P053OriginalNativeDeckArrow
import P053DeckConnectionNaturality

/-! Exact bridge between the two already fixed metric coefficient
constructions. Both are read in the original chart and in all tangent
slots. The retained original colour coefficient and true local deck
covariance are obtained from the original native connection. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
set_option maxErrors 12
open Set Function Filter
open scoped ContDiff Topology BigOperators
open KnotHolonomy.ContractRevision20261117.SourceForward0306

namespace P053.RetainedConnection
open KnotHolonomy.P002I02
open GC03 P026LC NativeFiniteJets P038Geometry
universe u v
variable {M : Type u} [TopologicalSpace M] (A : NativeAtlasData M) (g : NativeMetricData A)

theorem coordinateMetric_gram (i : A.Chart) (q : GC03.Coord A.dimension) :
    P026LC.coordinateMetric A g i q = nativeCoordinateGram g i ((P026LC.coordinates A).symm q) := by
  ext j k
  change g.tensor i ((P026LC.coordinates A).symm q)
      ((P026LC.coordinates A).symm (axisVector j))
      ((P026LC.coordinates A).symm (axisVector k)) =
    g.tensor i ((P026LC.coordinates A).symm q) (nativeCoordinateBasis j) (nativeCoordinateBasis k)
  rw [P026LC.modelCoordinates_symm_axis, P026LC.modelCoordinates_symm_axis]

theorem coordinateMetric_partial (i : A.Chart) (z : A.Model) (hz : z ∈ A.domain i)
    (a b c : Fin A.dimension) :
    GC03.metricPartial (P026LC.coordinateMetric A g i) (P026LC.coordinates A z) a b c =
      fderiv ℝ (fun y => nativeCoordinateGram g i y b c) z (nativeCoordinateBasis a) := by
  have hs : DifferentiableAt ℝ (fun y => nativeCoordinateGram g i y b c) z :=
    ((nativeCoordinateGramEntry_smooth g i b c).contDiffAt
      ((A.domain_open i).mem_nhds hz)).differentiableAt (by simp)
  unfold GC03.metricPartial
  simp only [coordinateMetric_gram A g]
  change fderiv ℝ ((fun y => nativeCoordinateGram g i y b c) ∘
    (P026LC.coordinates A).symm) (P026LC.coordinates A z) (axisVector a) = _
  rw [fderiv_comp _ (by simpa using hs) (P026LC.coordinates A).symm.differentiableAt,
    ContinuousLinearEquiv.fderiv,ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe,ContinuousLinearEquiv.symm_apply_apply,
    P026LC.modelCoordinates_symm_axis]

theorem coordinateChristoffel_original (i : A.Chart) (z : A.Model) (hz : z ∈ A.domain i)
    (out a b : Fin A.dimension) :
    GC03.christoffel (P026LC.coordinateMetric A g i) (P026LC.coordinates A z) out a b =
      metricChristoffelSymbol g i z out a b := by
  simp only [GC03.christoffel,metricChristoffelSymbol,
    coordinateMetric_partial A g i z hz,coordinateMetric_gram A g,
    ContinuousLinearEquiv.symm_apply_apply,one_div]
  congr 1
  apply Finset.sum_congr rfl
  intro l _
  simp only [nativeCoordinateGramDerivative_symmetric g i z hz l a,
    nativeCoordinateGramDerivative_symmetric g i z hz l b]

theorem nativeLC_original_basis (i : A.Chart) (z : A.Model) (hz : z ∈ A.domain i)
    (a b : Fin A.dimension) :
    P026LC.nativeLC A g i z (nativeCoordinateBasis a) (nativeCoordinateBasis b) =
      metricChristoffel g i z (nativeCoordinateBasis a) (nativeCoordinateBasis b) := by
  apply (P026LC.coordinates A).injective
  ext out
  rw [P026LC.nativeLC_apply,ContinuousLinearEquiv.apply_symm_apply,
    P026LC.modelCoordinates_basis,P026LC.modelCoordinates_basis,
    P026LC.coordinateLC_basis,coordinateChristoffel_original A g i z hz]
  rw [metricChristoffel_basis]
  simp [map_sum,map_smul,P026LC.modelCoordinates_basis,axisVector,Finset.sum_apply,Pi.single_apply]

/-- The retained I02 metric Christoffel coefficient and the P026 native LC
are the identical bilinear map on every original chart point. -/
theorem nativeLC_eq_original (i : A.Chart) (z : A.Model) (hz : z ∈ A.domain i) :
    P026LC.nativeLC A g i z = metricChristoffel g i z := by
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  let b := (nativeCoordinateBasis (A:=A)).toBasis
  have hleft (j : Fin A.dimension) :
      P026LC.nativeLC A g i z (b j) v = metricChristoffel g i z (b j) v := by
    rw [← b.sum_repr v]
    simp only [map_sum,map_smul]
    apply Finset.sum_congr rfl
    intro k _
    exact congrArg (fun t : A.Model => b.repr v k • t) (nativeLC_original_basis A g i z hz j k)
  rw [← b.sum_repr u]
  simp only [map_sum,map_smul,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply]
  apply Finset.sum_congr rfl
  intro j _
  exact congrArg (fun t : A.Model => b.repr u j • t) (hleft j)

section Original
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013
variable {Knot : Representative} {d : ImmersedDisk Knot} {n : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{v} d n omega) (hS : S.GeometryConditions)
local notation "RA" => originalNativeAtlas S
local notation "RF" => OriginalNativeColour S
local notation "RB" => originalNativeAdjoint S
local notation "RG" => originalNativeMetric S hS
local notation "RC" => originalUnifiedCoefficient S hS
local notation "Conn" => P053.DeckConnection.actualConnection RA RF RG RC

/-- Exact original reference coefficient, with no primitive covariance input. -/
theorem original_colour_arrow (a : (RA).Arrow) (z : (RA).Model)
    (hz : z ∈ (RA).arrowDomain a) (w : (RA).Model) (v : RF ((RA).sourceChart a)) :
    (RB).transition a z (RC ((RA).sourceChart a) z w v) =
      fderiv ℝ (fun y => ((RB).transition a y).toContinuousLinearMap) z w v +
        RC ((RA).targetChart a) ((RA).arrow a z) ((RA).derivative a z w) ((RB).transition a z v) :=
  (originalNativeConnection_primitiveColour S hS a z hz w v).symm

/-- The true finite deck action is an existing original arrow. Its fibre
transition is constant, so the derivative term is proved to vanish. -/
theorem original_colour_deck (i : (RA).Chart) (k : ZMod ((RA).order i)) (z : (RA).Model)
    (hz : z ∈ (RA).domain i) (w : (RA).Model) (v : RF i) :
    (RB).deck i k (RC i z w v) =
      RC i ((RA).deck i k z) ((RA).deckDerivative i k z w) ((RB).deck i k v) := by
  have h := original_colour_arrow S hS (originalNativeDeckArrow S i k) z hz w v
  simp only [originalNativeDeckArrow_source,originalNativeDeckArrow_target,
    originalNativeDeckArrow_apply,originalNativeDeckArrow_transition,
    originalNativeDeckArrow_derivative S i k z hz, fderiv_const_apply,zero_apply,zero_add] at h
  exact h

theorem original_tangent (i : (RA).Chart) (z : (RA).Model) (hz : z ∈ (RA).domain i) :
    (Conn).christoffel i z = (originalNativeConnection S hS).christoffel i z :=
  nativeLC_eq_original RA RG i z hz

#print axioms original_colour_arrow
#print axioms original_colour_deck
#print axioms original_tangent
end Original
#print axioms nativeLC_eq_original
end P053.RetainedConnection
