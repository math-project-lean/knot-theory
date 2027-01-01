import KnotHolonomy.ContractRevision20261114.SourceCapInteriorPositiveDeckHomeomorphism074
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
SOURCE-FIRST / UNBUILT. Child Lean/import/probe/compiler0.

C-infinity of the literal positive generator on the SAME filled cap,
then on its SAME literal Euclidean-model interior. Off axis the WHOLE
coordinate germ is identity, proved on the actual intersection of two
chart sources using continuity and original projection readbacks. At an
axis point the original full-chart positive rotation equation supplies
the WHOLE germ, including normal zero. No point-coordinate-only inference,
complement-deck retag, wanted smoothness premise or new SOURCE hypothesis.

The norm-one native rotation preserves the ACTUAL full normal disk. Its
smoothness is derived from the original nativeSurfaceRotation_smoothOn,
whose proof is the real-CLM normal coordinate, complex multiplication and
real-CLM inverse coordinate composition. No branched-projection derivative
at the axis is used. This does not yet bundle a diffeomorphism/finite group
action, glue an exterior operator or change the original physical data.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology Manifold
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261114.ActualFilledCapPositiveDeckSmooth075
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Geometry
open KnotHolonomy.FullContracts20261013.FloerObjects
open SurfaceLocalGeometry
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapContractibleCharts SourceActualCapLocalNativeTube
open SourceActualCapCyclicCover SourceActualCapPositiveDeck SourceFiniteFourier
open SourceCapBranchedCarrier SourceCapFilledChartedSpace SourceCapFullDiskTransition
open SourceActualCapNativeCoverTransition
open SourceCapFullDiskSmoothTransition SourceCapHalfspaceModel SourceCapNativeTubeDiffeomorph
open SourceCapFullModelDiffeomorph SourceCapSmoothChartReadback SourceCapCoverChartReadback
open SourceCapFilledSmoothManifold SourceActualCapInteriorModel
open KnotHolonomy.ContractRevision20261114.SourceCapFilledPositiveDeckHomeomorphism074
open KnotHolonomy.ContractRevision20261114.SourceCapInteriorPositiveDeckHomeomorphism074

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

private theorem positiveDeck_projection (n : ℕ) (z : CapFilledCarrier x d n) :
    capBranchedProjection x d n (capFilledPositiveDeck x d n z) =
      capBranchedProjection x d n z := by
  cases z with
  | inl e =>
    exact congrArg (fun q : SourceCapComplement x d => q.val)
      (capPositiveDeck_projection x d n e)
  | inr p => rfl

private theorem positiveDeck_contMDiffAt_cover (n : ℕ) (hn : 0 < n)
    (e : CapCyclicComplementCover x d n) :
    letI := capFilledChartedSpace x d n hn
    ContMDiffAt (𝓡∂ 4) (𝓡∂ 4) ∞ (capFilledPositiveDeck x d n)
      (capCoverInclusion x d n e) := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  let P := capFilledPositiveDeck x d n
  let q := capCoverInclusion x d n e
  let e' := capPositiveDeck x d n e
  let c := capFilledCoverChart x d n e
  let c' := capFilledCoverChart x d n e'
  have hq : q ∈ c.source := capFilledCoverChart_mem_source x d n e
  have hPq : P q ∈ c'.source := capFilledCoverChart_mem_source x d n e'
  have hbase : capCoverBaseChart x d n e' = capCoverBaseChart x d n e := by
    unfold capCoverBaseChart
    have hp : capCoverBallProjection x d n e' = capCoverBallProjection x d n e :=
      congrArg (fun q : SourceCapComplement x d => q.val)
        (capPositiveDeck_projection x d n e)
    rw [hp]
  have hcoords (y : CapFilledCarrier x d n) (hy : y ∈ c.source)
      (hPy : P y ∈ c'.source) : c' (P y) = c y := by
    rw [capFilledCoverChart_projection_value x d n e' (P y) hPy,
      capFilledCoverChart_projection_value x d n e y hy, hbase,
      positiveDeck_projection x d n y]
  have hPsource : ∀ᶠ y in 𝓝 q, P y ∈ c'.source :=
    (capFilledPositiveDeck_continuous x d n hn).continuousAt
      (c'.open_source.mem_nhds hPq)
  have hgerm : P =ᶠ[𝓝 q] (fun y => c'.symm (c y)) := by
    filter_upwards [c.open_source.mem_nhds hq,hPsource] with y hy hPy
    exact (c'.left_inv hPy).symm.trans (congrArg c'.symm (hcoords y hy hPy))
  have ht : c q ∈ c'.target := by
    rw [←hcoords q hq hPq]
    exact c'.map_source hPq
  have hc : ContMDiffAt (𝓡∂ 4) (𝓡∂ 4) ∞ c q :=
    (contMDiffOn_chart (I := 𝓡∂ 4) (x := q)).contMDiffAt
      (c.open_source.mem_nhds hq)
  have hc' : ContMDiffAt (𝓡∂ 4) (𝓡∂ 4) ∞ c'.symm (c q) :=
    (contMDiffOn_chart_symm (I := 𝓡∂ 4) (x := P q)).contMDiffAt
      (c'.open_target.mem_nhds ht)
  exact (hc'.comp q hc).congr_of_eventuallyEq hgerm

private def fullPositiveRotation (n : ℕ) (p : CapSurface x)
    (a : CapFullChartDomain x d p) : CapFullChartDomain x d p :=
  (a.1, nativeFullDiskPositiveDeck n (capLocalNativeRadius x d) a.2)

/-- A genuine real CLM on the fixed 2+2 model; no cap-subtype smoothness
instance is normalized in this declaration. -/
private def positiveNativeProductLinear (n : ℕ) : (E2 × E2) →L[ℝ] (E2 × E2) :=
  LinearMap.toContinuousLinearMap {
    toFun a := (a.1, nativeNormalRotation (deckRoot n) a.2)
    map_add' a b := Prod.ext rfl ((nativeNormalRotation (deckRoot n)).map_add a.2 b.2)
    map_smul' r a := Prod.ext rfl ((nativeNormalRotation (deckRoot n)).map_smul r a.2) }

private def positiveFullModelLinear (n : ℕ) : E4 →L[ℝ] E4 :=
  nativeCapModelCoordinates.toContinuousLinearMap.comp
    ((positiveNativeProductLinear n).comp nativeCapModelCoordinates.symm.toContinuousLinearMap)

private theorem positiveFullModelLinear_coordinates (n : ℕ) (a : E2 × E2) :
    positiveFullModelLinear n (nativeCapModelCoordinates a) =
      nativeCapModelCoordinates (a.1, nativeNormalRotation (deckRoot n) a.2) := by
  change nativeCapModelCoordinates
      (positiveNativeProductLinear n
        (nativeCapModelCoordinates.symm (nativeCapModelCoordinates a))) = _
  rw [nativeCapModelCoordinates.symm_apply_apply]
  rfl

private theorem positiveFullModelLinear_first (n : ℕ) (w : E4) :
    positiveFullModelLinear n w 0 = w 0 := by
  change nativeCapModelCoordinates
    (positiveNativeProductLinear n (nativeCapModelCoordinates.symm w)) 0 = w 0
  rw [nativeCapModelCoordinates_first]
  change (nativeCapModelCoordinates.symm w).1 0 = w 0
  have h := congrArg (fun v : E4 => v 0) (nativeCapModelCoordinates.apply_symm_apply w)
  simpa only [nativeCapModelCoordinates_first] using h

private def positiveHalfspaceRotation (n : ℕ) (w : EuclideanHalfSpace 4) :
    EuclideanHalfSpace 4 :=
  ⟨positiveFullModelLinear n w.val, by
    rw [positiveFullModelLinear_first]
    exact w.property⟩

/-- Only a CLM on E4 and the original halfspace model occur here. The
WorkingDisk-dependent RAW/smooth product domain is deliberately absent. -/
private theorem positiveHalfspaceRotation_smooth (n : ℕ) :
    ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ (positiveHalfspaceRotation n) := by
  apply smooth_model_of_coordinates (𝓡∂ 4) (𝓡∂ 4)
  exact (positiveFullModelLinear n).contDiff.contMDiff.comp (𝓡∂ 4).contMDiff

private theorem fullModel_positiveRotation (n : ℕ) (p : CapSurface x)
    (a : CapFullChartDomain x d p) :
    capFullModelEmbedding x d p (fullPositiveRotation x d n p a) =
      positiveHalfspaceRotation n (capFullModelEmbedding x d p a) := by
  apply Subtype.ext
  change nativeCapModelCoordinates
      ((capContractibleModelMap x d p a.1).val, nativeNormalRotation (deckRoot n) a.2.val) =
    positiveFullModelLinear n
      (nativeCapModelCoordinates ((capContractibleModelMap x d p a.1).val,a.2.val))
  exact (positiveFullModelLinear_coordinates n
    ((capContractibleModelMap x d p a.1).val,a.2.val)).symm

private theorem positiveDeck_contMDiffAt_axis (n : ℕ) (hn : 0 < n)
    (p : CapSurface x) :
    letI := capFilledChartedSpace x d n hn
    ContMDiffAt (𝓡∂ 4) (𝓡∂ 4) ∞ (capFilledPositiveDeck x d n)
      (capBranchInclusion x d n p) := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  let P := capFilledPositiveDeck x d n
  let q := capBranchInclusion x d n p
  let c := capFilledAxisChart x d n hn p
  let R := fullPositiveRotation x d n p
  let L := positiveHalfspaceRotation n
  have hPchart (a : CapFullChartDomain x d p) :
      P (capFullChartMap x d n p a) = capFullChartMap x d n p (R a) := by
    rcases a with ⟨u,v⟩
    exact capFilledPositiveDeck_chart x d n hn p u v
  have hq : q ∈ c.source := capFilledAxisChart_mem_source x d n hn p
  have hFsource (a : CapFullChartDomain x d p) :
      capFullChartMap x d n p a ∈ c.source := by
    rw [capFilledAxisChart_source]
    exact mem_range_self a
  have hPsource (y : CapFilledCarrier x d n) (hy : y ∈ c.source) : P y ∈ c.source := by
    rw [capFilledAxisChart_source] at hy
    obtain ⟨a,rfl⟩ := hy
    rw [hPchart a]
    exact hFsource (R a)
  have hcoords (y : CapFilledCarrier x d n) (hy : y ∈ c.source) : c (P y) = L (c y) := by
    rw [capFilledAxisChart_source] at hy
    obtain ⟨a,rfl⟩ := hy
    calc
      c (P (capFullChartMap x d n p a)) = c (capFullChartMap x d n p (R a)) :=
        congrArg c (hPchart a)
      _ = capFullModelEmbedding x d p (R a) := capFilledAxisChart_actual x d n hn p (R a)
      _ = L (capFullModelEmbedding x d p a) := fullModel_positiveRotation x d n p a
      _ = L (c (capFullChartMap x d n p a)) :=
        congrArg L (capFilledAxisChart_actual x d n hn p a).symm
  have hgerm : P =ᶠ[𝓝 q] (fun y => c.symm (L (c y))) := by
    filter_upwards [c.open_source.mem_nhds hq] with y hy
    exact (c.left_inv (hPsource y hy)).symm.trans (congrArg c.symm (hcoords y hy))
  have ht : L (c q) ∈ c.target := by
    rw [←hcoords q hq]
    exact c.map_source (hPsource q hq)
  have hc : ContMDiffAt (𝓡∂ 4) (𝓡∂ 4) ∞ c q :=
    (contMDiffOn_chart (I := 𝓡∂ 4) (x := q)).contMDiffAt
      (c.open_source.mem_nhds hq)
  have hL : ContMDiffAt (𝓡∂ 4) (𝓡∂ 4) ∞ L (c q) :=
    positiveHalfspaceRotation_smooth n (c q)
  have hcinv : ContMDiffAt (𝓡∂ 4) (𝓡∂ 4) ∞ c.symm (L (c q)) :=
    (contMDiffOn_chart_symm (I := 𝓡∂ 4) (x := q)).contMDiffAt
      (c.open_target.mem_nhds ht)
  have h1 : ContMDiffAt (𝓡∂ 4) (𝓡∂ 4) ∞ (fun y => L (c y)) q := hL.comp q hc
  have h2 : ContMDiffAt (𝓡∂ 4) (𝓡∂ 4) ∞ (fun y => c.symm (L (c y))) q :=
    hcinv.comp q h1
  exact h2.congr_of_eventuallyEq hgerm

/-- Genuine C-infinity of the SAME literal filled-cap positive generator.
The entire cap, including its boundary and axis, is covered by the two
actual chart-germ proofs, not by a complement-only action. -/
theorem capFilledPositiveDeck_contMDiff (n : ℕ) (hn : 0 < n) :
    letI := capFilledChartedSpace x d n hn
    ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ (capFilledPositiveDeck x d n) := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  intro z
  cases z with
  | inl e => exact positiveDeck_contMDiffAt_cover x d n hn e
  | inr p => exact positiveDeck_contMDiffAt_axis x d n hn p

/-- Restriction to the SAME literal interior is C-infinity in the actual
original Euclidean smooth model. The already-proved interior invariance
supplies membership; the original identity model-change supplies smoothness. -/
theorem capInteriorPositiveDeck_contMDiff (n : ℕ) (hn : 0 < n) :
    letI := capInteriorEuclideanChartedSpace x d n hn
    ContMDiff 𝓘(ℝ,E4) 𝓘(ℝ,E4) ∞ (capInteriorPositiveDeckHomeomorph x d n hn) := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  have hhalf : ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞
      (capInteriorPositiveDeckHomeomorph x d n hn) := by
    apply (ContMDiff.subtypeVal_comp_iff (capInteriorOpen x d n hn) _).mp
    exact (capFilledPositiveDeck_contMDiff x d n hn).comp contMDiff_subtype_val
  letI := capInteriorEuclideanChartedSpace x d n hn
  letI := capInteriorEuclideanIsManifold x d n hn
  let D := capInteriorModelDiffeomorph x d n hn
  exact D.symm.contMDiff.comp (hhalf.comp D.contMDiff)

end KnotHolonomy.ContractRevision20261114.ActualFilledCapPositiveDeckSmooth075
