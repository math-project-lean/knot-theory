import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25NativeMinimumBothOrders
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC05
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261020 NativeNormalCoverMetricRegularity
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone
open GC03 GC04
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (p : Completion.Surface d.disk)

private theorem twoDistanceTensor_smooth (hS : S.GeometryConditions) (e : Coord 4 ≃L[ℝ] Model 4) :
    ContDiff ℝ ∞ (originalTensor x d S p e) := by
  have H := (actualCoverMetricTensor_contDiff n (S.metricData.surfaceMetrics p)
    (S.metricData.normalConnections p) (hS.metric.2.1.2.1 p)).comp e.contDiff
  let L := e.toContinuousLinearMap
  have c : ContDiff ℝ ∞ (fun _ : Coord 4 => L) := contDiff_const
  have cc : ContDiff ℝ ∞ (fun _ : Coord 4 =>
    (L.precomp ℝ : (Model 4 →L[ℝ] ℝ) →L[ℝ] (Coord 4 →L[ℝ] ℝ))) := contDiff_const
  exact cc.clm_comp (H.clm_comp c)

private theorem twoDistanceTensor_pos (e : Coord 4 ≃L[ℝ] Model 4) (z : Coord 4) :
    (tensorMatrix (originalTensor x d S p e z)).PosDef := by
  apply tensorMatrix_posDef
  · intro a b
    exact actualCoverMetricTensor_symmetric n _ _ (e z) (e a) (e b)
  · intro a ha
    exact actualCoverMetricTensor_positive n _ _ (e z) (e a) (fun h => ha (e.injective (h.trans e.map_zero.symm)))

open GC06
theorem same_original_distance_and_square (hS : S.GeometryConditions) (e : Coord 4 ≃L[ℝ] Model 4)
    (U : Set (Model 4)) (oU : IsOpen U) (K : Set (Coord 4)) (kK : IsCompact K) (inside : K ⊆ e ⁻¹' U) :
    ∃ δ > 0, ContDiffOn ℝ ∞ (fun z : Phase 4 =>
      (intrinsicBoxDistance (fun y => tensorMatrix (originalTensor x d S p e y)) (e ⁻¹' U) z.1 z.2)^2)
      {z | z.1 ∈ K ∧ dist z.2 z.1 < δ} ∧
      ∀ z ∈ K, ∀ y, dist y z < δ →
        Geometry.GG25Canonical.nativePieceDistance x d S p U (e z) (e y) =
          ENNReal.ofReal (intrinsicBoxDistance (fun a => tensorMatrix (originalTensor x d S p e a)) (e ⁻¹' U) z y) := by
  let O := e ⁻¹' U
  have ho : IsOpen O := oU.preimage e.continuous
  let g := fun z => tensorMatrix (originalTensor x d S p e z)
  have hs := tensorMatrix_contDiffOn _ O (twoDistanceTensor_smooth x d S p hS e).contDiffOn
  have hp := fun (z : Coord 4) (_ : z∈O) => twoDistanceTensor_pos x d S p e z
  let D := buildGC03 g K O O kK inside ho Subset.rfl ho hs hp
  let sm := fun q (hq : q∈O) i j => ((hs i j) q hq).contDiffAt (ho.mem_nhds hq)
  let nd := fun q (hq : q∈O) => (hp q hq).det_pos.ne'
  let A := buildGC04 D inside ho Subset.rfl sm nd
  let B := buildGC05 D A kK inside ho Subset.rfl sm nd
  obtain ⟨δ,hδ,smooth,entries⟩ := (buildGC06 D A B kK inside ho Subset.rfl ho hs hp).distance_smooth_minimum
  refine ⟨δ,hδ,smooth,?_⟩
  intro z hz y hy
  obtain ⟨tgt,least,sq,len⟩ := entries z hz y hy
  let X := fun t => (normalPath B (z,y) t).1
  obtain ⟨zero,one,laws⟩ := normalPath_laws A B (z,y) tgt
  have sm (t) (ht : t ∈ Icc (0:ℝ) 1) : ContDiffAt ℝ 1 X t := by
    have H := (laws t ht).2.2
    exact ((H.comp t (contDiffAt_const.prodMk contDiffAt_id)).fst).of_le (by simp)
  have ncost := Geometry.GG25Canonical.physical_minimizer_native x d S p e U z y X sm
    (congrArg Prod.fst zero) one (fun t ht => (laws t ht).1)
  have leq : intrinsicBoxDistance g O z y = rho B z y :=
    least.isGLB.csInf_eq ⟨_,least.1⟩
  rw [show pathLength g X 0 1 = rho B z y from len.trans leq] at ncost
  exact Geometry.GG25Canonical.localDistance_same_path_minimum x d S p e U z y _ ncost least
#print axioms same_original_distance_and_square
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC05
