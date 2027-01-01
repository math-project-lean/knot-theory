import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25SameTensorPathEmbedding
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry PositiveWeightSupply
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development ReferenceConnection SingularAnalysis.NormalCone
open GG17 GG20 GG22 GG24 GG01 GG13CoverNative
universe u


open GG13 GG14
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega)
  (p₁ p₂ : Completion.Surface d.disk)
local notation "N" => normalUniformizingCoordinates n
set_option quotPrecheck false
local notation "C₁" => (S.atlas.charts p₁).chart
local notation "C₂" => (S.atlas.charts p₂).chart
local notation "F₁" => uniformizingMap S.completion n C₁
local notation "F₂" => uniformizingMap S.completion n C₂

open KnotHolonomy.ContractRevision20261109.SourceNativeProductAngleCover
open KnotHolonomy.ContractRevision20261020 NativeOriginalConeCoverMetric NativeNormalCoverMetricRegularity
local notation "m(" p ")" => actualCoverMetricTensor n (S.metricData.surfaceMetrics p) (S.metricData.normalConnections p)
open MeasureTheory
open GC03 GC04 GC05 GC06
variable (p : Completion.Surface d.disk) (e : Coord 4 ≃L[ℝ] Model 4)
local notation "g" => fun y => tensorMatrix (originalTensor x d S p e y)
theorem physical_minimizer_native (U : Set (Model 4)) (z y : Coord 4) (X : ℝ → Coord 4)
    (reg : ∀ t∈Icc (0:ℝ) 1, ContDiffAt ℝ 1 X t) (a : X 0=z) (b : X 1=y)
    (mem : MapsTo X (Icc 0 1) (e ⁻¹' U)) :
    PieceCost x d S p U (e z) (e y) (pathLength g X 0 1) := by
  obtain ⟨η,sm,eq⟩ := extendC1OnCompactInterval (e ∘ X) (fun t ht => e.contDiff.contDiffAt.comp t (reg t ht))
  apply PieceCost.arc
  exact ⟨η,sm,((eq 0 (by constructor <;> norm_num)).eq_of_nhds).trans (congrArg e a),
    ((eq 1 (by constructor <;> norm_num)).eq_of_nhds).trans (congrArg e b),
    fun t ht => (eq t ht).eq_of_nhds.symm ▸ mem ht,original_unit_length x d S p e η X eq
      (fun t ht => (reg t ht).differentiableAt (by simp))⟩
theorem localDistance_same_path_minimum (U : Set (Model 4)) (z y : Coord 4) (v : ℝ)
    (hn : PieceCost x d S p U (e z) (e y) v) (least : IsLeast {l | PiecewiseLength g (e ⁻¹' U) z y l} v) :
    nativePieceDistance x d S p U (e z) (e y) = ENNReal.ofReal (intrinsicBoxDistance g (e ⁻¹' U) z y) := by
  have gl : IsGLB {l | PiecewiseLength g (e ⁻¹' U) z y l} v := least.isGLB
  rw [intrinsicBoxDistance,gl.csInf_eq ⟨v,least.1⟩]
  unfold nativePieceDistance
  apply le_antisymm
  · apply sSup_le; rintro l ⟨k,h,rfl⟩; exact ENNReal.ofReal_le_ofReal (h hn)
  · apply le_sSup; refine ⟨v,?_,rfl⟩; intro l hl
    apply least.2
    simpa only [Set.mem_setOf_eq,e.symm_apply_apply] using original_piece_to_box x d S p e U hl
#print axioms physical_minimizer_native
#print axioms localDistance_same_path_minimum
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
