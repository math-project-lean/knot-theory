import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25MovingEnds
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
inductive PieceCost (p : Completion.Surface d.disk) (U : Set (Model 4)) : Model 4 → Model 4 → ℝ → Prop
| arc {z y l} (h : l∈nativePathCosts x d S p U z y) : PieceCost p U z y l
| join {z y t l k} (h : PieceCost p U z y l) (j : PieceCost p U y t k) : PieceCost p U z t (l+k)

theorem chordPiece (p : Completion.Surface d.disk) (U : Set (Model 4)) (z y : Model 4)
    (h : MapsTo (chord z y) (Icc 0 1) U) :
    PieceCost x d S p U z y (nativePathLength x d S p (chord z y)) :=
  .arc ⟨_,by unfold chord; fun_prop,(chord_ends z y).1,(chord_ends z y).2,h,rfl⟩
theorem transport_actual_arc_all_ends {a : axisPlane} {r : ℝ} (hS : S.GeometryConditions)
    (f : C(axisBox a r,Model 4)) (post : axisBoxPosting x d S p₁ p₂ f)
    {U V : Set (Model 4)} (ou : IsOpen U) (ov : IsOpen V) (fit : U ⊆ {y | boxFits a r y})
    (maps : MapsTo (boxTotal f) U V) {z y : Model 4} {l : ℝ}
    (arc : l∈nativePathCosts x d S p₁ U z y) (ε : ℝ) (hε : 0<ε) :
    ∃ L, PieceCost x d S p₂ V (boxTotal f z) (boxTotal f y) L ∧ L < l+ε := by
  obtain ⟨γ,hc,h0,h1,hγ,rfl⟩ := arc
  subst z; subst y
  let F := boxTotal f
  let D := fun w => shiftPath γ w
  have ez : D 0=γ := funext (fun t=>by simp [D,shiftPath])
  have e4 : 0<ε/4 := by positivity
  have hU0 := hγ (show (0:ℝ)∈Icc 0 1 by simp)
  have hU1 := hγ (show (1:ℝ)∈Icc 0 1 by simp)
  have cont (t : ℝ) (ht : γ t∈U) : ContinuousAt (fun w=> F (D w t)) 0 := by
    have cc : ContinuousAt F (D 0 t) := by rw [ez]; exact boxTotal_contAt f _ (fit ht)
    exact cc.comp (f:=fun w => D w t) (continuousAt_const.add normalInclusion.continuous.continuousAt)
  let W (w : E2) : C(ℝ, Model 4) := ⟨D w,hc.continuous.add continuous_const⟩
  have inU : ∀ᶠ w in 𝓝 (0:E2),MapsTo (D w) (Icc 0 1) U := compactPath_inside_open W (by
    change Continuous (fun p : E2 × ℝ=>γ p.2+normalInclusion p.1); fun_prop) 0 ou
    (show MapsTo (D 0) _ _ from ez ▸ hγ)
  have el : ∀ᶠ w in 𝓝 (0:E2), nativePathLength x d S p₁ (D w)<nativePathLength x d S p₁ γ+ε/4 :=
    (shift_cost_cont x d S hS p₁ γ hc).continuousAt.eventually (Iio_mem_nhds (by change nativePathLength x d S p₁ (D 0)<_; rw [ez]; linarith))
  let A (w:E2) := (F (γ 0),F (D w 0))
  let B (w:E2) := (F (D w 1),F (γ 1))
  have eA : A 0=(F (γ 0),F (γ 0)) := by simp only [A,ez]
  have eB : B 0=(F (γ 1),F (γ 1)) := by simp only [B,ez]
  have nA := nearby_chord x d S hS p₂ ov (F (γ 0)) (maps hU0) e4
  have nB := nearby_chord x d S hS p₂ ov (F (γ 1)) (maps hU1) e4
  rw [←eA] at nA; rw [←eB] at nB
  have cA : ContinuousAt A 0 := continuousAt_const.prodMk (cont 0 hU0)
  have cB : ContinuousAt B 0 := (cont 1 hU1).prodMk continuousAt_const
  have ev := inU.and (el.and ((cA.tendsto.eventually nA).and (cB.tendsto.eventually nB)))
  obtain ⟨O,sub,op,zero⟩ := mem_nhds_iff.mp ev
  obtain ⟨w,avoid,mem⟩ := (dense_shift_off γ hc).exists_mem_open op ⟨0,zero⟩
  obtain ⟨hwU,hwL,⟨hA,lA⟩,hB,lB⟩ := sub mem
  have cδ : ContDiff ℝ 1 (D w) := hc.add contDiff_const
  obtain ⟨η,cη,eq,len⟩ := mapPuncturedPath x d S p₁ p₂ hS f post (D w) cδ
    (fun t ht=>⟨fit (hwU ht),avoid t ht⟩)
  have mid : PieceCost x d S p₂ V (F (D w 0)) (F (D w 1)) (nativePathLength x d S p₂ η) := by
    refine .arc ⟨η,cη,eq 0 (by simp),eq 1 (by simp),?_,rfl⟩
    intro t ht; rw [eq t ht]; exact maps (hwU ht)
  refine ⟨_,((chordPiece x d S p₂ V _ _ hA).join mid).join (chordPiece x d S p₂ V _ _ hB),?_⟩
  rw [len]; linarith
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical.transport_actual_arc_all_ends
