import KnotHolonomy.ContractRevision20261025.NativeCanonicalEndLocalInverse
import KnotHolonomy.Dots.Development.SphereIntegration.TubeArclengthSourceChart

/-!
Actual Model4 adapted charts on the original positive ends of the GIVEN
completion. The coordinates are ordered as longitude, time, normal0, normal1.
The longitude chart is the already proved actual arclength chart; the time
chart is the genuine chart of the original PositiveTime open subtype.

The source is restricted to the proved original uniform tube. The actual
endTube local inverse is composed with these actual source coordinates, so
the zero normal coordinate identifies precisely the original completed
surface. The same original normalProjection, baseCoordinates and normalRadius
are compared with the unchanged normal coordinate and its Euclidean norm.

No orientation, metric/frame agreement, normal connection, curvature decay,
integrability or desired output chart is supplied as an additional input.
Those remain separate obligations of the original joint construction.
This fresh module and its fresh local-inverse dependency are unqualified.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology Manifold
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261025.NativeCanonicalEndChart
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDGeometry ASDNormalConventions
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.ContractRevision20261025.NativeCanonicalEndTube
open KnotHolonomy.ContractRevision20261025.NativeCanonicalEndLocalInverse

variable {K : Representative} {d : ImmersedDisk K}

/-- Only the coordinate order is changed; no equality of product and Hilbert
norms is asserted by this continuous linear equivalence. -/
def endCoordinateOrder : Model 4 ≃L[ℝ] ((ℝ × Model 2) × ℝ) :=
  (show Model 4 ≃ₗ[ℝ] ((ℝ × Model 2) × ℝ) from
    { toFun := fun z => ((z 0, WithLp.toLp 2 ![z 2,z 3]),z 1)
      invFun := fun q => WithLp.toLp 2 ![q.1.1,q.2,q.1.2 0,q.1.2 1]
      left_inv := by
        intro z
        apply PiLp.ext
        intro i
        fin_cases i <;> rfl
      right_inv := by
        intro q
        apply Prod.ext
        · apply Prod.ext
          · rfl
          · apply PiLp.ext
            intro i
            fin_cases i <;> rfl
        · rfl
      map_add' := by
        intro z w
        apply Prod.ext
        · apply Prod.ext
          · rfl
          · apply PiLp.ext
            intro i
            fin_cases i <;> rfl
        · rfl
      map_smul' := by
        intro a z
        apply Prod.ext
        · apply Prod.ext
          · rfl
          · apply PiLp.ext
            intro i
            fin_cases i <;> rfl
        · rfl }).toContinuousLinearEquiv

def endNormalCoordinates (z : Model 4) : Model 2 := WithLp.toLp 2 ![z 2,z 3]
def endBaseCoordinates (z : Model 4) : Model 2 := WithLp.toLp 2 ![z 0,z 1]

theorem original_normalProjection_eq (z : Model 4) :
    normalProjection z = endNormalCoordinates z := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [normalProjection,endNormalCoordinates,innerSL_apply_apply,
    EuclideanSpace.basisFun_apply,EuclideanSpace.inner_single_left]

theorem original_baseCoordinates_eq (z : Model 4) :
    baseCoordinates z = endBaseCoordinates z := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [baseCoordinates,endBaseCoordinates,EuclideanSpace.basisFun_apply]

theorem endNormalCoordinates_zero_iff (z : Model 4) :
    endNormalCoordinates z = 0 ↔ z 2 = 0 ∧ z 3 = 0 := by
  constructor
  · intro h
    exact ⟨congrArg (fun v : Model 2 => v 0) h,
      congrArg (fun v : Model 2 => v 1) h⟩
  · rintro ⟨h2,h3⟩
    apply PiLp.ext
    intro i
    fin_cases i
    · exact h2
    · exact h3

/-- The original geodesic normal radius is the norm of the unchanged normal
plane coordinate, with no complex power or cone-degree factor. -/
theorem original_normalRadius_eq_norm (z : Model 4) :
    normalRadius z = ‖endNormalCoordinates z‖ := by
  have hs := EuclideanSpace.real_norm_sq_eq (endNormalCoordinates z)
  simp only [Fin.sum_univ_two] at hs
  change ‖endNormalCoordinates z‖ ^ 2 = (z 2)^2 + (z 3)^2 at hs
  rw [normalRadius,← hs,Real.sqrt_sq (norm_nonneg _)]

/-- The original arclength/normal source chart times the actual positive-time
chart. Neither chart target is replaced by all of its model space. -/
def endSourceChart (L : Representative) (c : Circle) (t : Completion.PositiveTime) :
    OpenPartialHomeomorph EndTubeSource ((ℝ × Model 2) × ℝ) :=
  (tubeArclengthSourceChart L c).prod (chartAt ℝ t)

theorem endSourceChart_contMDiffOn (L : Representative) (c : Circle)
    (t : Completion.PositiveTime) :
    ContMDiffOn endTubeModel 𝓘(ℝ, (ℝ × Model 2) × ℝ) ∞
      (endSourceChart L c t) (endSourceChart L c t).source := by
  intro q hq
  have h0 := tubeArclengthSourceChart_contMDiffAt L c hq.1
  have ht : ContMDiffOn 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ∞
      (chartAt ℝ t) (chartAt ℝ t).source := contMDiffOn_chart
  have h1 := ht.contMDiffAt ((chartAt ℝ t).open_source.mem_nhds hq.2)
  exact ((h0.comp q contMDiffAt_fst).prodMk_space
    (h1.comp q contMDiffAt_snd)).contMDiffWithinAt

theorem endSourceChart_symm_contMDiffOn (L : Representative) (c : Circle)
    (t : Completion.PositiveTime) :
    ContMDiffOn 𝓘(ℝ, (ℝ × Model 2) × ℝ) endTubeModel ∞
      (endSourceChart L c t).symm (endSourceChart L c t).target := by
  intro z hz
  have h0 := tubeArclengthSourceParam_contMDiff L c z.1
  have ht : ContMDiffOn 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ∞
      (chartAt ℝ t).symm (chartAt ℝ t).target := contMDiffOn_chart_symm
  have h1 := ht.contMDiffAt ((chartAt ℝ t).open_target.mem_nhds hz.2)
  have hfst : ContMDiffAt 𝓘(ℝ, (ℝ × Model 2) × ℝ)
      𝓘(ℝ, ℝ × Model 2) ∞ (fun w : (ℝ × Model 2) × ℝ => w.1) z :=
    (ContinuousLinearMap.fst ℝ (ℝ × Model 2) ℝ).contDiff.contMDiff.contMDiffAt
  have hsnd : ContMDiffAt 𝓘(ℝ, (ℝ × Model 2) × ℝ)
      𝓘(ℝ, ℝ) ∞ (fun w : (ℝ × Model 2) × ℝ => w.2) z :=
    (ContinuousLinearMap.snd ℝ (ℝ × Model 2) ℝ).contDiff.contMDiff.contMDiffAt
  have hinv : ((endSourceChart L c t).symm : ((ℝ × Model 2) × ℝ) → EndTubeSource) =
      (fun w => (tubeArclengthSourceParam L c w.1, (chartAt ℝ t).symm w.2)) := by
    funext w
    change ((tubeArclengthSourceChart L c).symm w.1, (chartAt ℝ t).symm w.2) = _
    rw [tubeArclengthSourceChart_symm_apply]
  rw [hinv]
  simpa only [endTubeModel,sourceModel_eq,← modelWithCornersSelf_prod,Function.comp_def] using
    ((h0.comp z hfst).prodMk
      (h1.comp z hsnd)).contMDiffWithinAt

theorem endSourceChart_self_mem (L : Representative) (c : Circle)
    (t : Completion.PositiveTime) : ((c,0),t) ∈ (endSourceChart L c t).source := by
  change (c,0) ∈ (tubeArclengthSourceChart L c).source ∧ t ∈ (chartAt ℝ t).source
  refine ⟨?_,mem_chart_source ℝ t⟩
  rw [tubeArclengthSourceChart_source]
  exact tubeLongitudeArc_self c

/-- Bundle the actual source chart with the smoothness just proved. -/
def endSourcePartial (L : Representative) (c : Circle) (t : Completion.PositiveTime) :
    PartialDiffeomorph endTubeModel 𝓘(ℝ, (ℝ × Model 2) × ℝ)
      EndTubeSource ((ℝ × Model 2) × ℝ) ∞ where
  toPartialEquiv := (endSourceChart L c t).toPartialEquiv
  open_source := (endSourceChart L c t).open_source
  open_target := (endSourceChart L c t).open_target
  contMDiffOn_toFun := endSourceChart_contMDiffOn L c t
  contMDiffOn_invFun := endSourceChart_symm_contMDiffOn L c t

def endCoordinatePartial : PartialDiffeomorph 𝓘(ℝ,Model 4)
    𝓘(ℝ, (ℝ × Model 2) × ℝ) (Model 4) ((ℝ × Model 2) × ℝ) ∞ where
  toPartialEquiv := endCoordinateOrder.toHomeomorph.toOpenPartialHomeomorph.toPartialEquiv
  open_source := isOpen_univ
  open_target := isOpen_univ
  contMDiffOn_toFun := endCoordinateOrder.contDiff.contMDiff.contMDiffOn
  contMDiffOn_invFun := endCoordinateOrder.symm.contDiff.contMDiff.contMDiffOn

/-- Ordered Model4 coordinates mapped to the SAME actual tube source. -/
def model4EndSourcePartial (L : Representative) (c : Circle) (t : Completion.PositiveTime) :
    PartialDiffeomorph 𝓘(ℝ,Model 4) endTubeModel (Model 4) EndTubeSource ∞ :=
  endCoordinatePartial.trans (endSourcePartial L c t).symm

theorem model4EndSourcePartial_apply (L : Representative) (c : Circle)
    (t : Completion.PositiveTime) (z : Model 4) :
    model4EndSourcePartial L c t z =
      (((tubeArclengthChart L c).symm (z 0),endNormalCoordinates z),
        (chartAt ℝ t).symm (z 1)) := rfl

theorem model4EndSourcePartial_normal (L : Representative) (c : Circle)
    (t : Completion.PositiveTime) (z : Model 4) :
    (model4EndSourcePartial L c t z).1.2 = endNormalCoordinates z := rfl

/-- A Model4 point of the genuine inverse source chart over the actual axis. -/
def endAxisCoordinate (L : Representative) (c : Circle) (t : Completion.PositiveTime) :
    Model 4 := endCoordinateOrder.symm (endSourceChart L c t ((c,0),t))

theorem endAxisCoordinate_mem (L : Representative) (c : Circle)
    (t : Completion.PositiveTime) :
    endAxisCoordinate L c t ∈ (model4EndSourcePartial L c t).source := by
  change endAxisCoordinate L c t ∈ (Set.univ : Set (Model 4)) ∧
    endCoordinateOrder (endAxisCoordinate L c t) ∈ (endSourceChart L c t).target
  refine ⟨mem_univ _,?_⟩
  rw [endAxisCoordinate,ContinuousLinearEquiv.apply_symm_apply]
  exact (endSourceChart L c t).map_source (endSourceChart_self_mem L c t)

theorem endAxisCoordinate_apply (L : Representative) (c : Circle)
    (t : Completion.PositiveTime) :
    model4EndSourcePartial L c t (endAxisCoordinate L c t) = ((c,0),t) := by
  change (endSourceChart L c t).symm
    (endCoordinateOrder (endCoordinateOrder.symm (endSourceChart L c t ((c,0),t)))) = _
  rw [ContinuousLinearEquiv.apply_symm_apply]
  exact (endSourceChart L c t).left_inv (endSourceChart_self_mem L c t)

theorem endAxisCoordinate_normal (L : Representative) (c : Circle)
    (t : Completion.PositiveTime) : endNormalCoordinates (endAxisCoordinate L c t) = 0 := by
  have h := congrArg (fun q : EndTubeSource => q.1.2) (endAxisCoordinate_apply L c t)
  exact h

/-- The whole-map version of the proved original tube surface-preimage fact. -/
theorem endTube_surface_iff (G : Completion.Geometry d) (side : Bool) (q : EndTubeSource)
    (hq : q.1 ∈ tubeDomainOpen (endKnot (K := K) side)) :
    endTube d side q ∈ range (Completion.surfaceMap d) ↔ q.1.2 = 0 :=
  restrictedEndTube_surface_iff G side (⟨q.1,hq⟩,q.2)

/-- An actual original adapted chart at every positive-end surface point.
Its source is contained in the actual arclength/time chart targets and the
proved uniform tube; its forward map is literally the original end tube in
the ordered coordinates. No chart or geometric comparison is assumed. -/
theorem exists_actual_end_adapted_normal_chart (G : Completion.Geometry d)
    (side : Bool) (c : Circle) (t : Completion.PositiveTime) :
    ∃ C : AdaptedNormalChart G,
      Completion.surfaceMap d (openSurfaceEnd d side (c,t)) ∈ C.chart.target ∧
      (∀ z ∈ C.chart.source,
        z 0 ∈ (tubeArclengthChart (endKnot (K := K) side) c).target ∧
        z 1 ∈ (chartAt ℝ t).target ∧
        normalRadius z < tubeRadius (endKnot (K := K) side)) ∧
      (∀ z ∈ C.chart.source,
        C.chart z = endTube d side
          (model4EndSourcePartial (endKnot (K := K) side) c t z)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  let L := endKnot (K := K) side
  let q : EndTubeSource := ((c,0),t)
  have hq : q.1 ∈ tubeDomainOpen L := by
    change ‖(0 : Model 2)‖ < tubeRadius L
    simpa only [norm_zero] using tubeRadius_pos L
  obtain ⟨Φ,hΦ,hΦeq⟩ := endTube_isLocalDiffeomorphAt G side q hq
  let P := model4EndSourcePartial L c t
  let Ψ := P.trans Φ
  let e : OpenPartialHomeomorph (Model 4) (Completion.Ambient d) :=
    { toPartialEquiv := Ψ.toPartialEquiv
      open_source := Ψ.open_source
      open_target := Ψ.open_target
      continuousOn_toFun := Ψ.contMDiffOn_toFun.continuousOn
      continuousOn_invFun := Ψ.contMDiffOn_invFun.continuousOn }
  let D : Set (Model 4) := {z | ‖normalProjection z‖ < tubeRadius L}
  have hD : IsOpen D := isOpen_lt normalProjection.continuous.norm continuous_const
  let e' := e.restrOpen D hD
  have heq (z : Model 4) (hz : z ∈ e'.source) : e' z = endTube d side (P z) :=
    (hΦeq hz.1.2).symm
  have htube (z : Model 4) (hz : z ∈ e'.source) : (P z).1 ∈ tubeDomainOpen L := by
    change ‖(P z).1.2‖ < tubeRadius L
    rw [model4EndSourcePartial_normal,← original_normalProjection_eq]
    exact hz.2
  let C : AdaptedNormalChart G :=
    { chart := e'
      smooth := Ψ.contMDiffOn_toFun.mono (fun _ hz => hz.1)
      smooth_inverse := Ψ.contMDiffOn_invFun.mono (fun _ hz => hz.1)
      surface_iff := by
        intro z hz
        rw [heq z hz,endTube_surface_iff G side (P z) (htube z hz),
          model4EndSourcePartial_normal,endNormalCoordinates_zero_iff] }
  refine ⟨C,?_,?_,?_⟩
  · let z := endAxisCoordinate L c t
    have hzP : z ∈ P.source := endAxisCoordinate_mem L c t
    have hzq : P z = q := endAxisCoordinate_apply L c t
    have hzD : z ∈ D := by
      change ‖normalProjection z‖ < tubeRadius L
      rw [original_normalProjection_eq,endAxisCoordinate_normal,norm_zero]
      exact tubeRadius_pos L
    have hz : z ∈ C.chart.source := ⟨⟨hzP,by
      change P z ∈ Φ.source
      rw [hzq]
      exact hΦ⟩,hzD⟩
    have hp : C.chart z = Completion.surfaceMap d (openSurfaceEnd d side (c,t)) := by
      rw [heq z hz,hzq]
      exact endTube_zero side c t
    rw [← hp]
    exact C.chart.map_source hz
  · intro z hz
    have hc : endCoordinateOrder z ∈ (endSourceChart L c t).target := hz.1.1.2
    have hlong : z 0 ∈ (tubeArclengthChart L c).target := hc.1.1
    have htime : z 1 ∈ (chartAt ℝ t).target := hc.2
    refine ⟨hlong,htime,?_⟩
    rw [original_normalRadius_eq_norm,← original_normalProjection_eq]
    exact hz.2
  · exact heq

end KnotHolonomy.ContractRevision20261025.NativeCanonicalEndChart
