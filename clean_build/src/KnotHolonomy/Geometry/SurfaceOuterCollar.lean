import KnotHolonomy.Geometry.SurfaceOuterCollarField
import KnotHolonomy.Geometry.SurfaceNativeBandProduct
import TauCeti.Geometry.Manifold.IntegralCurve.Flow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Actual same-function outer boundary collar

The original native surface, scalar function and generated inward field are
retained. Ordinary ambient flows are used only on their genuine open domains.
All halfspace, original chart and normalized-field guards are proved before
returning a positive-time trajectory to the original surface.
-/
noncomputable section
open Set Function Filter Topology Manifold
open scoped Manifold ContDiff NNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
universe u
namespace KnotHolonomy.Geometry.SurfaceOuterCollar
open SurfaceLocalGeometry SurfaceRelativeMorse SurfaceBoundaryAtlas SurfaceOuterCollarField

/-- Actual ordinary Euclidean vector field of an ambient coordinate map. -/
def ambientVectorField (F : Plane → Plane) (x : Plane) : TangentSpace ordinaryModel x :=
  (NormedSpace.fromTangentSpace x).symm (F x)

theorem ambientVectorField_contMDiff {F : Plane → Plane} (hF : ContDiff ℝ ∞ F) :
    ContMDiff ordinaryModel ordinaryModel.tangent ∞
      (fun x => (⟨x,ambientVectorField F x⟩ : TangentBundle ordinaryModel Plane)) := by
  rw [contMDiff_vectorSpace_iff_contDiff]
  exact hF

/-- The actual maximal ordinary flow, with junk values irrelevant outside its domain. -/
def ambientFlow (F : Plane → Plane) (z : Plane × ℝ) : Plane :=
  maximalIntegralCurve (ambientVectorField F) z.1 z.2

def ambientFlowDomain (F : Plane → Plane) : Set (Plane × ℝ) :=
  TauCeti.maximalIntegralCurveFlowDomain (ambientVectorField F)

theorem ambientFlowDomain_isOpen {F : Plane → Plane} (hF : ContDiff ℝ ∞ F) :
    IsOpen (ambientFlowDomain F) :=
  TauCeti.isOpen_maximalIntegralCurveFlowDomain
    ((ambientVectorField_contMDiff hF).of_le (by norm_num : (1 : ℕ∞ω) ≤ ∞))

theorem ambientFlow_contDiffOn {F : Plane → Plane} (hF : ContDiff ℝ ∞ F) :
    ContDiffOn ℝ ∞ (ambientFlow F) (ambientFlowDomain F) := by
  have h := TauCeti.contMDiffOn_maximalIntegralCurve (v := ambientVectorField F)
    (n := (⊤ : ℕ∞)) (by simp : (1 : ℕ∞) ≤ (⊤ : ℕ∞)) (ambientVectorField_contMDiff hF)
  have hSelf : ContMDiffOn 𝓘(ℝ,Plane × ℝ) ordinaryModel ∞ (ambientFlow F) (ambientFlowDomain F) := by
    rw [modelWithCornersSelf_prod]
    convert! h using 1
    rw [chartedSpaceSelf_prod]
  exact hSelf.contDiffOn

theorem ambientFlow_zero_mem_domain {F : Plane → Plane} (hF : ContDiff ℝ ∞ F) (x : Plane) :
    (x,0) ∈ ambientFlowDomain F :=
  zero_mem_maximalIntegralCurveInterval
    (((ambientVectorField_contMDiff hF).of_le (by norm_num : (1 : ℕ∞ω) ≤ ∞)) x)

theorem ambientFlow_zero {F : Plane → Plane} (hF : ContDiff ℝ ∞ F) (x : Plane) :
    ambientFlow F (x,0) = x :=
  maximalIntegralCurve_zero (ambientFlow_zero_mem_domain hF x)

/-- Ordinary derivative is asserted only at a true maximal-domain time. -/
theorem ambientFlow_hasDerivAt {F : Plane → Plane} (hF : ContDiff ℝ ∞ F)
    (x : Plane) {t : ℝ} (ht : (x,t) ∈ ambientFlowDomain F) :
    HasDerivAt (fun r => ambientFlow F (x,r)) (F (ambientFlow F (x,t))) t := by
  have hV := (ambientVectorField_contMDiff hF).of_le (by norm_num : (1 : ℕ∞ω) ≤ ∞)
  have hInt := isMIntegralCurveOn_maximalIntegralCurve (x := x) hV
  have hMF := (hInt t ht).hasMFDerivAt (isOpen_maximalIntegralCurveInterval.mem_nhds ht)
  rw [hasDerivAt_iff_hasFDerivAt]
  exact hMF.hasFDerivAt

/-- Joint domain openness and true flow continuity supply a uniform two-sided
ambient tube for every initial point in an open neighbourhood of the actual compact K. -/
theorem exists_uniform_ambient_tube {F : Plane → Plane} (hF : ContDiff ℝ ∞ F)
    (U : Set Plane) (hU : IsOpen U) (K : Set Plane) (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ (A : Set Plane) (τ : ℝ), IsOpen A ∧ K ⊆ A ∧ 0 < τ ∧
      ∀ x ∈ A, ∀ t ∈ Icc (-2*τ) (2*τ),
        (x,t) ∈ ambientFlowDomain F ∧ ambientFlow F (x,t) ∈ U := by
  let N : Set (Plane × ℝ) := ambientFlowDomain F ∩ (ambientFlow F) ⁻¹' U
  have hN : IsOpen N := (ambientFlow_contDiffOn hF).continuousOn.isOpen_inter_preimage
    (ambientFlowDomain_isOpen hF) hU
  have hK0 : K ×ˢ ({0} : Set ℝ) ⊆ N := by
    rintro ⟨x,t⟩ ⟨hx,ht⟩
    have ht0 : t = 0 := mem_singleton_iff.mp ht
    subst t
    refine ⟨ambientFlow_zero_mem_domain hF x,?_⟩
    change ambientFlow F (x,0) ∈ U
    rw [ambientFlow_zero hF x]
    exact hKU hx
  obtain ⟨A,J,hA,hJ,hKA,h0J,hAJ⟩ := generalized_tube_lemma hK isCompact_singleton hN hK0
  have h0 : (0 : ℝ) ∈ J := h0J (mem_singleton 0)
  obtain ⟨ρ,hρ,hBall⟩ := Metric.mem_nhds_iff.mp (hJ.mem_nhds h0)
  refine ⟨A,ρ/4,hA,hKA,by linarith,?_⟩
  intro x hx t ht
  have htJ : t ∈ J := hBall (by
    simp only [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs,abs_lt]
    constructor <;> linarith [ht.1,ht.2])
  exact hAJ ⟨hx,htJ⟩

/-- Positive normal on the whole true ambient tube forces strict time monotonicity. -/
theorem ambientFlow_normal_strictMonoOn {F : Plane → Plane} (hF : ContDiff ℝ ∞ F)
    (U : Set Plane) (hPos : ∀ y ∈ U, 0 < F y 0) (x : Plane) (τ : ℝ)
    (hTube : ∀ t ∈ Icc (-2*τ) (2*τ),
      (x,t) ∈ ambientFlowDomain F ∧ ambientFlow F (x,t) ∈ U) :
    StrictMonoOn (fun t => ambientFlow F (x,t) 0) (Icc (-2*τ) (2*τ)) := by
  have hD : ∀ t ∈ Icc (-2*τ) (2*τ),
      HasDerivAt (fun r => ambientFlow F (x,r) 0) (F (ambientFlow F (x,t)) 0) t := by
    intro t ht
    exact normalCoordinate.hasFDerivAt.comp_hasDerivAt t (ambientFlow_hasDerivAt hF x (hTube t ht).1)
  apply strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _)
    (fun t ht => (hD t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hD t (interior_subset ht)).hasDerivWithinAt)
  intro t ht
  exact hPos _ (hTube t (interior_subset ht)).2

/-- A boundary initial normal zero has positive/negative normal exactly at positive/negative
actual tube times. This is a true ambient statement, with no inverse chart off H. -/
theorem ambientFlow_normal_sign {F : Plane → Plane} (hF : ContDiff ℝ ∞ F)
    (U : Set Plane) (hPos : ∀ y ∈ U, 0 < F y 0) (x : Plane) (hx : x 0 = 0)
    (τ : ℝ) (hτ : 0 < τ)
    (hTube : ∀ t ∈ Icc (-2*τ) (2*τ),
      (x,t) ∈ ambientFlowDomain F ∧ ambientFlow F (x,t) ∈ U)
    {t : ℝ} (ht : t ∈ Icc (-2*τ) (2*τ)) :
    (0 < ambientFlow F (x,t) 0 ↔ 0 < t) ∧
    (ambientFlow F (x,t) 0 = 0 ↔ t = 0) ∧
    (ambientFlow F (x,t) 0 < 0 ↔ t < 0) := by
  have hMono := ambientFlow_normal_strictMonoOn hF U hPos x τ hTube
  have h0 : (0 : ℝ) ∈ Icc (-2*τ) (2*τ) := ⟨by linarith,by linarith⟩
  have hz : ambientFlow F (x,0) 0 = 0 := by rw [ambientFlow_zero hF x,hx]
  constructor
  · simpa only [hz] using hMono.lt_iff_lt h0 ht
  constructor
  · simpa only [hz] using hMono.injOn.eq_iff ht h0
  · simpa only [hz] using hMono.lt_iff_lt ht h0

/-- Exact positive-time halfspace membership throughout the true uniform tube. -/
theorem ambientFlow_mem_halfSpace_iff {F : Plane → Plane} (hF : ContDiff ℝ ∞ F)
    (U : Set Plane) (hPos : ∀ y ∈ U, 0 < F y 0) (x : Plane) (hx : x 0 = 0)
    (τ : ℝ) (hτ : 0 < τ)
    (hTube : ∀ t ∈ Icc (-2*τ) (2*τ),
      (x,t) ∈ ambientFlowDomain F ∧ ambientFlow F (x,t) ∈ U)
    {t : ℝ} (ht : t ∈ Icc (-2*τ) (2*τ)) :
    ambientFlow F (x,t) ∈ range boundaryModel ↔ 0 ≤ t := by
  have hSign := (ambientFlow_normal_sign hF U hPos x hx τ hτ hTube ht).2.2
  rw [range_modelWithCornersEuclideanHalfSpace]
  change 0 ≤ ambientFlow F (x,t) 0 ↔ 0 ≤ t
  rw [←not_lt,←not_lt]
  exact not_congr hSign


variable {S : Type u} [TopologicalSpace S] [ChartedSpace HalfPlane S]
  [IsManifold boundaryModel ∞ S]

omit [IsManifold boundaryModel ∞ S] in
/-- Actual inverse frame cancels the actual fixed forward chart differential.
Both maximal-atlas and actual chart-source guards are retained. -/
theorem fixedChartVector_forward (e : OpenPartialHomeomorph S HalfPlane)
    (he : e ∈ IsManifold.maximalAtlas boundaryModel ∞ S) {p : S} (hp : p ∈ e.source)
    (v : TangentSpace boundaryModel p) :
    fixedChartVector e p (mvfderiv boundaryModel (e.extend boundaryModel) p v) = v := by
  rw [fixedChartVector_eq_range e he hp]
  have hC := mfderivWithin_extend_symm_comp_mfderiv_extend'
    (IsManifold.maximalAtlas_subset_of_le (by simp : (1 : ℕ∞ω) ≤ ∞) he) hp
  have hV := congrArg (fun A => A v) hC
  simp only [ContinuousLinearMap.comp_apply] at hV
  simp only [mvfderiv,ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,ContinuousLinearEquiv.symm_apply_apply]
  convert! hV using 1

omit [IsManifold boundaryModel ∞ S] in
/-- The actual original native scalar chain rule along a closed-time integral curve,
including its one-sided endpoint derivatives and genuine real tangent conversion. -/
theorem integralCurve_value_hasDerivWithinAt
    (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯)
    (V : (p : S) → TangentSpace boundaryModel p) (γ : ℝ → S) (I : Set ℝ)
    (hγ : IsMIntegralCurveOn γ V I) {t : ℝ} (ht : t ∈ I) :
    HasDerivWithinAt (fun r => f (γ r)) (mvfderiv boundaryModel f (γ t) (V (γ t))) I t := by
  have hd := (f.contMDiff (γ t)).mdifferentiableAt (by norm_num : (∞ : ℕ∞ω) ≠ 0)
  have hc := (hd.hasMFDerivAt.comp_hasMFDerivWithinAt t (hγ t ht)).hasFDerivWithinAt.hasDerivWithinAt
  convert! hc using 1
  change (mfderiv boundaryModel 𝓘(ℝ) f (γ t)) (V (γ t)) =
    (mfderiv boundaryModel 𝓘(ℝ) f (γ t)) ((1 : ℝ) • V (γ t))
  rw [one_smul]

variable [T2Space S] [CompactSpace S]

/-- Actual within-target chart inverse turns the actual generated coordinate equation
into the generated original native integral-curve equation on every valid one-sided time. -/
theorem chartInverse_isMIntegralCurveOn
    (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯) (hBC : RelativeBoundaryConditions f)
    (e : OpenPartialHomeomorph S HalfPlane)
    (he : e ∈ IsManifold.maximalAtlas boundaryModel ∞ S)
    (γ : ℝ → Plane) (I : Set ℝ)
    (hγ : ∀ t ∈ I, HasDerivWithinAt γ (chartCoordinateField f hBC e (γ t)) I t)
    (hTarget : MapsTo γ I (e.extend boundaryModel).target) :
    IsMIntegralCurveOn ((e.extend boundaryModel).symm ∘ γ) (normalizedInwardField f hBC) I := by
  intro t ht
  let q := (e.extend boundaryModel).symm (γ t)
  have hgt := hTarget ht
  have hq : q ∈ e.source := by
    simpa only [OpenPartialHomeomorph.extend_source] using (e.extend boundaryModel).map_target hgt
  have hRound : e.extend boundaryModel q = γ t := (e.extend boundaryModel).right_inv hgt
  have hInv := ((fixedChart_inverse_contMDiffOn e he) _ hgt).mdifferentiableWithinAt
    (by norm_num : (∞ : ℕ∞ω) ≠ 0)
  have hComp := hInv.hasMFDerivWithinAt.comp t (hγ t ht).hasFDerivWithinAt.hasMFDerivWithinAt hTarget
  apply hComp.congr_mfderiv
  have hFrame := fixedChartVector_forward e he hq (normalizedInwardField f hBC q)
  unfold fixedChartVector at hFrame
  rw [hRound] at hFrame
  ext1
  change (mfderivWithin ordinaryModel boundaryModel (e.extend boundaryModel).symm
    (e.extend boundaryModel).target (γ t)) ((1 : ℝ) • chartCoordinateField f hBC e (γ t)) =
      (1 : ℝ) • normalizedInwardField f hBC q
  rw [one_smul,one_smul]
  convert! hFrame using 1

/-- Original f decreases at unit speed on the entire valid closed time interval.
The actual Icc-to-Ici germ conversion discharges the initial one-sided endpoint. -/
theorem normalized_curve_value_linear
    (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯) (hBC : RelativeBoundaryConditions f)
    (γ : ℝ → S) {T : ℝ}
    (hγ : IsMIntegralCurveOn γ (normalizedInwardField f hBC) (Icc 0 T))
    (hW : MapsTo γ (Icc 0 T) (normalizationNeighborhood f hBC)) :
    ∀ t ∈ Icc 0 T, f (γ t) = f (γ 0) - t := by
  have hd : ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun r => f (γ r)) (-1) (Icc 0 T) t := by
    intro t ht
    have h := integralCurve_value_hasDerivWithinAt f _ γ _ hγ ht
    rw [(normalizationNeighborhood_spec f hBC).2.2 (γ t) (hW ht)] at h
    exact h
  have hAffine : ∀ t : ℝ, HasDerivAt (fun r => f (γ 0)-r) (-1) t := by
    intro t
    apply HasDerivAt.const_sub
    exact hasDerivAt_id t
  exact eq_of_has_deriv_right_eq
    (fun t ht => (hd t (mem_Icc_of_Ico ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht))
    (fun t _ => (hAffine t).hasDerivWithinAt)
    (f.contMDiff.continuous.comp_continuousOn hγ.continuousOn)
    (fun t _ => (hAffine t).continuousAt.continuousWithinAt) (by simp)

omit [IsManifold boundaryModel ∞ S] [T2Space S] in
/-- A genuine original OPEN boundary neighbourhood contains a whole small topstrip,
by the actual compact complement f-gap. Empty complement/carrier are handled directly. -/
theorem exists_topstrip_subset_open
    (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯) (hBC : RelativeBoundaryConditions f)
    (O : Set S) (hO : IsOpen O) (hBO : boundaryModel.boundary S ⊆ O) :
    ∃ ε : ℝ, 0 < ε ∧ f ⁻¹' Icc (1-ε) 1 ⊆ O := by
  classical
  let K : Set S := Oᶜ
  have hK : IsCompact K := hO.isClosed_compl.isCompact
  by_cases hKN : K.Nonempty
  · obtain ⟨p,hp,hMax⟩ := hK.exists_isMaxOn hKN f.contMDiff.continuous.continuousOn
    have hpI : boundaryModel.IsInteriorPoint p := by
      apply (boundaryModel.isInteriorPoint_iff_not_isBoundaryPoint p).mpr
      exact fun hb => hp (hBO hb)
    have hpLt : f p < 1 := hBC.2.1 ⟨p,hpI⟩
    refine ⟨(1-f p)/2,by linarith,?_⟩
    intro q hq
    by_contra hqO
    have hqMax : f q ≤ f p := hMax hqO
    have hqLow : 1-(1-f p)/2 ≤ f q := hq.1
    linarith
  · refine ⟨1,by norm_num,?_⟩
    intro p _
    by_contra hp
    exact hKN ⟨p,hp⟩


private def localPatchSet (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯)
    (hBC : RelativeBoundaryConditions f) (p : Boundary (S := S)) : Set Plane :=
  (exists_boundary_chart_ambient_extension f hBC (chartAt HalfPlane p.1)
    (IsManifold.chart_mem_maximalAtlas p.1) (mem_chart_source HalfPlane p.1) p.2).choose

private def localPatchField (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯)
    (hBC : RelativeBoundaryConditions f) (p : Boundary (S := S)) : Plane → Plane :=
  (exists_boundary_chart_ambient_extension f hBC (chartAt HalfPlane p.1)
    (IsManifold.chart_mem_maximalAtlas p.1) (mem_chart_source HalfPlane p.1) p.2).choose_spec.choose

private theorem localPatch_spec (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯)
    (hBC : RelativeBoundaryConditions f) (p : Boundary (S := S)) :
    let e := chartAt HalfPlane p.1
    IsOpen (localPatchSet f hBC p) ∧ e.extend boundaryModel p.1 ∈ localPatchSet f hBC p ∧
      localPatchSet f hBC p ∩ range boundaryModel ⊆ (e.extend boundaryModel).target ∧
      ContDiff ℝ ∞ (localPatchField f hBC p) ∧
      EqOn (localPatchField f hBC p) (chartCoordinateField f hBC e)
        (localPatchSet f hBC p ∩ range boundaryModel) ∧
      (∀ q ∈ e.source, e.extend boundaryModel q ∈ localPatchSet f hBC p →
        q ∈ normalizationNeighborhood f hBC ∧
        localPatchField f hBC p (e.extend boundaryModel q) =
          mvfderiv boundaryModel (e.extend boundaryModel) q (normalizedInwardField f hBC q) ∧
        mvfderiv boundaryModel f q (normalizedInwardField f hBC q) = -1) ∧
      (∀ x ∈ localPatchSet f hBC p, 0 < localPatchField f hBC p x 0) :=
  (exists_boundary_chart_ambient_extension f hBC (chartAt HalfPlane p.1)
    (IsManifold.chart_mem_maximalAtlas p.1) (mem_chart_source HalfPlane p.1) p.2).choose_spec.choose_spec

private theorem exists_local_tube (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯)
    (hBC : RelativeBoundaryConditions f) (p : Boundary (S := S)) :
    ∃ (A : Set Plane) (τ : ℝ), IsOpen A ∧
      ({extChartAt boundaryModel p.1 p.1} : Set Plane) ⊆ A ∧ 0 < τ ∧
      ∀ x ∈ A, ∀ t ∈ Icc (-2*τ) (2*τ),
        (x,t) ∈ ambientFlowDomain (localPatchField f hBC p) ∧
        ambientFlow (localPatchField f hBC p) (x,t) ∈ localPatchSet f hBC p := by
  have h := localPatch_spec f hBC p
  apply exists_uniform_ambient_tube h.2.2.2.1 _ h.1 _ isCompact_singleton
  intro x hx
  have heq : x = extChartAt boundaryModel p.1 p.1 := mem_singleton_iff.mp hx
  exact heq ▸ h.2.1

private def localInitialSet (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯)
    (hBC : RelativeBoundaryConditions f) (p : Boundary (S := S)) : Set Plane :=
  (exists_local_tube f hBC p).choose

/-- The actual positive time supplied by the generated compact singleton tube;
its OPEN initial set gives uniformity for ALL nearby boundary parameters. -/
def localTime (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯)
    (hBC : RelativeBoundaryConditions f) (p : Boundary (S := S)) : ℝ :=
  (exists_local_tube f hBC p).choose_spec.choose

private theorem localTube_spec (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯)
    (hBC : RelativeBoundaryConditions f) (p : Boundary (S := S)) :
    IsOpen (localInitialSet f hBC p) ∧
      ({extChartAt boundaryModel p.1 p.1} : Set Plane) ⊆ localInitialSet f hBC p ∧
      0 < localTime f hBC p ∧
      ∀ x ∈ localInitialSet f hBC p, ∀ t ∈ Icc (-2*localTime f hBC p) (2*localTime f hBC p),
        (x,t) ∈ ambientFlowDomain (localPatchField f hBC p) ∧
        ambientFlow (localPatchField f hBC p) (x,t) ∈ localPatchSet f hBC p :=
  (exists_local_tube f hBC p).choose_spec.choose_spec

theorem localTime_pos (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯)
    (hBC : RelativeBoundaryConditions f) (p : Boundary (S := S)) : 0 < localTime f hBC p :=
  (localTube_spec f hBC p).2.2.1

/-- A genuine relative-open set of original intrinsic boundary parameters. -/
def localBoundarySet (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯)
    (hBC : RelativeBoundaryConditions f) (p : Boundary (S := S)) : Set (Boundary (S := S)) :=
  Subtype.val ⁻¹' ((chartAt HalfPlane p.1).source ∩
    (extChartAt boundaryModel p.1) ⁻¹' localInitialSet f hBC p)

theorem localBoundarySet_isOpen (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯)
    (hBC : RelativeBoundaryConditions f) (p : Boundary (S := S)) : IsOpen (localBoundarySet f hBC p) :=
  ((chartAt HalfPlane p.1).isOpen_extend_preimage (I := boundaryModel)
    (localTube_spec f hBC p).1).preimage continuous_subtype_val

theorem localBoundarySet_self (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯)
    (hBC : RelativeBoundaryConditions f) (p : Boundary (S := S)) : p ∈ localBoundarySet f hBC p :=
  ⟨mem_chart_source HalfPlane p.1,(localTube_spec f hBC p).2.1 (mem_singleton _)⟩

/-- Literal joint ambient flow of all actual initial boundary parameters in one fixed chart. -/
def localPlaneCurve (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯)
    (hBC : RelativeBoundaryConditions f) (p : Boundary (S := S)) (z : Boundary (S := S) × ℝ) : Plane :=
  ambientFlow (localPatchField f hBC p) (extChartAt boundaryModel p.1 z.1.1,z.2)

/-- Literal positive-time return to the original native surface; outside proved domains
its totalized chart inverse is junk and no geometrical claim is made there. -/
def localCurve (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯)
    (hBC : RelativeBoundaryConditions f) (p : Boundary (S := S)) (z : Boundary (S := S) × ℝ) : S :=
  (extChartAt boundaryModel p.1).symm (localPlaneCurve f hBC p z)

theorem localPlaneCurve_tube (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯)
    (hBC : RelativeBoundaryConditions f) (p q : Boundary (S := S)) (hq : q ∈ localBoundarySet f hBC p)
    {t : ℝ} (ht : t ∈ Icc (-2*localTime f hBC p) (2*localTime f hBC p)) :
    (extChartAt boundaryModel p.1 q.1,t) ∈ ambientFlowDomain (localPatchField f hBC p) ∧
      localPlaneCurve f hBC p (q,t) ∈ localPatchSet f hBC p :=
  (localTube_spec f hBC p).2.2.2 _ hq.2 t ht

theorem localPlaneCurve_mem_target (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯)
    (hBC : RelativeBoundaryConditions f) (p q : Boundary (S := S)) (hq : q ∈ localBoundarySet f hBC p)
    {t : ℝ} (ht : t ∈ Icc 0 (2*localTime f hBC p)) :
    localPlaneCurve f hBC p (q,t) ∈ (extChartAt boundaryModel p.1).target := by
  have hτ := localTime_pos f hBC p
  have htFull : t ∈ Icc (-2*localTime f hBC p) (2*localTime f hBC p) := ⟨by linarith [ht.1],ht.2⟩
  have hTube := localPlaneCurve_tube f hBC p q hq htFull
  have hZero : extChartAt boundaryModel p.1 q.1 0 = 0 :=
    (maximalChart_boundary_iff (chartAt HalfPlane p.1)
      (IsManifold.chart_mem_maximalAtlas p.1) hq.1).mp q.2
  have hH := (ambientFlow_mem_halfSpace_iff (localPatch_spec f hBC p).2.2.2.1 _
    (localPatch_spec f hBC p).2.2.2.2.2.2 _ hZero _ hτ
    (fun r hr => localPlaneCurve_tube f hBC p q hq hr) htFull).mpr ht.1
  exact (localPatch_spec f hBC p).2.2.1 ⟨hTube.2,hH⟩

theorem localCurve_mem_source (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯)
    (hBC : RelativeBoundaryConditions f) (p q : Boundary (S := S)) (hq : q ∈ localBoundarySet f hBC p)
    {t : ℝ} (ht : t ∈ Icc 0 (2*localTime f hBC p)) :
    localCurve f hBC p (q,t) ∈ (chartAt HalfPlane p.1).source := by
  change (extChartAt boundaryModel p.1).symm (localPlaneCurve f hBC p (q,t)) ∈ (chartAt HalfPlane p.1).source
  simpa only [extChartAt_source] using
    (extChartAt boundaryModel p.1).map_target (localPlaneCurve_mem_target f hBC p q hq ht)

theorem localCurve_forward (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯)
    (hBC : RelativeBoundaryConditions f) (p q : Boundary (S := S)) (hq : q ∈ localBoundarySet f hBC p)
    {t : ℝ} (ht : t ∈ Icc 0 (2*localTime f hBC p)) :
    extChartAt boundaryModel p.1 (localCurve f hBC p (q,t)) = localPlaneCurve f hBC p (q,t) :=
  (extChartAt boundaryModel p.1).right_inv (localPlaneCurve_mem_target f hBC p q hq ht)

theorem localCurve_mem_W (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯)
    (hBC : RelativeBoundaryConditions f) (p q : Boundary (S := S)) (hq : q ∈ localBoundarySet f hBC p)
    {t : ℝ} (ht : t ∈ Icc 0 (2*localTime f hBC p)) :
    localCurve f hBC p (q,t) ∈ normalizationNeighborhood f hBC := by
  have hτ := localTime_pos f hBC p
  have hTube := localPlaneCurve_tube f hBC p q hq (t := t) ⟨by linarith [ht.1],ht.2⟩
  apply ((localPatch_spec f hBC p).2.2.2.2.2.1 _ (localCurve_mem_source f hBC p q hq ht) ?_).1
  change extChartAt boundaryModel p.1 (localCurve f hBC p (q,t)) ∈ localPatchSet f hBC p
  rw [localCurve_forward f hBC p q hq ht]
  exact hTube.2

theorem localCurve_zero (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯)
    (hBC : RelativeBoundaryConditions f) (p q : Boundary (S := S)) (hq : q ∈ localBoundarySet f hBC p) :
    localCurve f hBC p (q,0) = q.1 := by
  unfold localCurve localPlaneCurve
  rw [ambientFlow_zero (localPatch_spec f hBC p).2.2.2.1]
  exact (extChartAt boundaryModel p.1).left_inv (by simpa only [extChartAt_source] using hq.1)

theorem localCurve_isMIntegralCurveOn (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯)
    (hBC : RelativeBoundaryConditions f) (p q : Boundary (S := S)) (hq : q ∈ localBoundarySet f hBC p) :
    IsMIntegralCurveOn (fun t => localCurve f hBC p (q,t)) (normalizedInwardField f hBC)
      (Icc 0 (2*localTime f hBC p)) := by
  apply chartInverse_isMIntegralCurveOn f hBC (chartAt HalfPlane p.1)
    (IsManifold.chart_mem_maximalAtlas p.1) (fun t => localPlaneCurve f hBC p (q,t))
  · intro t ht
    have hτ := localTime_pos f hBC p
    have hTube := localPlaneCurve_tube f hBC p q hq (t := t) ⟨by linarith [ht.1],ht.2⟩
    have hd := (ambientFlow_hasDerivAt (localPatch_spec f hBC p).2.2.2.1
      (extChartAt boundaryModel p.1 q.1) hTube.1).hasDerivWithinAt (s := Icc 0 (2*localTime f hBC p))
    have hTarget := localPlaneCurve_mem_target f hBC p q hq ht
    have hH := (chartAt HalfPlane p.1).extend_target_subset_range hTarget
    change HasDerivWithinAt (fun r => localPlaneCurve f hBC p (q,r))
      (localPatchField f hBC p (localPlaneCurve f hBC p (q,t)))
      (Icc 0 (2*localTime f hBC p)) t at hd
    rw [(localPatch_spec f hBC p).2.2.2.2.1 ⟨hTube.2,hH⟩] at hd
    exact hd
  · intro t ht
    exact localPlaneCurve_mem_target f hBC p q hq ht

theorem localCurve_value (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯)
    (hBC : RelativeBoundaryConditions f) (p q : Boundary (S := S)) (hq : q ∈ localBoundarySet f hBC p)
    {t : ℝ} (ht : t ∈ Icc 0 (2*localTime f hBC p)) : f (localCurve f hBC p (q,t)) = 1-t := by
  have h := normalized_curve_value_linear f hBC (fun r => localCurve f hBC p (q,r))
    (localCurve_isMIntegralCurveOn f hBC p q hq)
    (fun r hr => localCurve_mem_W f hBC p q hq hr) t ht
  rw [localCurve_zero f hBC p q hq,hBC.1 q.1 q.2] at h
  exact h

theorem localCurve_isInteriorPoint (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯)
    (hBC : RelativeBoundaryConditions f) (p q : Boundary (S := S)) (hq : q ∈ localBoundarySet f hBC p)
    {t : ℝ} (ht : t ∈ Ioc 0 (2*localTime f hBC p)) :
    boundaryModel.IsInteriorPoint (localCurve f hBC p (q,t)) := by
  apply (boundaryModel.isInteriorPoint_iff_not_isBoundaryPoint _).mpr
  intro hb
  have hOne := hBC.1 _ hb
  have hValue := localCurve_value f hBC p q hq ⟨ht.1.le,ht.2⟩
  linarith [ht.1]


/-- Joint ambient flow depends smoothly on ALL actual boundary parameters and signed
true tube times; this does not return negative-time trajectories to the original surface. -/
theorem localPlaneCurve_contMDiffOn (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯)
    (hBC : RelativeBoundaryConditions f) (p : Boundary (S := S)) :
    letI := nativeBoundaryChartedSpace (S := S)
    ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ)) ordinaryModel ∞ (localPlaneCurve f hBC p)
      (localBoundarySet f hBC p ×ˢ Icc (-2*localTime f hBC p) (2*localTime f hBC p)) := by
  let _ := nativeBoundaryChartedSpace (S := S)
  let D := localBoundarySet f hBC p ×ˢ Icc (-2*localTime f hBC p) (2*localTime f hBC p)
  have hInc : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) boundaryModel ∞
      (fun z : Boundary (S := S) × ℝ => z.1.1) :=
    native_boundary_inclusion_contMDiff.comp contMDiff_fst
  have hE := (chartAt HalfPlane p.1).contMDiffOn_extend
    (IsManifold.chart_mem_maximalAtlas (I := boundaryModel) (n := ∞) p.1)
  have hCoord := hE.comp (hInc.contMDiffOn (s := D)) (fun z hz => hz.1.1)
  have hPair := hCoord.prodMk (contMDiff_snd.contMDiffOn (s := D))
  have hInput : ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ,Plane × ℝ) ∞
      (fun z : Boundary (S := S) × ℝ => (extChartAt boundaryModel p.1 z.1.1,z.2)) D := by
    rw [modelWithCornersSelf_prod]
    convert! hPair using 1
    rw [chartedSpaceSelf_prod]
  apply (ambientFlow_contDiffOn (localPatch_spec f hBC p).2.2.2.1).contMDiffOn.comp hInput
  intro z hz
  exact (localPlaneCurve_tube f hBC p z.1 hz.1 hz.2).1

/-- The actual positive closed-time original curve is jointly native smooth on its whole
parameter product. Smoothness uses the actual relative target and true H membership. -/
theorem localCurve_contMDiffOn (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯)
    (hBC : RelativeBoundaryConditions f) (p : Boundary (S := S)) :
    letI := nativeBoundaryChartedSpace (S := S)
    ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ)) boundaryModel ∞ (localCurve f hBC p)
      (localBoundarySet f hBC p ×ˢ Icc 0 (2*localTime f hBC p)) := by
  let _ := nativeBoundaryChartedSpace (S := S)
  have hτ := localTime_pos f hBC p
  have hP : ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ)) ordinaryModel ∞ (localPlaneCurve f hBC p)
      (localBoundarySet f hBC p ×ˢ Icc 0 (2*localTime f hBC p)) :=
    (localPlaneCurve_contMDiffOn f hBC p).mono (fun z hz =>
      ⟨hz.1,⟨by linarith [hz.2.1],hz.2.2⟩⟩)
  exact (fixedChart_inverse_contMDiffOn (chartAt HalfPlane p.1)
    (IsManifold.chart_mem_maximalAtlas (I := boundaryModel) (n := ∞) p.1)).comp hP
    (fun z hz => localPlaneCurve_mem_target f hBC p z.1 hz.1 hz.2)

/-- Actual native Icc inclusion keeps both endpoint charts, including the upper reflection.
The original curve on the entire actual boundary-interval product is genuine native C∞. -/
theorem localCurve_interval_contMDiffOn (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯)
    (hBC : RelativeBoundaryConditions f) (p : Boundary (S := S))
    {T : ℝ} (hT : 0 < T) (hTτ : T ≤ 2*localTime f hBC p) :
    letI := nativeBoundaryChartedSpace (S := S)
    letI : Fact (0 < T) := ⟨hT⟩
    ContMDiffOn (𝓘(ℝ).prod (𝓡∂ 1)) boundaryModel ∞
      (fun z : Boundary (S := S) × ↥(Icc 0 T) => localCurve f hBC p (z.1,z.2.val))
      (Prod.fst ⁻¹' localBoundarySet f hBC p) := by
  let _ := nativeBoundaryChartedSpace (S := S)
  let _ : Fact (0 < T) := ⟨hT⟩
  have hInput : ContMDiff (𝓘(ℝ).prod (𝓡∂ 1)) (𝓘(ℝ).prod 𝓘(ℝ)) ∞
      (fun z : Boundary (S := S) × ↥(Icc 0 T) => (z.1,z.2.val)) :=
    contMDiff_fst.prodMk (contMDiff_subtypeVal_Icc.comp contMDiff_snd)
  exact (localCurve_contMDiffOn f hBC p).comp hInput.contMDiffOn (fun z hz =>
    ⟨hz,⟨z.2.property.1,z.2.property.2.trans hTτ⟩⟩)


omit [IsManifold boundaryModel ∞ S] [T2Space S] [CompactSpace S] in
/-- Pushing a genuine original closed-time native integral curve into any actual maximal chart
supplies its exact ordinary within-time derivative on every true chart-source time. -/
theorem chartCurve_hasDerivWithinAt
    (e : OpenPartialHomeomorph S HalfPlane)
    (he : e ∈ IsManifold.maximalAtlas boundaryModel ∞ S)
    (V : (p : S) → TangentSpace boundaryModel p) (γ : ℝ → S) (I : Set ℝ)
    (hγ : IsMIntegralCurveOn γ V I) {t : ℝ} (ht : t ∈ I) (hs : γ t ∈ e.source) :
    HasDerivWithinAt ((e.extend boundaryModel) ∘ γ)
      (mvfderiv boundaryModel (e.extend boundaryModel) (γ t) (V (γ t))) I t := by
  have hd := (e.contMDiffAt_extend he hs).mdifferentiableAt (by norm_num : (∞ : ℕ∞ω) ≠ 0)
  have hc := (hd.hasMFDerivAt.comp_hasMFDerivWithinAt t (hγ t ht)).hasFDerivWithinAt.hasDerivWithinAt
  convert! hc using 1
  change (mfderiv boundaryModel ordinaryModel (e.extend boundaryModel) (γ t)) (V (γ t)) =
    (mfderiv boundaryModel ordinaryModel (e.extend boundaryModel) (γ t)) ((1 : ℝ) • V (γ t))
  rw [one_smul]


omit [TopologicalSpace S] [ChartedSpace HalfPlane S] [IsManifold boundaryModel ∞ S]
  [T2Space S] [CompactSpace S] in
/-- A real open local Lipschitz domain follows from the actual continuous derivative of F. -/
theorem exists_ambient_lipschitz_neighbourhood {F : Plane → Plane} (hF : ContDiff ℝ ∞ F) (x : Plane) :
    ∃ (K : ℝ≥0) (O : Set Plane), IsOpen O ∧ x ∈ O ∧ LipschitzOnWith K F O := by
  have hDF := hF.fderiv_right (by simp : (∞ : ℕ∞ω)+1 ≤ ∞)
  have hDer : ∀ᶠ y in 𝓝[univ] x, HasFDerivWithinAt F (fderiv ℝ F y) univ y :=
    Eventually.of_forall (fun y => (hF.differentiable (by norm_num : (∞ : ℕ∞ω) ≠ 0) y).hasFDerivAt.hasFDerivWithinAt)
  obtain ⟨K,L,hL,hLip⟩ := convex_univ.exists_nhdsWithin_lipschitzOnWith_of_hasFDerivWithinAt
    hDer hDF.continuous.continuousWithinAt
  rw [nhdsWithin_univ] at hL
  obtain ⟨O,hOL,hO,hxO⟩ := mem_nhds_iff.mp hL
  exact ⟨K,O,hO,hxO,hLip.mono hOL⟩

/-- Actual common-chart extension and right-endpoint derivative germs supply one-sided
uniqueness at a boundary initial value. No equality of off-H extensions is used. -/
theorem exists_initial_oneSided_eqOn
    (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯) (hBC : RelativeBoundaryConditions f)
    (γ δ : ℝ → S) {T : ℝ} (hT : 0 < T)
    (hγ : IsMIntegralCurveOn γ (normalizedInwardField f hBC) (Icc 0 T))
    (hδ : IsMIntegralCurveOn δ (normalizedInwardField f hBC) (Icc 0 T))
    (h0 : γ 0 = δ 0) :
    ∃ η : ℝ, 0 < η ∧ η ≤ T ∧ EqOn γ δ (Icc 0 η) := by
  let e := chartAt HalfPlane (γ 0)
  have he : e ∈ IsManifold.maximalAtlas boundaryModel ∞ S := IsManifold.chart_mem_maximalAtlas (γ 0)
  have hp : γ 0 ∈ e.source := mem_chart_source HalfPlane (γ 0)
  obtain ⟨U,F,hU,hxU,_,hF,_,hLiteral,_⟩ := exists_chart_ambient_extension f hBC e he hp
  obtain ⟨K,O,hO,hxO,hLip⟩ := exists_ambient_lipschitz_neighbourhood hF (e.extend boundaryModel (γ 0))
  let N := e.source ∩ (e.extend boundaryModel) ⁻¹' (U ∩ O)
  have hN : IsOpen N := e.isOpen_extend_preimage (I := boundaryModel) (hU.inter hO)
  have hpN : γ 0 ∈ N := ⟨hp,hxU,hxO⟩
  have h0I : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl,hT.le⟩
  have hγN := (hγ.continuousWithinAt h0I).preimage_mem_nhdsWithin (hN.mem_nhds hpN)
  have hδN := (hδ.continuousWithinAt h0I).preimage_mem_nhdsWithin
    (hN.mem_nhds (by rwa [←h0]))
  obtain ⟨ρ,hρ,hρSub⟩ := Metric.mem_nhdsWithin_iff.mp (inter_mem hγN hδN)
  let η := min (T/2) (ρ/2)
  have hη : 0 < η := lt_min (by linarith) (by linarith)
  have hηT : η ≤ T := (min_le_left _ _).trans (by linarith)
  have hηρ : η < ρ := (min_le_right _ _).trans_lt (by linarith)
  have hState : ∀ r ∈ Icc 0 η, γ r ∈ N ∧ δ r ∈ N := by
    intro r hr
    apply hρSub
    refine ⟨?_,⟨hr.1,hr.2.trans hηT⟩⟩
    simpa only [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs,abs_of_nonneg hr.1] using
      hr.2.trans_lt hηρ
  have hSub : Icc (0 : ℝ) η ⊆ Icc 0 T := fun r hr => ⟨hr.1,hr.2.trans hηT⟩
  have hγCoord : ContinuousOn ((e.extend boundaryModel) ∘ γ) (Icc 0 η) :=
    (e.continuousOn_extend (I := boundaryModel)).comp (hγ.continuousOn.mono hSub)
      (fun r hr => by simpa only [OpenPartialHomeomorph.extend_source] using (hState r hr).1.1)
  have hδCoord : ContinuousOn ((e.extend boundaryModel) ∘ δ) (Icc 0 η) :=
    (e.continuousOn_extend (I := boundaryModel)).comp (hδ.continuousOn.mono hSub)
      (fun r hr => by simpa only [OpenPartialHomeomorph.extend_source] using (hState r hr).2.1)
  have hγD : ∀ r ∈ Ico 0 η, HasDerivWithinAt ((e.extend boundaryModel) ∘ γ)
      (F (e.extend boundaryModel (γ r))) (Ici r) r := by
    intro r hr
    have hs := (hState r (mem_Icc_of_Ico hr)).1
    have hrT : r ∈ Ico 0 T := ⟨hr.1,hr.2.trans_le hηT⟩
    have hd := chartCurve_hasDerivWithinAt e he _ γ _ hγ (mem_Icc_of_Ico hrT) hs.1
    rw [←hLiteral (γ r) hs.1 hs.2.1] at hd
    exact hd.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hrT)
  have hδD : ∀ r ∈ Ico 0 η, HasDerivWithinAt ((e.extend boundaryModel) ∘ δ)
      (F (e.extend boundaryModel (δ r))) (Ici r) r := by
    intro r hr
    have hs := (hState r (mem_Icc_of_Ico hr)).2
    have hrT : r ∈ Ico 0 T := ⟨hr.1,hr.2.trans_le hηT⟩
    have hd := chartCurve_hasDerivWithinAt e he _ δ _ hδ (mem_Icc_of_Ico hrT) hs.1
    rw [←hLiteral (δ r) hs.1 hs.2.1] at hd
    exact hd.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hrT)
  have hEqCoord : EqOn ((e.extend boundaryModel) ∘ γ) ((e.extend boundaryModel) ∘ δ) (Icc 0 η) :=
    ODE_solution_unique_of_mem_Icc_right (v := fun _ => F) (s := fun _ => O)
      (fun _ _ => hLip) hγCoord hγD (fun r hr => (hState r (mem_Icc_of_Ico hr)).1.2.2)
      hδCoord hδD (fun r hr => (hState r (mem_Icc_of_Ico hr)).2.2.2)
      (by simp only [Function.comp_apply,h0])
  refine ⟨η,hη,hηT,?_⟩
  intro r hr
  apply (e.extend boundaryModel).injOn ?_ ?_ (hEqCoord hr)
  · simpa only [OpenPartialHomeomorph.extend_source] using (hState r hr).1.1
  · simpa only [OpenPartialHomeomorph.extend_source] using (hState r hr).2.1

/-- Once actual positive-time curves are interior, native open-interval uniqueness
propagates the genuine initial one-sided equality. Continuity supplies both closed endpoints. -/
theorem oneSided_curves_eqOn_of_interior
    (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯) (hBC : RelativeBoundaryConditions f)
    (γ δ : ℝ → S) {T : ℝ} (hT : 0 < T)
    (hγ : IsMIntegralCurveOn γ (normalizedInwardField f hBC) (Icc 0 T))
    (hδ : IsMIntegralCurveOn δ (normalizedInwardField f hBC) (Icc 0 T))
    (hI : ∀ t ∈ Ioo 0 T, boundaryModel.IsInteriorPoint (γ t))
    (h0 : γ 0 = δ 0) : EqOn γ δ (Icc 0 T) := by
  obtain ⟨η,hη,hηT,hEqη⟩ := exists_initial_oneSided_eqOn f hBC γ δ hT hγ hδ h0
  have ht0 : η/2 ∈ Ioo 0 T := ⟨by linarith,by linarith⟩
  have hEq0 : γ (η/2) = δ (η/2) := hEqη ⟨by linarith,by linarith⟩
  have hV := (normalizedInwardField_contMDiff f hBC).of_le (by norm_num : (1 : ℕ∞ω) ≤ ∞)
  have hEq := isMIntegralCurveOn_Ioo_eqOn_of_contMDiff ht0 hI hV
    (hγ.mono Ioo_subset_Icc_self) (hδ.mono Ioo_subset_Icc_self) hEq0
  apply hEq.of_subset_closure hγ.continuousOn hδ.continuousOn Ioo_subset_Icc_self
  rw [closure_Ioo hT.ne]

/-- Actual two generated chart patches agree for their ENTIRE common positive-time interval. -/
theorem localCurve_overlap
    (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯) (hBC : RelativeBoundaryConditions f)
    (p r q : Boundary (S := S)) (hpq : q ∈ localBoundarySet f hBC p)
    (hrq : q ∈ localBoundarySet f hBC r) {T : ℝ} (hT : 0 < T)
    (hTp : T ≤ 2*localTime f hBC p) (hTr : T ≤ 2*localTime f hBC r) :
    EqOn (fun t => localCurve f hBC p (q,t)) (fun t => localCurve f hBC r (q,t)) (Icc 0 T) := by
  apply oneSided_curves_eqOn_of_interior f hBC _ _ hT
    ((localCurve_isMIntegralCurveOn f hBC p q hpq).mono (fun t ht => ⟨ht.1,ht.2.trans hTp⟩))
    ((localCurve_isMIntegralCurveOn f hBC r q hrq).mono (fun t ht => ⟨ht.1,ht.2.trans hTr⟩))
  · intro t ht
    exact localCurve_isInteriorPoint f hBC p q hpq ⟨ht.1,ht.2.le.trans hTp⟩
  · rw [localCurve_zero f hBC p q hpq,localCurve_zero f hBC r q hrq]


private theorem exists_finite_boundary_cover
    (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯) (hBC : RelativeBoundaryConditions f) :
    ∃ t : Finset (Boundary (S := S)),
      (univ : Set (Boundary (S := S))) ⊆ ⋃ p ∈ t, localBoundarySet f hBC p := by
  classical
  let _ : CompactSpace (Boundary (S := S)) :=
    isCompact_iff_compactSpace.mp
      (boundaryModel.isClosed_boundary (by norm_num : (∞ : ℕ∞ω) ≠ 0)).isCompact
  apply isCompact_univ.elim_finite_subcover (localBoundarySet f hBC) (localBoundarySet_isOpen f hBC)
  intro q _
  exact mem_iUnion.mpr ⟨q,localBoundarySet_self f hBC q⟩

/-- Actual finite centers cover the entire original intrinsic boundary; empty boundary is allowed. -/
def finiteBoundaryCenters
    (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯) (hBC : RelativeBoundaryConditions f) : Finset (Boundary (S := S)) :=
  (exists_finite_boundary_cover f hBC).choose

theorem finiteBoundaryCenters_cover
    (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯) (hBC : RelativeBoundaryConditions f) (q : Boundary (S := S)) :
    ∃ p ∈ finiteBoundaryCenters f hBC, q ∈ localBoundarySet f hBC p := by
  have h := (exists_finite_boundary_cover f hBC).choose_spec (mem_univ q)
  rcases mem_iUnion.mp h with ⟨p,hp⟩
  rcases mem_iUnion.mp hp with ⟨hpt,hqp⟩
  exact ⟨p,hpt,hqp⟩

omit [TopologicalSpace S] [ChartedSpace HalfPlane S] [IsManifold boundaryModel ∞ S]
  [T2Space S] [CompactSpace S] in
private theorem finite_positive_lower_bound {α : Type*} (t : Finset α) (a : α → ℝ)
    (ha : ∀ p ∈ t, 0 < a p) : ∃ d : ℝ, 0 < d ∧ ∀ p ∈ t, d ≤ a p := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨1,by norm_num,by simp⟩
  | @insert p t hp ih =>
    obtain ⟨d,hd,hda⟩ := ih (fun q hq => ha q (Finset.mem_insert_of_mem hq))
    refine ⟨min d (a p),lt_min hd (ha p (Finset.mem_insert_self p t)),?_⟩
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hqt
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (hda q hqt)

private theorem exists_finite_uniform_time
    (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯) (hBC : RelativeBoundaryConditions f) :
    ∃ d : ℝ, 0 < d ∧ ∀ p ∈ finiteBoundaryCenters f hBC, d ≤ localTime f hBC p :=
  finite_positive_lower_bound (finiteBoundaryCenters f hBC) (localTime f hBC) (fun p _ => localTime_pos f hBC p)

/-- A genuine positive uniform time with extra buffer is generated by the actual finite cover.
The empty finite family still gives a positive d, without a nonexistent minimizer. -/
def uniformTime
    (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯) (hBC : RelativeBoundaryConditions f) : ℝ :=
  (exists_finite_uniform_time f hBC).choose / 8

theorem uniformTime_pos
    (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯) (hBC : RelativeBoundaryConditions f) : 0 < uniformTime f hBC :=
  div_pos (exists_finite_uniform_time f hBC).choose_spec.1 (by norm_num)

theorem uniformTime_lt_localTime
    (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯) (hBC : RelativeBoundaryConditions f)
    {p : Boundary (S := S)} (hp : p ∈ finiteBoundaryCenters f hBC) :
    2*uniformTime f hBC < localTime f hBC p := by
  have hd := (exists_finite_uniform_time f hBC).choose_spec.1
  have hdp := (exists_finite_uniform_time f hBC).choose_spec.2 p hp
  unfold uniformTime
  linarith

private def selectedCenter
    (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯) (hBC : RelativeBoundaryConditions f) (q : Boundary (S := S)) :
    Boundary (S := S) := (finiteBoundaryCenters_cover f hBC q).choose

private theorem selectedCenter_spec
    (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯) (hBC : RelativeBoundaryConditions f) (q : Boundary (S := S)) :
    selectedCenter f hBC q ∈ finiteBoundaryCenters f hBC ∧ q ∈ localBoundarySet f hBC (selectedCenter f hBC q) :=
  (finiteBoundaryCenters_cover f hBC q).choose_spec

/-- Literal global positive-time curve, using only actual finite-cover patches.
Patch independence and native regularity are proved through actual one-sided uniqueness. -/
def curve
    (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯) (hBC : RelativeBoundaryConditions f) (z : Boundary (S := S) × ℝ) : S :=
  localCurve f hBC (selectedCenter f hBC z.1) z

theorem curve_zero
    (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯) (hBC : RelativeBoundaryConditions f) (q : Boundary (S := S)) :
    curve f hBC (q,0) = q.1 := localCurve_zero f hBC _ q (selectedCenter_spec f hBC q).2

theorem curve_isMIntegralCurveOn
    (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯) (hBC : RelativeBoundaryConditions f) (q : Boundary (S := S)) :
    IsMIntegralCurveOn (fun t => curve f hBC (q,t)) (normalizedInwardField f hBC) (Icc 0 (2*uniformTime f hBC)) := by
  have hp := selectedCenter_spec f hBC q
  have hTime := uniformTime_lt_localTime f hBC hp.1
  have hPositive := uniformTime_pos f hBC
  exact (localCurve_isMIntegralCurveOn f hBC _ q hp.2).mono (fun t ht =>
    ⟨ht.1,ht.2.trans (by linarith)⟩)

theorem curve_value
    (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯) (hBC : RelativeBoundaryConditions f) (q : Boundary (S := S))
    {t : ℝ} (ht : t ∈ Icc 0 (2*uniformTime f hBC)) : f (curve f hBC (q,t)) = 1-t := by
  have hp := selectedCenter_spec f hBC q
  have hTime := uniformTime_lt_localTime f hBC hp.1
  have hPositive := uniformTime_pos f hBC
  exact localCurve_value f hBC _ q hp.2 ⟨ht.1,ht.2.trans (by linarith)⟩

theorem curve_isInteriorPoint
    (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯) (hBC : RelativeBoundaryConditions f) (q : Boundary (S := S))
    {t : ℝ} (ht : t ∈ Ioc 0 (2*uniformTime f hBC)) : boundaryModel.IsInteriorPoint (curve f hBC (q,t)) := by
  have hp := selectedCenter_spec f hBC q
  have hTime := uniformTime_lt_localTime f hBC hp.1
  have hPositive := uniformTime_pos f hBC
  exact localCurve_isInteriorPoint f hBC _ q hp.2 ⟨ht.1,ht.2.trans (by linarith)⟩

theorem curve_eq_localCurve
    (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯) (hBC : RelativeBoundaryConditions f)
    {p : Boundary (S := S)} (hp : p ∈ finiteBoundaryCenters f hBC)
    (q : Boundary (S := S)) (hq : q ∈ localBoundarySet f hBC p)
    {t : ℝ} (ht : t ∈ Icc 0 (2*uniformTime f hBC)) :
    curve f hBC (q,t) = localCurve f hBC p (q,t) := by
  have hSel := selectedCenter_spec f hBC q
  have hTs := uniformTime_lt_localTime f hBC hSel.1
  have hTp := uniformTime_lt_localTime f hBC hp
  have hPositive := uniformTime_pos f hBC
  exact localCurve_overlap f hBC (selectedCenter f hBC q) p q hSel.2 hq
    (mul_pos (by norm_num : (0 : ℝ) < 2) (uniformTime_pos f hBC)) (by linarith) (by linarith) ht

/-- The entire actual boundary-time product has genuine native C∞, including both
native Icc endpoint charts. Local agreement, not a smooth selector assumption, gives the proof. -/
theorem curve_interval_contMDiff
    (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯) (hBC : RelativeBoundaryConditions f)
    {T : ℝ} (hT : 0 < T) (hTτ : T ≤ 2*uniformTime f hBC) :
    letI := nativeBoundaryChartedSpace (S := S)
    letI : Fact (0 < T) := ⟨hT⟩
    ContMDiff (𝓘(ℝ).prod (𝓡∂ 1)) boundaryModel ∞
      (fun z : Boundary (S := S) × ↥(Icc 0 T) => curve f hBC (z.1,z.2.val)) := by
  let _ := nativeBoundaryChartedSpace (S := S)
  let _ : Fact (0 < T) := ⟨hT⟩
  intro z
  obtain ⟨p,hp,hzp⟩ := finiteBoundaryCenters_cover f hBC z.1
  have hTp := uniformTime_lt_localTime f hBC hp
  have hTlocal : T ≤ 2*localTime f hBC p := hTτ.trans (by linarith)
  have hOpen : IsOpen (Prod.fst ⁻¹' localBoundarySet f hBC p : Set (Boundary (S := S) × ↥(Icc 0 T))) :=
    (localBoundarySet_isOpen f hBC p).preimage continuous_fst
  have hLocal := ((localCurve_interval_contMDiffOn f hBC p hT hTlocal) z hzp).contMDiffAt (hOpen.mem_nhds hzp)
  have hEq : (fun w : Boundary (S := S) × ↥(Icc 0 T) => curve f hBC (w.1,w.2.val)) =ᶠ[𝓝 z]
      (fun w => localCurve f hBC p (w.1,w.2.val)) := by
    filter_upwards [hOpen.mem_nhds hzp] with w hw
    exact curve_eq_localCurve f hBC hp w.1 hw ⟨w.2.property.1,w.2.property.2.trans hTτ⟩
  exact hLocal.congr_of_eventuallyEq hEq


/-- True global source uniqueness, on the smaller interval inside the actual time buffer.
The original surface is never treated as boundaryless. -/
theorem curve_injOn
    (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯) (hBC : RelativeBoundaryConditions f) :
    InjOn (curve f hBC) ((univ : Set (Boundary (S := S))) ×ˢ Icc 0 (uniformTime f hBC)) := by
  rintro ⟨p,t⟩ ht ⟨q,s⟩ hs hEq
  have hu := uniformTime_pos f hBC
  have htFull : t ∈ Icc 0 (2*uniformTime f hBC) := ⟨ht.2.1,by linarith [ht.2.2]⟩
  have hsFull : s ∈ Icc 0 (2*uniformTime f hBC) := ⟨hs.2.1,by linarith [hs.2.2]⟩
  have hTime : t = s := by
    have hv := congrArg f hEq
    rw [curve_value f hBC p htFull,curve_value f hBC q hsFull] at hv
    linarith
  subst s
  have hpq : p = q := by
    apply Subtype.ext
    by_cases hz : t = 0
    · subst t
      simpa only [curve_zero] using hEq
    · have htPos : 0 < t := lt_of_le_of_ne ht.2.1 (Ne.symm hz)
      have htInterior : t ∈ Ioo 0 (2*uniformTime f hBC) := ⟨htPos,by linarith [ht.2.2]⟩
      have hγ := curve_isMIntegralCurveOn f hBC p
      have hδ := curve_isMIntegralCurveOn f hBC q
      have hV := (normalizedInwardField_contMDiff f hBC).of_le (by norm_num : (1 : ℕ∞ω) ≤ ∞)
      have hOpen := isMIntegralCurveOn_Ioo_eqOn_of_contMDiff htInterior
        (fun r hr => curve_isInteriorPoint f hBC p ⟨hr.1,hr.2.le⟩) hV
        (hγ.mono Ioo_subset_Icc_self) (hδ.mono Ioo_subset_Icc_self) hEq
      have hClosed : EqOn (fun r => curve f hBC (p,r)) (fun r => curve f hBC (q,r))
          (Icc 0 (2*uniformTime f hBC)) := by
        apply hOpen.of_subset_closure hγ.continuousOn hδ.continuousOn Ioo_subset_Icc_self
        rw [closure_Ioo (by linarith : (0 : ℝ) ≠ 2*uniformTime f hBC)]
      simpa only [curve_zero] using hClosed (show (0 : ℝ) ∈ Icc 0 (2*uniformTime f hBC) from ⟨le_rfl,by linarith⟩)
  exact Prod.ext hpq rfl

omit [TopologicalSpace S] [ChartedSpace HalfPlane S] [IsManifold boundaryModel ∞ S]
  [T2Space S] [CompactSpace S] in
/-- The literal differential of the joint ambient flow at time zero.
Both initial-point and time columns come from actual true-domain derivatives. -/
theorem ambientFlow_hasFDerivAt_zero {F : Plane → Plane} (hF : ContDiff ℝ ∞ F) (x : Plane) :
    HasFDerivAt (ambientFlow F)
      ((ContinuousLinearMap.fst ℝ Plane ℝ) + (ContinuousLinearMap.snd ℝ Plane ℝ).smulRight (F x)) (x,0) := by
  have hSmooth := ((ambientFlow_contDiffOn hF) (x,0) (ambientFlow_zero_mem_domain hF x)).contDiffAt
    ((ambientFlowDomain_isOpen hF).mem_nhds (ambientFlow_zero_mem_domain hF x))
  have hD : HasFDerivAt (ambientFlow F) (fderiv ℝ (ambientFlow F) (x,0)) (x,0) :=
    (hSmooth.differentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0)).hasFDerivAt
  have hInitial := hD.comp x (hasFDerivAt_prodMk_left (𝕜 := ℝ) x (0 : ℝ))
  have hInitialId : HasFDerivAt (fun y : Plane => ambientFlow F (y,0)) (ContinuousLinearMap.id ℝ Plane) x := by
    exact (hasFDerivAt_id x).congr_of_eventuallyEq
      (Filter.Eventually.of_forall (fun y => ambientFlow_zero hF y))
  have hInitialEq := hInitial.unique hInitialId
  have hTime := hD.comp (0 : ℝ) (hasFDerivAt_prodMk_right (𝕜 := ℝ) x (0 : ℝ))
  have hTimeEq := hTime.unique (ambientFlow_hasDerivAt hF x (ambientFlow_zero_mem_domain hF x)).hasFDerivAt
  rw [ambientFlow_zero hF x] at hTimeEq
  have hCLM : fderiv ℝ (ambientFlow F) (x,0) =
      (ContinuousLinearMap.fst ℝ Plane ℝ) + (ContinuousLinearMap.snd ℝ Plane ℝ).smulRight (F x) := by
    apply ContinuousLinearMap.ext
    intro w
    have hA := congrArg (fun L : Plane →L[ℝ] Plane => L w.1) hInitialEq
    have hB := congrArg (fun L : ℝ →L[ℝ] Plane => L w.2) hTimeEq
    change fderiv ℝ (ambientFlow F) (x,0) (w.1,0) = w.1 at hA
    change fderiv ℝ (ambientFlow F) (x,0) (0,w.2) = w.2 • F x at hB
    change fderiv ℝ (ambientFlow F) (x,0) w = w.1 + w.2 • F x
    have hSplit : w = (w.1,0) + (0,w.2) := by simp
    calc
      fderiv ℝ (ambientFlow F) (x,0) w = fderiv ℝ (ambientFlow F) (x,0) ((w.1,0) + (0,w.2)) := congrArg _ hSplit
      _ = fderiv ℝ (ambientFlow F) (x,0) (w.1,0) + fderiv ℝ (ambientFlow F) (x,0) (0,w.2) := map_add _ _ _
      _ = w.1 + w.2 • F x := by rw [hA,hB]
  rw [←hCLM]
  exact hD



section AmbientCoordinates
omit [TopologicalSpace S] [ChartedSpace HalfPlane S] [IsManifold boundaryModel ∞ S]
  [T2Space S] [CompactSpace S]

/-- Literal affine boundary-line input, keeping the true product and Euclidean norms. -/
def transverseInput (a : ℝ) (z : ℝ × ℝ) : Plane × ℝ :=
  ((z.1+a) • tangentVector,z.2)

def transverseMap (F : Plane → Plane) (a : ℝ) (z : ℝ × ℝ) : Plane :=
  ambientFlow F (transverseInput a z)

def transverseDomain (F : Plane → Plane) (a : ℝ) : Set (ℝ × ℝ) :=
  transverseInput a ⁻¹' ambientFlowDomain F

theorem transverseInput_contDiff (a : ℝ) : ContDiff ℝ ∞ (transverseInput a) := by
  unfold transverseInput
  fun_prop

theorem transverseDomain_isOpen {F : Plane → Plane} (hF : ContDiff ℝ ∞ F) (a : ℝ) :
    IsOpen (transverseDomain F a) :=
  (ambientFlowDomain_isOpen hF).preimage (transverseInput_contDiff a).continuous

theorem transverseMap_contDiffOn {F : Plane → Plane} (hF : ContDiff ℝ ∞ F) (a : ℝ) :
    ContDiffOn ℝ ∞ (transverseMap F a) (transverseDomain F a) :=
  (ambientFlow_contDiffOn hF).comp (transverseInput_contDiff a).contDiffOn (fun _ hz => hz)

/-- The actual time-normal frame, with explicit inverse coordinates.
The source order is (tangent parameter,time); no orientation conclusion is inferred. -/
def transverseFrame (v : Plane) (hv : v 0 ≠ 0) : (ℝ × ℝ) ≃L[ℝ] Plane := by
  let A : (ℝ × ℝ) →L[ℝ] Plane :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight tangentVector +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight v
  let B : Plane →L[ℝ] (ℝ × ℝ) :=
    (tangentCoordinate - (v 1 / v 0) • normalCoordinate).prod ((v 0)⁻¹ • normalCoordinate)
  apply ContinuousLinearEquiv.equivOfInverse A B
  · rintro ⟨a,b⟩
    apply Prod.ext
    · simp [A,B,tangentCoordinate,normalCoordinate]
      field_simp
      ring
    · simp [A,B,tangentCoordinate,normalCoordinate]
      field_simp
  · intro w
    ext i
    fin_cases i <;> simp [A,B,tangentCoordinate,normalCoordinate]
    all_goals field_simp
    all_goals ring

@[simp] theorem transverseFrame_apply (v : Plane) (hv : v 0 ≠ 0) (z : ℝ × ℝ) :
    transverseFrame v hv z = z.1 • tangentVector + z.2 • v := rfl

theorem transverseMap_hasFDerivAt_zero {F : Plane → Plane} (hF : ContDiff ℝ ∞ F)
    (a s : ℝ) (hNormal : F ((s+a) • tangentVector) 0 ≠ 0) :
    HasFDerivAt (transverseMap F a)
      (transverseFrame (F ((s+a) • tangentVector)) hNormal).toContinuousLinearMap (s,0) := by
  have hInput : HasFDerivAt (transverseInput a)
      (((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight tangentVector).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) (s,0) := by
    exact (((hasFDerivAt_fst (p := (s,(0 : ℝ)))).add_const a).smul_const tangentVector).prodMk hasFDerivAt_snd
  have hD := (ambientFlow_hasFDerivAt_zero hF ((s+a) • tangentVector)).comp (s,0) hInput
  convert! hD using 1

/-- Actual restarted flow-domain membership, with every maximal-time guard explicit. -/
theorem ambientFlow_restart_domain {F : Plane → Plane} (hF : ContDiff ℝ ∞ F)
    {x : Plane} {t : ℝ} (ht : (x,t) ∈ ambientFlowDomain F) (s : ℝ) :
    (ambientFlow F (x,t),s) ∈ ambientFlowDomain F ↔ (x,t+s) ∈ ambientFlowDomain F :=
  TauCeti.mem_maximalIntegralCurveInterval_maximalIntegralCurve_iff
    ((ambientVectorField_contMDiff hF).of_le (by norm_num : (1 : ℕ∞ω) ≤ ∞)) ht

theorem ambientFlow_restart {F : Plane → Plane} (hF : ContDiff ℝ ∞ F)
    {x : Plane} {t s : ℝ} (ht : (x,t) ∈ ambientFlowDomain F)
    (hts : (x,t+s) ∈ ambientFlowDomain F) :
    ambientFlow F (x,t+s) = ambientFlow F (ambientFlow F (x,t),s) :=
  TauCeti.maximalIntegralCurve_add
    ((ambientVectorField_contMDiff hF).of_le (by norm_num : (1 : ℕ∞ω) ≤ ∞)) ht hts

theorem ambientFlow_back_domain {F : Plane → Plane} (hF : ContDiff ℝ ∞ F)
    {x : Plane} {t : ℝ} (ht : (x,t) ∈ ambientFlowDomain F) :
    (ambientFlow F (x,t),-t) ∈ ambientFlowDomain F :=
  (ambientFlow_restart_domain hF ht (-t)).mpr (by simpa using ambientFlow_zero_mem_domain hF x)

theorem ambientFlow_back {F : Plane → Plane} (hF : ContDiff ℝ ∞ F)
    {x : Plane} {t : ℝ} (ht : (x,t) ∈ ambientFlowDomain F) :
    ambientFlow F (ambientFlow F (x,t),-t) = x := by
  rw [←ambientFlow_restart hF ht (by simpa using ambientFlow_zero_mem_domain hF x)]
  simp only [add_neg_cancel,ambientFlow_zero hF]


/-- Fixed-time ambient flow is genuinely smooth only at true maximal-domain points. -/
theorem ambientFlow_fixedTime_contDiffAt {F : Plane → Plane} (hF : ContDiff ℝ ∞ F)
    {x : Plane} {t : ℝ} (ht : (x,t) ∈ ambientFlowDomain F) :
    ContDiffAt ℝ ∞ (fun y : Plane => ambientFlow F (y,t)) x := by
  have hFlow := ((ambientFlow_contDiffOn hF) (x,t) ht).contDiffAt
    ((ambientFlowDomain_isOpen hF).mem_nhds ht)
  exact hFlow.comp x ((contDiff_id.prodMk contDiff_const).contDiffAt)

/-- Actual inverse-time flow proves an invertible fixed-time differential.
Neither a global flow domain nor a surface boundaryless instance is assumed. -/
theorem ambientFlow_fixedTime_exists_deriv_equiv {F : Plane → Plane} (hF : ContDiff ℝ ∞ F)
    {x : Plane} {t : ℝ} (ht : (x,t) ∈ ambientFlowDomain F) :
    ∃ A : Plane ≃L[ℝ] Plane, HasFDerivAt (fun y : Plane => ambientFlow F (y,t)) A.toContinuousLinearMap x := by
  let g : Plane → Plane := fun y => ambientFlow F (y,t)
  let k : Plane → Plane := fun y => ambientFlow F (y,-t)
  let A : Plane →L[ℝ] Plane := fderiv ℝ g x
  let B : Plane →L[ℝ] Plane := fderiv ℝ k (g x)
  have hA : HasFDerivAt g A x := (ambientFlow_fixedTime_contDiffAt hF ht).differentiableAt (by simp) |>.hasFDerivAt
  have hBackDom := ambientFlow_back_domain hF ht
  have hB : HasFDerivAt k B (g x) := (ambientFlow_fixedTime_contDiffAt hF hBackDom).differentiableAt (by simp) |>.hasFDerivAt
  have hBack : k (g x) = x := ambientFlow_back hF ht
  have hForwardNhds : {y : Plane | (y,t) ∈ ambientFlowDomain F} ∈ 𝓝 x :=
    ((ambientFlowDomain_isOpen hF).preimage (by fun_prop)).mem_nhds ht
  have hBackwardNhds : {y : Plane | (y,-t) ∈ ambientFlowDomain F} ∈ 𝓝 (g x) :=
    ((ambientFlowDomain_isOpen hF).preimage (by fun_prop)).mem_nhds hBackDom
  have hKG : (fun y : Plane => y) =ᶠ[𝓝 x] (k ∘ g) := by
    filter_upwards [hForwardNhds] with y hy
    exact (ambientFlow_back hF hy).symm
  have hGK : (fun y : Plane => y) =ᶠ[𝓝 (g x)] (g ∘ k) := by
    filter_upwards [hBackwardNhds] with y hy
    simpa only [g,k,Function.comp_apply,neg_neg] using (ambientFlow_back hF hy).symm
  have hBA := ((hB.comp x hA).congr_of_eventuallyEq hKG).unique (hasFDerivAt_id x)
  have hAback : HasFDerivAt g A (k (g x)) := by simpa only [hBack] using hA
  have hAB := ((hAback.comp (g x) hB).congr_of_eventuallyEq hGK).unique (hasFDerivAt_id (g x))
  let e : Plane ≃L[ℝ] Plane := ContinuousLinearEquiv.equivOfInverse A B
    (fun w => by simpa only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply] using congrArg (fun L : Plane →L[ℝ] Plane => L w) hBA)
    (fun w => by simpa only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply] using congrArg (fun L : Plane →L[ℝ] Plane => L w) hAB)
  exact ⟨e,hA⟩


/-- Every actual transverse point has an invertible differential, obtained from the
zero-time frame and genuine restarted ambient flow. -/
theorem transverseMap_exists_deriv_equiv {F : Plane → Plane} (hF : ContDiff ℝ ∞ F)
    (a : ℝ) (z : ℝ × ℝ) (hDom : z ∈ transverseDomain F a)
    (hNormal : F ((z.1+a) • tangentVector) 0 ≠ 0) :
    ∃ A : (ℝ × ℝ) ≃L[ℝ] Plane, HasFDerivAt (transverseMap F a) A.toContinuousLinearMap z := by
  rcases z with ⟨s,t⟩
  let x : Plane := (s+a) • tangentVector
  let e0 := transverseFrame (F x) hNormal
  obtain ⟨A,hA⟩ := ambientFlow_fixedTime_exists_deriv_equiv hF hDom
  have hZero : transverseMap F a (s,0) = x := ambientFlow_zero hF x
  have hA0 : HasFDerivAt (fun y : Plane => ambientFlow F (y,t)) A.toContinuousLinearMap
      (transverseMap F a (s,0)) := by simpa only [hZero] using hA
  have hFrame := transverseMap_hasFDerivAt_zero hF a s hNormal
  let E : (ℝ × ℝ) ≃L[ℝ] Plane := e0.trans A
  have hComp : HasFDerivAt (fun w : ℝ × ℝ => ambientFlow F (transverseMap F a w,t))
      E.toContinuousLinearMap (s,0) := hA0.comp (s,0) hFrame
  let shift : (ℝ × ℝ) → (ℝ × ℝ) := fun w => (w.1,w.2-t)
  have hShift : HasFDerivAt shift (ContinuousLinearMap.id ℝ (ℝ × ℝ)) (s,t) := by
    convert! (hasFDerivAt_fst (𝕜 := ℝ) (p := (s,t))).prodMk ((hasFDerivAt_snd (𝕜 := ℝ) (p := (s,t))).sub_const t) using 1
  have hComp0 : HasFDerivAt (fun w : ℝ × ℝ => ambientFlow F (transverseMap F a w,t))
      E.toContinuousLinearMap (shift (s,t)) := by simpa only [shift,sub_self] using hComp
  have hD : HasFDerivAt (fun w : ℝ × ℝ => ambientFlow F (transverseMap F a (shift w),t))
      E.toContinuousLinearMap (s,t) := by
    convert! hComp0.comp (s,t) hShift using 1

  have hShiftContinuous : Continuous shift := by fun_prop
  have hShiftDom : shift (s,t) ∈ transverseDomain F a := by
    change ((s+a) • tangentVector,t-t) ∈ ambientFlowDomain F
    simpa using ambientFlow_zero_mem_domain hF ((s+a) • tangentVector)
  have hNearShift : shift ⁻¹' transverseDomain F a ∈ 𝓝 (s,t) :=
    ((transverseDomain_isOpen hF a).preimage hShiftContinuous).mem_nhds hShiftDom
  have hNearDom := (transverseDomain_isOpen hF a).mem_nhds hDom
  have hEq : transverseMap F a =ᶠ[𝓝 (s,t)]
      (fun w : ℝ × ℝ => ambientFlow F (transverseMap F a (shift w),t)) := by
    filter_upwards [hNearShift,hNearDom] with w hwShift hw
    have hOld : ((w.1+a) • tangentVector,w.2-t) ∈ ambientFlowDomain F := hwShift
    have hNew : ((w.1+a) • tangentVector,(w.2-t)+t) ∈ ambientFlowDomain F := by
      change ((w.1+a) • tangentVector,w.2) ∈ ambientFlowDomain F at hw
      simpa only [sub_add_cancel] using hw
    simpa only [transverseMap,transverseInput,shift,sub_add_cancel] using ambientFlow_restart hF hOld hNew
  exact ⟨E,hD.congr_of_eventuallyEq hEq⟩

/-- Genuine Euclidean local inverse with C∞ on its ENTIRE target. The source is
restricted to actual maximal-domain and nonzero-normal points before using the IFT. -/
theorem exists_transverse_openPartialHomeomorph {F : Plane → Plane} (hF : ContDiff ℝ ∞ F)
    (a : ℝ) (z : ℝ × ℝ) (hDom : z ∈ transverseDomain F a)
    (hNormal : F ((z.1+a) • tangentVector) 0 ≠ 0) :
    ∃ e : OpenPartialHomeomorph (ℝ × ℝ) Plane,
      (e : (ℝ × ℝ) → Plane) = transverseMap F a ∧ z ∈ e.source ∧
      (∀ w ∈ e.source, w ∈ transverseDomain F a ∧ F ((w.1+a) • tangentVector) 0 ≠ 0) ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target := by
  obtain ⟨A,hA⟩ := transverseMap_exists_deriv_equiv hF a z hDom hNormal
  have hSmooth := ((transverseMap_contDiffOn hF a) z hDom).contDiffAt
    ((transverseDomain_isOpen hF a).mem_nhds hDom)
  let e0 := hSmooth.toOpenPartialHomeomorph (transverseMap F a) hA (by simp)
  let N : Set (ℝ × ℝ) := transverseDomain F a ∩ {w | F ((w.1+a) • tangentVector) 0 ≠ 0}
  have hN : IsOpen N := (transverseDomain_isOpen hF a).inter
    (isOpen_ne.preimage (show Continuous (fun w : ℝ × ℝ => F ((w.1+a) • tangentVector) 0) by fun_prop))
  let e := e0.restrOpen N hN
  have hSource : ∀ w ∈ e.source, w ∈ transverseDomain F a ∧ F ((w.1+a) • tangentVector) 0 ≠ 0 :=
    fun _ hw => hw.2
  refine ⟨e,rfl,⟨hSmooth.mem_toOpenPartialHomeomorph_source hA (by simp),hDom,hNormal⟩,hSource,?_,?_⟩
  · exact (transverseMap_contDiffOn hF a).mono (fun w hw => (hSource w hw).1)
  · intro y hy
    have hInv := hSource (e.symm y) (e.map_target hy)
    obtain ⟨B,hB⟩ := transverseMap_exists_deriv_equiv hF a (e.symm y) hInv.1 hInv.2
    have hC := ((transverseMap_contDiffOn hF a) (e.symm y) hInv.1).contDiffAt
      ((transverseDomain_isOpen hF a).mem_nhds hInv.1)
    exact (e.contDiffAt_symm hy hB hC).contDiffWithinAt

end AmbientCoordinates


/-- Actual affine initial-line clocks in one frozen original chart. -/
private def localInitialLineSet
    (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯) (hBC : RelativeBoundaryConditions f)
    (p : Boundary (S := S)) : Set ℝ :=
  (boundaryChart p).target ∩ (fun s : ℝ => (s+boundaryOffset p) • tangentVector) ⁻¹' localInitialSet f hBC p

private theorem localInitialLineSet_isOpen
    (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯) (hBC : RelativeBoundaryConditions f)
    (p : Boundary (S := S)) : IsOpen (localInitialLineSet f hBC p) :=
  (boundaryChart p).open_target.inter ((localTube_spec f hBC p).1.preimage (by fun_prop))

omit [T2Space S] [CompactSpace S] in
/-- Literal line equality for actual boundary points in the original chart source. -/
theorem localBoundary_line
    (p q : Boundary (S := S)) (hq : q.1 ∈ (chartAt HalfPlane p.1).source) :
    ((boundaryChart p q)+boundaryOffset p) • tangentVector = extChartAt boundaryModel p.1 q.1 := by
  have h := congrArg (fun w : HalfPlane => boundaryModel w) (boundaryLine_boundaryCoordinate p q hq)
  simpa only [boundaryLine,boundaryChart_apply,extChartAt,OpenPartialHomeomorph.extend_coe,
    Function.comp_apply,modelWithCornersEuclideanHalfSpace_apply] using h

private theorem localInitialLineSet_from_boundary
    (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯) (hBC : RelativeBoundaryConditions f)
    (p q : Boundary (S := S)) (hq : q ∈ localBoundarySet f hBC p) :
    boundaryChart p q ∈ localInitialLineSet f hBC p := by
  refine ⟨(boundaryChart p).map_source hq.1,?_⟩
  change ((boundaryChart p q)+boundaryOffset p) • tangentVector ∈ localInitialSet f hBC p
  rw [localBoundary_line p q hq.1]
  exact hq.2

private theorem localInitialLineSet_to_boundary
    (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯) (hBC : RelativeBoundaryConditions f)
    (p : Boundary (S := S)) {s : ℝ} (hs : s ∈ localInitialLineSet f hBC p) :
    (boundaryChart p).symm s ∈ localBoundarySet f hBC p ∧
      extChartAt boundaryModel p.1 ((boundaryChart p).symm s).1 = (s+boundaryOffset p) • tangentVector := by
  have hSource := (boundaryChart p).map_target hs.1
  have hLine := localBoundary_line p ((boundaryChart p).symm s) hSource
  rw [(boundaryChart p).right_inv hs.1] at hLine
  refine ⟨⟨hSource,?_⟩,hLine.symm⟩
  change extChartAt boundaryModel p.1 ((boundaryChart p).symm s).1 ∈ localInitialSet f hBC p
  rw [←hLine]
  exact hs.2

private theorem local_transverse_mem_halfSpace_iff
    (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯) (hBC : RelativeBoundaryConditions f)
    {p : Boundary (S := S)} (hp : p ∈ finiteBoundaryCenters f hBC)
    {s t : ℝ} (hs : s ∈ localInitialLineSet f hBC p)
    (ht : t ∈ Ioo (-uniformTime f hBC) (uniformTime f hBC)) :
    transverseMap (localPatchField f hBC p) (boundaryOffset p) (s,t) ∈ range boundaryModel ↔ 0 ≤ t := by
  have hu := uniformTime_pos f hBC
  have hτ := localTime_pos f hBC p
  have hBound := uniformTime_lt_localTime f hBC hp
  have htFull : t ∈ Icc (-2*localTime f hBC p) (2*localTime f hBC p) :=
    ⟨by linarith [ht.1],by linarith [ht.2]⟩
  exact ambientFlow_mem_halfSpace_iff (localPatch_spec f hBC p).2.2.2.1 _
    (localPatch_spec f hBC p).2.2.2.2.2.2 ((s+boundaryOffset p) • tangentVector)
    (by simp) _ hτ ((localTube_spec f hBC p).2.2.2 _ hs.2) htFull

/-- Actual local Euclidean collar inverse, with full source/time guards and whole
inverse infinity. Half-space membership is derived from the genuine signed ambient tube. -/
theorem exists_local_collar_inverse
    (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯) (hBC : RelativeBoundaryConditions f)
    {p : Boundary (S := S)} (hp : p ∈ finiteBoundaryCenters f hBC)
    (q : Boundary (S := S)) (hq : q ∈ localBoundarySet f hBC p) :
    ∃ e : OpenPartialHomeomorph (ℝ × ℝ) Plane,
      (e : (ℝ × ℝ) → Plane) = transverseMap (localPatchField f hBC p) (boundaryOffset p) ∧
      (boundaryChart p q,0) ∈ e.source ∧
      (∀ w ∈ e.source, w.1 ∈ localInitialLineSet f hBC p ∧
        w.2 ∈ Ioo (-uniformTime f hBC) (uniformTime f hBC)) ∧
      (∀ y ∈ e.target, y ∈ range boundaryModel ↔ 0 ≤ (e.symm y).2) ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target := by
  have hInit := localInitialLineSet_from_boundary f hBC p q hq
  have hu := uniformTime_pos f hBC
  let F := localPatchField f hBC p
  let a := boundaryOffset p
  let z : ℝ × ℝ := (boundaryChart p q,0)
  have hF : ContDiff ℝ ∞ F := (localPatch_spec f hBC p).2.2.2.1
  have hDom : z ∈ transverseDomain F a := ambientFlow_zero_mem_domain hF _
  have hTube0 := (localTube_spec f hBC p).2.2.2 _ hInit.2 (0 : ℝ)
    (by constructor <;> linarith [localTime_pos f hBC p])
  have hNormal : F ((z.1+a) • tangentVector) 0 ≠ 0 := by
    apply ne_of_gt
    apply (localPatch_spec f hBC p).2.2.2.2.2.2
    simpa only [F,a,z,ambientFlow_zero (localPatch_spec f hBC p).2.2.2.1] using hTube0.2
  obtain ⟨e0,he0,hze0,heSource,heSmooth,heInverse⟩ := exists_transverse_openPartialHomeomorph hF a z hDom hNormal
  let N : Set (ℝ × ℝ) := localInitialLineSet f hBC p ×ˢ Ioo (-uniformTime f hBC) (uniformTime f hBC)
  have hN : IsOpen N := (localInitialLineSet_isOpen f hBC p).prod isOpen_Ioo
  let e := e0.restrOpen N hN
  have hSource : ∀ w ∈ e.source, w.1 ∈ localInitialLineSet f hBC p ∧
      w.2 ∈ Ioo (-uniformTime f hBC) (uniformTime f hBC) := fun _ hw => hw.2
  refine ⟨e,he0,⟨hze0,hInit,⟨by linarith,hu⟩⟩,hSource,?_,?_,?_⟩
  · intro y hy
    have hw := hSource (e.symm y) (e.map_target hy)
    have hSign := local_transverse_mem_halfSpace_iff f hBC hp hw.1 hw.2
    have hCoe : (e : (ℝ × ℝ) → Plane) = transverseMap F a := he0
    rw [←hCoe] at hSign
    change e (e.symm y) ∈ range boundaryModel ↔ 0 ≤ (e.symm y).2 at hSign
    rw [e.right_inv hy] at hSign
    exact hSign
  · exact heSmooth.mono (fun _ hw => hw.1)
  · exact heInverse.mono (fun _ hy => hy.1)


/-- A genuine ORIGINAL-open neighbourhood of every actual boundary point is in
our generated positive-time image. The ambient inverse is used only on H. -/
theorem exists_original_boundary_open_image
    (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯) (hBC : RelativeBoundaryConditions f)
    (q : Boundary (S := S)) :
    ∃ O : Set S, IsOpen O ∧ q.1 ∈ O ∧
      ∀ r ∈ O, ∃ (q' : Boundary (S := S)) (t : ℝ),
        t ∈ Ico 0 (uniformTime f hBC) ∧ curve f hBC (q',t) = r := by
  obtain ⟨p,hp,hqp⟩ := finiteBoundaryCenters_cover f hBC q
  obtain ⟨e,he,hBase,hGuard,hHalf,hSmooth,hInverse⟩ := exists_local_collar_inverse f hBC hp q hqp
  let O : Set S := (chartAt HalfPlane p.1).source ∩ (extChartAt boundaryModel p.1) ⁻¹' e.target
  have hO : IsOpen O := (chartAt HalfPlane p.1).isOpen_extend_preimage (I := boundaryModel) e.open_target
  have hBaseImage : e (boundaryChart p q,0) = extChartAt boundaryModel p.1 q.1 := by
    rw [he]
    change ambientFlow (localPatchField f hBC p) (((boundaryChart p q)+boundaryOffset p) • tangentVector,0) = _
    rw [ambientFlow_zero (localPatch_spec f hBC p).2.2.2.1,localBoundary_line p q hqp.1]
  refine ⟨O,hO,⟨hqp.1,?_⟩,?_⟩
  · change extChartAt boundaryModel p.1 q.1 ∈ e.target
    rw [←hBaseImage]
    exact e.map_source hBase
  · intro r hr
    let w := e.symm (extChartAt boundaryModel p.1 r)
    have hwSource : w ∈ e.source := e.map_target hr.2
    have hwGuard := hGuard w hwSource
    have hRange : extChartAt boundaryModel p.1 r ∈ range boundaryModel := ⟨chartAt HalfPlane p.1 r,rfl⟩
    have htNonneg : 0 ≤ w.2 := (hHalf _ hr.2).mp hRange
    have ht : w.2 ∈ Ico 0 (uniformTime f hBC) := ⟨htNonneg,hwGuard.2.2⟩
    let q' : Boundary (S := S) := (boundaryChart p).symm w.1
    have hInit := localInitialLineSet_to_boundary f hBC p hwGuard.1
    have hu := uniformTime_pos f hBC
    have hTime : w.2 ∈ Icc 0 (2*uniformTime f hBC) := ⟨ht.1,by linarith [ht.2]⟩
    have hTimeLocal : w.2 ∈ Icc 0 (2*localTime f hBC p) :=
      ⟨ht.1,by linarith [ht.2,uniformTime_lt_localTime f hBC hp]⟩
    have hPlane : localPlaneCurve f hBC p (q',w.2) = extChartAt boundaryModel p.1 r := by
      change ambientFlow (localPatchField f hBC p) (extChartAt boundaryModel p.1 q'.1,w.2) = _
      rw [hInit.2]
      change transverseMap (localPatchField f hBC p) (boundaryOffset p) w = _
      rw [←he]
      exact e.right_inv hr.2
    have hNative : localCurve f hBC p (q',w.2) = r := by
      apply (extChartAt boundaryModel p.1).injOn
      · simpa only [extChartAt_source] using localCurve_mem_source f hBC p q' hInit.1 hTimeLocal
      · simpa only [extChartAt_source] using hr.1
      · exact (localCurve_forward f hBC p q' hInit.1 hTimeLocal).trans hPlane
    exact ⟨q',w.2,ht,(curve_eq_localCurve f hBC hp q' hInit.1 hTime).trans hNative⟩

/-- The actual union of ORIGINAL-open local images, allowing empty boundary. -/
def collarOpenImage
    (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯) (hBC : RelativeBoundaryConditions f) : Set S :=
  ⋃ q : Boundary (S := S), (exists_original_boundary_open_image f hBC q).choose

theorem collarOpenImage_isOpen
    (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯) (hBC : RelativeBoundaryConditions f) : IsOpen (collarOpenImage f hBC) :=
  isOpen_iUnion (fun q => (exists_original_boundary_open_image f hBC q).choose_spec.1)

theorem boundary_subset_collarOpenImage
    (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯) (hBC : RelativeBoundaryConditions f) :
    boundaryModel.boundary S ⊆ collarOpenImage f hBC := by
  intro q hq
  exact mem_iUnion.mpr ⟨⟨q,hq⟩,(exists_original_boundary_open_image f hBC ⟨q,hq⟩).choose_spec.2.1⟩

theorem collarOpenImage_subset_curve_image
    (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯) (hBC : RelativeBoundaryConditions f)
    {r : S} (hr : r ∈ collarOpenImage f hBC) :
    ∃ (q : Boundary (S := S)) (t : ℝ), t ∈ Ico 0 (uniformTime f hBC) ∧ curve f hBC (q,t) = r := by
  obtain ⟨q,hq⟩ := mem_iUnion.mp hr
  exact (exists_original_boundary_open_image f hBC q).choose_spec.2.2 r hq

private theorem exists_collarWidth
    (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯) (hBC : RelativeBoundaryConditions f) :
    ∃ ε : ℝ, 0 < ε ∧ ε < uniformTime f hBC ∧ f ⁻¹' Icc (1-ε) 1 ⊆ collarOpenImage f hBC := by
  obtain ⟨d,hd,hGap⟩ := exists_topstrip_subset_open f hBC _ (collarOpenImage_isOpen f hBC)
    (boundary_subset_collarOpenImage f hBC)
  let ε := min (d/2) (uniformTime f hBC/2)
  have hu := uniformTime_pos f hBC
  have hε : 0 < ε := lt_min (by linarith) (by linarith)
  have hεd : ε ≤ d := (min_le_left _ _).trans (by linarith)
  refine ⟨ε,hε,(min_le_right _ _).trans_lt (by linarith),?_⟩
  intro r hr
  exact hGap ⟨by linarith [hr.1],hr.2⟩

/-- Positive final width is generated by the actual original-open image and compact
far-complement SAME-f gap, with true time buffer. -/
def collarWidth
    (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯) (hBC : RelativeBoundaryConditions f) : ℝ :=
  (exists_collarWidth f hBC).choose

theorem collarWidth_spec
    (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯) (hBC : RelativeBoundaryConditions f) :
    0 < collarWidth f hBC ∧ collarWidth f hBC < uniformTime f hBC ∧
      f ⁻¹' Icc (1-collarWidth f hBC) 1 ⊆ collarOpenImage f hBC :=
  (exists_collarWidth f hBC).choose_spec

/-- WHOLE original closed topstrip coverage, including the actual original outer
boundary. This is an exact image theorem, not a compact local-collar assumption. -/
theorem curve_image_eq_original_topstrip
    (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯) (hBC : RelativeBoundaryConditions f) :
    range (fun z : Boundary (S := S) × ↥(Icc 0 (collarWidth f hBC)) => curve f hBC (z.1,z.2.val)) =
      f ⁻¹' Icc (1-collarWidth f hBC) 1 := by
  ext r
  constructor
  · rintro ⟨z,rfl⟩
    have hε := collarWidth_spec f hBC
    have hu := uniformTime_pos f hBC
    have hTime : z.2.val ∈ Icc 0 (2*uniformTime f hBC) :=
      ⟨z.2.property.1,by linarith [z.2.property.2]⟩
    change f (curve f hBC (z.1,z.2.val)) ∈ Icc (1-collarWidth f hBC) 1
    rw [curve_value f hBC z.1 hTime]
    constructor <;> linarith [z.2.property.1,z.2.property.2]
  · intro hr
    obtain ⟨q,t,ht,hEq⟩ := collarOpenImage_subset_curve_image f hBC ((collarWidth_spec f hBC).2.2 hr)
    have hu := uniformTime_pos f hBC
    have hTime : t ∈ Icc 0 (2*uniformTime f hBC) := ⟨ht.1,by linarith [ht.2]⟩
    have hValue := curve_value f hBC q hTime
    rw [hEq] at hValue
    have htε : t ≤ collarWidth f hBC := by linarith [hr.1]
    exact ⟨(q,⟨t,ht.1,htε⟩),hEq⟩


/-- The exact unchanged original subtype carrier at the generated final width. -/
abbrev OriginalTopstrip
    (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯) (hBC : RelativeBoundaryConditions f) :=
  SurfaceRegularLevelFlow.OriginalBand f (1-collarWidth f hBC) 1

/-- Literal original-subtype forward map; no new topology or atlas is introduced here. -/
def collarForward
    (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯) (hBC : RelativeBoundaryConditions f)
    (z : Boundary (S := S) × ↥(Icc 0 (collarWidth f hBC))) : OriginalTopstrip f hBC :=
  ⟨curve f hBC (z.1,z.2.val),by
    have hε := collarWidth_spec f hBC
    have hu := uniformTime_pos f hBC
    have hTime : z.2.val ∈ Icc 0 (2*uniformTime f hBC) :=
      ⟨z.2.property.1,by linarith [z.2.property.2]⟩
    change f (curve f hBC (z.1,z.2.val)) ∈ Icc (1-collarWidth f hBC) 1
    rw [curve_value f hBC z.1 hTime]
    constructor <;> linarith [z.2.property.1,z.2.property.2]⟩

@[simp] theorem collarForward_val
    (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯) (hBC : RelativeBoundaryConditions f)
    (z : Boundary (S := S) × ↥(Icc 0 (collarWidth f hBC))) :
    (collarForward f hBC z).val = curve f hBC (z.1,z.2.val) := rfl

theorem collarForward_bijective
    (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯) (hBC : RelativeBoundaryConditions f) :
    Bijective (collarForward f hBC) := by
  have hε := collarWidth_spec f hBC
  constructor
  · intro z w hEq
    have hTz : z.2.val ∈ Icc 0 (uniformTime f hBC) := ⟨z.2.property.1,z.2.property.2.trans hε.2.1.le⟩
    have hTw : w.2.val ∈ Icc 0 (uniformTime f hBC) := ⟨w.2.property.1,w.2.property.2.trans hε.2.1.le⟩
    have hPair := curve_injOn f hBC ⟨mem_univ _,hTz⟩ ⟨mem_univ _,hTw⟩ (congrArg Subtype.val hEq)
    apply Prod.ext
    · exact congrArg (fun x : Boundary (S := S) × ℝ => x.1) hPair
    · exact Subtype.ext (congrArg (fun x : Boundary (S := S) × ℝ => x.2) hPair)
  · intro r
    have hR : r.val ∈ range (fun z : Boundary (S := S) × ↥(Icc 0 (collarWidth f hBC)) => curve f hBC (z.1,z.2.val)) := by
      rw [curve_image_eq_original_topstrip f hBC]
      exact r.property
    obtain ⟨z,hz⟩ := hR
    exact ⟨z,Subtype.ext hz⟩

theorem collarForward_continuous
    (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯) (hBC : RelativeBoundaryConditions f) :
    Continuous (collarForward f hBC) := by
  let _ := nativeBoundaryChartedSpace (S := S)
  let _ : Fact (0 < collarWidth f hBC) := ⟨(collarWidth_spec f hBC).1⟩
  have hu := uniformTime_pos f hBC
  have hε := collarWidth_spec f hBC
  exact (curve_interval_contMDiff f hBC hε.1 (by linarith)).continuous.subtype_mk _

/-- Actual whole product homeomorphism on the unchanged original topstrip.
Compactness of the true boundary and closed interval supplies the inverse continuity. -/
def collarHomeomorph
    (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯) (hBC : RelativeBoundaryConditions f) :
    (Boundary (S := S) × ↥(Icc 0 (collarWidth f hBC))) ≃ₜ OriginalTopstrip f hBC := by
  let _ : CompactSpace (Boundary (S := S)) := isCompact_iff_compactSpace.mp
    (boundaryModel.isClosed_boundary (by norm_num : (∞ : ℕ∞ω) ≠ 0)).isCompact
  let _ : CompactSpace ↥(Icc 0 (collarWidth f hBC)) := isCompact_iff_compactSpace.mp isCompact_Icc
  let e := Equiv.ofBijective (collarForward f hBC) (collarForward_bijective f hBC)
  exact (show Continuous e from collarForward_continuous f hBC).homeoOfEquivCompactToT2

@[simp] theorem collarHomeomorph_apply_val
    (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯) (hBC : RelativeBoundaryConditions f)
    (z : Boundary (S := S) × ↥(Icc 0 (collarWidth f hBC))) :
    (collarHomeomorph f hBC z).val = curve f hBC (z.1,z.2.val) := rfl

theorem collarHomeomorph_value
    (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯) (hBC : RelativeBoundaryConditions f)
    (z : Boundary (S := S) × ↥(Icc 0 (collarWidth f hBC))) :
    f (collarHomeomorph f hBC z).val = 1-z.2.val := by
  have hε := collarWidth_spec f hBC
  have hu := uniformTime_pos f hBC
  exact curve_value f hBC z.1 ⟨z.2.property.1,by linarith [z.2.property.2]⟩

theorem collarHomeomorph_inverse_time
    (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯) (hBC : RelativeBoundaryConditions f)
    (r : OriginalTopstrip f hBC) :
    ((collarHomeomorph f hBC).symm r).2.val = 1-f r.val := by
  have h := collarHomeomorph_value f hBC ((collarHomeomorph f hBC).symm r)
  rw [(collarHomeomorph f hBC).apply_symm_apply r] at h
  linarith

@[simp] theorem collarHomeomorph_boundary_zero
    (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯) (hBC : RelativeBoundaryConditions f)
    (q : Boundary (S := S)) :
    (collarHomeomorph f hBC (q,⟨0,le_rfl,(collarWidth_spec f hBC).1.le⟩)).val = q.val :=
  curve_zero f hBC q

theorem collarHomeomorph_originalBoundary_iff
    (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯) (hBC : RelativeBoundaryConditions f)
    (z : Boundary (S := S) × ↥(Icc 0 (collarWidth f hBC))) :
    boundaryModel.IsBoundaryPoint (collarHomeomorph f hBC z).val ↔ z.2.val = 0 := by
  rw [←relative_f_eq_one_iff hBC,collarHomeomorph_value]
  constructor <;> intro h <;> linarith

theorem exists_local_collar_inverse_at
    (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯) (hBC : RelativeBoundaryConditions f)
    {p : Boundary (S := S)} (hp : p ∈ finiteBoundaryCenters f hBC)
    (q : Boundary (S := S)) (hq : q ∈ localBoundarySet f hBC p)
    (t : ℝ) (ht : t ∈ Ioo (-uniformTime f hBC) (uniformTime f hBC)) :
    ∃ e : OpenPartialHomeomorph (ℝ × ℝ) Plane,
      (e : (ℝ × ℝ) → Plane) = transverseMap (localPatchField f hBC p) (boundaryOffset p) ∧
      (boundaryChart p q,t) ∈ e.source ∧
      (∀ w ∈ e.source, w.1 ∈ localInitialLineSet f hBC p ∧
        w.2 ∈ Ioo (-uniformTime f hBC) (uniformTime f hBC)) ∧
      (∀ y ∈ e.target, y ∈ range boundaryModel ↔ 0 ≤ (e.symm y).2) ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target := by
  have hInit := localInitialLineSet_from_boundary f hBC p q hq
  have hu := uniformTime_pos f hBC
  let F := localPatchField f hBC p
  let a := boundaryOffset p
  let z : ℝ × ℝ := (boundaryChart p q,t)
  have hF : ContDiff ℝ ∞ F := (localPatch_spec f hBC p).2.2.2.1
  have hBound := uniformTime_lt_localTime f hBC hp
  have htFull : t ∈ Icc (-2*localTime f hBC p) (2*localTime f hBC p) :=
    ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hDom : z ∈ transverseDomain F a := by
    change (((boundaryChart p q)+boundaryOffset p) • tangentVector,t) ∈ ambientFlowDomain F
    rw [localBoundary_line p q hq.1]
    exact (localPlaneCurve_tube f hBC p q hq htFull).1
  have hTube0 := (localTube_spec f hBC p).2.2.2 _ hInit.2 (0 : ℝ)
    (by constructor <;> linarith [localTime_pos f hBC p])
  have hNormal : F ((z.1+a) • tangentVector) 0 ≠ 0 := by
    apply ne_of_gt
    apply (localPatch_spec f hBC p).2.2.2.2.2.2
    simpa only [F,a,z,ambientFlow_zero (localPatch_spec f hBC p).2.2.2.1] using hTube0.2
  obtain ⟨e0,he0,hze0,heSource,heSmooth,heInverse⟩ := exists_transverse_openPartialHomeomorph hF a z hDom hNormal
  let N : Set (ℝ × ℝ) := localInitialLineSet f hBC p ×ˢ Ioo (-uniformTime f hBC) (uniformTime f hBC)
  have hN : IsOpen N := (localInitialLineSet_isOpen f hBC p).prod isOpen_Ioo
  let e := e0.restrOpen N hN
  have hSource : ∀ w ∈ e.source, w.1 ∈ localInitialLineSet f hBC p ∧
      w.2 ∈ Ioo (-uniformTime f hBC) (uniformTime f hBC) := fun _ hw => hw.2
  refine ⟨e,he0,⟨hze0,hInit,ht⟩,hSource,?_,?_,?_⟩
  · intro y hy
    have hw := hSource (e.symm y) (e.map_target hy)
    have hSign := local_transverse_mem_halfSpace_iff f hBC hp hw.1 hw.2
    have hCoe : (e : (ℝ × ℝ) → Plane) = transverseMap F a := he0
    rw [←hCoe] at hSign
    change e (e.symm y) ∈ range boundaryModel ↔ 0 ≤ (e.symm y).2 at hSign
    rw [e.right_inv hy] at hSign
    exact hSign
  · exact heSmooth.mono (fun _ hw => hw.1)
  · exact heInverse.mono (fun _ hy => hy.1)




/-- Every actual final point has ORIGINAL-open inverse boundary coordinates with
native infinity on the WHOLE patch. The patch, clocks and inverse are generated;
no collar or local inverse certificate is an input. -/
theorem exists_original_inverse_boundary_chart
    (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯) (hBC : RelativeBoundaryConditions f)
    (r : OriginalTopstrip f hBC) :
    letI := nativeBoundaryChartedSpace (S := S)
    ∃ (O : Set S) (g : S → Boundary (S := S)), IsOpen O ∧ r.val ∈ O ∧
      ContMDiffOn boundaryModel 𝓘(ℝ) ∞ g O ∧
      EqOn (fun r' : OriginalTopstrip f hBC => ((collarHomeomorph f hBC).symm r').1)
        (g ∘ Subtype.val) (Subtype.val ⁻¹' O) := by
  let _ := nativeBoundaryChartedSpace (S := S)
  let _ : IsManifold 𝓘(ℝ) ∞ (Boundary (S := S)) := native_boundary_isManifold
  let z := (collarHomeomorph f hBC).symm r
  obtain ⟨p,hp,hzp⟩ := finiteBoundaryCenters_cover f hBC z.1
  have hε := collarWidth_spec f hBC
  have hu := uniformTime_pos f hBC
  have ht : z.2.val ∈ Ioo (-uniformTime f hBC) (uniformTime f hBC) :=
    ⟨by linarith [z.2.property.1],z.2.property.2.trans_lt hε.2.1⟩
  have htFull : z.2.val ∈ Icc 0 (2*uniformTime f hBC) := ⟨z.2.property.1,by linarith [z.2.property.2]⟩
  have htLocal : z.2.val ∈ Icc 0 (2*localTime f hBC p) :=
    ⟨z.2.property.1,by linarith [ht.2,uniformTime_lt_localTime f hBC hp]⟩
  obtain ⟨e,he,hBase,hGuard,hHalf,hSmooth,hInverse⟩ :=
    exists_local_collar_inverse_at f hBC hp z.1 hzp z.2.val ht
  let O : Set S := (chartAt HalfPlane p.1).source ∩ (extChartAt boundaryModel p.1) ⁻¹' e.target
  let g : S → Boundary (S := S) := fun x => (boundaryChart p).symm (e.symm (extChartAt boundaryModel p.1 x)).1
  have hO : IsOpen O := (chartAt HalfPlane p.1).isOpen_extend_preimage (I := boundaryModel) e.open_target
  have hImage : curve f hBC (z.1,z.2.val) = r.val := congrArg Subtype.val ((collarHomeomorph f hBC).apply_symm_apply r)
  have hSource : r.val ∈ (chartAt HalfPlane p.1).source := by
    rw [←hImage,curve_eq_localCurve f hBC hp z.1 hzp htFull]
    exact localCurve_mem_source f hBC p z.1 hzp htLocal
  have hBaseImage : e (boundaryChart p z.1,z.2.val) = extChartAt boundaryModel p.1 r.val := by
    rw [he]
    change ambientFlow (localPatchField f hBC p) (((boundaryChart p z.1)+boundaryOffset p) • tangentVector,z.2.val) = _
    rw [localBoundary_line p z.1 hzp.1]
    change localPlaneCurve f hBC p (z.1,z.2.val) = _
    rw [←localCurve_forward f hBC p z.1 hzp htLocal,←curve_eq_localCurve f hBC hp z.1 hzp htFull,hImage]
  have hPointO : r.val ∈ O := ⟨hSource,by change extChartAt boundaryModel p.1 r.val ∈ e.target; rw [←hBaseImage]; exact e.map_source hBase⟩
  have hExt : ContMDiffOn boundaryModel ordinaryModel ∞ (extChartAt boundaryModel p.1) O := by
    intro x hx
    exact (contMDiffAt_extChartAt' (I := boundaryModel) (n := ∞) hx.1).contMDiffWithinAt
  have hInvNative : ContMDiffOn ordinaryModel 𝓘(ℝ,ℝ × ℝ) ∞ e.symm e.target :=
    contMDiffOn_iff_contDiffOn.mpr hInverse
  have hCoord := hInvNative.comp hExt (fun x hx => hx.2)
  have hClock : ContMDiffOn boundaryModel 𝓘(ℝ) ∞
      (fun x : S => (e.symm (extChartAt boundaryModel p.1 x)).1) O :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).contDiff.contMDiff.comp_contMDiffOn hCoord
  have hBoundaryInverse : ContMDiffOn 𝓘(ℝ) 𝓘(ℝ) ∞ (boundaryChart p).symm (boundaryChart p).target :=
    contMDiffOn_chart_symm
  have hG : ContMDiffOn boundaryModel 𝓘(ℝ) ∞ g O := by
    apply hBoundaryInverse.comp hClock
    intro x hx
    exact (hGuard (e.symm (extChartAt boundaryModel p.1 x)) (e.map_target hx.2)).1.1
  refine ⟨O,g,hO,hPointO,hG,?_⟩
  intro r' hr'
  let w := e.symm (extChartAt boundaryModel p.1 r'.val)
  have hwGuard := hGuard w (e.map_target hr'.2)
  have hRange : extChartAt boundaryModel p.1 r'.val ∈ range boundaryModel := ⟨chartAt HalfPlane p.1 r'.val,rfl⟩
  have hTime : w.2 ∈ Ico 0 (uniformTime f hBC) := ⟨(hHalf _ hr'.2).mp hRange,hwGuard.2.2⟩
  have hInit := localInitialLineSet_to_boundary f hBC p hwGuard.1
  let q' : Boundary (S := S) := (boundaryChart p).symm w.1
  have hTimeFull : w.2 ∈ Icc 0 (2*uniformTime f hBC) := ⟨hTime.1,by linarith [hTime.2]⟩
  have hTimeLocal : w.2 ∈ Icc 0 (2*localTime f hBC p) :=
    ⟨hTime.1,by linarith [hTime.2,uniformTime_lt_localTime f hBC hp]⟩
  have hPlane : localPlaneCurve f hBC p (q',w.2) = extChartAt boundaryModel p.1 r'.val := by
    change ambientFlow (localPatchField f hBC p) (extChartAt boundaryModel p.1 q'.1,w.2) = _
    rw [hInit.2]
    change transverseMap (localPatchField f hBC p) (boundaryOffset p) w = _
    rw [←he]
    exact e.right_inv hr'.2
  have hNative : localCurve f hBC p (q',w.2) = r'.val := by
    apply (extChartAt boundaryModel p.1).injOn
    · simpa only [extChartAt_source] using localCurve_mem_source f hBC p q' hInit.1 hTimeLocal
    · simpa only [extChartAt_source] using hr'.1
    · exact (localCurve_forward f hBC p q' hInit.1 hTimeLocal).trans hPlane
  have hGlobal : curve f hBC (q',w.2) = r'.val :=
    (curve_eq_localCurve f hBC hp q' hInit.1 hTimeFull).trans hNative
  have hValue := curve_value f hBC q' hTimeFull
  rw [hGlobal] at hValue
  have htε : w.2 ≤ collarWidth f hBC := by linarith [r'.property.1]
  let z' : Boundary (S := S) × ↥(Icc 0 (collarWidth f hBC)) := (q',⟨w.2,hTime.1,htε⟩)
  have hForward : collarHomeomorph f hBC z' = r' := Subtype.ext hGlobal
  have hInverse : (collarHomeomorph f hBC).symm r' = z' := by rw [←hForward,(collarHomeomorph f hBC).symm_apply_apply]
  exact congrArg Prod.fst hInverse


universe v
section OriginalLiftCriterion
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type v} [TopologicalSpace M] [ChartedSpace H M]

/-- Actual ORIGINAL smooth compatibility for the whole product inverse.
The original topology/function are unchanged; the backward implication uses
proved generated local inverse charts, not an arbitrary transported atlas. -/
theorem collarInverse_native_iff_original
    (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯) (hBC : RelativeBoundaryConditions f)
    (g : M → OriginalTopstrip f hBC) :
    letI := nativeBoundaryChartedSpace (S := S)
    letI : Fact (0 < collarWidth f hBC) := ⟨(collarWidth_spec f hBC).1⟩
    ContMDiff I SurfaceNativeBandProduct.bandModel ∞ ((collarHomeomorph f hBC).symm ∘ g) ↔
      ContMDiff I boundaryModel ∞ (Subtype.val ∘ g) := by
  let _ := nativeBoundaryChartedSpace (S := S)
  let _ : Fact (0 < collarWidth f hBC) := ⟨(collarWidth_spec f hBC).1⟩
  let _ : IsManifold 𝓘(ℝ) ∞ (Boundary (S := S)) := native_boundary_isManifold
  have hu := uniformTime_pos f hBC
  have hε := collarWidth_spec f hBC
  have hRaw := curve_interval_contMDiff f hBC hε.1 (by linarith)
  constructor
  · intro hInverse
    have h := hRaw.comp hInverse
    have hEq : (fun z : Boundary (S := S) × ↥(Icc 0 (collarWidth f hBC)) => curve f hBC (z.1,z.2.val)) ∘
        ((collarHomeomorph f hBC).symm ∘ g) = Subtype.val ∘ g := by
      funext m
      exact congrArg Subtype.val ((collarHomeomorph f hBC).apply_symm_apply (g m))
    rw [←hEq]
    exact h
  · intro hOriginal
    have hGContinuous : Continuous g := hOriginal.continuous.subtype_mk _
    have hInverseContinuous := (collarHomeomorph f hBC).symm.continuous.comp hGContinuous
    have hBoundary : ContMDiff I 𝓘(ℝ) ∞ (fun m => ((collarHomeomorph f hBC).symm (g m)).1) := by
      intro m
      obtain ⟨O,rec,hO,hmO,hRec,hEq⟩ := exists_original_inverse_boundary_chart f hBC (g m)
      have hLocal := ((hRec (g m).val hmO).contMDiffAt (hO.mem_nhds hmO)).comp m (hOriginal m)
      have hNear : {x : M | (g x).val ∈ O} ∈ 𝓝 m :=
        (hOriginal.continuous.continuousAt (x := m)).preimage_mem_nhds (hO.mem_nhds hmO)
      have hEventual : (fun x : M => ((collarHomeomorph f hBC).symm (g x)).1) =ᶠ[𝓝 m]
          (rec ∘ Subtype.val ∘ g) := by
        filter_upwards [hNear] with x hx
        exact hEq hx
      exact hLocal.congr_of_eventuallyEq hEventual
    have hTimeValue : ContMDiff I 𝓘(ℝ) ∞ (fun m => ((collarHomeomorph f hBC).symm (g m)).2.val) := by
      have hValue : ContMDiff I 𝓘(ℝ) ∞ (fun m : M => 1-f (g m).val) :=
        contMDiff_const.sub (f.contMDiff.comp hOriginal)
      have hEq : (fun m : M => ((collarHomeomorph f hBC).symm (g m)).2.val) =
          (fun m => 1-f (g m).val) := funext (fun m => collarHomeomorph_inverse_time f hBC (g m))
      rw [hEq]
      exact hValue
    have hTime : ContMDiff I (𝓡∂ 1) ∞ (fun m => ((collarHomeomorph f hBC).symm (g m)).2) :=
      contMDiff_iff_comp_subtypeVal_Icc.mpr ⟨continuous_snd.comp hInverseContinuous,hTimeValue⟩
    exact hBoundary.prodMk hTime

end OriginalLiftCriterion


open SurfaceNativeBandProduct

/-- Actual native product charts transported through the generated whole topstrip
homeomorphism and the fixed genuine model diffeomorphism. Original smooth
compatibility is a separate theorem and is not asserted by this definition. -/
private def outerBandChart
    (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯) (hBC : RelativeBoundaryConditions f)
    (r : OriginalTopstrip f hBC) :
    letI := nativeBoundaryChartedSpace (S := S)
    letI : Fact (0 < collarWidth f hBC) := ⟨(collarWidth_spec f hBC).1⟩
    OpenPartialHomeomorph (OriginalTopstrip f hBC) HalfPlane := by
  let _ := nativeBoundaryChartedSpace (S := S)
  let _ : Fact (0 < collarWidth f hBC) := ⟨(collarWidth_spec f hBC).1⟩
  exact (collarHomeomorph f hBC).symm.toOpenPartialHomeomorph.trans
    ((chartAt BandModelSpace ((collarHomeomorph f hBC).symm r)).trans
      normalModelDiffeomorph.toHomeomorph.toOpenPartialHomeomorph)

@[instance_reducible] def nativeTopstripChartedSpace
    (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯) (hBC : RelativeBoundaryConditions f) :
    ChartedSpace HalfPlane (OriginalTopstrip f hBC) where
  atlas := range (outerBandChart f hBC)
  chartAt := outerBandChart f hBC
  mem_chart_source r := by
    let _ := nativeBoundaryChartedSpace (S := S)
    let _ : Fact (0 < collarWidth f hBC) := ⟨(collarWidth_spec f hBC).1⟩
    simp only [outerBandChart,mfld_simps]
  chart_mem_atlas r := mem_range_self r

private theorem outerBandTransition_native
    (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯) (hBC : RelativeBoundaryConditions f)
    (p q : OriginalTopstrip f hBC) :
    let e := (outerBandChart f hBC p).symm.trans (outerBandChart f hBC q)
    ContMDiffOn boundaryModel boundaryModel ∞ e e.source := by
  let _ := nativeBoundaryChartedSpace (S := S)
  let _ : Fact (0 < collarWidth f hBC) := ⟨(collarWidth_spec f hBC).1⟩
  let _ : IsManifold 𝓘(ℝ) ∞ (Boundary (S := S)) := native_boundary_isManifold
  let h := collarHomeomorph f hBC
  let η := chartAt BandModelSpace (h.symm p)
  let η' := chartAt BandModelSpace (h.symm q)
  let κ := normalModelDiffeomorph
  let e := (outerBandChart f hBC p).symm.trans (outerBandChart f hBC q)
  have hηI : ContMDiffOn bandModel bandModel ∞ η.symm η.target := contMDiffOn_chart_symm
  have hηF : ContMDiffOn bandModel bandModel ∞ η' η'.source := contMDiffOn_chart
  have h1 : ContMDiffOn boundaryModel bandModel ∞ (η.symm ∘ κ.symm) e.source := by
    apply hηI.comp κ.symm.contMDiff.contMDiffOn
    intro y hy
    have hy1 := hy.1
    simp only [outerBandChart,η,κ,h,mfld_simps] at hy1 ⊢
    convert! hy1 using 1
  have h2 : ContMDiffOn boundaryModel bandModel ∞ (η' ∘ η.symm ∘ κ.symm) e.source := by
    apply hηF.comp h1
    intro y hy
    have hy2 := hy.2
    simp only [outerBandChart,η,η',κ,h,mfld_simps] at hy2 ⊢
    rw [(collarHomeomorph f hBC).symm_apply_apply] at hy2
    convert! hy2 using 1
  have h3 := κ.contMDiff.comp_contMDiffOn h2
  apply h3.congr
  intro y hy
  simp only [outerBandChart,mfld_simps]
  change κ (η' (h.symm (h (η.symm (κ.symm y))))) = κ (η' (η.symm (κ.symm y)))
  rw [h.symm_apply_apply]

theorem native_topstrip_isManifold
    (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯) (hBC : RelativeBoundaryConditions f) :
    letI := nativeTopstripChartedSpace f hBC
    IsManifold boundaryModel ∞ (OriginalTopstrip f hBC) := by
  let _ := nativeTopstripChartedSpace f hBC
  apply isManifold_of_contDiffOn boundaryModel ∞ (OriginalTopstrip f hBC)
  rintro _ _ ⟨p,rfl⟩ ⟨q,rfl⟩
  let e := (outerBandChart f hBC p).symm.trans (outerBandChart f hBC q)
  have hE := outerBandTransition_native f hBC p q
  have hE' : ContMDiffOn ordinaryModel boundaryModel ∞ (e ∘ boundaryModel.symm)
      (boundaryModel.symm ⁻¹' e.source ∩ range boundaryModel) :=
    hE.comp (boundaryModel.contMDiffOn_symm.mono (fun _ hx => hx.2)) (fun _ hx => hx.1)
  exact contMDiffOn_iff_contDiffOn.mp (boundaryModel.contMDiff.comp_contMDiffOn hE')


private theorem native_product_homeomorph
    (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯) (hBC : RelativeBoundaryConditions f) :
    letI := nativeBoundaryChartedSpace (S := S)
    letI : Fact (0 < collarWidth f hBC) := ⟨(collarWidth_spec f hBC).1⟩
    letI := nativeTopstripChartedSpace f hBC
    ContMDiff bandModel boundaryModel ∞ (collarHomeomorph f hBC) ∧
      ContMDiff boundaryModel bandModel ∞ (collarHomeomorph f hBC).symm := by
  let _ := nativeBoundaryChartedSpace (S := S)
  let _ : Fact (0 < collarWidth f hBC) := ⟨(collarWidth_spec f hBC).1⟩
  let _ := nativeTopstripChartedSpace f hBC
  let _ : IsManifold 𝓘(ℝ) ∞ (Boundary (S := S)) := native_boundary_isManifold
  let _ : IsManifold boundaryModel ∞ (OriginalTopstrip f hBC) := native_topstrip_isManifold f hBC
  let h := collarHomeomorph f hBC
  constructor
  · intro z
    apply contMDiffAt_iff.mpr
    refine ⟨h.continuous.continuousAt,?_⟩
    let η := chartAt BandModelSpace z
    let α := outerBandChart f hBC (h z)
    have hCoordinates : EqOn (fun w : BandVector => extChartAt boundaryModel (h z)
        (h ((extChartAt bandModel z).symm w))) normalReorder (η.extend bandModel).target := by
      intro w hw
      change boundaryModel (normalModelDiffeomorph
        ((chartAt BandModelSpace (h.symm (h z))) (h.symm (h ((η.extend bandModel).symm w))))) = normalReorder w
      rw [h.symm_apply_apply,h.symm_apply_apply,normalModelDiffeomorph_model]
      change normalReorder ((η.extend bandModel) ((η.extend bandModel).symm w)) = normalReorder w
      rw [(η.extend bandModel).right_inv hw]
    have hEventual : (fun w : BandVector => extChartAt boundaryModel (h z)
        (h ((extChartAt bandModel z).symm w))) =ᶠ[𝓝[range bandModel] (η.extend bandModel z)] normalReorder := by
      filter_upwards [η.extend_target_mem_nhdsWithin (mem_chart_source BandModelSpace z)] with w hw
      exact hCoordinates hw
    exact normalReorder.contDiff.contDiffAt.contDiffWithinAt.congr_of_eventuallyEq_of_mem hEventual ⟨chartAt BandModelSpace z z,rfl⟩
  · intro r
    apply contMDiffAt_iff.mpr
    refine ⟨h.symm.continuous.continuousAt,?_⟩
    let η := chartAt BandModelSpace (h.symm r)
    let α := outerBandChart f hBC r
    have hCoordinates : EqOn (fun w : Plane => extChartAt bandModel (h.symm r)
        (h.symm ((extChartAt boundaryModel r).symm w))) normalReorder.symm (α.extend boundaryModel).target := by
      intro w hw
      apply normalReorder.injective
      rw [normalReorder.apply_symm_apply]
      change normalReorder (bandModel (η (h.symm ((α.extend boundaryModel).symm w)))) = w
      rw [←normalModelDiffeomorph_model]
      change (α.extend boundaryModel) ((α.extend boundaryModel).symm w) = w
      exact (α.extend boundaryModel).right_inv hw
    have hEventual : (fun w : Plane => extChartAt bandModel (h.symm r)
        (h.symm ((extChartAt boundaryModel r).symm w))) =ᶠ[𝓝[range boundaryModel] (α.extend boundaryModel r)] normalReorder.symm := by
      filter_upwards [α.extend_target_mem_nhdsWithin (mem_chart_source HalfPlane r)] with w hw
      exact hCoordinates hw
    exact normalReorder.symm.contDiff.contDiffAt.contDiffWithinAt.congr_of_eventuallyEq_of_mem hEventual ⟨chartAt HalfPlane r r,rfl⟩

/-- Genuine whole native outer collar product for SAME original function, with
unchanged original strip topology and generated atlas proved original-compatible. -/
def nativeCollarDiffeomorph
    (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯) (hBC : RelativeBoundaryConditions f) :
    letI := nativeBoundaryChartedSpace (S := S)
    letI : Fact (0 < collarWidth f hBC) := ⟨(collarWidth_spec f hBC).1⟩
    letI := nativeTopstripChartedSpace f hBC
    Diffeomorph bandModel boundaryModel
      (Boundary (S := S) × ↥(Icc 0 (collarWidth f hBC))) (OriginalTopstrip f hBC) ∞ := by
  let _ := nativeBoundaryChartedSpace (S := S)
  let _ : Fact (0 < collarWidth f hBC) := ⟨(collarWidth_spec f hBC).1⟩
  let _ := nativeTopstripChartedSpace f hBC
  exact {(collarHomeomorph f hBC).toEquiv with
    contMDiff_toFun := (native_product_homeomorph f hBC).1,
    contMDiff_invFun := (native_product_homeomorph f hBC).2}

theorem nativeTopstrip_inclusion_contMDiff
    (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯) (hBC : RelativeBoundaryConditions f) :
    letI := nativeTopstripChartedSpace f hBC
    ContMDiff boundaryModel boundaryModel ∞ (Subtype.val : OriginalTopstrip f hBC → S) := by
  let _ := nativeBoundaryChartedSpace (S := S)
  let _ : Fact (0 < collarWidth f hBC) := ⟨(collarWidth_spec f hBC).1⟩
  let _ := nativeTopstripChartedSpace f hBC
  apply (collarInverse_native_iff_original f hBC (id : OriginalTopstrip f hBC → OriginalTopstrip f hBC)).mp
  have hInverseEq : ((nativeCollarDiffeomorph f hBC).symm : OriginalTopstrip f hBC →
      Boundary (S := S) × ↥(Icc 0 (collarWidth f hBC))) = (collarHomeomorph f hBC).symm := by
    funext r
    apply (collarHomeomorph f hBC).injective
    rw [(collarHomeomorph f hBC).apply_symm_apply r]
    exact (nativeCollarDiffeomorph f hBC).apply_symm_apply r
  have hInverse := (nativeCollarDiffeomorph f hBC).symm.contMDiff
  rw [hInverseEq] at hInverse
  simpa only [Function.comp_id] using hInverse


/-- The whole native product keeps the literal actual compact homeomorphism. -/
theorem nativeCollarDiffeomorph_toHomeomorph
    (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯) (hBC : RelativeBoundaryConditions f) :
    letI := nativeBoundaryChartedSpace (S := S)
    letI : Fact (0 < collarWidth f hBC) := ⟨(collarWidth_spec f hBC).1⟩
    letI := nativeTopstripChartedSpace f hBC
    (nativeCollarDiffeomorph f hBC).toHomeomorph = collarHomeomorph f hBC := by
  let _ := nativeBoundaryChartedSpace (S := S)
  let _ : Fact (0 < collarWidth f hBC) := ⟨(collarWidth_spec f hBC).1⟩
  let _ := nativeTopstripChartedSpace f hBC
  rfl

/-- Same original scalar function, exactly one minus the actual native time. -/
theorem nativeCollarDiffeomorph_value
    (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯) (hBC : RelativeBoundaryConditions f)
    (z : Boundary (S := S) × ↥(Icc 0 (collarWidth f hBC))) :
    letI := nativeBoundaryChartedSpace (S := S)
    letI : Fact (0 < collarWidth f hBC) := ⟨(collarWidth_spec f hBC).1⟩
    letI := nativeTopstripChartedSpace f hBC
    f (nativeCollarDiffeomorph f hBC z).val = 1-z.2.val := by
  let _ := nativeBoundaryChartedSpace (S := S)
  let _ : Fact (0 < collarWidth f hBC) := ⟨(collarWidth_spec f hBC).1⟩
  let _ := nativeTopstripChartedSpace f hBC
  exact collarHomeomorph_value f hBC z

theorem nativeCollarDiffeomorph_inverse_time
    (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯) (hBC : RelativeBoundaryConditions f)
    (r : OriginalTopstrip f hBC) :
    letI := nativeBoundaryChartedSpace (S := S)
    letI : Fact (0 < collarWidth f hBC) := ⟨(collarWidth_spec f hBC).1⟩
    letI := nativeTopstripChartedSpace f hBC
    ((nativeCollarDiffeomorph f hBC).symm r).2.val = 1-f r.val := by
  let _ := nativeBoundaryChartedSpace (S := S)
  let _ : Fact (0 < collarWidth f hBC) := ⟨(collarWidth_spec f hBC).1⟩
  let _ := nativeTopstripChartedSpace f hBC
  exact collarHomeomorph_inverse_time f hBC r

section NativeOriginalLift
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type v} [TopologicalSpace M] [ChartedSpace H M]

/-- The generated whole-band native atlas is exactly compatible with original
smooth maps into its unchanged subtype carrier, for arbitrary native source models. -/
theorem nativeTopstrip_lift_contMDiff_iff_original
    (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯) (hBC : RelativeBoundaryConditions f)
    (g : M → OriginalTopstrip f hBC) :
    letI := nativeTopstripChartedSpace f hBC
    ContMDiff I boundaryModel ∞ g ↔ ContMDiff I boundaryModel ∞ (Subtype.val ∘ g) := by
  let _ := nativeBoundaryChartedSpace (S := S)
  let _ : Fact (0 < collarWidth f hBC) := ⟨(collarWidth_spec f hBC).1⟩
  let _ := nativeTopstripChartedSpace f hBC
  constructor
  · intro hNative
    exact (nativeTopstrip_inclusion_contMDiff f hBC).comp hNative
  · intro hOriginal
    have hInverse := (collarInverse_native_iff_original f hBC g).mpr hOriginal
    have hResult := (nativeCollarDiffeomorph f hBC).contMDiff.comp hInverse
    have hEq : (nativeCollarDiffeomorph f hBC) ∘ ((collarHomeomorph f hBC).symm ∘ g) = g := by
      funext m
      exact (collarHomeomorph f hBC).apply_symm_apply (g m)
    rw [←hEq]
    exact hResult
end NativeOriginalLift

/-- Empty boundary is handled by the actual whole product, without a nonempty
chart center or a flow certificate. -/
theorem originalTopstrip_isEmpty_of_boundary_isEmpty
    (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯) (hBC : RelativeBoundaryConditions f)
    [IsEmpty (Boundary (S := S))] : IsEmpty (OriginalTopstrip f hBC) :=
  ⟨fun r => isEmptyElim ((collarHomeomorph f hBC).symm r).1⟩


/-- Literal native outer trace is the original intrinsic boundary point. -/
theorem nativeCollarDiffeomorph_boundary_zero
    (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯) (hBC : RelativeBoundaryConditions f)
    (q : Boundary (S := S)) :
    letI := nativeBoundaryChartedSpace (S := S)
    letI : Fact (0 < collarWidth f hBC) := ⟨(collarWidth_spec f hBC).1⟩
    letI := nativeTopstripChartedSpace f hBC
    (nativeCollarDiffeomorph f hBC (q,⟨0,le_rfl,(collarWidth_spec f hBC).1.le⟩)).val = q.val := by
  let _ := nativeBoundaryChartedSpace (S := S)
  let _ : Fact (0 < collarWidth f hBC) := ⟨(collarWidth_spec f hBC).1⟩
  let _ := nativeTopstripChartedSpace f hBC
  exact collarHomeomorph_boundary_zero f hBC q

theorem nativeCollarDiffeomorph_originalBoundary_iff
    (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯) (hBC : RelativeBoundaryConditions f)
    (z : Boundary (S := S) × ↥(Icc 0 (collarWidth f hBC))) :
    letI := nativeBoundaryChartedSpace (S := S)
    letI : Fact (0 < collarWidth f hBC) := ⟨(collarWidth_spec f hBC).1⟩
    letI := nativeTopstripChartedSpace f hBC
    boundaryModel.IsBoundaryPoint (nativeCollarDiffeomorph f hBC z).val ↔ z.2.val = 0 := by
  let _ := nativeBoundaryChartedSpace (S := S)
  let _ : Fact (0 < collarWidth f hBC) := ⟨(collarWidth_spec f hBC).1⟩
  let _ := nativeTopstripChartedSpace f hBC
  exact collarHomeomorph_originalBoundary_iff f hBC z

end KnotHolonomy.Geometry.SurfaceOuterCollar
