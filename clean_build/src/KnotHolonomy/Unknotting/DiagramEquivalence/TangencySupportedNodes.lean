import KnotHolonomy.Unknotting.DiagramEquivalence.TangencyExteriorNodes
import KnotHolonomy.Unknotting.DiagramEquivalence.RelativeCirclePointMotion
import KnotHolonomy.Unknotting.DiagramEquivalence.RelativeCrossingStability

/-!
# Actual supported exterior source motion at a coherent RII tangency

Finite actual exterior IFT labels are followed by a concrete supported Circle
family and its genuine joint inverse. A proved stationary clock stays in the
actual IFT domain, retaining the signed quadratic physical time. The SAME
normalized source box is fixed on an open neighborhood. Selected all-partner
completeness, true target-transformed pair tangents and uniform global
immersion are derived from actual generic RII geometry.
-/

noncomputable section
open Set Function Filter Topology Manifold
open scoped Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace KnotHolonomy.Unknotting.DiagramEquivalence.TangencySupportedNodes
open PlanarMovieJets GenericPlanarMovie PlanarMovieSeparation PlanarMovieFiniteness
open TangencyBranchNormalForm TangencyMoveLocalization CommonTangencyCoordinates TangencyNormalizedMotion
open TangencyExteriorNodes ExteriorCrossingTracking UniformCutoffMotions

/-- The actual all-real plateau clock on the fixed closed model interval. -/
def quarterTime (ℓ : ℝ) : ℝ := -(1/4)+(1/2)*Real.smoothTransition ℓ

theorem quarterTime_smooth : ContDiff ℝ ∞ quarterTime :=
  contDiff_const.add (contDiff_const.mul Real.smoothTransition.contDiff)

theorem quarterTime_mem (ℓ : ℝ) : quarterTime ℓ ∈ cutoffInterval := by
  have hlo := Real.smoothTransition.nonneg ℓ
  have hhi := Real.smoothTransition.le_one ℓ
  change -(1/4) ≤ quarterTime ℓ ∧ quarterTime ℓ ≤ 1/4
  dsimp [quarterTime]
  constructor <;> linarith

theorem quarterTime_left {ℓ : ℝ} (hℓ : ℓ ≤ 0) : quarterTime ℓ = quarterTime 0 := by
  simp [quarterTime,Real.smoothTransition.zero_of_nonpos hℓ,Real.smoothTransition.zero]

theorem quarterTime_right {ℓ : ℝ} (hℓ : 1 ≤ ℓ) : quarterTime ℓ = quarterTime 1 := by
  simp [quarterTime,Real.smoothTransition.one_of_one_le hℓ,Real.smoothTransition.one]

@[simp] theorem quarterTime_zero : quarterTime 0 = Reidemeister.beforeTime := by
  norm_num [quarterTime,Reidemeister.beforeTime,Real.smoothTransition.zero]

@[simp] theorem quarterTime_one : quarterTime 1 = Reidemeister.afterTime := by
  norm_num [quarterTime,Reidemeister.afterTime,Real.smoothTransition.one]

/-- The SAME actual normalized curve, with stationary endpoint plateaus. -/
def stationaryCurve {H : Homotopy} {a : Param} {x : AngleConfig 2}
    {R : BranchNormalForm (localBranch H a x 0) (localBranch H a x 1)} {C : Coordinates R x.2}
    {d : ℝ} (N : NormalizedData R C d) (q : ℝ × Circle) : Plane :=
  normalizedCurve N (quarterTime q.1) q.2

/-- The literal changing source core lies strictly inside the fixed box. -/
def localCore {H : Homotopy} {a : Param} {x : AngleConfig 2}
    {R : BranchNormalForm (localBranch H a x 0) (localBranch H a x 1)} {C : Coordinates R x.2}
    {d : ℝ} (N : NormalizedData R C d) : Set Circle :=
  {z | ∃ (i : Fin 2) (s : ℝ), |s| < 3/2 ∧ z = (N.arcs i).chart s}

def selectedExterior {H : Homotopy} {a : Param} {x : AngleConfig 2}
    {R : BranchNormalForm (localBranch H a x 0) (localBranch H a x 1)} {C : Coordinates R x.2}
    {d : ℝ} (N : NormalizedData R C d) : Set Circle := (localCore N)ᶜ

/-- The actual compact protected source box, retaining the SAME final arcs. -/
def closedSourceBox {H : Homotopy} {a : Param} {x : AngleConfig 2}
    {R : BranchNormalForm (localBranch H a x 0) (localBranch H a x 1)} {C : Coordinates R x.2}
    {d : ℝ} (N : NormalizedData R C d) : Set Circle :=
  ⋃ i : Fin 2, (N.arcs i).chart '' Icc (-8 : ℝ) 8

theorem localCore_isOpen {H : Homotopy} {a : Param} {x : AngleConfig 2}
    {R : BranchNormalForm (localBranch H a x 0) (localBranch H a x 1)} {C : Coordinates R x.2}
    {d : ℝ} (N : NormalizedData R C d) : IsOpen (localCore N) := by
  have he : localCore N = ⋃ i : Fin 2, (N.arcs i).chart '' Ioo (-(3/2) : ℝ) (3/2) := by
    ext z
    simp only [localCore,mem_ofPred_eq,mem_iUnion,mem_image]
    constructor
    · rintro ⟨i,s,hs,rfl⟩
      exact ⟨i,s,abs_lt.mp hs,rfl⟩
    · rintro ⟨i,s,hs,rfl⟩
      exact ⟨i,s,abs_lt.mpr hs,rfl⟩
  rw [he]
  apply isOpen_iUnion
  intro i
  apply (N.arcs i).chart.isOpen_image_of_subset_source isOpen_Ioo
  intro s hs
  rw [(N.arcs i).source_eq]
  constructor <;> linarith [hs.1,hs.2]

theorem selectedExterior_isCompact {H : Homotopy} {a : Param} {x : AngleConfig 2}
    {R : BranchNormalForm (localBranch H a x 0) (localBranch H a x 1)} {C : Coordinates R x.2}
    {d : ℝ} (N : NormalizedData R C d) : IsCompact (selectedExterior N) :=
  (localCore_isOpen N).isClosed_compl.isCompact

theorem closedSourceBox_isCompact {H : Homotopy} {a : Param} {x : AngleConfig 2}
    {R : BranchNormalForm (localBranch H a x 0) (localBranch H a x 1)} {C : Coordinates R x.2}
    {d : ℝ} (N : NormalizedData R C d) : IsCompact (closedSourceBox N) := by
  apply isCompact_iUnion
  intro i
  apply isCompact_Icc.image_of_continuousOn
  apply (N.arcs i).smooth.continuousOn.mono
  intro s hs
  rw [(N.arcs i).source_eq]
  constructor <;> linarith [hs.1,hs.2]

theorem localCore_subset_closedSourceBox {H : Homotopy} {a : Param} {x : AngleConfig 2}
    {R : BranchNormalForm (localBranch H a x 0) (localBranch H a x 1)} {C : Coordinates R x.2}
    {d : ℝ} (N : NormalizedData R C d) : localCore N ⊆ closedSourceBox N := by
  rintro z ⟨i,s,hs,rfl⟩
  apply mem_iUnion.mpr
  refine ⟨i,s,?_,rfl⟩
  have hh := abs_lt.mp hs
  constructor <;> linarith [hh.1,hh.2]

theorem NormalizedLocalCollision.in_localCore {H : Homotopy} {a : Param} {x : AngleConfig 2}
    {R : BranchNormalForm (localBranch H a x 0) (localBranch H a x 1)} {C : Coordinates R x.2}
    {d : ℝ} {N : NormalizedData R C d} {τ : ℝ} {z w : Circle}
    (h : NormalizedLocalCollision N τ z w) : z ∈ localCore N ∧ w ∈ localCore N := by
  obtain ⟨i,j,s,u,hij,hs,hu,hsu,hs2,hz,hw⟩ := h
  exact ⟨⟨i,s,by linarith,hz⟩,⟨j,u,by linarith,hw⟩⟩

abbrev CoarseLabel {H : Homotopy} {a : Param} {x : AngleConfig 2}
    {R : BranchNormalForm (localBranch H a x 0) (localBranch H a x 1)} {C : Coordinates R x.2}
    (T : CoarseTracking C) := DoubleLabel (fun z => precutCurve C (0,z)) T.innerᶜ

/-- Concrete actual exterior paths with the signed quadratic physical clock. -/
def exteriorNode {H : Homotopy} {a : Param} {x : AngleConfig 2}
    {R : BranchNormalForm (localBranch H a x 0) (localBranch H a x 1)} {C : Coordinates R x.2}
    (T : CoarseTracking C) (d ℓ : ℝ) (c : CoarseLabel T) : Circle :=
  T.tracking.node c (R.scale*d^2*quarterTime ℓ)

/-- One actual supported source motion of the actual finite exterior labels.
Selected completeness and actual raw pair-LI are proved outputs. -/
structure NodeMotion {H : Homotopy} {a : Param} {x : AngleConfig 2}
    {R : BranchNormalForm (localBranch H a x 0) (localBranch H a x 1)} {C : Coordinates R x.2}
    (T : CoarseTracking C) {d : ℝ} (N : NormalizedData R C d) where
  clock_inside : ∀ ℓ, R.scale*d^2*quarterTime ℓ ∈ T.tracking.domain
  node_smooth : ∀ c : CoarseLabel T, ContMDiff 𝓘(ℝ,ℝ) (𝓡 1) ∞ (fun ℓ => exteriorNode T d ℓ c)
  node_injective : ∀ ℓ, Injective (exteriorNode T d ℓ)
  node_double : ∀ ℓ c, exteriorNode T d ℓ c ≠ exteriorNode T d ℓ c.swap ∧
    stationaryCurve N (ℓ,exteriorNode T d ℓ c) = stationaryCurve N (ℓ,exteriorNode T d ℓ c.swap)
  node_raw_transverse : ∀ ℓ c, LinearIndependent ℝ
    ![angularTangent (fun z => precutCurve C (R.scale*d^2*quarterTime ℓ,z)) (exteriorNode T d ℓ c),
      angularTangent (fun z => precutCurve C (R.scale*d^2*quarterTime ℓ,z)) (exteriorNode T d ℓ c.swap)]
  sourceMotion : ℝ → RelativeCirclePointMotion.CircleDiffeomorphism
  source_smooth : ContMDiff (𝓘(ℝ,ℝ).prod (𝓡 1)) (𝓡 1) ∞ (fun q : ℝ × Circle => sourceMotion q.1 q.2)
  source_inverse_smooth : ContMDiff (𝓘(ℝ,ℝ).prod (𝓡 1)) (𝓡 1) ∞
    (fun q : ℝ × Circle => (sourceMotion q.1).symm q.2)
  source_zero : ∀ z, sourceMotion 0 z = z
  source_left : ∀ ℓ, ℓ ≤ 0 → sourceMotion ℓ = sourceMotion 0
  source_right : ∀ ℓ, 1 ≤ ℓ → sourceMotion ℓ = sourceMotion 1
  source_track : ∀ ℓ c, sourceMotion ℓ (exteriorNode T d 0 c) = exteriorNode T d ℓ c
  fixedNeighborhood : Set Circle
  fixedNeighborhood_open : IsOpen fixedNeighborhood
  sourceBox_subset : closedSourceBox N ⊆ fixedNeighborhood
  source_fixed : ∀ ℓ z, z ∈ fixedNeighborhood → sourceMotion ℓ z = z
  complete : ∀ ℓ z, z ∈ selectedExterior N → ∀ w, sourceMotion ℓ z ≠ w →
    stationaryCurve N (ℓ,sourceMotion ℓ z) = stationaryCurve N (ℓ,w) →
    ∃ c, sourceMotion ℓ z = exteriorNode T d ℓ c ∧ w = exteriorNode T d ℓ c.swap

/-- Actual finite node paths avoid the constructed fixed protection. The
actual relative Circle flow then supplies sigma, its actual joint inverse,
plateaus and protected fixation. Source injectivity derives selected all-pair
completeness from the actual coarse collision alternative. -/
theorem exists_supported_node_motion {H : Homotopy} {a : Param} {x : AngleConfig 2}
    {R : BranchNormalForm (localBranch H a x 0) (localBranch H a x 1)} {C : Coordinates R x.2}
    (T : CoarseTracking C) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ d : ℝ, 0 < d → d < ε → ∀ N : NormalizedData R C d,
      Nonempty (NodeMotion T N) := by
  classical
  obtain ⟨P⟩ := exists_protected_tracking T
  let : Fintype (CoarseLabel T) := T.tracking.labels_finite.fintype
  let η := min T.timeRadius P.nodeRadius
  have hη : 0 < η := lt_min T.timeRadius_pos P.nodeRadius_pos
  have hc : 0 < |R.scale|+1 := by positivity
  let ε := min P.sourceRadius (min 1 (η/(|R.scale|+1)))
  have hε : 0 < ε := lt_min P.sourceRadius_pos (lt_min (by norm_num) (div_pos hη hc))
  refine ⟨ε,hε,?_⟩
  intro d hd hde N
  have hdP : d < P.sourceRadius := hde.trans_le (min_le_left _ _)
  have hd1 : d ≤ 1 := (hde.trans_le ((min_le_right _ _).trans (min_le_left _ _))).le
  have hdη : d < η/(|R.scale|+1) := hde.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hprod : d*(|R.scale|+1) < η := (lt_div_iff₀ hc).mp hdη
  have hd2 : d^2 ≤ d := by nlinarith
  have hclockSmall : |R.scale| *d^2/4 < η := by
    have hsq := mul_le_mul_of_nonneg_left hd2 (abs_nonneg R.scale)
    nlinarith [abs_nonneg R.scale]
  have hT : |R.scale| *d^2/4 < T.timeRadius := hclockSmall.trans_le (min_le_left _ _)
  have hP : |R.scale| *d^2/4 < P.nodeRadius := hclockSmall.trans_le (min_le_right _ _)
  have hin : ∀ ℓ, R.scale*d^2*quarterTime ℓ ∈ T.tracking.domain :=
    fun ℓ => T.normalized_tracking_time d (quarterTime ℓ) (quarterTime_mem ℓ) hT
  have hclock : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ∞ (fun ℓ => R.scale*d^2*quarterTime ℓ) :=
    (contDiff_const.mul quarterTime_smooth).contMDiff
  have hs : ∀ c : CoarseLabel T, ContMDiff 𝓘(ℝ,ℝ) (𝓡 1) ∞ (fun ℓ => exteriorNode T d ℓ c) := by
    intro c
    apply contMDiffOn_univ.mp
    exact (T.tracking.node_smooth c).comp hclock.contMDiffOn (fun ℓ _ => hin ℓ)
  have hi : ∀ ℓ, Injective (exteriorNode T d ℓ) := fun ℓ => T.tracking.node_injective _ (hin ℓ)
  have hboxL : closedSourceBox N ⊆ P.L := by
    intro z hz
    obtain ⟨i,s,hs,rfl⟩ := mem_iUnion.mp hz
    exact interior_subset (P.normalized_arcs N (by simpa only [abs_of_pos hd] using hdP) i s (abs_le.mpr hs))
  have hnL : ∀ ℓ c, exteriorNode T d ℓ c ∉ P.L :=
    fun ℓ c => P.normalized_node_avoid d (quarterTime ℓ) (quarterTime_mem ℓ) hP c
  have hav : ∀ ℓ ∈ Icc (0 : ℝ) 1, ∀ c, exteriorNode T d ℓ c ∉ closedSourceBox N :=
    fun ℓ _ c hc => hnL ℓ c (hboxL hc)
  have hl : ∀ ℓ, ℓ ≤ 0 → exteriorNode T d ℓ = exteriorNode T d 0 := by
    intro ℓ hℓ
    funext c
    simp only [exteriorNode,quarterTime_left hℓ]
  have hr : ∀ ℓ, 1 ≤ ℓ → exteriorNode T d ℓ = exteriorNode T d 1 := by
    intro ℓ hℓ
    funext c
    simp only [exteriorNode,quarterTime_right hℓ]
  obtain ⟨σ,hσ,hσi,hσ0,hσl,hσr,htrack,V,hV,hboxV,hfix⟩ :=
    RelativeCirclePointMotion.exists_relative_circleFamily hs (fun ℓ _ => hi ℓ)
      (closedSourceBox N) (closedSourceBox_isCompact N).isClosed hav hl hr
  refine ⟨{
    clock_inside := hin, node_smooth := hs, node_injective := hi,
    node_double := ?_, node_raw_transverse := ?_,
    sourceMotion := σ, source_smooth := hσ, source_inverse_smooth := hσi,
    source_zero := hσ0, source_left := hσl, source_right := hσr, source_track := htrack,
    fixedNeighborhood := V, fixedNeighborhood_open := hV, sourceBox_subset := hboxV, source_fixed := hfix,
    complete := ?_ }⟩
  · intro ℓ c
    have hh := T.tracking.node_double _ (hin ℓ) c
    refine ⟨hh.1,?_⟩
    exact (normalizedCurve_fibre_iff_precut N (quarterTime ℓ) _ _).mpr hh.2
  · intro ℓ c
    exact T.tracking.node_transverse _ (hin ℓ) c
  · intro ℓ z hz w hzw heq
    rcases T.normalized_capture N hT (quarterTime ℓ) (quarterTime_mem ℓ) _ _ hzw heq with hlocal | hnode
    · have hzcore := (NormalizedLocalCollision.in_localCore hlocal).1
      have hzbox := localCore_subset_closedSourceBox N hzcore
      have hself : σ ℓ z = z := (σ ℓ).injective (hfix ℓ (σ ℓ z) (hboxV hzbox))
      rw [hself] at hzcore
      exact (hz hzcore).elim
    · exact hnode

/-- Actual RII data construct the finite labels and actual supported source
family for EVERY sufficiently small SAME supplied normalized witness. -/
theorem generic_supported_exterior_nodes {H : Homotopy}
    (hH : ContMDiff (𝓘(ℝ,ℝ).prod (𝓡 1)) 𝓘(ℝ,Space) ∞ H)
    {a : Param} (hg : GoodSeparated H a) (x : AngleConfig 2)
    (hx : x ∈ domain 2) (hz : test riiTest H (a,x) = 0)
    {R : BranchNormalForm (localBranch H a x 0) (localBranch H a x 1)} (C : Coordinates R x.2) :
    ∃ T : CoarseTracking C, ∃ ε : ℝ, 0 < ε ∧ ∀ d : ℝ, 0 < d → d < ε →
      ∀ N : NormalizedData R C d, Nonempty (NodeMotion T N) := by
  obtain ⟨T⟩ := exists_coarse_tracking hH hg x hx hz C
  obtain ⟨ε,hε,hm⟩ := exists_supported_node_motion T
  exact ⟨T,ε,hε,hm⟩

/-- The actual derivative of a genuine plane diffeomorphism is injective. -/
theorem planeDiffeomorph_fderiv_injective (e : Plane ≃ₘ[ℝ] Plane) (y : Plane) :
    Injective (fderiv ℝ e y) := by
  let L := fderiv ℝ e y
  let M := fderiv ℝ e.symm (e y)
  have he : HasFDerivAt e L y := (e.contMDiff.contDiff.differentiable (by simp) y).hasFDerivAt
  have hi : HasFDerivAt e.symm M (e y) := (e.symm.contMDiff.contDiff.differentiable (by simp) (e y)).hasFDerivAt
  have hid : HasFDerivAt (e.symm ∘ e) (ContinuousLinearMap.id ℝ Plane) y := by
    convert (hasFDerivAt_id y) using 1
    funext z
    exact e.symm_apply_apply z
  have hML : M.comp L = ContinuousLinearMap.id ℝ Plane := (hi.comp y he).unique hid
  have hleft : ∀ v : Plane, M (L v) = v := by
    intro v
    simpa only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply] using congrArg (fun f => f v) hML
  intro v w hvw
  rw [← hleft v,← hleft w,hvw]

theorem angularTangent_target_diffeomorph {γ : Circle → Plane}
    (hγ : ContMDiff (𝓡 1) 𝓘(ℝ,Plane) ∞ γ) (e : Plane ≃ₘ[ℝ] Plane) (z : Circle) :
    angularTangent (e ∘ γ) z = (fderiv ℝ e (γ z)) (angularTangent γ z) := by
  have he : HasFDerivAt e (fderiv ℝ e (γ z)) (γ (z*Circle.exp 0)) := by
    simpa using (e.contMDiff.contDiff.differentiable (by simp) (γ z)).hasFDerivAt
  exact (he.comp_hasDerivAt 0 (DiagramStability.angular_hasDerivAt hγ z)).deriv

theorem transverse_target_diffeomorph {γ : Circle → Plane}
    (hγ : ContMDiff (𝓡 1) 𝓘(ℝ,Plane) ∞ γ) (e : Plane ≃ₘ[ℝ] Plane)
    (z w : Circle) (heq : γ z = γ w)
    (hli : LinearIndependent ℝ ![angularTangent γ z,angularTangent γ w]) :
    LinearIndependent ℝ ![angularTangent (e ∘ γ) z,angularTangent (e ∘ γ) w] := by
  rw [angularTangent_target_diffeomorph hγ,angularTangent_target_diffeomorph hγ,← heq]
  let L := fderiv ℝ e (γ z)
  have hm := hli.map' L.toLinearMap (LinearMap.ker_eq_bot.mpr (planeDiffeomorph_fderiv_injective e (γ z)))
  convert hm using 1
  funext i
  fin_cases i <;> rfl

def postcutDiffeomorph {H : Homotopy} {a : Param} {x : AngleConfig 2}
    {R : BranchNormalForm (localBranch H a x 0) (localBranch H a x 1)} {C : Coordinates R x.2}
    {d : ℝ} (N : NormalizedData R C d) (τ : ℝ) : Plane ≃ₘ[ℝ] Plane :=
  N.chart.symm.trans ((N.cutoffMotion τ).trans N.chart)

/-- True actual normalized tangents are linearly independent at exterior nodes. -/
theorem NodeMotion.normalized_transverse {H : Homotopy}
    (hH : ContMDiff (𝓘(ℝ,ℝ).prod (𝓡 1)) 𝓘(ℝ,Space) ∞ H)
    {a : Param} {x : AngleConfig 2}
    {R : BranchNormalForm (localBranch H a x 0) (localBranch H a x 1)} {C : Coordinates R x.2}
    {T : CoarseTracking C} {d : ℝ} {N : NormalizedData R C d} (M : NodeMotion T N)
    (ℓ : ℝ) (c : CoarseLabel T) : LinearIndependent ℝ
      ![angularTangent (fun z => stationaryCurve N (ℓ,z)) (exteriorNode T d ℓ c),
        angularTangent (fun z => stationaryCurve N (ℓ,z)) (exteriorNode T d ℓ c.swap)] := by
  have hγ : ContMDiff (𝓡 1) 𝓘(ℝ,Plane) ∞ (fun z => precutCurve C (R.scale*d^2*quarterTime ℓ,z)) :=
    (precutCurve_smooth hH C).comp (contMDiff_const.prodMk contMDiff_id)
  have heq := (T.tracking.node_double _ (M.clock_inside ℓ) c).2
  have hfun : (fun z => stationaryCurve N (ℓ,z)) = postcutDiffeomorph N (quarterTime ℓ) ∘
      (fun z => precutCurve C (R.scale*d^2*quarterTime ℓ,z)) := by
    funext z
    exact normalizedCurve_eq_precut N (quarterTime ℓ) z
  rw [hfun]
  exact transverse_target_diffeomorph hγ _ _ _ heq (M.node_raw_transverse ℓ c)

/-- Every actual partner of a selected reparametrized source has genuine LI. -/
theorem NodeMotion.selected_transverse {H : Homotopy}
    (hH : ContMDiff (𝓘(ℝ,ℝ).prod (𝓡 1)) 𝓘(ℝ,Space) ∞ H)
    {a : Param} {x : AngleConfig 2}
    {R : BranchNormalForm (localBranch H a x 0) (localBranch H a x 1)} {C : Coordinates R x.2}
    {T : CoarseTracking C} {d : ℝ} {N : NormalizedData R C d} (M : NodeMotion T N)
    (ℓ : ℝ) (z : Circle) (hz : z ∈ selectedExterior N) (w : Circle)
    (hne : M.sourceMotion ℓ z ≠ w)
    (heq : stationaryCurve N (ℓ,M.sourceMotion ℓ z) = stationaryCurve N (ℓ,w)) :
    LinearIndependent ℝ ![angularTangent (fun v => stationaryCurve N (ℓ,v)) (M.sourceMotion ℓ z),
      angularTangent (fun v => stationaryCurve N (ℓ,v)) w] := by
  obtain ⟨c,hc,hcw⟩ := M.complete ℓ z hz w hne heq
  rw [hc,hcw]
  exact M.normalized_transverse hH ℓ c

/-- The stationary actual normalized family is jointly smooth. -/
theorem stationaryCurve_smooth {H : Homotopy}
    (hH : ContMDiff (𝓘(ℝ,ℝ).prod (𝓡 1)) 𝓘(ℝ,Space) ∞ H)
    {a : Param} {x : AngleConfig 2}
    {R : BranchNormalForm (localBranch H a x 0) (localBranch H a x 1)} {C : Coordinates R x.2}
    {d : ℝ} (N : NormalizedData R C d) :
    ContMDiff (𝓘(ℝ,ℝ).prod (𝓡 1)) 𝓘(ℝ,Plane) ∞ (stationaryCurve N) := by
  have hmovie : ContMDiff (𝓘(ℝ,ℝ).prod (𝓡 1)) 𝓘(ℝ,Plane) ∞
      (fun q : ℝ × Circle => planeFamily H a (x.1+R.scale*d^2*q.1) (N.sourceMotion q.1 q.2)) :=
    (planeFamily_contMDiff hH a).comp
      ((contMDiff_const.add (contMDiff_const.mul contMDiff_fst)).prodMk N.sourceMotion_smooth)
  have hn : ContMDiff (𝓘(ℝ,ℝ).prod (𝓡 1)) 𝓘(ℝ,Plane) ∞
      (fun q : ℝ × Circle => normalizedCurve N q.1 q.2) :=
    N.planeMotion_smooth.contMDiff.comp (contMDiff_fst.prodMk_space hmovie)
  exact hn.comp ((quarterTime_smooth.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)

/-- An actual tangency excludes every simultaneous actual cusp. -/
theorem tangency_slice_velocity_ne_zero {H : Homotopy}
    (hH : ContMDiff (𝓘(ℝ,ℝ).prod (𝓡 1)) 𝓘(ℝ,Space) ∞ H)
    {a : Param} (hg : GoodSeparated H a) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    {S : Finset Circle} (hS : TangencyEvent H a t S) (p : Circle) :
    circleVelocity H a t p ≠ 0 := by
  intro hp
  exact cusp_tangency_impossible hH hg t ht hp hS

/-- The actual critical tangency slice is globally immersed even though its
central pair tangents are dependent. -/
theorem tangency_slice_isDiffImmersion {H : Homotopy}
    (hH : ContMDiff (𝓘(ℝ,ℝ).prod (𝓡 1)) 𝓘(ℝ,Space) ∞ H)
    {a : Param} (hg : GoodSeparated H a) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    {S : Finset Circle} (hS : TangencyEvent H a t S) (p : Circle) :
    IsDiffImmersionAt (𝓡 1) 𝓘(ℝ,Plane) (planeFamily H a t) p := by
  have hs : ContMDiff (𝓡 1) 𝓘(ℝ,Plane) ∞ (planeFamily H a t) :=
    (planeFamily_contMDiff hH a).comp (contMDiff_const.prodMk contMDiff_id)
  apply circle_isDiffImmersionAt_of_nonzero_angular_deriv hs
    (velocity := fun θ => planeJet H 1 (a,(t,θ)))
  · intro θ
    simpa only [Function.comp_def,planeJet_zero] using planeJet_hasDerivAt hH 0 a t θ
  · intro θ
    simpa only [circleVelocity_exp hH] using tangency_slice_velocity_ne_zero hH hg ht hS (Circle.exp θ)

/-- Actual supported sigma and true GLOBAL normalized immersion are obtained
simultaneously for all sufficiently small SAME supplied normalized witnesses. -/
theorem generic_supported_exterior_nodes_regular {H : Homotopy}
    (hH : ContMDiff (𝓘(ℝ,ℝ).prod (𝓡 1)) 𝓘(ℝ,Space) ∞ H)
    {a : Param} (hg : GoodSeparated H a) (x : AngleConfig 2)
    (hx : x ∈ domain 2) (hz : test riiTest H (a,x) = 0)
    {R : BranchNormalForm (localBranch H a x 0) (localBranch H a x 1)} (C : Coordinates R x.2) :
    ∃ T : CoarseTracking C, ∃ ε : ℝ, 0 < ε ∧ ∀ d : ℝ, 0 < d → d < ε →
      ∀ N : NormalizedData R C d, ∃ _M : NodeMotion T N, ∀ ℓ z,
        IsDiffImmersionAt (𝓡 1) 𝓘(ℝ,Plane) (fun w => stationaryCurve N (ℓ,w)) z := by
  have hS := anglePairEvent hH x hx hz
  have hshift : ContMDiff (𝓘(ℝ,ℝ).prod (𝓡 1)) 𝓘(ℝ,Plane) ∞
      (fun q : ℝ × Circle => planeFamily H a (x.1+q.1) q.2) :=
    (planeFamily_contMDiff hH a).comp ((contMDiff_const.add contMDiff_fst).prodMk contMDiff_snd)
  have hreg := RelativeCrossingStability.eventually_regular hshift (p₀ := (0 : ℝ))
    (fun z => by simpa only [add_zero] using tangency_slice_isDiffImmersion hH hg hx.1 hS z)
  obtain ⟨η,hη,hregball⟩ := Metric.mem_nhds_iff.mp hreg
  obtain ⟨T,ε,hε,hm⟩ := generic_supported_exterior_nodes hH hg x hx hz C
  have hc : 0 < |R.scale|+1 := by positivity
  let εR := min 1 (η/(|R.scale|+1))
  have hεR : 0 < εR := lt_min (by norm_num) (div_pos hη hc)
  refine ⟨T,min ε εR,lt_min hε hεR,?_⟩
  intro d hd hdmin N
  obtain ⟨M⟩ := hm d hd (hdmin.trans_le (min_le_left _ _)) N
  refine ⟨M,?_⟩
  intro ℓ z
  have hdR : d < εR := hdmin.trans_le (min_le_right _ _)
  have hd1 : d ≤ 1 := (hdR.trans_le (min_le_left _ _)).le
  have hprod : d*(|R.scale|+1) < η := (lt_div_iff₀ hc).mp (hdR.trans_le (min_le_right _ _))
  have hd2 : d^2 ≤ d := by nlinarith
  have hclockSmall : |R.scale| *d^2/4 < η := by
    have hsq := mul_le_mul_of_nonneg_left hd2 (abs_nonneg R.scale)
    nlinarith [abs_nonneg R.scale]
  have ht : |R.scale*d^2*quarterTime ℓ| < η :=
    (normalized_clock_bound _ _ _ (quarterTime_mem ℓ)).trans_lt hclockSmall
  have htm : R.scale*d^2*quarterTime ℓ ∈ Metric.ball (0 : ℝ) η := by
    simpa only [Metric.mem_ball,Real.dist_eq,sub_zero] using ht
  have hf := hregball htm (N.sourceMotion (quarterTime ℓ) z)
  have hs := ((N.sourceMotion (quarterTime ℓ)).isLocalDiffeomorph z).isDiffImmersionAt (by simp)
  have hp := ((N.planeMotion (quarterTime ℓ)).isLocalDiffeomorph
    (planeFamily H a (x.1+R.scale*d^2*quarterTime ℓ) (N.sourceMotion (quarterTime ℓ) z))).isDiffImmersionAt (by simp)
  exact hp.comp (f := fun w => planeFamily H a (x.1+R.scale*d^2*quarterTime ℓ) (N.sourceMotion (quarterTime ℓ) w)) (hf.comp hs)

theorem stationaryCurve_left {H : Homotopy} {a : Param} {x : AngleConfig 2}
    {R : BranchNormalForm (localBranch H a x 0) (localBranch H a x 1)} {C : Coordinates R x.2}
    {d : ℝ} (N : NormalizedData R C d) (ℓ : ℝ) (hℓ : ℓ ≤ 0) (z : Circle) :
    stationaryCurve N (ℓ,z) = stationaryCurve N (0,z) := by
  simp only [stationaryCurve,quarterTime_left hℓ]

theorem stationaryCurve_right {H : Homotopy} {a : Param} {x : AngleConfig 2}
    {R : BranchNormalForm (localBranch H a x 0) (localBranch H a x 1)} {C : Coordinates R x.2}
    {d : ℝ} (N : NormalizedData R C d) (ℓ : ℝ) (hℓ : 1 ≤ ℓ) (z : Circle) :
    stationaryCurve N (ℓ,z) = stationaryCurve N (1,z) := by
  simp only [stationaryCurve,quarterTime_right hℓ]

/-- The same fixed open neighborhood bounds one common compact source support. -/
def NodeMotion.sourceSupport {H : Homotopy} {a : Param} {x : AngleConfig 2}
    {R : BranchNormalForm (localBranch H a x 0) (localBranch H a x 1)} {C : Coordinates R x.2}
    {T : CoarseTracking C} {d : ℝ} {N : NormalizedData R C d} (M : NodeMotion T N) : Set Circle :=
  M.fixedNeighborhoodᶜ

theorem NodeMotion.sourceSupport_isCompact {H : Homotopy} {a : Param} {x : AngleConfig 2}
    {R : BranchNormalForm (localBranch H a x 0) (localBranch H a x 1)} {C : Coordinates R x.2}
    {T : CoarseTracking C} {d : ℝ} {N : NormalizedData R C d} (M : NodeMotion T N) :
    IsCompact M.sourceSupport := M.fixedNeighborhood_open.isClosed_compl.isCompact

theorem NodeMotion.source_fixed_outside {H : Homotopy} {a : Param} {x : AngleConfig 2}
    {R : BranchNormalForm (localBranch H a x 0) (localBranch H a x 1)} {C : Coordinates R x.2}
    {T : CoarseTracking C} {d : ℝ} {N : NormalizedData R C d} (M : NodeMotion T N)
    (ℓ : ℝ) (z : Circle) (hz : z ∉ M.sourceSupport) : M.sourceMotion ℓ z = z :=
  M.source_fixed ℓ z (not_not.mp hz)

/-- Restrict the actual joint source family and inverse to one genuine path. -/
def NodeMotion.sourceDiffeotopy {H : Homotopy} {a : Param} {x : AngleConfig 2}
    {R : BranchNormalForm (localBranch H a x 0) (localBranch H a x 1)} {C : Coordinates R x.2}
    {T : CoarseTracking C} {d : ℝ} {N : NormalizedData R C d} (M : NodeMotion T N) :
    TauCeti.Diffeotopy (𝓡 1) ∞ Circle :=
  RelativeCirclePointMotion.familyDiffeotopy M.sourceMotion M.source_smooth M.source_inverse_smooth M.source_zero

@[simp] theorem NodeMotion.sourceDiffeotopy_apply {H : Homotopy} {a : Param} {x : AngleConfig 2}
    {R : BranchNormalForm (localBranch H a x 0) (localBranch H a x 1)} {C : Coordinates R x.2}
    {T : CoarseTracking C} {d : ℝ} {N : NormalizedData R C d} (M : NodeMotion T N)
    (u : unitInterval) (z : Circle) : M.sourceDiffeotopy (u,z) = M.sourceMotion (u : ℝ) z := rfl

/-- Actual generic RII data construct R/C first, then actual normalized N,
supported sigma and true global regularity at ALL sufficiently small scales. -/
theorem generic_rii_supported_nodes_regular {H : Homotopy}
    (hH : ContMDiff (𝓘(ℝ,ℝ).prod (𝓡 1)) 𝓘(ℝ,Space) ∞ H)
    {a : Param} (hg : GoodSeparated H a) (x : AngleConfig 2)
    (hx : x ∈ domain 2) (hz : test riiTest H (a,x) = 0) :
    ∃ (R : BranchNormalForm (localBranch H a x 0) (localBranch H a x 1)) (C : Coordinates R x.2)
      (T : CoarseTracking C), ∃ ε : ℝ, 0 < ε ∧ ∀ d : ℝ, 0 < d → d < ε →
      ∃ (N : NormalizedData R C d) (_M : NodeMotion T N), ∀ ℓ z,
        IsDiffImmersionAt (𝓡 1) 𝓘(ℝ,Plane) (fun w => stationaryCurve N (ℓ,w)) z := by
  obtain ⟨R,C,_,_⟩ := generic_rii_common_coordinates hH hg.base x hx hz
  obtain ⟨T,εS,hεS,hS⟩ := generic_supported_exterior_nodes_regular hH hg x hx hz C
  obtain ⟨εN,hεN,hN⟩ := TangencyNormalizedMotion.exists_all_small_scales R C
  refine ⟨R,C,T,min εS εN,lt_min hεS hεN,?_⟩
  intro d hd hde
  obtain ⟨N⟩ := hN d hd (hde.trans_le (min_le_right _ _))
  obtain ⟨M,hreg⟩ := hS d hd (hde.trans_le (min_le_left _ _)) N
  exact ⟨N,M,hreg⟩

end KnotHolonomy.Unknotting.DiagramEquivalence.TangencySupportedNodes


