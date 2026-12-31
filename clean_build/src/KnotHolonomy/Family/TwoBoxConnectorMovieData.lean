import KnotHolonomy.Family.TwoBoxConnectorSecantData
import KnotHolonomy.Family.TwoBoxMixedConnectorIncidence
import Mathlib.Topology.Compactness.Compact
import Mathlib.Analysis.Calculus.MeanValue

/-! Literal heights, collars and scheduling for the actual connector family.
The actual Circle source charts and global movie assembly are separate constructions. -/
noncomputable section
open Set Function Filter Topology
open scoped ContDiff BigOperators
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

namespace KnotHolonomy.Family.TwoBoxConnectorMovieData
open TwoBoxConnectorArcData TwoBoxConnectorJetData TwoBoxConnectorSecantData

abbrev R3 := TwoBoxConnectorArcData.R3

def sideSource (e : Fin 2) (r : ℝ) : ℝ := ![r,1-r] e
def adjacentBox (j : Fin 4) (e : Fin 2) : Fin 2 := ![(startBox j).1,(endBox j).1] e
def planePoint (m : ℕ) (j : Fin 4) (u s : ℝ) : R3 :=
  ![(plane m j u s).re,(plane m j u s).im,0]
def outwardRate (m : ℕ) (j : Fin 4) : ℝ :=
  2*TwoBoxSourceClock.connectorLength m j/DoubleTwistLayout.width m

private theorem rate_pos (m : ℕ) (j : Fin 4) : 0<outwardRate m j :=
  div_pos (mul_pos (by norm_num) (oldLength_pos m j)) (TwoBoxFamilyCoordinates.width_positive m)

private theorem sideSource_smooth (e : Fin 2) : ContDiff ℝ ∞ (sideSource e) := by
  fin_cases e
  · exact contDiff_id
  · exact contDiff_const.sub contDiff_id

private theorem outwardDistance_smooth (j : Fin 4) (e : Fin 2) : ContDiff ℝ ∞ (outwardDistance j e) := by
  fin_cases j <;> fin_cases e
  · exact (contDiff_apply ℝ ℝ 0).add contDiff_const
  · exact (contDiff_apply ℝ ℝ 1).sub contDiff_const
  · exact (contDiff_apply ℝ ℝ 1).neg.sub contDiff_const
  · exact (contDiff_apply ℝ ℝ 0).add contDiff_const
  · exact (contDiff_apply ℝ ℝ 0).neg.sub contDiff_const
  · exact (contDiff_apply ℝ ℝ 1).neg.sub contDiff_const
  · exact (contDiff_apply ℝ ℝ 1).sub contDiff_const
  · exact (contDiff_apply ℝ ℝ 0).neg.sub contDiff_const

private theorem planePoint_joint_smooth (m : ℕ) (j : Fin 4) :
    ContDiff ℝ ∞ (fun q:ℝ×ℝ=>planePoint m j q.1 q.2) := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · exact Complex.reCLM.contDiff.comp (plane_joint_smooth m j)
  · exact Complex.imCLM.contDiff.comp (plane_joint_smooth m j)
  · exact contDiff_const

private def outwardFamily (m : ℕ) (j : Fin 4) (e : Fin 2) (q : ℝ×ℝ) : ℝ :=
  outwardDistance j e (planePoint m j q.1 (sideSource e q.2))

private theorem outwardFamily_smooth (m : ℕ) (j : Fin 4) (e : Fin 2) : ContDiff ℝ ∞ (outwardFamily m j e) :=
  (outwardDistance_smooth j e).comp
    ((planePoint_joint_smooth m j).comp (contDiff_fst.prodMk ((sideSource_smooth e).comp contDiff_snd)))

private theorem deriv_eq_on_closed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ→E} {a b s : ℝ} (hab : a<b) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (heq : EqOn f g (Icc a b)) (hs : s∈Icc a b) : deriv f s=deriv g s := by
  have hdF:=(hf.differentiable (by simp) s).hasDerivAt.hasDerivWithinAt (s:=Icc a b)
  have hdG:=(hg.differentiable (by simp) s).hasDerivAt.hasDerivWithinAt (s:=Icc a b)
  exact UniqueDiffWithinAt.eq_deriv (Icc a b) (uniqueDiffOn_Icc hab s hs)
    hdF (hdG.congr_of_mem heq hs)

private theorem outward_plane_outside (m : ℕ) (j : Fin 4) (e : Fin 2) (u : ℝ) {s : ℝ}
    (hs : s≤0∨1≤s) : outwardDistance j e (planePoint m j u s)=outwardDistance j e (gamma0 m j s) := by
  fin_cases j <;> fin_cases e <;> simp [outwardDistance,planePoint,plane_outside m _ u hs,planeCurve,complexPoint]

private theorem baseline_outward_linear (m : ℕ) (j : Fin 4) (e : Fin 2) {r : ℝ}
    (hr : r∈Icc (0:ℝ) (1/(8*TwoBoxSourceClock.connectorLength m j))) :
    outwardDistance j e (gamma0 m j (sideSource e r))=outwardRate m j*r := by
  have hd:=oldLength_pos m j
  have hp : TwoBoxSourceClock.connectorLength m j*r∈Icc (0:ℝ) (1/8) := by
    constructor
    · exact mul_nonneg hd.le hr.1
    · have h:=mul_le_mul_of_nonneg_left hr.2 hd.le
      have he : TwoBoxSourceClock.connectorLength m j*(1/(8*TwoBoxSourceClock.connectorLength m j))=1/8 := by
        field_simp [hd.ne']
      simpa only [he] using h
  have hc : TwoBoxSourceClock.connectorLength m j*r/TwoBoxSourceClock.connectorLength m j=r := by
    field_simp [hd.ne']
  fin_cases e
  · have h:=gamma0_start_outwardDistance m j hp
    rw [hc] at h
    change outwardDistance j 0 (gamma0 m j r)=_
    rw [h]
    unfold outwardRate
    ring
  · have h:=gamma0_end_outwardDistance m j hp
    rw [hc] at h
    change outwardDistance j 1 (gamma0 m j (1-r))=_
    rw [h]
    unfold outwardRate
    ring

private theorem planePoint_fixed_smooth (m : ℕ) (j : Fin 4) (u : ℝ) : ContDiff ℝ ∞ (planePoint m j u) := by
  change ContDiff ℝ ∞ ((fun q:ℝ×ℝ=>planePoint m j q.1 q.2) ∘ (fun s:ℝ=>(u,s)))
  apply (planePoint_joint_smooth m j).comp
  exact (show ContDiff ℝ ∞ (fun _ :ℝ=>u) from contDiff_const).prodMk contDiff_id

theorem plane_endpoint_outward_deriv (m : ℕ) (j : Fin 4) (e : Fin 2) (u : ℝ) :
    HasDerivAt (fun r=>outwardDistance j e (planePoint m j u (sideSource e r))) (outwardRate m j) 0 := by
  let f : ℝ→ℝ := fun r=>outwardDistance j e (gamma0 m j (sideSource e r))
  let g : ℝ→ℝ := fun r=>outwardDistance j e (planePoint m j u (sideSource e r))
  have hf : ContDiff ℝ ∞ f := (outwardDistance_smooth j e).comp ((gamma0_smooth m j).comp (sideSource_smooth e))
  have hg : ContDiff ℝ ∞ g := (outwardDistance_smooth j e).comp ((planePoint_fixed_smooth m j u).comp (sideSource_smooth e))
  have he : EqOn f (fun r=>outwardRate m j*r) (Icc (0:ℝ) (1/(8*TwoBoxSourceClock.connectorLength m j))) :=
    fun _ hr=>baseline_outward_linear m j e hr
  have ha : 0<1/(8*TwoBoxSourceClock.connectorLength m j) :=
    div_pos (by norm_num) (mul_pos (by norm_num) (oldLength_pos m j))
  have hd:=deriv_eq_on_closed ha hf (contDiff_const.mul contDiff_id) he ⟨le_rfl,ha.le⟩
  have hlinear : deriv (fun r:ℝ=>outwardRate m j*r) 0=outwardRate m j := by
    simpa only [mul_one,id_eq] using ((hasDerivAt_id (0:ℝ)).const_mul (outwardRate m j)).deriv
  have hegf : EqOn g f (Icc (-1:ℝ) 0) := by
    intro r hr
    apply outward_plane_outside m j e u
    fin_cases e
    · exact Or.inl hr.2
    · exact Or.inr (by change 1≤1-r;linarith [hr.2])
  have hgf:=deriv_eq_on_closed (by norm_num : (-1:ℝ)<0) hg hf hegf (by norm_num : (0:ℝ)∈Icc (-1:ℝ) 0)
  have hderiv : deriv g 0=outwardRate m j := hgf.trans (hd.trans hlinear)
  simpa only [hderiv] using (hg.differentiable (by simp) 0).hasDerivAt

private theorem uniform_open_collar {S : Set (ℝ×ℝ)} (hS : IsOpen S)
    (h0 : ∀ u∈Icc (0:ℝ) 1,(u,0)∈S) :
    ∃ ε:ℝ,0<ε∧∀u∈Icc (0:ℝ) 1,∀r∈Icc (0:ℝ) ε,(u,r)∈S := by
  have ht : S∈(𝓝ˢ (Icc (0:ℝ) 1)) ×ˢ 𝓝 (0:ℝ) :=
    isCompact_Icc.mem_nhdsSet_prod_of_forall fun u hu=>by
      rw [←nhds_prod_eq]
      exact hS.mem_nhds (h0 u hu)
  obtain ⟨U,hU,V,hV,hUV⟩:=Filter.mem_prod_iff.mp ht
  obtain ⟨a,ha,hAV⟩:=Metric.mem_nhds_iff.mp hV
  refine ⟨a/2,by linarith,?_⟩
  intro u hu r hr
  apply hUV
  constructor
  · exact mem_of_mem_nhds ((mem_nhdsSet_iff_forall.mp hU) u hu)
  · apply hAV
    rw [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs,abs_of_nonneg hr.1]
    linarith [hr.2]

private def sidePlane (m : ℕ) (j : Fin 4) (e : Fin 2) (q : ℝ×ℝ) : ℂ :=
  plane m j q.1 (sideSource e q.2)

private theorem sidePlane_smooth (m : ℕ) (j : Fin 4) (e : Fin 2) : ContDiff ℝ ∞ (sidePlane m j e) :=
  (plane_joint_smooth m j).comp (contDiff_fst.prodMk ((sideSource_smooth e).comp contDiff_snd))

private def endpointComplex (j : Fin 4) (e : Fin 2) : ℂ := complexPoint (![initialPoint j,terminalPoint j] e)

private theorem planeCurve_endpoint (m : ℕ) (j : Fin 4) (b : Fin 2) (e : Fin 2) :
    planeCurve m j b (e.val:ℝ)=endpointComplex j e := by
  fin_cases e <;> fin_cases b <;> norm_num [planeCurve,endpointComplex]

private theorem sidePlane_zero (m : ℕ) (j : Fin 4) (e : Fin 2) (u : ℝ) :
    sidePlane m j e (u,0)=endpointComplex j e := by
  fin_cases e
  · change plane m j u 0=complexPoint (initialPoint j)
    rw [plane_outside m j u (Or.inl le_rfl)]
    change complexPoint (gamma0 m j 0)=complexPoint (initialPoint j)
    rw [gamma0_zero]
  · simp only [sidePlane,sideSource,endpointComplex,sub_zero]
    change plane m j u 1=complexPoint (terminalPoint j)
    rw [plane_outside m j u (Or.inr le_rfl)]
    change complexPoint (gamma0 m j 1)=complexPoint (terminalPoint j)
    rw [gamma0_one]

private theorem complex_eq_projected (p q : R3) (h : complexPoint p=complexPoint q) :
    projectedPlane p=projectedPlane q := by
  have hx:=congrArg Complex.re h
  have hy:=congrArg Complex.im h
  ext i
  fin_cases i
  · simpa [complexPoint,projectedPlane] using hx
  · simpa [complexPoint,projectedPlane] using hy

private theorem planeCurve_ne_same_family (m : ℕ) (j k : Fin 4) (hjk : j≠k) (b : Fin 2)
    {s v : ℝ} (hs : s∈Icc (0:ℝ) 1) (hv : v∈Icc (0:ℝ) 1) :
    planeCurve m j b s≠planeCurve m k b v := by
  fin_cases b
  · intro he
    exact gamma0_projected_ne_other_connector m j k hjk hs hv (complex_eq_projected _ _ he)
  · intro he
    exact gamma1_projected_ne_other_connector m j k hjk hs hv (complex_eq_projected _ _ he)

private def groundObstacle (m : ℕ) (j : Fin 4) : Set ℂ :=
  ⋃ k : {k:Fin 4 // k≠j}, ⋃ b : Fin 2, (planeCurve m k.val b) '' Icc (0:ℝ) 1

private theorem groundObstacle_compact (m : ℕ) (j : Fin 4) : IsCompact (groundObstacle m j) :=
  isCompact_iUnion fun k=>isCompact_iUnion fun b=>isCompact_Icc.image (planeCurve_smooth m k.val b).continuous

private theorem endpoint_not_groundObstacle (m : ℕ) (j : Fin 4) (e : Fin 2) :
    endpointComplex j e∉groundObstacle m j := by
  intro he
  rcases mem_iUnion.mp he with ⟨k,hk⟩
  rcases mem_iUnion.mp hk with ⟨b,v,hv,hvE⟩
  have hs : (e.val:ℝ)∈Icc (0:ℝ) 1 := by fin_cases e <;> norm_num
  exact planeCurve_ne_same_family m j k.val (Ne.symm k.property) b hs hv
    ((planeCurve_endpoint m j b e).trans hvE.symm)

private def partialOutward (m : ℕ) (j : Fin 4) (e : Fin 2) (q : ℝ×ℝ) : ℝ :=
  fderiv ℝ (outwardFamily m j e) q (0,1)

private theorem outwardFamily_hasDerivAt (m : ℕ) (j : Fin 4) (e : Fin 2) (u r : ℝ) :
    HasDerivAt (fun s=>outwardFamily m j e (u,s)) (partialOutward m j e (u,r)) r := by
  exact ((outwardFamily_smooth m j e).differentiable (by simp) (u,r)).hasFDerivAt.comp_hasDerivAt r
    ((hasDerivAt_const r u).prodMk (hasDerivAt_id r))

private theorem partialOutward_continuous (m : ℕ) (j : Fin 4) (e : Fin 2) : Continuous (partialOutward m j e) :=
  ((outwardFamily_smooth m j e).continuous_fderiv_apply (by simp)).comp (continuous_id.prodMk continuous_const)

private theorem partialOutward_zero (m : ℕ) (j : Fin 4) (e : Fin 2) (u : ℝ) :
    partialOutward m j e (u,0)=outwardRate m j :=
  (outwardFamily_hasDerivAt m j e u 0).unique (plane_endpoint_outward_deriv m j e u)

private def collarGoodSet (m : ℕ) (j : Fin 4) (e : Fin 2) : Set (ℝ×ℝ) :=
  {q | outwardRate m j/2<partialOutward m j e q ∧
    |(sidePlane m j e q).re-(endpointComplex j e).re|<1 ∧
      sidePlane m j e q∉groundObstacle m j}

private theorem collarGoodSet_open (m : ℕ) (j : Fin 4) (e : Fin 2) : IsOpen (collarGoodSet m j e) :=
  (isOpen_lt continuous_const (partialOutward_continuous m j e)).inter
    ((isOpen_lt (((Complex.reCLM.continuous.comp (sidePlane_smooth m j e).continuous).sub continuous_const).abs)
      continuous_const).inter ((groundObstacle_compact m j).isClosed.isOpen_compl.preimage (sidePlane_smooth m j e).continuous))

private theorem collarGoodSet_zero (m : ℕ) (j : Fin 4) (e : Fin 2) (u : ℝ) : (u,0)∈collarGoodSet m j e := by
  refine ⟨?_,?_,?_⟩
  · rw [partialOutward_zero]
    linarith [rate_pos m j]
  · rw [sidePlane_zero,sub_self,abs_zero]
    norm_num
  · rw [sidePlane_zero]
    exact endpoint_not_groundObstacle m j e

private theorem exists_good_radius (m : ℕ) (j : Fin 4) (e : Fin 2) :
    ∃ a:ℝ,0<a∧∀u∈Icc (0:ℝ) 1,∀r∈Icc (0:ℝ) a,(u,r)∈collarGoodSet m j e :=
  uniform_open_collar (collarGoodSet_open m j e) (fun u _=>collarGoodSet_zero m j e u)

private def goodRadius (m : ℕ) (j : Fin 4) (e : Fin 2) : ℝ := (exists_good_radius m j e).choose
private theorem goodRadius_pos (m : ℕ) (j : Fin 4) (e : Fin 2) : 0<goodRadius m j e :=
  (exists_good_radius m j e).choose_spec.1
private theorem goodRadius_good (m : ℕ) (j : Fin 4) (e : Fin 2) {u r : ℝ}
    (hu : u∈Icc (0:ℝ) 1) (hr : r∈Icc (0:ℝ) (goodRadius m j e)) :
    (u,r)∈collarGoodSet m j e := (exists_good_radius m j e).choose_spec.2 u hu r hr

def collarWidth (m : ℕ) (j : Fin 4) : ℝ :=
  min (1/4) (min (boxSideCollar m j/4) (min (1/(8*TwoBoxSourceClock.connectorLength m j))
    (min (goodRadius m j 0) (goodRadius m j 1))))

theorem collarWidth_pos (m : ℕ) (j : Fin 4) : 0<collarWidth m j :=
  lt_min (by norm_num) (lt_min (div_pos (boxSideCollar_pos m j) (by norm_num))
    (lt_min (div_pos (by norm_num) (mul_pos (by norm_num) (oldLength_pos m j)))
      (lt_min (goodRadius_pos m j 0) (goodRadius_pos m j 1))))

theorem collarWidth_bounds (m : ℕ) (j : Fin 4) :
    collarWidth m j≤1/4 ∧ collarWidth m j≤boxSideCollar m j/4 ∧
      collarWidth m j≤1/(8*TwoBoxSourceClock.connectorLength m j) := by
  refine ⟨min_le_left _ _,?_,?_⟩
  · exact (min_le_right _ _).trans (min_le_left _ _)
  · exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))

private theorem width_le_good (m : ℕ) (j : Fin 4) (e : Fin 2) : collarWidth m j≤goodRadius m j e := by
  have h : collarWidth m j≤min (goodRadius m j 0) (goodRadius m j 1) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  fin_cases e
  · exact h.trans (min_le_left _ _)
  · exact h.trans (min_le_right _ _)

private theorem width_good (m : ℕ) (j : Fin 4) (e : Fin 2) {u r : ℝ}
    (hu : u∈Icc (0:ℝ) 1) (hr : r∈Icc (0:ℝ) (collarWidth m j)) :
    (u,r)∈collarGoodSet m j e := goodRadius_good m j e hu ⟨hr.1,hr.2.trans (width_le_good m j e)⟩

private theorem outwardFamily_zero (m : ℕ) (j : Fin 4) (e : Fin 2) (u : ℝ) : outwardFamily m j e (u,0)=0 := by
  change outwardDistance j e ![(sidePlane m j e (u,0)).re,(sidePlane m j e (u,0)).im,0]=0
  rw [sidePlane_zero]
  fin_cases j <;> fin_cases e <;> norm_num [outwardDistance,endpointComplex,complexPoint,initialPoint,terminalPoint]

theorem uniform_collar_outward (m : ℕ) (j : Fin 4) (e : Fin 2) {u r : ℝ}
    (hu : u∈Icc (0:ℝ) 1) (hr : r∈Ioc (0:ℝ) (collarWidth m j)) :
    (outwardRate m j/2)*r≤outwardDistance j e (planePoint m j u (sideSource e r)) := by
  have hsmooth : ContDiff ℝ ∞ (fun s:ℝ=>outwardFamily m j e (u,s)) := by
    change ContDiff ℝ ∞ ((outwardFamily m j e) ∘ (fun s:ℝ=>(u,s)))
    apply (outwardFamily_smooth m j e).comp
    exact (show ContDiff ℝ ∞ (fun _ :ℝ=>u) from contDiff_const).prodMk contDiff_id
  have hb : ∀s∈interior (Icc (0:ℝ) (collarWidth m j)),outwardRate m j/2≤deriv (fun x=>outwardFamily m j e (u,x)) s := by
    intro s hs
    rw [(outwardFamily_hasDerivAt m j e u s).deriv]
    exact (width_good m j e hu (interior_subset hs)).1.le
  have h := (convex_Icc (0:ℝ) (collarWidth m j)).mul_sub_le_image_sub_of_le_deriv
    hsmooth.continuous.continuousOn (hsmooth.differentiable (by simp)).differentiableOn hb
    0 ⟨le_rfl,(collarWidth_pos m j).le⟩ r ⟨hr.1.le,hr.2⟩ hr.1.le
  change (outwardRate m j/2)*(r-0)≤outwardFamily m j e (u,r)-outwardFamily m j e (u,0) at h
  rw [outwardFamily_zero,sub_zero,sub_zero] at h
  exact h

theorem uniform_collar_ne_other_ground (m : ℕ) (j k : Fin 4) (hjk : j≠k) (e : Fin 2) (b : Fin 2)
    {u r v : ℝ} (hu : u∈Icc (0:ℝ) 1) (hr : r∈Icc (0:ℝ) (collarWidth m j)) (hv : v∈Icc (0:ℝ) 1) :
    plane m j u (sideSource e r)≠planeCurve m k b v := by
  intro he
  have hn:=(width_good m j e hu hr).2.2
  apply hn
  rw [show sidePlane m j e (u,r)=planeCurve m k b v from he]
  apply mem_iUnion.mpr
  refine ⟨⟨k,Ne.symm hjk⟩,mem_iUnion.mpr ⟨b,?_⟩⟩
  exact mem_image_of_mem _ hv

private theorem adjacent_box_outward_nonpos (m : ℕ) (j : Fin 4) (e : Fin 2) (i : Fin 2) {v : ℝ}
    (hv : v∈Icc (0:ℝ) 1) : outwardDistance j e (boxPoint m (adjacentBox j e) i v)≤0 := by
  fin_cases j <;> fin_cases e
  · change boxPoint m 0 i v 0+2≤0
    linarith [(boxPoint_left_core m i hv).1.2]
  · change boxPoint m 1 i v 1-1≤0
    linarith [(boxPoint_right_core m i hv).2.2]
  · change -boxPoint m 1 i v 1-1≤0
    linarith [(boxPoint_right_core m i hv).2.1]
  · change boxPoint m 0 i v 0+2≤0
    linarith [(boxPoint_left_core m i hv).1.2]
  · change -boxPoint m 0 i v 0-4≤0
    linarith [(boxPoint_left_core m i hv).1.1]
  · change -boxPoint m 1 i v 1-1≤0
    linarith [(boxPoint_right_core m i hv).2.1]
  · change boxPoint m 1 i v 1-1≤0
    linarith [(boxPoint_right_core m i hv).2.2]
  · change -boxPoint m 0 i v 0-4≤0
    linarith [(boxPoint_left_core m i hv).1.1]

private theorem outward_plane_eq_of_complex (m : ℕ) (j : Fin 4) (e : Fin 2) (u s : ℝ) (p : R3)
    (he : plane m j u s=complexPoint p) : outwardDistance j e (planePoint m j u s)=outwardDistance j e p := by
  have hx : (plane m j u s).re=p 0 := by simpa [complexPoint] using congrArg Complex.re he
  have hy : (plane m j u s).im=p 1 := by simpa [complexPoint] using congrArg Complex.im he
  fin_cases j
  · change (plane m 0 u s).re=p 0 at hx
    change (plane m 0 u s).im=p 1 at hy
    fin_cases e
    · change (plane m 0 u s).re+2=p 0+2;linarith
    · change (plane m 0 u s).im-1=p 1-1;linarith
  · change (plane m 1 u s).re=p 0 at hx
    change (plane m 1 u s).im=p 1 at hy
    fin_cases e
    · change -(plane m 1 u s).im-1= -p 1-1;linarith
    · change (plane m 1 u s).re+2=p 0+2;linarith
  · change (plane m 2 u s).re=p 0 at hx
    change (plane m 2 u s).im=p 1 at hy
    fin_cases e
    · change -(plane m 2 u s).re-4= -p 0-4;linarith
    · change -(plane m 2 u s).im-1= -p 1-1;linarith
  · change (plane m 3 u s).re=p 0 at hx
    change (plane m 3 u s).im=p 1 at hy
    fin_cases e
    · change (plane m 3 u s).im-1=p 1-1;linarith
    · change -(plane m 3 u s).re-4= -p 0-4;linarith

theorem uniform_collar_ne_box (m : ℕ) (j : Fin 4) (e : Fin 2) (p i : Fin 2) {u r v : ℝ}
    (hu : u∈Icc (0:ℝ) 1) (hr : r∈Ioc (0:ℝ) (collarWidth m j)) (hv : v∈Icc (0:ℝ) 1) :
    plane m j u (sideSource e r)≠complexPoint (boxPoint m p i v) := by
  intro he
  by_cases hp : p=adjacentBox j e
  · rw [hp] at he
    have hdist:=outward_plane_eq_of_complex m j e u (sideSource e r) _ he
    have hl:=uniform_collar_outward m j e hu hr
    have hpos : 0<(outwardRate m j/2)*r := mul_pos (div_pos (rate_pos m j) (by norm_num)) hr.1
    rw [hdist] at hl
    have hnonpos:=adjacent_box_outward_nonpos m j e i hv
    linarith
  · have hclose:=(width_good m j e hu ⟨hr.1.le,hr.2⟩).2.1
    have hx : (plane m j u (sideSource e r)).re=boxPoint m p i v 0 := by
      simpa [complexPoint] using congrArg Complex.re he
    change |(plane m j u (sideSource e r)).re-(endpointComplex j e).re|<1 at hclose
    rw [hx] at hclose
    have ha:=abs_lt.mp hclose
    fin_cases j <;> fin_cases e <;> fin_cases p <;> norm_num [adjacentBox,startBox,endBox] at hp
    all_goals norm_num [endpointComplex,complexPoint,initialPoint,terminalPoint] at ha
    all_goals first
      | (have hb:=boxPoint_left_core m i hv;linarith [hb.1.2])
      | (have hb:=boxPoint_right_core m i hv;linarith [hb.1.1])

def heightConstant (m : ℕ) (j : Fin 4) : ℝ := 2/bump (collarWidth m j)

theorem heightConstant_pos (m : ℕ) (j : Fin 4) : 0<heightConstant m j :=
  div_pos (by norm_num) (bump_pos ⟨collarWidth_pos m j,lt_of_le_of_lt (collarWidth_bounds m j).1 (by norm_num)⟩)

private theorem bump_strictMono_half : StrictMonoOn bump (Icc (0:ℝ) (1/2)) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc (0:ℝ) (1/2)) bump_smooth.continuous.continuousOn
  intro s hs
  rw [interior_Icc] at hs
  have hc : s∈Ioo (0:ℝ) 1 := ⟨hs.1,by linarith [hs.2]⟩
  rw [(bump_hasDerivAt hc).deriv]
  exact div_pos (mul_pos (bump_pos hc) (by linarith [hs.2]))
    (mul_pos (sq_pos_of_pos hs.1) (sq_pos_of_pos (by linarith [hc.2])))

theorem central_bump_ge (m : ℕ) (j : Fin 4) {s : ℝ} (hs : s∈Icc (collarWidth m j) (1-collarWidth m j)) :
    bump (collarWidth m j)≤bump s := by
  have he : collarWidth m j∈Icc (0:ℝ) (1/2) := ⟨(collarWidth_pos m j).le,by linarith [(collarWidth_bounds m j).1]⟩
  by_cases hm : s≤1/2
  · exact bump_strictMono_half.monotoneOn he ⟨he.1.trans hs.1,hm⟩ hs.1
  · rw [←bump_reflect s]
    apply bump_strictMono_half.monotoneOn he
    · constructor <;> linarith [hs.2,collarWidth_pos m j,not_le.mp hm]
    · linarith [hs.2]

theorem central_height_ge_two (m : ℕ) (j : Fin 4) (u : ℝ) {s : ℝ}
    (hs : s∈Icc (collarWidth m j) (1-collarWidth m j)) : 2≤liftedArc m j u (heightConstant m j) s 2 := by
  have hc : s∈Icc (0:ℝ) 1 := ⟨le_trans (collarWidth_pos m j).le hs.1,by linarith [hs.2,collarWidth_pos m j]⟩
  rw [liftedArc_on_core m j u (heightConstant m j) hc]
  change 2≤heightConstant m j*bump s
  have hlow:=mul_le_mul_of_nonneg_left (central_bump_ge m j hs) (heightConstant_pos m j).le
  have he : heightConstant m j*bump (collarWidth m j)=2 := by
    unfold heightConstant
    field_simp [(bump_pos ⟨collarWidth_pos m j,lt_of_le_of_lt (collarWidth_bounds m j).1 (by norm_num)⟩).ne']
  simpa only [he] using hlow

theorem boxPoint_height_abs_le_one (m : ℕ) (p i : Fin 2) {v : ℝ} (hv : v∈Icc (0:ℝ) 1) : |boxPoint m p i v 2|≤1 := by
  fin_cases p
  · change |boxPoint m 0 i v 2|≤1
    rw [boxPoint_left m i hv]
    fin_cases i <;> simpa [TwoBoxTangleClosure.leftBox,TwoBoxTangleClosure.leftPlacement,
      NormalizedIntegerTangle.normalizedMap,SmoothTwistBox.strandSign] using
      Real.abs_sin_le_one (NormalizedIntegerTangle.normalizedPhase (IntegerTwistTangle.decreasingWord m) v)
  · change |boxPoint m 1 i v 2|≤1
    rw [boxPoint_right m i hv]
    fin_cases i <;> simpa [TwoBoxTangleClosure.rightBox,TwoBoxTangleClosure.rightPlacement,
      NormalizedIntegerTangle.normalizedMap,SmoothTwistBox.strandSign] using
      Real.abs_sin_le_one (NormalizedIntegerTangle.normalizedPhase (IntegerTwistTangle.decreasingWord m) v)

def slotIndex (j : Fin 4) (a : Fin 3) : Fin 12 :=
  ⟨3*(TwoBoxMixedConnectorIncidence.replacementOrder j).val+a.val,by
    have hr:=(TwoBoxMixedConnectorIncidence.replacementOrder j).isLt
    have ha:=a.isLt
    omega⟩
def slotProgress (l : Fin 12) (t : ℝ) : ℝ := Real.smoothTransition (23*t-2*(l.val:ℝ))
def moveProgress (j : Fin 4) (t : ℝ) : ℝ := slotProgress (slotIndex j 1) t
def heightProgress (j : Fin 4) (t : ℝ) : ℝ := slotProgress (slotIndex j 0) t-slotProgress (slotIndex j 2) t
def movieHeight (m : ℕ) (j : Fin 4) (t : ℝ) : ℝ := heightConstant m j*heightProgress j t

private theorem slotProgress_index (j : Fin 4) (a : Fin 3) (t : ℝ) :
    slotProgress (slotIndex j a) t=Real.smoothTransition
      (23*t-(6*((TwoBoxMixedConnectorIncidence.replacementOrder j).val:ℝ)+2*(a.val:ℝ))) := by
  unfold slotProgress slotIndex
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  congr 1
  ring

private theorem lift_formula (j : Fin 4) (t : ℝ) : slotProgress (slotIndex j 0) t=
    Real.smoothTransition (23*t-6*((TwoBoxMixedConnectorIncidence.replacementOrder j).val:ℝ)) := by
  rw [slotProgress_index]
  norm_num
private theorem move_formula (j : Fin 4) (t : ℝ) : moveProgress j t=
    Real.smoothTransition (23*t-(6*((TwoBoxMixedConnectorIncidence.replacementOrder j).val:ℝ)+2)) := by
  rw [moveProgress,slotProgress_index]
  norm_num
private theorem lower_formula (j : Fin 4) (t : ℝ) : slotProgress (slotIndex j 2) t=
    Real.smoothTransition (23*t-(6*((TwoBoxMixedConnectorIncidence.replacementOrder j).val:ℝ)+4)) := by
  rw [slotProgress_index]
  norm_num

private theorem slot_bounds (l : Fin 12) (t : ℝ) : slotProgress l t∈Icc (0:ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩
private theorem slot_antitone (l k : Fin 12) (hlk : l.val≤k.val) (t : ℝ) : slotProgress k t≤slotProgress l t := by
  apply Real.smoothTransition.monotone
  have hcast : (l.val:ℝ)≤(k.val:ℝ) := by exact_mod_cast hlk
  linarith

theorem progress_bounds (j : Fin 4) (t : ℝ) : moveProgress j t∈Icc (0:ℝ) 1 ∧ heightProgress j t∈Icc (0:ℝ) 1 := by
  refine ⟨slot_bounds _ t,?_,?_⟩
  · have h : (slotIndex j 0).val≤(slotIndex j 2).val := by simp [slotIndex]
    exact sub_nonneg.mpr (slot_antitone _ _ h t)
  · have h0:=slot_bounds (slotIndex j 0) t
    have h2:=slot_bounds (slotIndex j 2) t
    change slotProgress (slotIndex j 0) t-slotProgress (slotIndex j 2) t≤1
    linarith [h0.2,h2.1]

private theorem transition_arg_pos {a : ℝ} (h : 0<Real.smoothTransition a) : 0<a :=
  lt_of_not_ge fun ha=>h.ne' (Real.smoothTransition.zero_of_nonpos ha)
private theorem transition_arg_lt_one {a : ℝ} (h : Real.smoothTransition a<1) : a<1 :=
  lt_of_not_ge fun ha=>h.ne (Real.smoothTransition.one_of_one_le ha)

theorem interior_move_height_one (j : Fin 4) {t : ℝ} (hu : moveProgress j t∈Ioo (0:ℝ) 1) : heightProgress j t=1 := by
  rw [move_formula] at hu
  have ha:=transition_arg_pos hu.1
  have hb:=transition_arg_lt_one hu.2
  rw [heightProgress,lift_formula,lower_formula,Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.zero_of_nonpos (by linarith)]
  norm_num

theorem movieHeight_hc (m : ℕ) (j : Fin 4) (t : ℝ) :
    movieHeight m j t≠0∨moveProgress j t=0∨moveProgress j t=1 := by
  by_cases h0 : moveProgress j t=0
  · exact Or.inr (Or.inl h0)
  by_cases h1 : moveProgress j t=1
  · exact Or.inr (Or.inr h1)
  have hb:=(progress_bounds j t).1
  have hu : moveProgress j t∈Ioo (0:ℝ) 1 :=
    ⟨lt_of_le_of_ne hb.1 (Ne.symm h0),lt_of_le_of_ne hb.2 h1⟩
  left
  rw [movieHeight,interior_move_height_one j hu,mul_one]
  exact (heightConstant_pos m j).ne'

theorem heightProgress_pos_iff (j : Fin 4) (t : ℝ) : 0<heightProgress j t ↔
    6*((TwoBoxMixedConnectorIncidence.replacementOrder j).val:ℝ)/23<t ∧
      t<(6*((TwoBoxMixedConnectorIncidence.replacementOrder j).val:ℝ)+5)/23 := by
  rw [heightProgress,lift_formula,lower_formula]
  constructor
  · intro h
    have ha : 0<Real.smoothTransition (23*t-6*((TwoBoxMixedConnectorIncidence.replacementOrder j).val:ℝ)) := by
      linarith [Real.smoothTransition.nonneg (23*t-(6*((TwoBoxMixedConnectorIncidence.replacementOrder j).val:ℝ)+4))]
    have hb : Real.smoothTransition (23*t-(6*((TwoBoxMixedConnectorIncidence.replacementOrder j).val:ℝ)+4))<1 := by
      linarith [Real.smoothTransition.le_one (23*t-6*((TwoBoxMixedConnectorIncidence.replacementOrder j).val:ℝ))]
    have hap:=transition_arg_pos ha
    have hbl:=transition_arg_lt_one hb
    constructor <;> linarith
  · rintro ⟨ha,hb⟩
    have hapos : 0<23*t-6*((TwoBoxMixedConnectorIncidence.replacementOrder j).val:ℝ) := by linarith
    have hb_lt : 23*t-(6*((TwoBoxMixedConnectorIncidence.replacementOrder j).val:ℝ)+4)<1 := by linarith
    by_cases hb0 : 23*t-(6*((TwoBoxMixedConnectorIncidence.replacementOrder j).val:ℝ)+4)≤0
    · rw [Real.smoothTransition.zero_of_nonpos hb0,sub_zero]
      exact Real.smoothTransition.pos_of_pos hapos
    · rw [Real.smoothTransition.one_of_one_le (by linarith [not_le.mp hb0])]
      linarith [Real.smoothTransition.lt_one_of_lt_one hb_lt]

theorem at_most_one_raised (m : ℕ) (j k : Fin 4) {t : ℝ}
    (hj : 0<movieHeight m j t) (hk : 0<movieHeight m k t) : j=k := by
  have hjp : 0<heightProgress j t := (mul_pos_iff_of_pos_left (heightConstant_pos m j)).mp hj
  have hkp : 0<heightProgress k t := (mul_pos_iff_of_pos_left (heightConstant_pos m k)).mp hk
  have hJ:=(heightProgress_pos_iff j t).mp hjp
  have hK:=(heightProgress_pos_iff k t).mp hkp
  have he : (TwoBoxMixedConnectorIncidence.replacementOrder j).val=(TwoBoxMixedConnectorIncidence.replacementOrder k).val := by
    rcases lt_trichotomy (TwoBoxMixedConnectorIncidence.replacementOrder j).val
      (TwoBoxMixedConnectorIncidence.replacementOrder k).val with h|h|h
    · have hcast : ((TwoBoxMixedConnectorIncidence.replacementOrder j).val:ℝ)+1≤
          (TwoBoxMixedConnectorIncidence.replacementOrder k).val := by exact_mod_cast Nat.succ_le_iff.mpr h
      linarith [hJ.2,hK.1]
    · exact h
    · have hcast : ((TwoBoxMixedConnectorIncidence.replacementOrder k).val:ℝ)+1≤
          (TwoBoxMixedConnectorIncidence.replacementOrder j).val := by exact_mod_cast Nat.succ_le_iff.mpr h
      linarith [hK.2,hJ.1]
  have hfin := Fin.ext he
  have hinv:=congrArg TwoBoxMixedConnectorIncidence.replacementOrder hfin
  simpa only [TwoBoxMixedConnectorIncidence.replacementOrder_involutive j,
    TwoBoxMixedConnectorIncidence.replacementOrder_involutive k] using hinv

theorem progress_order (r q : Fin 4) (hrq : r<q) (t : ℝ) :
    moveProgress (TwoBoxMixedConnectorIncidence.replacementOrder q) t≤
      moveProgress (TwoBoxMixedConnectorIncidence.replacementOrder r) t := by
  change slotProgress (slotIndex (TwoBoxMixedConnectorIncidence.replacementOrder q) 1) t≤
    slotProgress (slotIndex (TwoBoxMixedConnectorIncidence.replacementOrder r) 1) t
  apply slot_antitone
  change 3*(TwoBoxMixedConnectorIncidence.replacementOrder (TwoBoxMixedConnectorIncidence.replacementOrder r)).val+1≤
    3*(TwoBoxMixedConnectorIncidence.replacementOrder (TwoBoxMixedConnectorIncidence.replacementOrder q)).val+1
  rw [TwoBoxMixedConnectorIncidence.replacementOrder_involutive r,TwoBoxMixedConnectorIncidence.replacementOrder_involutive q]
  change r.val<q.val at hrq
  omega

private theorem moveProgress_smooth (j : Fin 4) : ContDiff ℝ ∞ (moveProgress j) :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
private theorem heightProgress_smooth (j : Fin 4) : ContDiff ℝ ∞ (heightProgress j) :=
  (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)).sub
    (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const))

def scheduledArc (m : ℕ) (j : Fin 4) (t s : ℝ) : R3 := liftedArc m j (moveProgress j t) (movieHeight m j t) s

theorem scheduledArc_joint_smooth (m : ℕ) (j : Fin 4) : ContDiff ℝ ∞ (fun q:ℝ×ℝ=>scheduledArc m j q.1 q.2) := by
  have hH : ContDiff ℝ ∞ (fun q:ℝ×ℝ=>movieHeight m j q.1) :=
    (show ContDiff ℝ ∞ (fun _ :ℝ×ℝ=>heightConstant m j) from contDiff_const).mul
      ((heightProgress_smooth j).comp contDiff_fst)
  change ContDiff ℝ ∞ ((fun p:(ℝ×ℝ)×ℝ=>liftedArc m j p.1.1 p.1.2 p.2) ∘
    (fun q:ℝ×ℝ=>((moveProgress j q.1,movieHeight m j q.1),q.2)))
  apply (liftedArc_joint_smooth m j).comp
  exact (((moveProgress_smooth j).comp contDiff_fst).prodMk hH).prodMk contDiff_snd

private theorem initial_progress (j : Fin 4) : moveProgress j 0=0∧heightProgress j 0=0 := by
  have hr : (0:ℝ)≤(TwoBoxMixedConnectorIncidence.replacementOrder j).val := Nat.cast_nonneg _
  rw [move_formula,heightProgress,lift_formula,lower_formula]
  norm_num only [mul_zero,zero_sub]
  rw [Real.smoothTransition.zero_of_nonpos (by linarith),Real.smoothTransition.zero_of_nonpos (by linarith),
    Real.smoothTransition.zero_of_nonpos (by linarith)]
  exact ⟨rfl,sub_self _⟩

private theorem final_progress (j : Fin 4) : moveProgress j 1=1∧heightProgress j 1=0 := by
  have hr : ((TwoBoxMixedConnectorIncidence.replacementOrder j).val:ℝ)≤3 := by
    exact_mod_cast Nat.le_of_lt_succ (TwoBoxMixedConnectorIncidence.replacementOrder j).isLt
  rw [move_formula,heightProgress,lift_formula,lower_formula]
  rw [Real.smoothTransition.one_of_one_le (by linarith),Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith)]
  exact ⟨rfl,sub_self _⟩

theorem scheduledArc_initial (m : ℕ) (j : Fin 4) (s : ℝ) : scheduledArc m j 0 s=gamma0 m j s := by
  simp only [scheduledArc,movieHeight,(initial_progress j).1,(initial_progress j).2,mul_zero]
  exact liftedArc_zero_zero m j s

theorem scheduledArc_final_boxSide (m : ℕ) (j : Fin 4) : EqOn (scheduledArc m j 1) (gamma1 m j)
    (Icc (-boxSideCollar m j) (1+boxSideCollar m j)) := by
  intro s hs
  simp only [scheduledArc,movieHeight,(final_progress j).1,(final_progress j).2,mul_zero]
  exact liftedArc_one_zero_on_boxSide m j hs

theorem scheduledArc_outside (m : ℕ) (j : Fin 4) (t : ℝ) {s : ℝ} (hs : s≤0∨1≤s) : scheduledArc m j t s=gamma0 m j s :=
  liftedArc_outside m j _ _ hs

theorem scheduledArc_endpoint_jets (m : ℕ) (j : Fin 4) (t : ℝ) (n : ℕ) (e : Fin 2) :
    iteratedDeriv n (scheduledArc m j t) (e.val:ℝ)=iteratedDeriv n (gamma0 m j) (e.val:ℝ) :=
  liftedArc_endpoint_iteratedDeriv m j _ _ n e

theorem scheduledArc_core_injOn (m : ℕ) (j : Fin 4) (t : ℝ) : InjOn (scheduledArc m j t) (Icc (0:ℝ) 1) :=
  liftedArc_injOn m j (movieHeight_hc m j t)

theorem scheduledArc_regular_allreal (m : ℕ) (j : Fin 4) (t s : ℝ) : deriv (scheduledArc m j t) s≠0 :=
  liftedArc_regular m j (movieHeight_hc m j t) s

private theorem scheduled_height_core (m : ℕ) (j : Fin 4) (t : ℝ) {s : ℝ} (hs : s∈Icc (0:ℝ) 1) :
    scheduledArc m j t s 2=movieHeight m j t*bump s := by
  rw [scheduledArc,liftedArc_on_core m j _ _ hs]
  rfl

private theorem scheduled_complex_core (m : ℕ) (j : Fin 4) (t : ℝ) {s : ℝ} (hs : s∈Icc (0:ℝ) 1) :
    complexPoint (scheduledArc m j t s)=plane m j (moveProgress j t) s := by
  rw [scheduledArc,liftedArc_on_core m j _ _ hs]
  apply Complex.ext <;> simp [complexPoint]

private theorem movieHeight_nonneg (m : ℕ) (j : Fin 4) (t : ℝ) : 0≤movieHeight m j t :=
  mul_nonneg (heightConstant_pos m j).le (progress_bounds j t).2.1

private theorem core_extended (m : ℕ) (j : Fin 4) {s : ℝ} (hs : s∈Icc (0:ℝ) 1) :
    s∈Icc (-boxSideCollar m j) (1+boxSideCollar m j) :=
  ⟨by linarith [hs.1,boxSideCollar_pos m j],by linarith [hs.2,boxSideCollar_pos m j]⟩

theorem scheduledArc_ne_closed_box_strict (m : ℕ) (j : Fin 4) (p i : Fin 2) (t : ℝ) {s v : ℝ}
    (hs : s∈Ioo (0:ℝ) 1) (hv : v∈Icc (0:ℝ) 1) : scheduledArc m j t s≠boxPoint m p i v := by
  intro he
  have hcore : s∈Icc (0:ℝ) 1 := ⟨hs.1.le,hs.2.le⟩
  have hc:=congrArg complexPoint he
  rw [scheduled_complex_core m j t hcore] at hc
  by_cases h0 : moveProgress j t=0
  · rw [h0,plane_zero] at hc
    change complexPoint (gamma0 m j s)=complexPoint (boxPoint m p i v) at hc
    exact gamma0_project_ne_closed_box m j p i hs hv (complex_eq_projected _ _ hc)
  by_cases h1 : moveProgress j t=1
  · rw [h1,plane_one_on_boxSide m j (core_extended m j hcore)] at hc
    change complexPoint (gamma1 m j s)=complexPoint (boxPoint m p i v) at hc
    exact gamma1_project_ne_closed_box m j p i hs hv (complex_eq_projected _ _ hc)
  have hu : moveProgress j t∈Ioo (0:ℝ) 1 :=
    ⟨lt_of_le_of_ne (progress_bounds j t).1.1 (Ne.symm h0),lt_of_le_of_ne (progress_bounds j t).1.2 h1⟩
  have hH : movieHeight m j t=heightConstant m j := by
    rw [movieHeight,interior_move_height_one j hu,mul_one]
  by_cases hl : s≤collarWidth m j
  · exact uniform_collar_ne_box m j 0 p i (progress_bounds j t).1 ⟨hs.1,hl⟩ hv hc
  by_cases hr : 1-collarWidth m j≤s
  · have hd : 1-s∈Ioc (0:ℝ) (collarWidth m j) := ⟨by linarith [hs.2],by linarith⟩
    have hh:=uniform_collar_ne_box m j 1 p i (progress_bounds j t).1 hd hv
    have hside : sideSource 1 (1-s)=s := by simp only [sideSource,Matrix.cons_val_one,Matrix.cons_val_zero];ring
    rw [hside] at hh
    exact hh hc
  · have hmid : s∈Icc (collarWidth m j) (1-collarWidth m j) := ⟨(not_le.mp hl).le,(not_le.mp hr).le⟩
    have hh:=central_height_ge_two m j (moveProgress j t) hmid
    have hcurve : scheduledArc m j t s=liftedArc m j (moveProgress j t) (heightConstant m j) s := by rw [scheduledArc,hH]
    rw [←hcurve,he] at hh
    linarith [(abs_le.mp (boxPoint_height_abs_le_one m p i hv)).2]

private theorem box_as_postFlow (m : ℕ) (p i : Fin 2) {v : ℝ} (hv : v∈Icc (0:ℝ) 1) :
    postFlowCircle m (Circle.exp (2*Real.pi/DoubleTwistLayout.period m*TwoBoxFamilyCoordinates.oldBoxClock m p i v))=
      boxPoint m p i v := (circles_eq_on_box m p i hv).trans (targetCircle_boxPoint m p i hv)

private theorem endpoint_of_not_strict {s : ℝ} (hs : s∈Icc (0:ℝ) 1) (hn : s∉Ioo (0:ℝ) 1) : s=0∨s=1 := by
  by_cases h0 : s=0
  · exact Or.inl h0
  · right
    by_contra h1
    exact hn ⟨lt_of_le_of_ne hs.1 (Ne.symm h0),lt_of_le_of_ne hs.2 h1⟩

private theorem scheduled_edge_eq_gamma0 (m : ℕ) (j : Fin 4) (t : ℝ) {s : ℝ} (hs : s=0∨s=1) :
    scheduledArc m j t s=gamma0 m j s := by
  rcases hs with hs|hs
  · subst s
    exact scheduledArc_outside m j t (Or.inl le_rfl)
  · subst s
    exact scheduledArc_outside m j t (Or.inr le_rfl)

theorem scheduledArc_box_closed_source_iff (m : ℕ) (j : Fin 4) (p i : Fin 2) (t : ℝ)
    {s v : ℝ} (hs : s∈Icc (0:ℝ) 1) (hv : v∈Icc (0:ℝ) 1) :
    scheduledArc m j t s=boxPoint m p i v ↔ sourcePoint m j s=
      Circle.exp (2*Real.pi/DoubleTwistLayout.period m*TwoBoxFamilyCoordinates.oldBoxClock m p i v) := by
  constructor
  · intro he
    have hedge : s=0∨s=1 := endpoint_of_not_strict hs (fun hi=>scheduledArc_ne_closed_box_strict m j p i t hi hv he)
    apply postFlowCircle_injective m
    change gamma0 m j s=postFlowCircle m _
    rw [box_as_postFlow m p i hv,←scheduled_edge_eq_gamma0 m j t hedge]
    exact he
  · intro he
    have hedge : s=0∨s=1 := endpoint_of_not_strict hs (fun hi=>sourcePoint_ne_box_interior m j p i hi hv he)
    rw [scheduled_edge_eq_gamma0 m j t hedge]
    change postFlowCircle m (sourcePoint m j s)=_
    rw [he,box_as_postFlow m p i hv]

private theorem zero_height_plane_endpoint (m : ℕ) (j : Fin 4) (t : ℝ) (hH : movieHeight m j t=0) :
    moveProgress j t=0∨moveProgress j t=1 := by
  rcases movieHeight_hc m j t with h|h|h
  · exact False.elim (h hH)
  · exact Or.inl h
  · exact Or.inr h

private theorem scheduled_gamma0 (m : ℕ) (j : Fin 4) (t : ℝ) (hU : moveProgress j t=0)
    (hH : movieHeight m j t=0) (s : ℝ) : scheduledArc m j t s=gamma0 m j s := by
  rw [scheduledArc,hU,hH,liftedArc_zero_zero]

private theorem scheduled_gamma1 (m : ℕ) (j : Fin 4) (t : ℝ) (hU : moveProgress j t=1)
    (hH : movieHeight m j t=0) {s : ℝ} (hs : s∈Icc (0:ℝ) 1) : scheduledArc m j t s=gamma1 m j s := by
  rw [scheduledArc,hU,hH]
  exact liftedArc_one_zero_on_boxSide m j (core_extended m j hs)

private theorem ground_ordered_ne (m : ℕ) (hm : 2≤m) (r q : Fin 4) (hrq : r<q) (t : ℝ)
    (hR : movieHeight m (TwoBoxMixedConnectorIncidence.replacementOrder r) t=0)
    (hQ : movieHeight m (TwoBoxMixedConnectorIncidence.replacementOrder q) t=0)
    {s v : ℝ} (hs : s∈Icc (0:ℝ) 1) (hv : v∈Icc (0:ℝ) 1) :
    scheduledArc m (TwoBoxMixedConnectorIncidence.replacementOrder r) t s≠
      scheduledArc m (TwoBoxMixedConnectorIncidence.replacementOrder q) t v := by
  have hjk : TwoBoxMixedConnectorIncidence.replacementOrder r≠TwoBoxMixedConnectorIncidence.replacementOrder q := by
    intro he
    apply hrq.ne
    have h:=congrArg TwoBoxMixedConnectorIncidence.replacementOrder he
    simpa only [TwoBoxMixedConnectorIncidence.replacementOrder_involutive r,
      TwoBoxMixedConnectorIncidence.replacementOrder_involutive q] using h
  rcases zero_height_plane_endpoint m _ t hR with hR0|hR1 <;>
    rcases zero_height_plane_endpoint m _ t hQ with hQ0|hQ1
  · rw [scheduled_gamma0 m _ t hR0 hR s,scheduled_gamma0 m _ t hQ0 hQ v]
    exact gamma0_ne_other_connector m _ _ hjk hs hv
  · have horder:=progress_order r q hrq t
    rw [hR0,hQ1] at horder
    norm_num at horder
  · rw [scheduled_gamma1 m _ t hR1 hR hs,scheduled_gamma0 m _ t hQ0 hQ v]
    intro he
    exact TwoBoxMixedConnectorIncidence.mixed_project_ne_in_order m hm r q hrq hs hv
      (congrArg projectedPlane he)
  · rw [scheduled_gamma1 m _ t hR1 hR hs,scheduled_gamma1 m _ t hQ1 hQ hv]
    exact gamma1_ne_other_connector m _ _ hjk hs hv

private theorem raised_ne_ground (m : ℕ) (j k : Fin 4) (hjk : j≠k) (t : ℝ)
    (hJ : 0<movieHeight m j t) (hK : movieHeight m k t=0) {s v : ℝ}
    (hs : s∈Icc (0:ℝ) 1) (hv : v∈Icc (0:ℝ) 1) : scheduledArc m j t s≠scheduledArc m k t v := by
  intro he
  by_cases hstrict : s∈Ioo (0:ℝ) 1
  · have hz:=congrFun he (2:Fin 3)
    rw [scheduled_height_core m j t hs,scheduled_height_core m k t hv,hK,zero_mul] at hz
    exact (mul_pos hJ (bump_pos hstrict)).ne' hz
  · have hedge:=endpoint_of_not_strict hs hstrict
    rw [scheduled_edge_eq_gamma0 m j t hedge] at he
    rcases zero_height_plane_endpoint m k t hK with h0|h1
    · rw [scheduled_gamma0 m k t h0 hK v] at he
      exact gamma0_ne_other_connector m j k hjk hs hv he
    · rw [scheduled_gamma1 m k t h1 hK hv] at he
      have hedge_eq : gamma0 m j s=gamma1 m j s := by
        rcases hedge with hedge|hedge <;> subst s <;> simp
      rw [hedge_eq] at he
      exact gamma1_ne_other_connector m j k hjk hs hv he

theorem scheduledArc_ne_other (m : ℕ) (hm : 2≤m) (j k : Fin 4) (hjk : j≠k) (t : ℝ)
    {s v : ℝ} (hs : s∈Icc (0:ℝ) 1) (hv : v∈Icc (0:ℝ) 1) : scheduledArc m j t s≠scheduledArc m k t v := by
  by_cases hJ : movieHeight m j t=0
  · by_cases hK : movieHeight m k t=0
    · have hrq : TwoBoxMixedConnectorIncidence.replacementOrder j≠TwoBoxMixedConnectorIncidence.replacementOrder k := by
        intro he
        apply hjk
        have h:=congrArg TwoBoxMixedConnectorIncidence.replacementOrder he
        simpa only [TwoBoxMixedConnectorIncidence.replacementOrder_involutive j,
          TwoBoxMixedConnectorIncidence.replacementOrder_involutive k] using h
      rcases lt_or_gt_of_ne hrq with hl|hr
      · simpa only [TwoBoxMixedConnectorIncidence.replacementOrder_involutive j,
          TwoBoxMixedConnectorIncidence.replacementOrder_involutive k] using
          ground_ordered_ne m hm _ _ hl t (by simpa only [TwoBoxMixedConnectorIncidence.replacementOrder_involutive j] using hJ)
            (by simpa only [TwoBoxMixedConnectorIncidence.replacementOrder_involutive k] using hK) hs hv
      · apply Ne.symm
        simpa only [TwoBoxMixedConnectorIncidence.replacementOrder_involutive j,
          TwoBoxMixedConnectorIncidence.replacementOrder_involutive k] using
          ground_ordered_ne m hm _ _ hr t (by simpa only [TwoBoxMixedConnectorIncidence.replacementOrder_involutive k] using hK)
            (by simpa only [TwoBoxMixedConnectorIncidence.replacementOrder_involutive j] using hJ) hv hs
    · exact (raised_ne_ground m k j (Ne.symm hjk) t
        (lt_of_le_of_ne (movieHeight_nonneg m k t) (Ne.symm hK)) hJ hv hs).symm
  · by_cases hK : movieHeight m k t=0
    · exact raised_ne_ground m j k hjk t (lt_of_le_of_ne (movieHeight_nonneg m j t) (Ne.symm hJ)) hK hs hv
    · exact False.elim (hjk (at_most_one_raised m j k
        (lt_of_le_of_ne (movieHeight_nonneg m j t) (Ne.symm hJ))
        (lt_of_le_of_ne (movieHeight_nonneg m k t) (Ne.symm hK))))

theorem scheduledArc_union_injective (m : ℕ) (hm : 2≤m) (j k : Fin 4) (t : ℝ) {s v : ℝ}
    (hs : s∈Icc (0:ℝ) 1) (hv : v∈Icc (0:ℝ) 1) (he : scheduledArc m j t s=scheduledArc m k t v) : j=k∧s=v := by
  by_cases hjk : j=k
  · subst k
    exact ⟨rfl,scheduledArc_core_injOn m j t hs hv he⟩
  · exact False.elim (scheduledArc_ne_other m hm j k hjk t hs hv he)

theorem scheduledArc_core_ne_boxed_tail (m : ℕ) (j k : Fin 4) (t : ℝ) {s v : ℝ} (hs : s∈Ioo (0:ℝ) 1)
    (hv : v∈Icc (-boxSideCollar m k) 0∨v∈Icc 1 (1+boxSideCollar m k)) :
    scheduledArc m j t s≠scheduledArc m k t v := by
  rcases hv with hv|hv
  · rw [scheduledArc_outside m k t (Or.inl hv.2),gamma_boxSide_left m k hv]
    have hbox : gamma1 m k v=boxPoint m (startBox k).1 (startBox k).2 (startBoxSourceParameter m k v) := by
      change targetCircle m (sourcePoint m k v)=_
      rw [sourcePoint_startBox,targetCircle_boxPoint m _ _ (startBoxSourceParameter_mem m k hv)]
    rw [hbox]
    exact scheduledArc_ne_closed_box_strict m j _ _ t hs (startBoxSourceParameter_mem m k hv)
  · rw [scheduledArc_outside m k t (Or.inr hv.1),gamma_boxSide_right m k hv]
    have hbox : gamma1 m k v=boxPoint m (endBox k).1 (endBox k).2 (endBoxSourceParameter m k v) := by
      change targetCircle m (sourcePoint m k v)=_
      rw [sourcePoint_endBox,targetCircle_boxPoint m _ _ (endBoxSourceParameter_mem m k hv)]
    rw [hbox]
    exact scheduledArc_ne_closed_box_strict m j _ _ t hs (endBoxSourceParameter_mem m k hv)


end KnotHolonomy.Family.TwoBoxConnectorMovieData
