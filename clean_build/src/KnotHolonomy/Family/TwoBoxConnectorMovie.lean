import KnotHolonomy.Family.TwoBoxConnectorMovieData
import KnotHolonomy.Family.TwoBoxConnectorSourceCharts
import KnotHolonomy.Geometry.PositiveDiagramRealization
import KnotHolonomy.Unknotting.DiagramEquivalence.IsotopyExtension

/-!
# Actual whole connector movie
Actual corrections on the four frozen source charts assemble the literal movie.
Native smoothness, immersion and closed-source incidence are proved from the
constructed maps. Named Conway and positive trefoil calibration remain separate.
-/
noncomputable section
open Set Function Filter Topology Manifold
open scoped Manifold ContDiff BigOperators
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

namespace KnotHolonomy.Family.TwoBoxConnectorMovie
open KnotHolonomy.Unknotting
open KnotHolonomy.Geometry
open KnotHolonomy.Unknotting.DiagramEquivalence
open TwoBoxConnectorArcData (postFlowCircle targetCircle gamma0 sourcePoint)
open TwoBoxConnectorSourceCharts (sourceArc kappa)
open TwoBoxConnectorMovieData (scheduledArc)

abbrev R3 := TwoBoxConnectorArcData.R3

def correction (m : ℕ) (j : Fin 4) (q : ℝ×ℝ) : R3 :=
  scheduledArc m j q.1 (kappa m j q.2)-gamma0 m j (kappa m j q.2)

theorem correction_contMDiff (m : ℕ) (j : Fin 4) :
    ContMDiff (𝓘(ℝ,ℝ).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,R3) ∞ (correction m j) := by
  have hκ : ContMDiff (𝓘(ℝ,ℝ).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) ∞
      (fun q : ℝ×ℝ=>kappa m j q.2) :=
    (TwoBoxConnectorSourceCharts.kappa_smooth m j).contMDiff.comp contMDiff_snd
  have hp : ContMDiff (𝓘(ℝ,ℝ).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ×ℝ) ∞
      (fun q : ℝ×ℝ=>(q.1,kappa m j q.2)) :=
    (contMDiff_prod_module_iff _).mpr ⟨contMDiff_fst,hκ⟩
  exact ((TwoBoxConnectorMovieData.scheduledArc_joint_smooth m j).comp_contMDiff hp).sub
    ((TwoBoxConnectorArcData.gamma0_smooth m j).contMDiff.comp hκ)

private theorem correction_zero_of_kappa_outside (m : ℕ) (j : Fin 4) (t v : ℝ)
    (hv : kappa m j v≤0 ∨ 1≤kappa m j v) : correction m j (t,v)=0 := by
  rw [correction,TwoBoxConnectorMovieData.scheduledArc_outside m j t hv,sub_self]

theorem correction_zero_outside (m : ℕ) (j : Fin 4) (t v : ℝ)
    (hv : 2≤|v|) : correction m j (t,v)=0 := by
  apply correction_zero_of_kappa_outside
  exact (TwoBoxConnectorSourceCharts.kappa_outside_core m j hv).imp le_of_lt le_of_lt

def movie (m : ℕ) : ℝ×Circle→R3 :=
  Reidemeister.patchFamily (sourceArc m) (postFlowCircle m) (correction m)

private theorem base_contMDiff (m : ℕ) :
    ContMDiff (𝓡 1) 𝓘(ℝ,R3) ∞ (postFlowCircle m) :=
  (TwoBoxRightBoxMotion.twoBoxFamily_smooth m).comp (contMDiff_const.prodMk contMDiff_id)

theorem movie_contMDiff (m : ℕ) :
    ContMDiff (𝓘(ℝ,ℝ).prod (𝓡 1)) 𝓘(ℝ,R3) ∞ (movie m) :=
  Reidemeister.patchFamily_contMDiff _ _ _ (base_contMDiff m)
    (fun j=>(correction_contMDiff m j).contMDiffOn) (correction_zero_outside m)

theorem movie_chart (m : ℕ) (j : Fin 4) (t : ℝ) {v : ℝ}
    (hv : v∈(sourceArc m j).chart.source) :
    movie m (t,(sourceArc m j).chart v)=scheduledArc m j t (kappa m j v) := by
  rw [movie,Reidemeister.patchFamily_chart_apply _ _ _
    (TwoBoxConnectorSourceCharts.sourceArc_disjoint m) j t v hv,
    TwoBoxConnectorSourceCharts.sourceArc_apply]
  change gamma0 m j (kappa m j v)+
    (scheduledArc m j t (kappa m j v)-gamma0 m j (kappa m j v))=_
  abel

theorem movie_sourcePoint (m : ℕ) (j : Fin 4) (t : ℝ) {s : ℝ}
    (hs : s∈Icc (0:ℝ) 1) :
    movie m (t,sourcePoint m j s)=scheduledArc m j t s := by
  obtain ⟨hv,he⟩ := TwoBoxConnectorSourceCharts.sourcePoint_core_chart m j hs
  rw [←he,movie_chart m j t hv]
  have hk := TwoBoxConnectorSourceCharts.kappa_core m j
    (show 2*s-1∈Icc (-1:ℝ) 1 by constructor <;> linarith [hs.1,hs.2])
  have hks : kappa m j (2*s-1)=s := by rw [hk];ring
  rw [hks]

theorem movie_chart_tail (m : ℕ) (j : Fin 4) (t : ℝ) {v : ℝ}
    (hv : v∈(sourceArc m j).chart.source)
    (hk : kappa m j v≤0 ∨ 1≤kappa m j v) :
    movie m (t,(sourceArc m j).chart v)=gamma0 m j (kappa m j v) := by
  rw [movie_chart m j t hv,TwoBoxConnectorMovieData.scheduledArc_outside m j t hk]

theorem movie_eq_base_off_targets (m : ℕ) (t : ℝ) (z : Circle)
    (hz : ∀j : Fin 4,z∉(sourceArc m j).chart.target) :
    movie m (t,z)=postFlowCircle m z := by
  unfold movie Reidemeister.patchFamily
  rw [show ∑j : Fin 4,(sourceArc m j).extendFamily (correction m j) (t,z)=0 from
    Finset.sum_eq_zero (fun j _=>
      (sourceArc m j).extendFamily_eq_zero_off_target _ t z (hz j)),add_zero]

theorem movie_eq_base_near_off_targets (m : ℕ) (t : ℝ) (z : Circle)
    (hz : ∀j : Fin 4,z∉(sourceArc m j).chart.target) :
    (fun w : Circle=>movie m (t,w)) =ᶠ[𝓝 z] postFlowCircle m := by
  have heach : ∀j : Fin 4,∀ᶠ w in 𝓝 z,w∉(sourceArc m j).compactCore := by
    intro j
    exact ((sourceArc m j).compactCore_isCompact.isClosed.isOpen_compl).mem_nhds
      (fun h=>hz j ((sourceArc m j).compactCore_subset_target h))
  have hall : ∀ᶠ w in 𝓝 z,∀j : Fin 4,w∉(sourceArc m j).compactCore :=
    eventually_all.mpr heach
  filter_upwards [hall] with w hw
  exact Reidemeister.patchFamily_eq_base_off_cores _ _ _ (correction_zero_outside m) t w hw

private theorem base_box (m : ℕ) (p i : Fin 2) {s : ℝ} (hs : s∈Icc (0:ℝ) 1) :
    postFlowCircle m (Circle.exp (2*Real.pi/DoubleTwistLayout.period m*
      TwoBoxFamilyCoordinates.oldBoxClock m p i s))=
      TwoBoxConnectorJetData.boxPoint m p i s :=
  (TwoBoxConnectorArcData.circles_eq_on_box m p i hs).trans
    (TwoBoxConnectorJetData.targetCircle_boxPoint m p i hs)

theorem movie_closed_box (m : ℕ) (p i : Fin 2) (t : ℝ) {s : ℝ}
    (hs : s∈Icc (0:ℝ) 1) :
    movie m (t,Circle.exp (2*Real.pi/DoubleTwistLayout.period m*
      TwoBoxFamilyCoordinates.oldBoxClock m p i s))=
        TwoBoxConnectorJetData.boxPoint m p i s := by
  let z := Circle.exp (2*Real.pi/DoubleTwistLayout.period m*
    TwoBoxFamilyCoordinates.oldBoxClock m p i s)
  have hzero (j : Fin 4) : (sourceArc m j).extendFamily (correction m j) (t,z)=0 := by
    by_cases hz : z∈(sourceArc m j).chart.target
    · let v := (sourceArc m j).chart.symm z
      have hsource : sourcePoint m j (kappa m j v)=z :=
        (TwoBoxConnectorSourceCharts.sourceArc_apply m j v).symm.trans
          ((sourceArc m j).chart.right_inv hz)
      have hk : kappa m j v≤0 ∨ 1≤kappa m j v := by
        by_cases h0 : kappa m j v≤0
        · exact Or.inl h0
        by_cases h1 : 1≤kappa m j v
        · exact Or.inr h1
        exact False.elim (TwoBoxConnectorArcData.sourcePoint_ne_box_interior m j p i
          ⟨lt_of_not_ge h0,lt_of_not_ge h1⟩ hs hsource)
      simpa only [Reidemeister.SourceArc.extendFamily,hz,ite_true] using
        correction_zero_of_kappa_outside m j t v hk
    · exact (sourceArc m j).extendFamily_eq_zero_off_target _ t z hz
  calc
    movie m (t,z)=postFlowCircle m z := by
      unfold movie Reidemeister.patchFamily
      rw [show ∑j : Fin 4,(sourceArc m j).extendFamily (correction m j) (t,z)=0 from
        Finset.sum_eq_zero (fun j _=>hzero j),add_zero]
    _=TwoBoxConnectorJetData.boxPoint m p i s := base_box m p i hs

private theorem traversal_mem (b : Fin 4) {u : ℝ} (hu : u∈Icc (0:ℝ) 1) :
    TwoBoxConnectorSourceCharts.traversalBoxParameter b u∈Icc (0:ℝ) 1 := by
  fin_cases b <;> norm_num [TwoBoxConnectorSourceCharts.traversalBoxParameter,
    DoubleTwistLayout.boxOrientation] <;> constructor <;> linarith [hu.1,hu.2]

private theorem connector_piece (m : ℕ) (j : Fin 4) (s : ℝ) :
    TwoBoxConnectorSourceCharts.pieceSource m (TwoBoxConnectorSourceCharts.connectorPiece j) s=
      sourcePoint m j s := by
  rw [TwoBoxConnectorSourceCharts.pieceSource,TwoBoxConnectorSourceCharts.pieceClock_connector]
  rfl

private theorem box_piece (m : ℕ) (b : Fin 4) (s : ℝ) :
    TwoBoxConnectorSourceCharts.pieceSource m (TwoBoxConnectorSourceCharts.boxPiece b) s=
      Circle.exp (2*Real.pi/DoubleTwistLayout.period m*
        TwoBoxFamilyCoordinates.oldBoxClock m (TwoBoxConnectorSourceCharts.physicalBox b).1
          (TwoBoxConnectorSourceCharts.physicalBox b).2
            (TwoBoxConnectorSourceCharts.traversalBoxParameter b s)) := by
  rw [TwoBoxConnectorSourceCharts.pieceSource,TwoBoxConnectorSourceCharts.pieceClock_box]
  rfl

theorem closed_source_coverage (m : ℕ) (z : Circle) :
    (∃j : Fin 4,∃s : ℝ,s∈Icc (0:ℝ) 1 ∧ sourcePoint m j s=z) ∨
    (∃p i : Fin 2,∃s : ℝ,s∈Icc (0:ℝ) 1 ∧
      Circle.exp (2*Real.pi/DoubleTwistLayout.period m*
        TwoBoxFamilyCoordinates.oldBoxClock m p i s)=z) := by
  obtain ⟨e,s,hs,he⟩ := TwoBoxConnectorSourceCharts.closed_piece_coverage m z
  have hc (j : Fin 4) (hj : e=TwoBoxConnectorSourceCharts.connectorPiece j) :
      ∃j : Fin 4,∃s : ℝ,s∈Icc (0:ℝ) 1 ∧ sourcePoint m j s=z := by
    refine ⟨j,s,hs,?_⟩
    rw [hj,connector_piece] at he
    exact he
  have hb (b : Fin 4) (hb : e=TwoBoxConnectorSourceCharts.boxPiece b) :
      ∃p i : Fin 2,∃s : ℝ,s∈Icc (0:ℝ) 1 ∧
        Circle.exp (2*Real.pi/DoubleTwistLayout.period m*
          TwoBoxFamilyCoordinates.oldBoxClock m p i s)=z := by
    refine ⟨(TwoBoxConnectorSourceCharts.physicalBox b).1,
      (TwoBoxConnectorSourceCharts.physicalBox b).2,
      TwoBoxConnectorSourceCharts.traversalBoxParameter b s,traversal_mem b hs,?_⟩
    rw [hb,box_piece] at he
    exact he
  fin_cases e
  · exact Or.inr (hb 0 rfl)
  · exact Or.inl (hc 0 rfl)
  · exact Or.inr (hb 1 rfl)
  · exact Or.inl (hc 1 rfl)
  · exact Or.inr (hb 2 rfl)
  · exact Or.inl (hc 2 rfl)
  · exact Or.inr (hb 3 rfl)
  · exact Or.inl (hc 3 rfl)

theorem movie_initial (m : ℕ) :
    (fun z : Circle=>movie m (0,z))=postFlowCircle m := by
  funext z
  unfold movie Reidemeister.patchFamily
  have hzero (j : Fin 4) : (sourceArc m j).extendFamily (correction m j) (0,z)=0 := by
    simp [Reidemeister.SourceArc.extendFamily,correction,TwoBoxConnectorMovieData.scheduledArc_initial]
  rw [show ∑j : Fin 4,(sourceArc m j).extendFamily (correction m j) (0,z)=0 from
    Finset.sum_eq_zero (fun j _=>hzero j),add_zero]

private theorem core_extended (m : ℕ) (j : Fin 4) {s : ℝ} (hs : s∈Icc (0:ℝ) 1) :
    s∈Icc (-TwoBoxConnectorJetData.boxSideCollar m j)
      (1+TwoBoxConnectorJetData.boxSideCollar m j) := by
  have hd := (TwoBoxConnectorJetData.boxSideCollar_pos m j).le
  constructor <;> linarith [hs.1,hs.2]

theorem movie_final (m : ℕ) :
    (fun z : Circle=>movie m (1,z))=targetCircle m := by
  funext z
  rcases closed_source_coverage m z with ⟨j,s,hs,rfl⟩|⟨p,i,s,hs,rfl⟩
  · rw [movie_sourcePoint m j 1 hs]
    exact TwoBoxConnectorMovieData.scheduledArc_final_boxSide m j (core_extended m j hs)
  · rw [movie_closed_box m p i 1 hs]
    exact (TwoBoxConnectorJetData.targetCircle_boxPoint m p i hs).symm

theorem movie_final_pullback (m : ℕ) (z : Circle) :
    movie m (1,(TwoBoxSourceClock.sourceDiffeomorph m).symm z)=
      TwoBoxClosedCurve.circleCurve
        (IntegerTwistTangle.decreasingWord m) (IntegerTwistTangle.decreasingWord m) z := by
  rw [congrFun (movie_final m) _]
  unfold targetCircle
  rw [Diffeomorph.apply_symm_apply]

theorem movie_slice_contMDiff (m : ℕ) (t : ℝ) :
    ContMDiff (𝓡 1) 𝓘(ℝ,R3) ∞ (fun z : Circle=>movie m (t,z)) :=
  (movie_contMDiff m).comp (contMDiff_const.prodMk contMDiff_id)

set_option backward.isDefEq.respectTransparency true in
private theorem scheduled_smooth (m : ℕ) (j : Fin 4) (t : ℝ) :
    ContDiff ℝ ∞ (scheduledArc m j t) := by
  have hp : ContDiff ℝ ∞ (fun s : ℝ=>(t,s)) := contDiff_const.prodMk contDiff_id
  exact ContDiff.comp (g := fun q : ℝ×ℝ=>scheduledArc m j q.1 q.2)
    (f := fun s : ℝ=>(t,s)) (TwoBoxConnectorMovieData.scheduledArc_joint_smooth m j) hp

theorem movie_chart_hasDerivAt (m : ℕ) (j : Fin 4) (t : ℝ) {v : ℝ}
    (hv : v∈(sourceArc m j).chart.source) :
    HasDerivAt (fun w : ℝ=>movie m (t,(sourceArc m j).chart w))
      (TwoBoxConnectorSourceCharts.compressionDensity m j v •
        deriv (scheduledArc m j t) (kappa m j v)) v := by
  have hd := ((scheduled_smooth m j t).differentiable (by simp) _).hasDerivAt.scomp v
    (TwoBoxConnectorSourceCharts.kappa_hasDerivAt m j v)
  apply hd.congr_of_eventuallyEq
  filter_upwards [(sourceArc m j).chart.open_source.mem_nhds hv] with w hw
  exact movie_chart m j t hw

theorem movie_chart_velocity_ne_zero (m : ℕ) (j : Fin 4) (t v : ℝ) :
    TwoBoxConnectorSourceCharts.compressionDensity m j v •
      deriv (scheduledArc m j t) (kappa m j v)≠0 := by
  have hd := TwoBoxConnectorSourceCharts.compressionDensity_bounds m j v
  exact smul_ne_zero (lt_of_lt_of_le hd.1 hd.2.1).ne'
    (TwoBoxConnectorMovieData.scheduledArc_regular_allreal m j t _)

theorem movie_isDiffImmersionAt (m : ℕ) (t : ℝ) (z : Circle) :
    IsDiffImmersionAt (𝓡 1) 𝓘(ℝ,R3) (fun w : Circle=>movie m (t,w)) z := by
  by_cases hex : ∃j : Fin 4,z∈(sourceArc m j).chart.target
  · obtain ⟨j,hz⟩ := hex
    let v := (sourceArc m j).chart.symm z
    have hv : v∈(sourceArc m j).chart.source := (sourceArc m j).chart.map_target hz
    have he : (sourceArc m j).chart v=z := (sourceArc m j).chart.right_inv hz
    have hc : ContMDiffAt 𝓘(ℝ,ℝ) (𝓡 1) ∞ (sourceArc m j).chart v :=
      (sourceArc m j).smooth.contMDiffAt ((sourceArc m j).chart.open_source.mem_nhds hv)
    have hi := circle_isDiffImmersionAt_of_hasDerivAt_comp
      ((movie_slice_contMDiff m t).mdifferentiable (by simp) _)
      (hc.mdifferentiableAt (by simp)) (movie_chart_hasDerivAt m j t hv)
      (movie_chart_velocity_ne_zero m j t v)
    rw [he] at hi
    exact hi
  · have hz : ∀j : Fin 4,z∉(sourceArc m j).chart.target :=
      fun j hj=>hex ⟨j,hj⟩
    have hi := (TwoBoxRightBoxMotion.twoBoxFamily_embedding m 1).isImmersion.isDiffImmersionAt
      (by simp) z
    exact hi.congr (movie_eq_base_near_off_targets m t z hz)

theorem movie_isImmersion (m : ℕ) (t : ℝ) :
    Manifold.IsImmersion (𝓡 1) 𝓘(ℝ,R3) ∞ (fun z : Circle=>movie m (t,z)) :=
  circle_isImmersion_of_isDiffImmersionAt (movie_slice_contMDiff m t) (movie_isDiffImmersionAt m t)

theorem movie_injective (m : ℕ) (hm : 2≤m) (t : ℝ) :
    Function.Injective (fun z : Circle=>movie m (t,z)) := by
  intro z w he
  change movie m (t,z)=movie m (t,w) at he
  rcases closed_source_coverage m z with ⟨j,s,hs,rfl⟩|⟨p,i,s,hs,rfl⟩
  · rcases closed_source_coverage m w with ⟨k,v,hv,rfl⟩|⟨q,h,v,hv,rfl⟩
    · rw [movie_sourcePoint m j t hs,movie_sourcePoint m k t hv] at he
      obtain ⟨hjk,hsv⟩ := TwoBoxConnectorMovieData.scheduledArc_union_injective m hm j k t hs hv he
      subst k;subst v;rfl
    · rw [movie_sourcePoint m j t hs,movie_closed_box m q h t hv] at he
      exact (TwoBoxConnectorMovieData.scheduledArc_box_closed_source_iff m j q h t hs hv).mp he
  · rcases closed_source_coverage m w with ⟨j,v,hv,rfl⟩|⟨q,h,v,hv,rfl⟩
    · rw [movie_closed_box m p i t hs,movie_sourcePoint m j t hv] at he
      exact ((TwoBoxConnectorMovieData.scheduledArc_box_closed_source_iff m j p i t hv hs).mp he.symm).symm
    · rw [movie_closed_box m p i t hs,movie_closed_box m q h t hv] at he
      exact TwoBoxConnectorArcData.postFlowCircle_injective m
        ((base_box m p i hs).trans (he.trans (base_box m q h hv).symm))

theorem movie_isClosedEmbedding (m : ℕ) (hm : 2≤m) (t : ℝ) :
    Topology.IsClosedEmbedding (fun z : Circle=>movie m (t,z)) :=
  (movie_slice_contMDiff m t).continuous.isClosedEmbedding (movie_injective m hm t)

theorem movie_isSmoothEmbedding (m : ℕ) (hm : 2≤m) (t : ℝ) :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ,R3) ∞ (fun z : Circle=>movie m (t,z)) :=
  ⟨movie_isImmersion m t,(movie_isClosedEmbedding m hm t).isEmbedding⟩

theorem movie_cut (m : ℕ) (t : ℝ) :
    movie m (t,TwoBoxConnectorSourceCharts.sourceCut m)=
      postFlowCircle m (TwoBoxConnectorSourceCharts.sourceCut m) :=
  movie_eq_base_off_targets m t _ (TwoBoxConnectorSourceCharts.sourceCut_not_mem_sourceArc m)

theorem movie_boxed_height_preserved (m : ℕ) (p i : Fin 2) (t : ℝ) {s : ℝ}
    (hs : s∈Icc (0:ℝ) 1) :
    movie m (t,Circle.exp (2*Real.pi/DoubleTwistLayout.period m*
        TwoBoxFamilyCoordinates.oldBoxClock m p i s)) 2=
      DoubleTwistCurve.circleCurve m (Circle.exp (2*Real.pi/DoubleTwistLayout.period m*
        TwoBoxFamilyCoordinates.oldBoxClock m p i s)) 2 := by
  rw [movie_closed_box m p i t hs,←base_box m p i hs]
  exact TwoBoxRightBoxMotion.twoBoxFamily_height m 1 _

def spaceEmbedding (m : ℕ) (hm : 2≤m) (t : ℝ) :
    TauCeti.SmoothCircleEmbedding 𝓘(ℝ,R3) R3 :=
  TauCeti.SmoothEmbedding.ofIsSmoothEmbedding (fun z=>movie m (t,z))
    (movie_isSmoothEmbedding m hm t)

def representative (m : ℕ) (hm : 2≤m) (t : ℝ) : KnotType.Representative :=
  OrientedDoubleTwistEmbedding.representativeOfSpaceEmbedding (spaceEmbedding m hm t)

def knot (m : ℕ) (hm : 2≤m) (t : ℝ) : KnotType.Knot :=
  KnotType.mk (representative m hm t)

def independentRepresentative (m : ℕ) : KnotType.Representative :=
  OrientedDoubleTwistEmbedding.representativeOfSpaceEmbedding
    (TwoBoxClosedCurve.decreasingSpaceEmbedding m m)

def independentKnot (m : ℕ) : KnotType.Knot := KnotType.mk (independentRepresentative m)

theorem representative_zero (m : ℕ) (hm : 2≤m) :
    representative m hm 0=TwoBoxRightBoxMotion.twoBoxRepresentative m 1 := by
  apply TauCeti.SmoothEmbedding.ext
  intro z
  change OrientedSphereChart.embedding (movie m (0,z))=OrientedSphereChart.embedding (postFlowCircle m z)
  rw [congrFun (movie_initial m) z]

theorem representative_one (m : ℕ) (hm : 2≤m) :
    representative m hm 1=
      (independentRepresentative m).compDiffeomorph (TwoBoxSourceClock.sourceDiffeomorph m) := by
  apply TauCeti.SmoothEmbedding.ext
  intro z
  change OrientedSphereChart.embedding (movie m (1,z))=
    OrientedSphereChart.embedding (targetCircle m z)
  rw [congrFun (movie_final m) z]

theorem knot_zero (m : ℕ) (hm : 2≤m) :
    knot m hm 0=OrientedDoubleTwistEmbedding.actualKnot m := by
  rw [knot,representative_zero]
  exact TwoBoxRightBoxMotion.twoBoxKnot_one_eq_actual m

theorem knot_one (m : ℕ) (hm : 2≤m) : knot m hm 1=independentKnot m := by
  rw [knot,representative_one,KnotType.mk_compDiffeomorph]
  rfl

theorem exists_compact_endpoint_diffeotopy (m : ℕ) (hm : 2≤m) :
    ∃Φ : TauCeti.Diffeotopy 𝓘(ℝ,R3) ∞ R3,∃K : Set R3,
      IsCompact K ∧ (∀(t : unitInterval)(y : R3),y∉K→Φ (t,y)=y) ∧
        ∀z : Circle,Φ.final (postFlowCircle m z)=targetCircle m z := by
  obtain ⟨Φ,K,hK,hfix,hmove⟩ := exists_circle_endpoint_diffeotopy (movie m)
    (movie_contMDiff m) (fun t _=>movie_isSmoothEmbedding m hm t)
  refine ⟨Φ,K,hK,hfix,?_⟩
  intro z
  have he := hmove z
  rw [congrFun (movie_initial m) z,congrFun (movie_final m) z] at he
  exact he

theorem exists_compact_actual_to_independent_diffeotopy (m : ℕ) (hm : 2≤m) :
    ∃Φ : TauCeti.Diffeotopy 𝓘(ℝ,R3) ∞ R3,∃K : Set R3,
      IsCompact K ∧ (∀(t : unitInterval)(y : R3),y∉K→Φ (t,y)=y) ∧
        ∀z : Circle,Φ.final (DoubleTwistCurve.circleCurve m z)=
          TwoBoxClosedCurve.circleCurve (IntegerTwistTangle.decreasingWord m)
            (IntegerTwistTangle.decreasingWord m) (TwoBoxSourceClock.sourceDiffeomorph m z) := by
  obtain ⟨Φ,K,hK,hfix,hmove⟩ := exists_compact_endpoint_diffeotopy m hm
  refine ⟨(TwoBoxRightBoxMotion.twoBoxDiffeotopy m).trans Φ,
    TwoBoxRightBoxMotion.twoBoxMotionSupport m∪K,
    (TwoBoxRightBoxMotion.twoBoxMotionSupport_compact m).union hK,?_,?_⟩
  · intro t y hy
    rw [TauCeti.Diffeotopy.trans_apply,
      TwoBoxRightBoxMotion.twoBoxDiffeotopy_fixed_off_support m
        (fun h=>hy (Or.inl h)),hfix t y (fun h=>hy (Or.inr h))]
  · intro z
    rw [TauCeti.Diffeotopy.final_trans,Diffeomorph.coe_trans,Function.comp_apply,TwoBoxRightBoxMotion.twoBoxDiffeotopy_final]
    exact hmove z

theorem postFlow_target_ambientEquiv (m : ℕ) (hm : 2≤m) :
    KnotType.AmbientEquiv (TwoBoxRightBoxMotion.twoBoxRepresentative m 1)
      ((independentRepresentative m).compDiffeomorph (TwoBoxSourceClock.sourceDiffeomorph m)) := by
  apply Geometry.PositiveDiagramRealization.ambientEquiv_of_positiveChartIsotopy
    (movie m) (movie_contMDiff m) (fun t _=>movie_isSmoothEmbedding m hm t)
  · intro z
    change OrientedSphereChart.embedding (postFlowCircle m z)=OrientedSphereChart.embedding (movie m (0,z))
    rw [congrFun (movie_initial m) z]
  · intro z
    change OrientedSphereChart.embedding (targetCircle m z)=OrientedSphereChart.embedding (movie m (1,z))
    rw [congrFun (movie_final m) z]

theorem actual_independent_ambientEquiv (m : ℕ) (hm : 2≤m) :
    KnotType.AmbientEquiv (OrientedDoubleTwistEmbedding.actualRepresentative m)
      (independentRepresentative m) :=
  (TwoBoxRightBoxMotion.twoBoxRepresentative_endpoint_ambientEquiv m).trans
    ((postFlow_target_ambientEquiv m hm).trans
      (KnotType.AmbientEquiv.of_ranges (TauCeti.SmoothEmbedding.range_compDiffeomorph
        (independentRepresentative m) (TwoBoxSourceClock.sourceDiffeomorph m))))

theorem independentKnot_eq_actual (m : ℕ) (hm : 2≤m) :
    independentKnot m=OrientedDoubleTwistEmbedding.actualKnot m :=
  ((KnotType.mk_eq_mk_iff _ _).2 (actual_independent_ambientEquiv m hm)).symm

theorem spaceEmbedding_one_pullback (m : ℕ) (hm : 2≤m) :
    (spaceEmbedding m hm 1).compDiffeomorph (TwoBoxSourceClock.sourceDiffeomorph m).symm=
      TwoBoxClosedCurve.decreasingSpaceEmbedding m m := by
  apply TauCeti.SmoothEmbedding.ext
  intro z
  exact movie_final_pullback m z

end KnotHolonomy.Family.TwoBoxConnectorMovie
