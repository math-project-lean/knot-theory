import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG05
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Data
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG26Data

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P012Original
open Geometry Geometry.GG25Canonical Geometry.GG01 Geometry.GG13 Geometry.GG17
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry PositiveWeightSupply
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis NormalCone
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]

/-- The already fixed GG25 posting and the supplied GG05 full map have one
constant finite residue on the common original window. Neither map is reselected.
The conclusion is equality in the full original subtype, including both actual
components, and also identifies every power of the physical positive clock. -/
theorem fixed_full_posting_matches_supplied_original_window
    (p : Completion.Surface d.disk) (a : axisPlane)
    (P : FullClockedPosting x d n (NeZero.pos n) S p a)
    {δ r : ℝ} (L : C(axisBox a δ,ActualOutgoingFilledSeam x d n))
    (post : ∀ q,originalCollarAmbient x d S.completion true (L q).val.1=
      uniformizingMap S.completion n (S.atlas.charts p).chart (originalBoxPos q))
    (hr : 0<r) (leP : r≤P.r) (leL : r≤δ) :
    ∃ k : ℕ,k<n ∧
      (∀ q : axisBox a r,
        (actualOutgoingFilledDeckHomeomorph x d n (NeZero.pos n))^[k]
          (P.F (boxIncl leP q)) = L (boxIncl leL q)) ∧
      (∀ q : axisBox a r,
        P.F (boxIncl leP ((physicalFullPositive n (NeZero.pos n))^[k] q)) =
          L (boxIncl leL q)) ∧
      (∀ (j : ℕ) (q : axisBox a r),
        L (boxIncl leL ((physicalFullPositive n (NeZero.pos n))^[j] q)) =
          (actualOutgoingFilledDeckHomeomorph x d n (NeZero.pos n))^[j]
            (L (boxIncl leL q))) := by
  let X := P.F.comp ⟨boxIncl leP,boxIncl_cont leP⟩
  let Y := L.comp ⟨boxIncl leL,boxIncl_cont leL⟩
  have same (q : axisBox a r) : (X q).val.1=(Y q).val.1 := by
    apply (originalCollar_embedding x d S.completion true).injective
    exact (P.physical (boxIncl leP q)).trans (post (boxIncl leL q)).symm
  have branch (q : axisBox a r) : (X q).val.1.1∈range d.representative ↔ q.2.val=0 :=
    P.branch (boxIncl leP q)
  obtain ⟨k,kn,matched⟩ := two_full_native_postings_match_by_one_clock x d n S hr X Y same branch
  have eq (q : axisBox a r) :
      (actualOutgoingFilledDeckHomeomorph x d n (NeZero.pos n))^[k]
        (P.F (boxIncl leP q))=L (boxIncl leL q) := matched q
  refine ⟨k,kn,eq,?_,?_⟩
  · intro q
    exact (true_full_posting_intertwines_every_deck_at_every_point x d n S p a P leP k q).trans (eq q)
  · intro j q
    let D := actualOutgoingFilledDeckHomeomorph x d n (NeZero.pos n)
    calc
      L (boxIncl leL ((physicalFullPositive n (NeZero.pos n))^[j] q)) =
          D^[k] (P.F (boxIncl leP ((physicalFullPositive n (NeZero.pos n))^[j] q))) := (eq _).symm
      _ = D^[k] (D^[j] (P.F (boxIncl leP q))) := congrArg (D^[k])
        (true_full_posting_intertwines_every_deck_at_every_point x d n S p a P leP j q)
      _ = D^[j] (D^[k] (P.F (boxIncl leP q))) := by
        rw [←Function.iterate_add_apply,←Function.iterate_add_apply,Nat.add_comm]
      _ = D^[j] (L (boxIncl leL q)) := congrArg (D^[j]) (eq q)


open Geometry.GG26CanonicalFibre
variable (hS : S.GeometryConditions) (hAb : AbelianBoundary S)
  (hPositive : PositiveNormalConvention S) (anchor : Circle)
  (D20 : GG20Data x d S anchor)

/-- Direct consumption of the original GG05 outgoing supplier. The GG25 chart,
its seed and the GG26 action were fixed before the selected GG05 window is
compared. The witness L in every conclusion is the one returned by D5.outgoing. -/
theorem fixed_frame_matches_actual_GG05_outgoing
    (T : TruePhysicalFrameChart x d S hS hAb anchor)
    (g : ∀ _z : CapFilledCarrier x d n,E4 →L[ℝ] E4 →L[ℝ] ℝ)
    (β : ℝ) (D5 : GG05Data x d n S (NeZero.pos n) g β)
    (ha : T.a.val∈(S.atlas.charts T.p).chart.chart.source)
    (b : UnitS3 × capAttachmentTimeOpen x d)
    (hb : (S.atlas.charts T.p).chart.chart T.a.val=
      originalCollarAmbient x d S.completion true b) (below : b.2.val<β) :
    ∃ δ : ℝ,0<δ ∧ ∃ L : C(axisBox T.a δ,ActualOutgoingFilledSeam x d n),
      _root_.Topology.IsOpenEmbedding (fun q=>(L q).val.2) ∧
      (∀ q,originalCollarAmbient x d S.completion true (L q).val.1=
        uniformizingMap S.completion n (S.atlas.charts T.p).chart (originalBoxPos q)) ∧
      ∃ r : ℝ,∃ hr : 0<r,∃ leA : r≤T.A.r,∃ leL : r≤δ,
        ∃ k : ℕ,k<n ∧
        (∀ q : axisBox T.a r,
          (actualOutgoingFilledDeckHomeomorph x d n (NeZero.pos n))^[k]
            (T.X.F (boxIncl (leA.trans T.A.le) q))=L (boxIncl leL q)) ∧
        (∀ q : axisBox T.a r,
          T.X.F (boxIncl (leA.trans T.A.le)
            ((physicalFullPositive n (NeZero.pos n))^[k] q))=L (boxIncl leL q)) ∧
        (∀ (j : ℕ) (q : axisBox T.a r),
          L (boxIncl leL ((physicalFullPositive n (NeZero.pos n))^[j] q))=
            (actualOutgoingFilledDeckHomeomorph x d n (NeZero.pos n))^[j]
              (L (boxIncl leL q))) ∧
        (∀ (q : axisBox T.a r) (v : V S hS hAb anchor),
          GG26.originalFiniteIsometry S.bundle (S.atlas.charts T.p) (k:ZMod n)
            (fullRealPostingFrame x d S hS hAb anchor T.A (boxIncl leA q) v)=
          fullRealPostingFrame x d S hS hAb anchor T.A
            ((physicalFullPositive n (NeZero.pos n))^[k] (boxIncl leA q))
            (Additive.toMul ((GG26Data.ofActual x d S hS hAb hPositive anchor D20).action (k:ZMod n)) v)) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n (NeZero.pos n)
  letI := SourceCapFilledSmoothManifold.capFilledIsManifold x d n (NeZero.pos n)
  obtain ⟨R,hR,U,ou,E₀,δ,hd,le,W,ow,wu,F,ag,act,L,op,agree,post,inv,dd,sc,packet⟩ :=
    D5.outgoing T.p T.a ha b hb below
  let r := min T.A.r δ
  have hr : 0<r := lt_min T.A.hr hd
  have leA : r≤T.A.r := min_le_left _ _
  have leL : r≤δ := min_le_right _ _
  obtain ⟨k,kn,eq,rotation,clock⟩ :=
    fixed_full_posting_matches_supplied_original_window x d S T.p T.a T.X L post hr
      (leA.trans T.A.le) leL
  refine ⟨δ,hd,L,op,post,r,hr,leA,leL,k,kn,eq,rotation,clock,?_⟩
  intro q v
  exact (GG26Data.ofActual x d S hS hAb hPositive anchor D20).transported_full_chart T k (boxIncl leA q) v

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P012Original
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.P012Original.fixed_full_posting_matches_supplied_original_window

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.P012Original.fixed_frame_matches_actual_GG05_outgoing
