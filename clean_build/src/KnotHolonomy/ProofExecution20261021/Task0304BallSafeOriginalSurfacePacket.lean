import KnotHolonomy.ProofExecution20261021.Task0304OriginalSliceBallSafeRoundingPlacement
import KnotHolonomy.ProofExecution20261021.Task0304ActualOrientedCoverAssembly
import Batteries.Tactic.OpenPrivate

noncomputable section
open scoped Manifold ContDiff _root_.Topology
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 20000
set_option maxRecDepth 4096
universe u

namespace KnotHolonomy.ProofExecution20261021.Task0304BallSafeOriginalSurfacePacket
open Set Function _root_.Topology _root_.Manifold IsManifold
open KnotHolonomy.Geometry
open SurfaceGenus SurfaceLocalGeometry SurfaceRelativeMorse SurfaceRegularSublevelAtlas
open SurfaceBoundaryAtlas SurfaceOuterCollarField SurfaceOuterCollar
open SurfaceNativeDiskRecognition SurfaceHomology
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Handoff20261011.ClassicalGenusComparison
open KnotHolonomy.Handoff20261011.TargetConvention
open KnotHolonomy.Family.DoubleTwistSeifertPositiveBandSurface
open KnotHolonomy.Dots.SharedGeometry
open Task0304PhysicalCompactSeifertBundle

/- All constructions below use the given new profile. No old existential
surface producer is used to replace its carrier or inclusions. -/

private theorem proper_slice_norm_le_one
    (S : CompactOrientedSurface.{u}) (Kprime : Representative)
    (v : ProperSliceSurface S Kprime) (p : S.core.carrier) :
    ‖v.embedding p‖ ≤ 1 := by
  rcases boundaryModel.isInteriorPoint_or_isBoundaryPoint p with hp | hp
  · exact (v.interior_mem p hp).le
  · exact (v.boundary_mem p hp).le

private theorem proper_retained_norm_lt_one
    (S : CompactOrientedSurface.{u}) (Kprime : Representative)
    (v : ProperSliceSurface S Kprime) (a : ℝ) (ha : 0 < a)
    (p : S.core.carrier)
    (hp : initialRelativeFunction (S := S.core.carrier) p ≤ 1 - a) :
    ‖v.embedding p‖ < 1 := by
  apply v.interior_mem p
  apply (boundaryModel.isInteriorPoint_iff_not_isBoundaryPoint p).2
  intro hb
  have hf := (core_boundary_conditions S.core).1 p hb
  linarith

private theorem actual_ball_safe_union_geometry
    (m : ℕ) (hm : 0 < m)
    (S : CompactOrientedSurface.{u}) (Kprime : Representative)
    (v : ProperSliceSurface S Kprime) (aF aS : ℝ)
    (F : Circle × ↥(Icc (-1 : ℝ) 1) → KnotHolonomy.Unknotting.SphereChart.E4)
    (hF : _root_.Topology.IsEmbedding F)
    (hBallF : ∀ p, ‖F p‖ ≤ 1) :
  let SF := physicalPositiveSurface m hm
  let FF := physicalPositiveSeifertSurface m hm
  let fF := initialRelativeFunction (S := SF.core.carrier)
  let fS := initialRelativeFunction (S := S.core.carrier)
  let RF : Set SF.core.carrier := {p | fF p ≤ 1 - aF}
  let RS : Set S.core.carrier := {p | fS p ≤ 1 - aS}
  let iF : SF.core.carrier → KnotHolonomy.Unknotting.SphereChart.E4 := fun p => (FF.embedding p : KnotHolonomy.Unknotting.SphereChart.E4)
  let iS : S.core.carrier → KnotHolonomy.Unknotting.SphereChart.E4 := fun p => v.embedding p
  let K : Set KnotHolonomy.Unknotting.SphereChart.E4 := (iF '' RF ∪ range F) ∪ iS '' RS
  let Sigma : Type u := ULift.{u} ↥K
  let iSigma : Sigma → KnotHolonomy.Unknotting.SphereChart.E4 := fun p => p.down.val
  let jF : ULift.{u} ↥RF → Sigma := fun p =>
    ULift.up (⟨iF p.down.val, Or.inl (Or.inl ⟨p.down.val,p.down.property,rfl⟩)⟩ : ↥K)
  let jS : ↥RS → Sigma := fun p =>
    ULift.up (⟨iS p.val, Or.inr ⟨p.val,p.property,rfl⟩⟩ : ↥K)
  let jA : ULift.{u} (Circle × ↥(Icc (-1 : ℝ) 1)) → Sigma := fun p =>
    ULift.up (⟨F p.down, Or.inl (Or.inr ⟨p.down,rfl⟩)⟩ : ↥K)
  IsCompact K ∧ CompactSpace Sigma ∧
    _root_.Topology.IsEmbedding iSigma ∧
    _root_.Topology.IsEmbedding jF ∧
    _root_.Topology.IsEmbedding jS ∧
    _root_.Topology.IsEmbedding jA ∧
    (∀ p, iSigma (jF p) = iF p.down.val) ∧
    (∀ p, iSigma (jS p) = iS p.val) ∧
    (∀ p, iSigma (jA p) = F p.down) ∧
    (∀ p : Sigma, ‖iSigma p‖ ≤ 1) := by
  classical
  intro SF FF fF fS RF RS iF iS K Sigma iSigma jF jS jA
  have hiF : _root_.Topology.IsEmbedding iF :=
    (_root_.Topology.IsEmbedding.subtypeVal).comp FF.embedding.isEmbedding
  have hiS : _root_.Topology.IsEmbedding iS := v.embedding.isEmbedding
  have hRF : IsClosed RF := isClosed_le fF.contMDiff.continuous continuous_const
  have hRS : IsClosed RS := isClosed_le fS.contMDiff.continuous continuous_const
  have hCapF : IsCompact (iF '' RF) := hRF.isCompact.image hiF.continuous
  have hCapS : IsCompact (iS '' RS) := hRS.isCompact.image hiS.continuous
  have hAnn : IsCompact (range F) := by
    simpa only [image_univ] using
      (isCompact_univ : IsCompact (univ : Set (Circle × ↥(Icc (-1 : ℝ) 1)))).image hF.continuous
  have hK : IsCompact K := (hCapF.union hAnn).union hCapS
  have hCompact : CompactSpace Sigma := by
    letI : CompactSpace ↥K := isCompact_iff_compactSpace.mp hK
    exact inferInstance
  have hiSigma : _root_.Topology.IsEmbedding iSigma :=
    (_root_.Topology.IsEmbedding.subtypeVal).comp (_root_.Topology.IsEmbedding.uliftDown)
  have hjF : _root_.Topology.IsEmbedding jF := by
    apply hiSigma.of_comp_iff.mp
    change _root_.Topology.IsEmbedding (fun p : ULift.{u} ↥RF => iF p.down.val)
    exact (hiF.comp (_root_.Topology.IsEmbedding.subtypeVal)).comp
      (_root_.Topology.IsEmbedding.uliftDown)
  have hjS : _root_.Topology.IsEmbedding jS := by
    apply hiSigma.of_comp_iff.mp
    change _root_.Topology.IsEmbedding (fun p : ↥RS => iS p.val)
    exact hiS.comp (_root_.Topology.IsEmbedding.subtypeVal)
  have hjA : _root_.Topology.IsEmbedding jA := by
    apply hiSigma.of_comp_iff.mp
    change _root_.Topology.IsEmbedding (fun p : ULift.{u} (Circle × ↥(Icc (-1 : ℝ) 1)) => F p.down)
    exact hF.comp (_root_.Topology.IsEmbedding.uliftDown)
  refine ⟨hK,hCompact,hiSigma,hjF,hjS,hjA,(fun _ => rfl),(fun _ => rfl),
    (fun _ => rfl),?_⟩
  intro p
  change ‖p.down.val‖ ≤ 1
  rcases p.down.property with (hp | hp) | hp
  · rcases hp with ⟨x,hx,heq⟩
    rw [← heq]
    have hn : ‖iF x‖ = 1 := by
      simpa only [Metric.mem_sphere, dist_zero_right] using (FF.embedding x).property
    exact hn.le
  · rcases hp with ⟨x,heq⟩
    rw [← heq]
    exact hBallF x
  · rcases hp with ⟨x,hx,heq⟩
    rw [← heq]
    exact proper_slice_norm_le_one S Kprime v x

private theorem actual_minus_plus_disjoint
    (F : Circle × ↥(Set.Icc (-1 : ℝ) 1) → KnotHolonomy.Unknotting.SphereChart.E4)
    (hF : Injective F)
    (capF capS : Set KnotHolonomy.Unknotting.SphereChart.E4)
    (hcap : Disjoint capF capS)
    (hFCapF : ∀ a : Circle × ↥(Set.Icc (-1 : ℝ) 1),
      F a ∈ capF → a.2.val = 1)
    (hFCapS : ∀ a : Circle × ↥(Set.Icc (-1 : ℝ) 1),
      F a ∈ capS → a.2.val = -1) :
    Disjoint
      (capS ∪ F '' {a : Circle × ↥(Set.Icc (-1 : ℝ) 1) |
        a.2.val ≤ -(1 / 2 : ℝ)})
      (capF ∪ F '' {a : Circle × ↥(Set.Icc (-1 : ℝ) 1) |
        (1 / 2 : ℝ) ≤ a.2.val}) := by
  refine Set.disjoint_left.mpr ?_
  intro z hzminus hzplus
  rcases hzminus with hzS | ⟨a, ha, haz⟩
  · rcases hzplus with hzF | ⟨b, hb, hbz⟩
    · exact (Set.disjoint_left.mp hcap) hzF hzS
    · have hbS : F b ∈ capS := by
        rw [hbz]
        exact hzS
      have hbEndpoint := hFCapS b hbS
      change (1 / 2 : ℝ) ≤ b.2.val at hb
      linarith
  · rcases hzplus with hzF | ⟨b, hb, hbz⟩
    · have haF : F a ∈ capF := by
        rw [haz]
        exact hzF
      have haEndpoint := hFCapF a haF
      change a.2.val ≤ -(1 / 2 : ℝ) at ha
      linarith
    · have hab : a = b := hF (haz.trans hbz.symm)
      have htime : a.2.val = b.2.val :=
        congrArg (fun p : Circle × ↥(Set.Icc (-1 : ℝ) 1) => p.2.val) hab
      change a.2.val ≤ -(1 / 2 : ℝ) at ha
      change (1 / 2 : ℝ) ≤ b.2.val at hb
      linarith

open Task0304OriginalSmallCollarCurveCoordinates

private theorem actual_supplied_profile_annulus_F_cap_intersection
    (S : CompactOrientedSurface.{u})
    (e : Circle ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Circle)
    (i : S.core.carrier → KnotHolonomy.Unknotting.SphereChart.E4)
    (q : Circle → Boundary (S := S.core.carrier))
    (hq : ∀ z : Circle, (q z).val = S.boundary.map (e z))
    (epsS : ℝ) (zeroS : ↥(Icc (0 : ℝ) epsS)) (hzeroS : zeroS.val = 0) :
    let f := initialRelativeFunction (S := S.core.carrier)
    let bc := core_boundary_conditions S.core
    let epsF := collarWidth f bc
    let IF := ↥(Icc (0 : ℝ) epsF)
    let IS := ↥(Icc (0 : ℝ) epsS)
    ∀ (delta : ℝ) (hdelta : 0 < delta) (hdelta_eps : delta < epsF)
      (cF : ℝ → IF) (cS : ℝ → IS)
      (J : Circle × (ℝ × (IF × IS)) → KnotHolonomy.Unknotting.SphereChart.E4)
      (F : Circle × ↥(Icc (-1 : ℝ) 1) → KnotHolonomy.Unknotting.SphereChart.E4)
      (U Vg : Set (Circle × (ℝ × (IF × IS))))
      (hJinj : InjOn J U)
      (hbox : {a : Circle × (ℝ × (IF × IS)) |
        |a.2.1| ≤ delta ∧ a.2.2.1.val ≤ delta ∧ a.2.2.2.val ≤ delta} ⊆ U)
      (hVgU : Vg ⊆ U)
      (hgraph : ∀ (z : Circle) (r : ↥(Icc (-1 : ℝ) 1)),
        (z, (0, (cF r.val, cS r.val))) ∈ Vg)
      (hcapture : ∀ a ∈ Vg, ∀ p : S.core.carrier, J a = i p → 1 - delta < f p)
      (haxis : ∀ (z : Circle) (t : IF),
        J (z, (0, (t, zeroS))) = i (curve f bc (q z, t.val)))
      (hcSzero : ∀ r : ℝ, (cS r).val = 0 ↔ 1 ≤ r)
      (hFdef : ∀ (z : Circle) (r : ↥(Icc (-1 : ℝ) 1)),
        F (z, r) = J (z, (0, (cF r.val, cS r.val)))),
      ∀ (z : Circle) (r : ↥(Icc (-1 : ℝ) 1)) (p : S.core.carrier),
        F (z, r) = i p ↔
          r.val = 1 ∧ p = curve f bc (q z, (cF 1).val) := by
  dsimp only
  intro delta hdelta hdelta_eps cF cS J F U Vg
    hJinj hbox hVgU hgraph hcapture haxis hcSzero hFdef z r p
  let f := initialRelativeFunction (S := S.core.carrier)
  let bc := core_boundary_conditions S.core
  let epsF := collarWidth f bc
  let IF := ↥(Icc (0 : ℝ) epsF)
  let IS := ↥(Icc (0 : ℝ) epsS)
  let q0 : Circle → Boundary (S := S.core.carrier) := fun z =>
    ⟨S.boundary.map z, by
      rw [← S.boundary.wholeBoundary]
      exact ⟨z, rfl⟩⟩
  constructor
  · intro hFp
    have hJp : J (z, (0, (cF r.val, cS r.val))) = i p := by
      rw [← hFdef z r]
      exact hFp
    have hpSmall : 1 - delta < f p :=
      hcapture (z, (0, (cF r.val, cS r.val))) (hgraph z r) p hJp
    obtain ⟨z0, t, ht, hp⟩ :=
      (original_surface_small_collar_curve_coordinates S delta hdelta hdelta_eps).2 p hpSmall
    change p = curve f bc (q0 z0, t.val) at hp
    have hq0 : q (e.symm z0) = q0 z0 := by
      apply Subtype.ext
      change (q (e.symm z0)).val = S.boundary.map z0
      rw [hq (e.symm z0)]
      simp
    have hpAxis : p = curve f bc (q (e.symm z0), t.val) := by
      rw [hq0]
      exact hp
    have hAxisU : (e.symm z0, (0, (t, zeroS))) ∈ U := by
      apply hbox
      change |(0 : ℝ)| ≤ delta ∧ t.val ≤ delta ∧ zeroS.val ≤ delta
      rw [abs_zero, hzeroS]
      exact ⟨hdelta.le, ht.le, hdelta.le⟩
    have hGraphU : (z, (0, (cF r.val, cS r.val))) ∈ U := hVgU (hgraph z r)
    have hJaxis : J (z, (0, (cF r.val, cS r.val))) =
        J (e.symm z0, (0, (t, zeroS))) := by
      calc
        J (z, (0, (cF r.val, cS r.val))) = i p := hJp
        _ = i (curve f bc (q (e.symm z0), t.val)) := congrArg i hpAxis
        _ = J (e.symm z0, (0, (t, zeroS))) := (haxis (e.symm z0) t).symm
    have hParams : (z, ((0 : ℝ), (cF r.val, cS r.val))) =
        (e.symm z0, ((0 : ℝ), (t, zeroS))) := hJinj hGraphU hAxisU hJaxis
    have hCircle : z = e.symm z0 := congrArg Prod.fst hParams
    have hTime : cF r.val = t :=
      congrArg (fun a : Circle × (ℝ × (IF × IS)) => a.2.2.1) hParams
    have hTimeZero : (cS r.val).val = 0 := by
      have h := congrArg (fun a : Circle × (ℝ × (IF × IS)) => a.2.2.2.val) hParams
      exact h.trans hzeroS
    have hr : r.val = 1 := le_antisymm r.property.2 ((hcSzero r.val).mp hTimeZero)
    refine ⟨hr, ?_⟩
    calc
      p = curve f bc (q (e.symm z0), t.val) := hpAxis
      _ = curve f bc (q z, (cF 1).val) := by
        rw [← hCircle, ← hTime, hr]
  · rintro ⟨hr, hp⟩
    have hcSone : cS 1 = zeroS := by
      apply Subtype.ext
      rw [hzeroS]
      exact (hcSzero 1).mpr le_rfl
    rw [hFdef z r, hr, hp, hcSone]
    exact haxis z (cF 1)

/-- The actual minus/S cap intersection, with the same supplied J/profile/F.
The only side-dependent change is which native time axis must vanish. -/
private theorem actual_supplied_profile_annulus_S_cap_intersection
    (S : CompactOrientedSurface.{u})
    (e : Circle ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Circle)
    (i : S.core.carrier → KnotHolonomy.Unknotting.SphereChart.E4)
    (q : Circle → Boundary (S := S.core.carrier))
    (hq : ∀ z : Circle, (q z).val = S.boundary.map (e z))
    (epsF : ℝ) (zeroF : ↥(Icc (0 : ℝ) epsF)) (hzeroF : zeroF.val = 0) :
    let f := initialRelativeFunction (S := S.core.carrier)
    let bc := core_boundary_conditions S.core
    let epsS := collarWidth f bc
    let IF := ↥(Icc (0 : ℝ) epsF)
    let IS := ↥(Icc (0 : ℝ) epsS)
    ∀ (delta : ℝ) (hdelta : 0 < delta) (hdelta_eps : delta < epsS)
      (cF : ℝ → IF) (cS : ℝ → IS)
      (J : Circle × (ℝ × (IF × IS)) → KnotHolonomy.Unknotting.SphereChart.E4)
      (F : Circle × ↥(Icc (-1 : ℝ) 1) → KnotHolonomy.Unknotting.SphereChart.E4)
      (U Vg : Set (Circle × (ℝ × (IF × IS))))
      (hJinj : InjOn J U)
      (hbox : {a : Circle × (ℝ × (IF × IS)) |
        |a.2.1| ≤ delta ∧ a.2.2.1.val ≤ delta ∧ a.2.2.2.val ≤ delta} ⊆ U)
      (hVgU : Vg ⊆ U)
      (hgraph : ∀ (z : Circle) (r : ↥(Icc (-1 : ℝ) 1)),
        (z, (0, (cF r.val, cS r.val))) ∈ Vg)
      (hcapture : ∀ a ∈ Vg, ∀ p : S.core.carrier, J a = i p → 1 - delta < f p)
      (haxis : ∀ (z : Circle) (t : IS),
        J (z, (0, (zeroF, t))) = i (curve f bc (q z, t.val)))
      (hcFzero : ∀ r : ℝ, (cF r).val = 0 ↔ r ≤ -1)
      (hFdef : ∀ (z : Circle) (r : ↥(Icc (-1 : ℝ) 1)),
        F (z, r) = J (z, (0, (cF r.val, cS r.val)))),
      ∀ (z : Circle) (r : ↥(Icc (-1 : ℝ) 1)) (p : S.core.carrier),
        F (z, r) = i p ↔
          r.val = -1 ∧ p = curve f bc (q z, (cS (-1)).val) := by
  dsimp only
  intro delta hdelta hdelta_eps cF cS J F U Vg
    hJinj hbox hVgU hgraph hcapture haxis hcFzero hFdef z r p
  let f := initialRelativeFunction (S := S.core.carrier)
  let bc := core_boundary_conditions S.core
  let epsS := collarWidth f bc
  let IF := ↥(Icc (0 : ℝ) epsF)
  let IS := ↥(Icc (0 : ℝ) epsS)
  let q0 : Circle → Boundary (S := S.core.carrier) := fun z =>
    ⟨S.boundary.map z, by
      rw [← S.boundary.wholeBoundary]
      exact ⟨z, rfl⟩⟩
  constructor
  · intro hFp
    have hJp : J (z, (0, (cF r.val, cS r.val))) = i p := by
      rw [← hFdef z r]
      exact hFp
    have hpSmall : 1 - delta < f p :=
      hcapture (z, (0, (cF r.val, cS r.val))) (hgraph z r) p hJp
    obtain ⟨z0, t, ht, hp⟩ :=
      (original_surface_small_collar_curve_coordinates S delta hdelta hdelta_eps).2 p hpSmall
    change p = curve f bc (q0 z0, t.val) at hp
    have hq0 : q (e.symm z0) = q0 z0 := by
      apply Subtype.ext
      change (q (e.symm z0)).val = S.boundary.map z0
      rw [hq (e.symm z0)]
      simp
    have hpAxis : p = curve f bc (q (e.symm z0), t.val) := by
      rw [hq0]
      exact hp
    have hAxisU : (e.symm z0, (0, (zeroF, t))) ∈ U := by
      apply hbox
      change |(0 : ℝ)| ≤ delta ∧ zeroF.val ≤ delta ∧ t.val ≤ delta
      rw [abs_zero, hzeroF]
      exact ⟨hdelta.le, hdelta.le, ht.le⟩
    have hGraphU : (z, (0, (cF r.val, cS r.val))) ∈ U := hVgU (hgraph z r)
    have hJaxis : J (z, (0, (cF r.val, cS r.val))) =
        J (e.symm z0, (0, (zeroF, t))) := by
      calc
        J (z, (0, (cF r.val, cS r.val))) = i p := hJp
        _ = i (curve f bc (q (e.symm z0), t.val)) := congrArg i hpAxis
        _ = J (e.symm z0, (0, (zeroF, t))) := (haxis (e.symm z0) t).symm
    have hParams : (z, ((0 : ℝ), (cF r.val, cS r.val))) =
        (e.symm z0, ((0 : ℝ), (zeroF, t))) := hJinj hGraphU hAxisU hJaxis
    have hCircle : z = e.symm z0 := congrArg Prod.fst hParams
    have hTime : cS r.val = t :=
      congrArg (fun a : Circle × (ℝ × (IF × IS)) => a.2.2.2) hParams
    have hTimeZero : (cF r.val).val = 0 := by
      have h := congrArg (fun a : Circle × (ℝ × (IF × IS)) => a.2.2.1.val) hParams
      exact h.trans hzeroF
    have hr : r.val = -1 := le_antisymm ((hcFzero r.val).mp hTimeZero) r.property.1
    refine ⟨hr, ?_⟩
    calc
      p = curve f bc (q (e.symm z0), t.val) := hpAxis
      _ = curve f bc (q z, (cS (-1)).val) := by
        rw [← hCircle, ← hTime, hr]
  · rintro ⟨hr, hp⟩
    have hcFminusOne : cF (-1) = zeroF := by
      apply Subtype.ext
      rw [hzeroF]
      exact (hcFzero (-1)).mpr le_rfl
    rw [hFdef z r, hr, hp, hcFminusOne]
    exact haxis z (cS (-1))

/- This first public stage supplies the same new compact embedded packet and
its literal Ball control. The later H1/oriented-cover join is not asserted here. -/
theorem original_slice_ball_safe_compact_surface_packet
    (m : ℕ) (hm : 0 < m) (h2 : 2 ≤ m)
    (w : ClassicalSliceWitness.{u} (targetKnot m)) : by
  exact (
      let SF := physicalPositiveSurface m hm
      let FF := physicalPositiveSeifertSurface m hm
      let fF := initialRelativeFunction (S := SF.core.carrier)
      let bcF := core_boundary_conditions SF.core
      let fS := initialRelativeFunction (S := w.surface.core.carrier)
      let bcS := core_boundary_conditions w.surface.core
      ∃ (Kprime : Representative) (v : ProperSliceSurface w.surface Kprime)
        (e : Circle ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Circle),
        (∀ z : Circle, v.embedding (w.surface.boundary.map (e z)) =
          (OrientedSphereChart.embedding (KnotHolonomy.Family.DoubleTwistSeifertPositiveBandSurface.finalBoundary m hm z) : KnotHolonomy.Unknotting.SphereChart.E4)) ∧
        ∃ B : Circle → Module.Basis (Fin 4) ℝ KnotHolonomy.Unknotting.SphereChart.E4,
          (∀ z : Circle,
            let pF := SF.boundary.map z
            let pS := w.surface.boundary.map (e z)
            let WF := normalizedInwardField fF bcF pF
            let WS := normalizedInwardField fS bcS pS
            let N := fderiv ℝ OrientedSphereChart.ambientMap (KnotHolonomy.Family.DoubleTwistSeifertPositiveBandSurface.finalBoundary m hm z)
              (KnotHolonomy.Family.DoubleTwistSeifertPositiveBandSurface.positiveUnitNormal m hm (KnotHolonomy.Family.DoubleTwistSeifertPositiveBandSurface.positiveBoundaryCircle m hm z))
            let T := deriv (fun r : ℝ =>
              OrientedSphereChart.ambientMap (KnotHolonomy.Family.DoubleTwistSeifertPositiveBandSurface.finalBoundary m hm (z * Circle.exp r))) 0
            let AF := mvfderiv boundaryModel
              (fun p : SF.core.carrier => (FF.embedding p : KnotHolonomy.Unknotting.SphereChart.E4)) pF WF
            let AS := mvfderiv boundaryModel
              (fun p : w.surface.core.carrier => v.embedding p) pS WS
            (B z : Fin 4 → KnotHolonomy.Unknotting.SphereChart.E4) = ![N, T, AF, AS]) ∧
          (∀ i : Fin 4,
            ContMDiff (𝓡 1) 𝓘(ℝ, KnotHolonomy.Unknotting.SphereChart.E4) ∞ (fun z : Circle => B z i)) ∧
          let epsF := collarWidth fF bcF
          let epsS := collarWidth fS bcS
          letI : Fact (0 < epsF) := ⟨(collarWidth_spec fF bcF).1⟩
          letI : Fact (0 < epsS) := ⟨(collarWidth_spec fS bcS).1⟩
          let IF := ↥(Set.Icc (0 : ℝ) epsF)
          let IS := ↥(Set.Icc (0 : ℝ) epsS)
          let zeroF : IF := ⟨0, le_rfl, (collarWidth_spec fF bcF).1.le⟩
          let zeroS : IS := ⟨0, le_rfl, (collarWidth_spec fS bcS).1.le⟩
          let qF : Circle → ↥(boundaryModel.boundary SF.core.carrier) := fun z =>
            ⟨SF.boundary.map z, by
              rw [← SF.boundary.wholeBoundary]
              exact ⟨z, rfl⟩⟩
          let qS : Circle → ↥(boundaryModel.boundary w.surface.core.carrier) := fun z =>
            ⟨w.surface.boundary.map (e z), by
              rw [← w.surface.boundary.wholeBoundary]
              exact ⟨e z, rfl⟩⟩
          let CF : Circle → ℝ → KnotHolonomy.Unknotting.SphereChart.E4 := fun z t =>
            (FF.embedding (curve fF bcF (qF z, t)) : KnotHolonomy.Unknotting.SphereChart.E4)
          let CS : Circle → ℝ → KnotHolonomy.Unknotting.SphereChart.E4 := fun z t =>
            v.embedding (curve fS bcS (qS z, t))
          let q : Circle → KnotHolonomy.Unknotting.SphereChart.E4 := fun z =>
            OrientedSphereChart.ambientMap (KnotHolonomy.Family.DoubleTwistSeifertPositiveBandSurface.finalBoundary m hm z)
          let N : Circle → KnotHolonomy.Unknotting.SphereChart.E4 := fun z =>
            fderiv ℝ OrientedSphereChart.ambientMap (KnotHolonomy.Family.DoubleTwistSeifertPositiveBandSurface.finalBoundary m hm z)
              (KnotHolonomy.Family.DoubleTwistSeifertPositiveBandSurface.positiveUnitNormal m hm (KnotHolonomy.Family.DoubleTwistSeifertPositiveBandSurface.positiveBoundaryCircle m hm z))
          let AF : Circle → KnotHolonomy.Unknotting.SphereChart.E4 := fun z =>
            let pF := SF.boundary.map z
            mvfderiv boundaryModel (fun p : SF.core.carrier => (FF.embedding p : KnotHolonomy.Unknotting.SphereChart.E4))
              pF (normalizedInwardField fF bcF pF)
          let AS : Circle → KnotHolonomy.Unknotting.SphereChart.E4 := fun z =>
            let pS := w.surface.boundary.map (e z)
            mvfderiv boundaryModel (fun p : w.surface.core.carrier => v.embedding p)
              pS (normalizedInwardField fS bcS pS)
          let J : Circle × (ℝ × (IF × IS)) → KnotHolonomy.Unknotting.SphereChart.E4 := fun a =>
            CF a.1 a.2.2.1.val + CS a.1 a.2.2.2.val - q a.1 + a.2.1 • N a.1
          ContMDiff ((𝓡 1).prod ((𝓘(ℝ)).prod ((𝓡∂ 1).prod (𝓡∂ 1))))
            𝓘(ℝ, KnotHolonomy.Unknotting.SphereChart.E4) ∞ J ∧
          (∀ z : Circle, ∀ tF : IF, J (z, (0, (tF, zeroS))) = CF z tF.val) ∧
          (∀ z : Circle, ∀ tS : IS, J (z, (0, (zeroF, tS))) = CS z tS.val) ∧
          (∀ z : Circle, J (z, (0, (zeroF, zeroS))) = q z) ∧
          (∀ z : Circle,
            HasDerivWithinAt (CF z) (AF z) (Set.Icc 0 epsF) 0 ∧
            HasDerivWithinAt (CS z) (AS z) (Set.Icc 0 epsS) 0) ∧
          ∃ U : Set (Circle × (ℝ × (IF × IS))),
            IsOpen U ∧ (∀ z : Circle, (z, (0, (zeroF, zeroS))) ∈ U) ∧ Set.InjOn J U ∧
            ∃ δ : ℝ, 0 < δ ∧ δ < epsF ∧ δ < epsS ∧
              let Tδ : Set (Circle × (ℝ × (IF × IS))) :=
                {a | |a.2.1| ≤ δ ∧ a.2.2.1.val ≤ δ ∧ a.2.2.2.val ≤ δ}
              IsCompact Tδ ∧ Tδ ⊆ U ∧
                Topology.IsEmbedding (fun a : Tδ => J a.val) ∧
                let Aδ : Set (Circle × (ℝ × (IF × IS))) :=
                  {a | |a.2.1| < δ ∧ a.2.2.1.val < δ ∧ a.2.2.2.val < δ}
                IsOpen Aδ ∧
                  (∀ z : Circle, (z, (0, (zeroF, zeroS))) ∈ Aδ) ∧
                  Aδ ⊆ Tδ ∧ Topology.IsEmbedding (fun a : Aδ => J a.val) ∧
                  ∃ V : Set (Circle × (ℝ × (IF × IS))),
                    IsOpen V ∧
                      (∀ z : Circle, (z, (0, (zeroF, zeroS))) ∈ V) ∧
                      V ⊆ Aδ ∧
                      (∀ p ∈ V, Function.Bijective
                        (mfderiv ((𝓡 1).prod ((𝓘(ℝ)).prod ((𝓡∂ 1).prod (𝓡∂ 1))))
                          𝓘(ℝ, KnotHolonomy.Unknotting.SphereChart.E4) J p)) ∧
                      let WF : Set SF.core.carrier := {x | 1 - δ < fF x}
                      let WS : Set w.surface.core.carrier := {x | 1 - δ < fS x}
                      ∃ Vg : Set (Circle × (ℝ × (IF × IS))),
                        IsOpen Vg ∧
                          (∀ z : Circle, (z, (0, (zeroF, zeroS))) ∈ Vg) ∧
                          Vg ⊆ V ∧
                          (∀ a ∈ Vg, ∀ x : SF.core.carrier,
                            J a = (FF.embedding x : KnotHolonomy.Unknotting.SphereChart.E4) → x ∈ WF) ∧
                          (∀ a ∈ Vg, ∀ x : w.surface.core.carrier,
                            J a = v.embedding x → x ∈ WS) ∧
                          (∀ p ∈ Vg, Function.Bijective
                            (mfderiv ((𝓡 1).prod ((𝓘(ℝ)).prod ((𝓡∂ 1).prod (𝓡∂ 1))))
                              𝓘(ℝ, KnotHolonomy.Unknotting.SphereChart.E4) J p)) ∧
                        ∃ kappa : ℝ, 0 < kappa ∧ kappa ≤ epsF ∧ kappa ≤ epsS ∧
                        ∃ τ : ℝ, 0 < τ ∧ τ < δ ∧ τ < epsF ∧ τ < epsS ∧ τ < kappa ∧
                          ∃ c : ℝ → ℝ × ℝ,
                            ContDiff ℝ ∞ c ∧
                            Function.Injective c ∧
                            (∀ r : ℝ, 0 ≤ (c r).1 ∧ (c r).1 < τ ∧
                              0 ≤ (c r).2 ∧ (c r).2 < τ) ∧
                            (∀ r : ℝ, 0 < (c r).1 + (c r).2) ∧
                            (∀ r : ℝ, r ≤ -1 → (c r).1 = 0) ∧
                            (∀ r : ℝ, 1 ≤ r → (c r).2 = 0) ∧
                            (∀ r : ℝ, deriv c r ≠ 0) ∧
                            (∀ r : ℝ, (c r).1 = 0 ↔ r ≤ -1) ∧
                            (∀ r : ℝ, (c r).2 = 0 ↔ 1 ≤ r) ∧
                            (∀ r : ℝ, -1 < r → 0 < deriv (fun s : ℝ => (c s).1) r) ∧
                            (∀ r : ℝ, r < 1 → deriv (fun s : ℝ => (c s).2) r < 0) ∧
                            ∃ (cF : ℝ → IF) (cS : ℝ → IS),
                              (∀ r : ℝ, (cF r).val = (c r).1) ∧
                              (∀ r : ℝ, (cS r).val = (c r).2) ∧
                              (∀ (z : Circle) (r u : ℝ), |u| ≤ τ →
                                (z, (u, (cF r, cS r))) ∈ Vg ∧
                                Function.Bijective
                                  (mfderiv ((𝓡 1).prod
                                    ((𝓘(ℝ)).prod ((𝓡∂ 1).prod (𝓡∂ 1))))
                                    𝓘(ℝ, KnotHolonomy.Unknotting.SphereChart.E4) J (z, (u, (cF r, cS r))))) ∧
                              let H : Circle × ℝ → KnotHolonomy.Unknotting.SphereChart.E4 := fun p =>
                                J (p.1, (0, (cF p.2, cS p.2)))
                              (∀ (z : Circle) (r : ℝ), ‖H (z, r)‖ ≤ 1) ∧
                              (∀ (z : Circle) (r : ℝ), 0 < (cS r).val →
                                ‖H (z, r)‖ < 1) ∧
                              (∀ (z : Circle) (r : ℝ), r < 1 → ‖H (z, r)‖ < 1) ∧
                              (∀ (z : Circle) (r : ℝ), 1 ≤ r → ‖H (z, r)‖ = 1) ∧
                              ContMDiff ((𝓡 1).prod 𝓘(ℝ)) 𝓘(ℝ, KnotHolonomy.Unknotting.SphereChart.E4) ∞ H ∧
                              Function.Injective H ∧
                              (∀ p : Circle × ℝ, Function.Injective
                                (mfderiv ((𝓡 1).prod 𝓘(ℝ)) 𝓘(ℝ, KnotHolonomy.Unknotting.SphereChart.E4) H p)) ∧
                              letI : Fact ((-1 : ℝ) < 1) := ⟨by norm_num⟩
                              let A := Circle × ↥(Icc (-1 : ℝ) 1)
                              let F : A → KnotHolonomy.Unknotting.SphereChart.E4 := fun p => H (p.1, p.2.val)
                              IsCompact (univ : Set A) ∧
                              ContMDiff ((𝓡 1).prod (𝓡∂ 1)) 𝓘(ℝ, KnotHolonomy.Unknotting.SphereChart.E4) ∞ F ∧
                              _root_.Topology.IsEmbedding F ∧
                              (∀ p : A, Function.Injective
                                (mfderiv ((𝓡 1).prod (𝓡∂ 1)) 𝓘(ℝ, KnotHolonomy.Unknotting.SphereChart.E4) F p)) ∧
                              let aF := (cF 1).val
                              let aS := (cS (-1)).val
                              let RF : Set SF.core.carrier := {p | fF p ≤ 1 - aF}
                              let RS : Set w.surface.core.carrier := {p | fS p ≤ 1 - aS}
                              let iF : SF.core.carrier → KnotHolonomy.Unknotting.SphereChart.E4 := fun p => (FF.embedding p : KnotHolonomy.Unknotting.SphereChart.E4)
                              let iS : w.surface.core.carrier → KnotHolonomy.Unknotting.SphereChart.E4 := fun p => v.embedding p
                              let K : Set KnotHolonomy.Unknotting.SphereChart.E4 := (iF '' RF ∪ range F) ∪ iS '' RS
                              let Sigma : Type u := ULift.{u} ↥K
                              let iSigma : Sigma → KnotHolonomy.Unknotting.SphereChart.E4 := fun p => p.down.val
                              let jF : ULift.{u} ↥RF → Sigma := fun p =>
                                ULift.up (⟨iF p.down.val,
                                  Or.inl (Or.inl ⟨p.down.val,p.down.property,rfl⟩)⟩ : ↥K)
                              let jS : ↥RS → Sigma := fun p =>
                                ULift.up (⟨iS p.val, Or.inr ⟨p.val,p.property,rfl⟩⟩ : ↥K)
                              let jA : ULift.{u} A → Sigma := fun p =>
                                ULift.up (⟨F p.down, Or.inl (Or.inr ⟨p.down,rfl⟩)⟩ : ↥K)
                              IsCompact K ∧ CompactSpace Sigma ∧
                                _root_.Topology.IsEmbedding iSigma ∧
                                _root_.Topology.IsEmbedding jF ∧
                                _root_.Topology.IsEmbedding jS ∧
                                _root_.Topology.IsEmbedding jA ∧
                                (∀ p, iSigma (jF p) = iF p.down.val) ∧
                                (∀ p, iSigma (jS p) = iS p.val) ∧
                                (∀ p, iSigma (jA p) = F p.down) ∧
                                (∀ p : Sigma, ‖iSigma p‖ ≤ 1)
    : Prop) := by
  classical
  intro SF FF fF bcF fS bcS
  obtain ⟨Kprime,v,e,halign,B,hcols,hBsmooth,hrest⟩ :=
    Task0304OriginalSliceBallSafeRoundingPlacement.original_slice_ball_safe_rounding_placement
      m hm h2 w
  refine ⟨Kprime,v,e,halign,B,hcols,hBsmooth,?_⟩
  intro epsF epsS
  have hF : 0 < epsF := (collarWidth_spec fF bcF).1
  have hS : 0 < epsS := (collarWidth_spec fS bcS).1
  letI : Fact (0 < epsF) := ⟨hF⟩
  letI : Fact (0 < epsS) := ⟨hS⟩
  intro IF IS zeroF zeroS qF qS CF CS q N AF AS J
  obtain ⟨hJ,hfaceF,hfaceS,hseam,hend,U,hU,hseamU,hinj,
    δ,hδ,hδF,hδS,hbox⟩ := hrest
  refine ⟨hJ,hfaceF,hfaceS,hseam,hend,U,hU,hseamU,hinj,
    δ,hδ,hδF,hδS,?_⟩
  intro Tδ
  obtain ⟨hcompact,hTU,hTembed,hArest⟩ := hbox
  refine ⟨hcompact,hTU,hTembed,?_⟩
  intro Aδ
  obtain ⟨hAopen,hseamA,hAT,hAembed,V,hV,hseamV,hVA,hbijV,hVrest⟩ := hArest
  refine ⟨hAopen,hseamA,hAT,hAembed,V,hV,hseamV,hVA,hbijV,?_⟩
  intro WF WS
  obtain ⟨Vg,hVg,hseamVg,hVgV,hcaptureF,hcaptureS,hbijVg,
    kappa,hkappa,hkappaF,hkappaS,
    τ,hτ,hτδ,hτF,hτS,hτkappa,c,hcSmooth,hcInj,hcBounds,hcSum,
    hcFirstZero,hcSecondZero,hcDeriv,hcFirstZeroIff,hcSecondZeroIff,
    hcFirstDerivPos,hcSecondDerivNeg,cF,cS,hcF,hcS,hplace,hBall⟩ := hVrest
  refine ⟨Vg,hVg,hseamVg,hVgV,hcaptureF,hcaptureS,hbijVg,
    kappa,hkappa,hkappaF,hkappaS,
    τ,hτ,hτδ,hτF,hτS,hτkappa,c,hcSmooth,hcInj,hcBounds,hcSum,
    hcFirstZero,hcSecondZero,hcDeriv,hcFirstZeroIff,hcSecondZeroIff,
    hcFirstDerivPos,hcSecondDerivNeg,cF,cS,hcF,hcS,hplace,?_⟩
  intro H
  rcases hBall with ⟨hNorm,hNormStrict,hNormBeforeOne,hNormAfterOne⟩
  have hPair : (fun r : ℝ => ((cF r).val,(cS r).val)) = c := by
    funext r
    exact Prod.ext (hcF r) (hcS r)
  have hCurveSmooth : ContDiff ℝ ∞ (fun r : ℝ => ((cF r).val,(cS r).val)) := by
    rw [hPair]
    exact hcSmooth
  have hCurveInj : Function.Injective (fun r : ℝ => ((cF r).val,(cS r).val)) := by
    rw [hPair]
    exact hcInj
  have hCurveDeriv : ∀ r : ℝ,
      deriv (fun s : ℝ => ((cF s).val,(cS s).val)) r ≠ 0 := by
    rw [hPair]
    exact hcDeriv
  have hVgU : Vg ⊆ U := hVgV.trans (hVA.trans (hAT.trans hTU))
  have hzero : |(0 : ℝ)| ≤ τ := by simpa only [abs_zero] using hτ.le
  have hGraphU (p : Circle × ℝ) : (p.1,(0,(cF p.2,cS p.2))) ∈ U :=
    hVgU (hplace p.1 p.2 0 hzero).1
  have hGraphBij (p : Circle × ℝ) : Function.Bijective
      (mfderiv ((𝓡 1).prod ((𝓘(ℝ)).prod ((𝓡∂ 1).prod (𝓡∂ 1))))
        𝓘(ℝ, KnotHolonomy.Unknotting.SphereChart.E4) J (p.1,(0,(cF p.2,cS p.2)))) :=
    (hplace p.1 p.2 0 hzero).2
  obtain ⟨hHsmooth,hHinj,hHderiv⟩ :=
    Task0304NativeRoundedCylinderImmersion.native_rounded_cylinder_immersion
      epsF epsS cF cS J U hCurveSmooth hCurveInj hCurveDeriv hJ hinj hGraphU hGraphBij
  refine ⟨hNorm,hNormStrict,hNormBeforeOne,hNormAfterOne,
    hHsmooth,hHinj,hHderiv,?_⟩
  letI : Fact ((-1 : ℝ) < 1) := ⟨by norm_num⟩
  intro A F
  obtain ⟨hFsmooth,hFembed,hFderiv⟩ :=
    Task0304NativeCompactRoundedAnnulus.native_compact_rounded_annulus_embedding
      H hHsmooth hHinj hHderiv
  refine ⟨isCompact_univ,hFsmooth,hFembed,hFderiv,?_⟩
  intro aF aS RF RS iF iS K Sigma iSigma jF jS jA
  exact actual_ball_safe_union_geometry m hm w.surface Kprime v aF aS
    F hFembed (fun p => hNorm p.1 p.2.val)

end KnotHolonomy.ProofExecution20261021.Task0304BallSafeOriginalSurfacePacket
