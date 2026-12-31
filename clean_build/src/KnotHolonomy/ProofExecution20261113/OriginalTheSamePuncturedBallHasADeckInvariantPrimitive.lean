import KnotHolonomy.ProofExecution20261113.OriginalTwoOrderedScalarRowsGiveOneLocalRelativePotential
import KnotHolonomy.ProofExecution20261113.OriginalTheFourOpenHalfBallsGiveTheActualOffAxisParallelLift
import Mathlib.Analysis.Normed.Module.FiniteDimension
import KnotHolonomy.ProofExecution20261113.OriginalAxisBallScalarOneFormsHaveTheirActualLocalPrimitive
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalHodgePreservesItsNativeSmoothTwoForms

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 64000
set_option synthInstance.maxHeartbeats 3000000
set_option maxHeartbeats 230000000
set_option linter.style.haveILetI false
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.ProofExecution20261113
open scoped _root_.Topology ContDiff Manifold Bundle Matrix InnerProductSpace BigOperators
open OriginalTheSignedAxesSupplyTheSameColumnCurvature
open OriginalTwoOrderedScalarRowsGiveOneLocalRelativePotential
open KnotHolonomy.Dots.Development.FlatCorrespondence
open private side piece piece_geometry piece_cover from
  KnotHolonomy.ProofExecution20261113.OriginalTheFourOpenHalfBallsGiveTheActualOffAxisParallelLift
open scoped NNReal
open OriginalASDDataToCoulombQuotient (original_off_axis_source_eq)
open private actual_axis_ball_branch from
  KnotHolonomy.ProofExecution20261113.OriginalAxisBallScalarOneFormsHaveTheirActualLocalPrimitive
open private actual_deck_coordinate_tangent from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalHodgePreservesItsNativeSmoothTwoForms

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSamePuncturedBallHasADeckInvariantPrimitive

universe u

abbrev LocalPotential (a : Model 4 → Model 4 →L[ℝ] ℂ) (x : Model 4) :=
  ∃ f : Model 4 → ℂ, ContDiffAt ℝ ∞ f x ∧ fderiv ℝ f =ᶠ[𝓝 x] a

private theorem one_open_cone (o : Model 4) (r : ℝ) (hr : 0 < r)
    (L : Model 4 →L[ℝ] Model 2) (ho : L o = 0) :
    let U := {x | x ∈ Metric.ball o r ∧ L x ≠ 0}
    ∀ x ∈ U, ∃ W : Set (Model 4), IsOpen W ∧ Convex ℝ W ∧ x ∈ W ∧ W ⊆ U ∧
      ∀ y ∈ W, openSegment ℝ o y ⊆ W := by
  intro U x hx
  obtain ⟨i,t,hi⟩ := (piece_cover o x r L 0).mpr
    ⟨hx.1,by simpa only [add_zero] using hx.2⟩
  obtain ⟨hc,hw⟩ := piece_geometry o r L 0 i t
  refine ⟨piece o r L 0 i t,hw,hc,hi,?_,?_⟩
  · intro y hy
    obtain ⟨hb,hn⟩ := (piece_cover o y r L 0).mp ⟨i,t,hy⟩
    exact ⟨hb,by simpa only [add_zero] using hn⟩
  · intro y hy z hz
    have hb := (convex_ball o r).segment_subset (Metric.mem_ball_self hr) hy.1
    refine ⟨hb (openSegment_subset_segment _ _ _ hz),?_⟩
    rcases hz with ⟨a,b,_,hb',_,rfl⟩
    cases t with
    | false =>
      have hh : L y i < -(0 : Model 2) i := hy.2
      change L (a • o + b • y) i < -(0 : Model 2) i
      simp only [PiLp.zero_apply,neg_zero] at hh
      simp only [map_add,map_smul,ho,smul_zero,zero_add,PiLp.smul_apply,
        smul_eq_mul,PiLp.zero_apply,neg_zero]
      exact mul_neg_of_pos_of_neg hb' hh
    | true =>
      have hh : -(0 : Model 2) i < L y i := hy.2
      change -(0 : Model 2) i < L (a • o + b • y) i
      simp only [PiLp.zero_apply,neg_zero] at hh
      simp only [map_add,map_smul,ho,smul_zero,zero_add,PiLp.smul_apply,
        smul_eq_mul,PiLp.zero_apply,neg_zero]
      exact mul_pos hb' hh

private theorem one_normalized_patch (a : Model 4 → Model 4 →L[ℝ] ℂ)
    (o x : Model 4) (W : Set (Model 4)) (hw : IsOpen W) (hc : Convex ℝ W) (hx : x ∈ W)
    (M : ℝ) (hm : 0 ≤ M) (hl : ∀ y ∈ W, LocalPotential a y)
    (hb : ∀ y ∈ W, ‖a y‖ ≤ M) :
    ∃ g : Model 4 → ℂ, Continuous g ∧ g o = 0 ∧
      ∀ y ∈ W, ContDiffAt ℝ ∞ g y ∧ HasFDerivAt g (a y) y := by
  have ha : ContDiffOn ℝ ∞ a W := by
    intro y hy
    obtain ⟨f,hf,he⟩ := hl y hy
    exact ((hf.fderiv_right (m := ∞) (by simp)).congr_of_eventuallyEq he.symm).contDiffWithinAt
  have hs (y : Model 4) (hy : y ∈ W) (u v : Model 4) :
      fderiv ℝ a y u v = fderiv ℝ a y v u := by
    obtain ⟨f,hf,he⟩ := hl y hy
    rw [← he.fderiv_eq]
    exact hf.isSymmSndFDerivAt (by simp) u v
  let f := segmentPrimitive a x
  have hf : ContDiffOn ℝ ∞ f W := segmentPrimitive_contDiffOn hc hw a ha hs hx
  have hd (y : Model 4) (hy : y ∈ W) : HasFDerivAt f (a y) y :=
    segmentPrimitive_hasFDerivAt hc hw a (ha.differentiableOn (by simp)) hs hx hy
  let K : ℝ≥0 := ⟨M,hm⟩
  have hLip : LipschitzOnWith K f W := by
    apply hc.lipschitzOnWith_of_nnnorm_fderiv_le
      (fun y hy => (hd y hy).differentiableAt)
    intro y hy
    rw [(hd y hy).fderiv]
    exact hb y hy
  obtain ⟨g,hg,he⟩ := hLip.extend_finite_dimension
  refine ⟨fun y => g y - g o,hg.continuous.sub continuous_const,sub_self _,?_⟩
  intro y hy
  have hn := hw.mem_nhds hy
  have heq : g =ᶠ[𝓝 y] f := Filter.eventually_of_mem hn (fun _ h => (he h).symm)
  exact ⟨(((hf y hy).contDiffAt hn).congr_of_eventuallyEq heq).sub contDiffAt_const,
    ((hd y hy).congr_of_eventuallyEq heq).sub_const _⟩

private theorem agree_at_the_endpoint (o x : Model 4)
    (R : Model 4 ≃ₗᵢ[ℝ] Model 4) (ho : R o = o)
    (V W : Set (Model 4)) (hv : IsOpen V) (hw : IsOpen W)
    (cv : Convex ℝ V) (cw : Convex ℝ W)
    (hx : x ∈ V) (hrx : R x ∈ W)
    (sv : openSegment ℝ o x ⊆ V) (sw : openSegment ℝ o (R x) ⊆ W)
    (a : Model 4 → Model 4 →L[ℝ] ℂ) (f g : Model 4 → ℂ)
    (hf : Continuous f) (hg : Continuous g) (hf0 : f o = 0) (hg0 : g o = 0)
    (df : ∀ y ∈ V, HasFDerivAt f (a y) y) (dg : ∀ y ∈ W, HasFDerivAt g (a y) y)
    (ha : ∀ y ∈ V, R y ∈ W → ∀ v, a (R y) (R v) = a y v) :
    f x = g (R x) := by
  let S := V ∩ R ⁻¹' W
  have hs : IsOpen S := hv.inter (hw.preimage R.continuous)
  have cs : Convex ℝ S := cv.inter (cw.linear_preimage R.toLinearEquiv.toLinearMap)
  have hseg : openSegment ℝ o x ⊆ S := by
    intro y hy
    refine ⟨sv hy,sw ?_⟩
    rcases hy with ⟨a,b,ha,hb,hab,rfl⟩
    exact ⟨a,b,ha,hb,hab,by rw [map_add,map_smul,map_smul,ho]⟩
  have hcenter : o ∈ closure S :=
    closure_mono hseg (by rw [closure_openSegment]; exact left_mem_segment _ _ _)
  have dR (y : Model 4) (hy : y ∈ S) : HasFDerivAt (g ∘ R) (a y) y := by
    let T := R.toContinuousLinearEquiv.toContinuousLinearMap
    have h : HasFDerivAt (g ∘ R) ((a (R y)).comp T) y :=
      (dg _ hy.2).comp y T.hasFDerivAt
    rwa [show (a (R y)).comp T = a y by
      apply ContinuousLinearMap.ext
      exact ha y hy.1 hy.2] at h
  obtain ⟨b,hb⟩ := hs.exists_eq_add_of_fderiv_eq cs.isPreconnected
    (show DifferentiableOn ℝ f S from fun y hy => (df _ hy.1).differentiableAt.differentiableWithinAt)
    (show DifferentiableOn ℝ (g ∘ R) S from fun y hy => (dR y hy).differentiableAt.differentiableWithinAt)
    (fun {_} hy => (df _ hy.1).fderiv.trans (dR _ hy).fderiv.symm)
  have he := hb.closure hf ((hg.comp R.continuous).add continuous_const) hcenter
  change f o = g (R o) + b at he
  have hb0 : b = 0 := by simpa only [ho,hf0,hg0,zero_add] using he.symm
  have e : f x = g (R x) + b := hb (show x ∈ S from ⟨hx,hrx⟩)
  rwa [hb0,add_zero] at e

private theorem off_axis_potential_with_deck (o : Model 4) (r : ℝ) (hr : 0 < r)
    (L : Model 4 →L[ℝ] Model 2) (ho : L o = 0)
    (a : Model 4 → Model 4 →L[ℝ] ℂ) :
    let U := {x | x ∈ Metric.ball o r ∧ L x ≠ 0}
    ∀ M : ℝ, 0 ≤ M → (∀ x ∈ U, LocalPotential a x) → (∀ x ∈ U, ‖a x‖ ≤ M) →
    ∃ f : Model 4 → ℂ,
      (∀ x ∈ U, ContDiffAt ℝ ∞ f x ∧ HasFDerivAt f (a x) x) ∧
      ∀ R : Model 4 ≃ₗᵢ[ℝ] Model 4, R o = o →
        (∀ y ∈ U, R y ∈ U → ∀ v, a (R y) (R v) = a y v) →
        ∀ x ∈ U, R x ∈ U → f (R x) = f x := by
  classical
  intro U M hm hl hb
  have hpatch (x : Model 4) (hx : x ∈ U) :
      ∃ (W : Set (Model 4)) (g : Model 4 → ℂ),
        IsOpen W ∧ Convex ℝ W ∧ x ∈ W ∧ W ⊆ U ∧
        (∀ y ∈ W, openSegment ℝ o y ⊆ W) ∧
        Continuous g ∧ g o = 0 ∧
        ∀ y ∈ W, ContDiffAt ℝ ∞ g y ∧ HasFDerivAt g (a y) y := by
    obtain ⟨W,hw,cv,hxw,hwu,hs⟩ := one_open_cone o r hr L ho x hx
    obtain ⟨g,hg,hg0,dg⟩ :=
      one_normalized_patch a o x W hw cv hxw M hm (fun y hy => hl y (hwu hy))
        (fun y hy => hb y (hwu hy))
    exact ⟨W,g,hw,cv,hxw,hwu,hs,hg,hg0,dg⟩
  choose! W g hp using hpatch
  let f (x : Model 4) := g x x
  have hsame (x y t : Model 4) (hx : x ∈ U) (hy : y ∈ U)
      (R : Model 4 ≃ₗᵢ[ℝ] Model 4) (hr₀ : R o = o)
      (ha : ∀ u ∈ U, R u ∈ U → ∀ v, a (R u) (R v) = a u v)
      (ht : t ∈ W x) (hRt : R t ∈ W y) : g x t = g y (R t) := by
    obtain ⟨ox,cx,_,sx,tx,fx,zx,dx⟩ := hp x hx
    obtain ⟨oy,cy,_,sy,ty,fy,zy,dy⟩ := hp y hy
    exact agree_at_the_endpoint o t R hr₀ (W x) (W y) ox oy cx cy ht hRt
      (tx _ ht) (ty _ hRt) a (g x) (g y) fx fy zx zy
      (fun u hu => (dx u hu).2) (fun u hu => (dy u hu).2)
      (fun u hu hr => ha u (sx hu) (sy hr))
  refine ⟨f,?_,?_⟩
  · intro x hx
    obtain ⟨ho,_,hc,hW,_,_,_,hd⟩ := hp x hx
    have heq : f =ᶠ[𝓝 x] g x := by
      filter_upwards [ho.mem_nhds hc] with y hy
      exact hsame y x y (hW hy) hx (LinearIsometryEquiv.refl ℝ (Model 4)) rfl
        (fun _ _ _ _ => rfl) (hp y (hW hy)).2.2.1 hy
    exact ⟨(hd x hc).1.congr_of_eventuallyEq heq,(hd x hc).2.congr_of_eventuallyEq heq⟩
  · intro R hR ha x hx hRx
    exact (hsame x (R x) x hx hRx R hR ha (hp _ hx).2.2.1 (hp _ hRx).2.2.1).symm

variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}

def pulledCoefficient (ν : ℕ) (C : ASDGeometry.AdaptedNormalChart G) (α : Coefficient G)
    (y : Model 4) : Model 4 →L[ℝ] ℂ := by
  classical
  let D := ASDAdjoint.OffAxisSource (G := G) ν C
  exact if hy : y ∈ D then
    (α (ASDAdjoint.coverPoint ν C ⟨y,hy⟩)).comp (ASDAdjoint.coverTangent ν C ⟨y,hy⟩)
    else 0

private theorem pulledCoefficient_apply (ν : ℕ) (C : ASDGeometry.AdaptedNormalChart G)
    (α : Coefficient G) (z : ASDAdjoint.OffAxisSource (G := G) ν C) (v : Model 4) :
    pulledCoefficient ν C α z.val v =
      α (ASDAdjoint.coverPoint ν C z) (ASDAdjoint.coverTangent ν C z v) := by
  simp only [pulledCoefficient, dite_eq_left z.property, ContinuousLinearMap.comp_apply]

private theorem pulled_local_potential (ν : ℕ) (hν : 0 < ν) (C : ASDGeometry.AdaptedNormalChart G)
    (α : Coefficient G) (W : Set (Model 4)) (hW : IsOpen W) :
    let D := ASDAdjoint.OffAxisSource (G := G) ν C
    let φ := ASDAdjoint.coverPoint ν C
    let a := pulledCoefficient ν C α
    (∀ z : D, z.val ∈ W → exactNear α (φ z)) →
    ∀ z : D, z.val ∈ W → LocalPotential a z.val := by
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro D φ a hLoc z hx
  let x := z.val
  obtain ⟨V, f, hV, hzV, hf⟩ := hLoc z hx
  obtain ⟨e, L, hL, hzL, hLD, hLW, _, he, heSm, _, _, _⟩ :=
    actual_axis_ball_branch G (Nat.ne_of_gt hν) C W hW z hx
  have hxV : e z.val ∈ V := by
    rw [he z hzL]
    exact hzV
  have hSmooth : ContDiffAt ℝ ∞ (f ∘ e) x :=
    ((hf (e x) hxV).1.comp x heSm).contDiffAt
  have hEV : ∀ᶠ y in 𝓝 x, e y ∈ V :=
    heSm.continuousAt.eventually_mem (hV.mem_nhds hxV)
  have hGerm : fderiv ℝ (f ∘ e) =ᶠ[𝓝 x] a := by
    filter_upwards [hL.mem_nhds hzL, hEV] with y hy hyV
    let t : D := ⟨y, hLD hy⟩
    obtain ⟨g, J, hJ, htJ, _, _, _, hg, hgSm, _, hgTan, _⟩ :=
      actual_axis_ball_branch G (Nat.ne_of_gt hν) C W hW t (hLW hy)
    have hSame : (f ∘ e) =ᶠ[𝓝 y] (f ∘ g) := by
      filter_upwards [hL.mem_nhds hy, hJ.mem_nhds htJ] with b hb hbJ
      let p : D := ⟨b, hLD hb⟩
      exact congrArg f ((he p hb).trans (hg p hbJ).symm)
    have htV : φ t ∈ V := by
      have hePoint : e t.val = φ t := he t hy
      rw [← hePoint]
      exact hyV
    have hPoint : g t.val = φ t := hg t htJ
    have hDiff : MDifferentiableAt (𝓡 4) 𝓘(ℝ,ℂ) f (g t.val) := by
      rw [hPoint]
      exact (hf (φ t) htV).1.mdifferentiableAt (by simp)
    rw [hSame.fderiv_eq]
    apply ContinuousLinearMap.ext
    intro u
    have hc := mfderiv_comp_apply t.val hDiff (hgSm.mdifferentiableAt (by simp))
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) t.val).symm u)
    rw [mfderiv_eq_fderiv, hgTan u, hPoint, (hf (φ t) htV).2] at hc
    exact hc.trans (pulledCoefficient_apply ν C α t u).symm
  exact ⟨f ∘ e,hSmooth,hGerm⟩

private theorem pulled_rotation {ν : ℕ} {omega : ℝ} {E : FramedSU2Bundle.{u} d G}
    (C : ASDAdjoint.OrbifoldChart E ν omega) (α : Coefficient G)
    (k : ℤ) (R : Model 4 ≃ₗᵢ[ℝ] Model 4)
    (hR : ∀ y : Model 4, R y = ASDAdjoint.deckCoordinates ν k y) :
    let D := ASDAdjoint.OffAxisSource (G := G) ν C.chart
    let a := pulledCoefficient ν C.chart α
    ∀ z : D, ∀ v, a (R z.val) (R v) = a z.val v := by
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro D a z v
  obtain ⟨y,hp,hy,ht⟩ := actual_deck_coordinate_tangent E C k z
  let T := R.toContinuousLinearEquiv.toContinuousLinearMap
  have h₀ : ASDAdjoint.deckCoordinates ν k = T := funext fun u => (hR u).symm
  have hv := ht v
  rw [h₀,T.hasFDerivAt.fderiv] at hv
  have hRz : R z.val = y.val := (hR _).trans hy.symm
  rw [hRz]
  unfold a
  rw [pulledCoefficient_apply,pulledCoefficient_apply]
  let read : ASDGeometry.Complement G → Model 4 → ℂ := fun q w => α q w
  change read (ASDAdjoint.coverPoint ν C.chart y) (ASDAdjoint.coverTangent ν C.chart y (R v)) =
    read (ASDAdjoint.coverPoint ν C.chart z) (ASDAdjoint.coverTangent ν C.chart z v)
  rw [hp]
  exact congrArg (read _) hv

private theorem rotate_in_ball {ν : ℕ} {omega : ℝ} {E : FramedSU2Bundle.{u} d G}
    (C : ASDAdjoint.OrbifoldChart E ν omega) (o : Model 4) (r : ℝ)
    (k : ℤ) (R : Model 4 ≃ₗᵢ[ℝ] Model 4)
    (hR : ∀ y : Model 4, R y = ASDAdjoint.deckCoordinates ν k y) (hfix : R o = o)
    (z : ASDAdjoint.OffAxisSource (G := G) ν C.chart) (hz : z.val ∈ Metric.ball o r) :
    ∃ w : ASDAdjoint.OffAxisSource (G := G) ν C.chart,
      R z.val = w.val ∧ w.val ∈ Metric.ball o r := by
  obtain ⟨w,_,hw,_⟩ := actual_deck_coordinate_tangent E C k z
  have he : R z.val = w.val := (hR _).trans hw.symm
  refine ⟨w,he,?_⟩
  rw [← he, Metric.mem_ball, ← hfix, R.isometry.dist_eq]
  exact hz

theorem the_same_punctured_ball_has_a_deck_invariant_primitive :
    ∀ {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
      {ν : ℕ} {omega : ℝ} {E : FramedSU2Bundle.{u} disk G}
      (C : ASDAdjoint.OrbifoldChart E ν omega), 0 < ν →
    ∀ (α : Coefficient G) (o : Model 4), ASDGeometry.normalProjection o = 0 →
    ∀ r : ℝ, 0 < r →
    let B := Metric.ball o r
    let D := ASDAdjoint.OffAxisSource (G := G) ν C.chart
    B ⊆ ASDGeometry.uniformizingSource G ν C.chart →
    ∀ R : ℤ → Model 4 ≃ₗᵢ[ℝ] Model 4,
    (∀ k y, R k y = ASDAdjoint.deckCoordinates ν k y) → (∀ k, R k o = o) →
    ∀ W : Set (Model 4), IsOpen W → B ⊆ W →
    (∀ z : D, z.val ∈ W → exactNear α (ASDAdjoint.coverPoint ν C.chart z)) →
    let a : Model 4 → Model 4 →L[ℝ] ℂ := by
      classical
      exact fun y => if hy : y ∈ D then
        (α (ASDAdjoint.coverPoint ν C.chart ⟨y,hy⟩)).comp
          (ASDAdjoint.coverTangent ν C.chart ⟨y,hy⟩)
        else 0
    ∀ M : ℝ, 0 ≤ M → (∀ z : D, z.val ∈ W → ‖a z.val‖ ≤ M) →
    ∃ f : Model 4 → ℂ,
      (∀ z : D, z.val ∈ B → ContDiffAt ℝ ∞ f z.val ∧ HasFDerivAt f (a z.val) z.val) ∧
      ∀ k : ℤ, ∀ z : D, z.val ∈ B → f (R k z.val) = f z.val := by
  intro K disk G ν omega E C hν α o hAxis r hr B D hBU R hR hfix W hW hBW hl a M hm hb
  let U := ASDGeometry.uniformizingSource G ν C.chart
  let U₀ := {x | x ∈ B ∧ ASDGeometry.normalProjection x ≠ 0}
  have hOff : D = U ∩ {y | ASDGeometry.normalProjection y ≠ 0} :=
    original_off_axis_source_eq ν C.chart
  have hUD (x : Model 4) (hx : x ∈ U₀) : x ∈ D := by
    rw [hOff]
    exact ⟨hBU hx.1,hx.2⟩
  have hDU (z : D) (hz : z.val ∈ B) : z.val ∈ U₀ :=
    ⟨hz,(show z.val ∈ U ∩ {y | ASDGeometry.normalProjection y ≠ 0} by
      rw [← hOff]; exact z.property).2⟩
  obtain ⟨f,hf,hdeck⟩ :=
    off_axis_potential_with_deck o r hr ASDGeometry.normalProjection hAxis a M hm
      (fun x hx => pulled_local_potential ν hν C.chart α W hW hl ⟨x,hUD x hx⟩ (hBW hx.1))
      (fun x hx => hb ⟨x,hUD x hx⟩ (hBW hx.1))
  refine ⟨f,fun z hz => hf _ (hDU z hz),?_⟩
  intro k z hz
  obtain ⟨w,he,hw⟩ := rotate_in_ball C o r k (R k) (hR k) (hfix k) z hz
  apply hdeck (R k) (hfix k)
    (fun y hy _ v => pulled_rotation C α k (R k) (hR k) ⟨y,hUD y hy⟩ v)
    z.val (hDU z hz)
  rw [he]
  exact hDU w hw

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
      {ν : ℕ} {omega : ℝ} {E : FramedSU2Bundle.{u} disk G}
      (C : ASDAdjoint.OrbifoldChart E ν omega), 0 < ν →
    ∀ (α : Coefficient G) (o : Model 4), ASDGeometry.normalProjection o = 0 →
    ∀ r : ℝ, 0 < r →
    let B := Metric.ball o r
    let D := ASDAdjoint.OffAxisSource (G := G) ν C.chart
    B ⊆ ASDGeometry.uniformizingSource G ν C.chart →
    ∀ R : ℤ → Model 4 ≃ₗᵢ[ℝ] Model 4,
    (∀ k y, R k y = ASDAdjoint.deckCoordinates ν k y) → (∀ k, R k o = o) →
    ∀ W : Set (Model 4), IsOpen W → B ⊆ W →
    (∀ z : D, z.val ∈ W → exactNear α (ASDAdjoint.coverPoint ν C.chart z)) →
    let a : Model 4 → Model 4 →L[ℝ] ℂ := by
      classical
      exact fun y => if hy : y ∈ D then
        (α (ASDAdjoint.coverPoint ν C.chart ⟨y,hy⟩)).comp
          (ASDAdjoint.coverTangent ν C.chart ⟨y,hy⟩)
        else 0
    ∀ M : ℝ, 0 ≤ M → (∀ z : D, z.val ∈ W → ‖a z.val‖ ≤ M) →
    ∃ f : Model 4 → ℂ,
      (∀ z : D, z.val ∈ B → ContDiffAt ℝ ∞ f z.val ∧ HasFDerivAt f (a z.val) z.val) ∧
      ∀ k : ℤ, ∀ z : D, z.val ∈ B → f (R k z.val) = f z.val := the_same_punctured_ball_has_a_deck_invariant_primitive.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheSamePuncturedBallHasADeckInvariantPrimitive
