import KnotHolonomy.ProofExecution20261113.OriginalASDNativeGaugeActsOnOriginalConnections
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalHodgePreservesItsNativeSmoothTwoForms
import KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature
import KnotHolonomy.ProofExecution20261113.OriginalASDOrbifoldOverlapCarriesItsActualFullEndTransition
import KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle Module
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold BigOperators Bundle ENNReal NNReal InnerProductSpace
open KnotHolonomy.ProofExecution20261113
open OriginalUnitBallDilationPreservesItsActualFormFiberNorms (E4 V)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (bracket matrixRead actualAd unitaryFrame the_original_adjoint_rows_read_the_same_unitary_matrix)
open OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions
set_option maxHeartbeats 23000000
set_option synthInstance.maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open ASDSectors (SU2Model)

namespace KnotHolonomy.ProofExecution20261113.OriginalOrbifoldTransitionsDifferentiateTheSameActualNativeReference

universe u

open private actual_off_axis_source_iff from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalHodgePreservesItsNativeSmoothTwoForms
open private global_adjoint_smooth_section_with_value original_cover_local_adjoint_lift_is_smooth from
  KnotHolonomy.ProofExecution20261113.OriginalASDNativeGaugeActsOnOriginalConnections

section
variable {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
  {G : Completion.Geometry disk} {E : ASDSectors.FramedSU2Bundle.{u} disk G}
  {C C' : ASDAdjoint.OrbifoldChart E ν omega}

/- The source and target use different uniformizing maps.  Keep both
   subtype witnesses so the fiber comparison is over the physical base. -/
private theorem change_off_axis_point
    (F : ASDAdjoint.OrbifoldTransition E C C')
    (z : ASDAdjoint.OffAxisSource (G := G) ν C.chart)
    (hz : z.val ∈ F.change.source) :
    ∃ w : ASDAdjoint.OffAxisSource (G := G) ν C'.chart,
      w.val = F.change z.val ∧
      ASDAdjoint.coverPoint ν C'.chart w = ASDAdjoint.coverPoint ν C.chart z := by
  have hb := F.base_agreement z.val hz
  have hw : F.change z.val ∈ ASDAdjoint.OffAxisSource (G := G) ν C'.chart := by
    refine ⟨F.target_subset (F.change.map_source hz), ?_⟩
    rw [hb]
    exact z.property.2
  exact ⟨⟨_, hw⟩, rfl, Subtype.ext hb⟩

private theorem change_off_axis_tangent
    (F : ASDAdjoint.OrbifoldTransition E C C')
    (z : ASDAdjoint.OffAxisSource (G := G) ν C.chart)
    (hz : z.val ∈ F.change.source) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∃ w : ASDAdjoint.OffAxisSource (G := G) ν C'.chart,
      w.val = F.change z.val ∧
      ASDAdjoint.coverPoint ν C'.chart w = ASDAdjoint.coverPoint ν C.chart z ∧
      ∀ v : Model 4, (ASDAdjoint.coverTangent ν C'.chart w
        (fderiv ℝ (fun y => F.change y) z.val v) : Model 4) =
        (ASDAdjoint.coverTangent ν C.chart z v : Model 4) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  let r := fun y => F.change y
  let f := ASDGeometry.uniformizingMap G ν C.chart
  let g := ASDGeometry.uniformizingMap G ν C'.chart
  let I := 𝓘(ℝ, Model 4)
  obtain ⟨w,hw,hp⟩ := change_off_axis_point F z hz
  refine ⟨w,hw,hp,?_⟩
  have hU := F.change.open_source.mem_nhds hz
  have hBase : g ∘ r =ᶠ[𝓝 z.val] f := by
    filter_upwards [hU] with x hx
    exact F.base_agreement x hx
  have hr : ContDiffAt ℝ ∞ r z.val := F.smooth.contDiffAt hU
  have hreg : r z.val ∈ ASDAdjoint.OffAxisSource (G := G) ν C'.chart := by
    change F.change z.val ∈ _
    rw [← hw]
    exact w.property
  have hFy := (ASDGeometry.uniformizingMap_contMDiffAt G ν C'.chart hreg.1
    ((actual_off_axis_source_iff C'.chart (r z.val)).mp hreg).2).mdifferentiableAt (by simp)
  intro v
  have hDer := mfderiv_comp_apply z.val hFy (hr.contMDiffAt.mdifferentiableAt (by simp)) v
  rw [hBase.mfderiv_eq] at hDer
  change ASDGeometry.uniformizingDerivative G ν C.chart z.val v =
    ASDGeometry.uniformizingDerivative G ν C'.chart (r z.val) (mfderiv I I r z.val v) at hDer
  rw [mfderiv_eq_fderiv] at hDer
  have hDer' : (ASDGeometry.uniformizingDerivative G ν C.chart z.val v : Model 4) =
      (ASDGeometry.uniformizingDerivative G ν C'.chart w.val (fderiv ℝ r z.val v) : Model 4) := by
    rw [hw]
    exact hDer
  have hInv (x x' : ASDGeometry.Complement G) (h : x = x') (u : Model 4) :
      (ASDGeometry.inclusionDerivativeInverse G x u : Model 4) =
        (ASDGeometry.inclusionDerivativeInverse G x' u : Model 4) := by
    cases h
    rfl
  change (ASDGeometry.inclusionDerivativeInverse G (ASDAdjoint.coverPoint ν C'.chart w)
      (ASDGeometry.uniformizingDerivative G ν C'.chart w.val (fderiv ℝ r z.val v)) : Model 4) =
    (ASDGeometry.inclusionDerivativeInverse G (ASDAdjoint.coverPoint ν C.chart z)
      (ASDGeometry.uniformizingDerivative G ν C.chart z.val v) : Model 4)
  rw [← hDer']
  exact hInv _ _ hp _

/- This comparison does not require regularity of the section.  In
   particular it applies after evaluating any one-form on a fixed vector. -/
private theorem inverse_reads_section
    (F : ASDAdjoint.OrbifoldTransition E C C')
    (z : ASDAdjoint.OffAxisSource (G := G) ν C.chart)
    (w : ASDAdjoint.OffAxisSource (G := G) ν C'.chart)
    (hz : z.val ∈ F.change.source) (hw : w.val = F.change z.val)
    (hp : ASDAdjoint.coverPoint ν C'.chart w = ASDAdjoint.coverPoint ν C.chart z)
    (σ : ASDAdjoint.Section E) :
    C.fiberIsometry z (σ (ASDAdjoint.coverPoint ν C.chart z)) =
      (F.linear z.val).symm (C'.fiberIsometry w (σ (ASDAdjoint.coverPoint ν C'.chart w))) := by
  have transport {p q : ASDGeometry.Complement G} (h : p = q) :
      σ p = h.symm ▸ σ q := by
    subst q
    rfl
  apply (F.linear z.val).injective
  rw [LinearIsometryEquiv.apply_symm_apply, transport hp]
  exact F.actual_transition z w hz hw hp _

private theorem inverse_lift_product_rule
    (F : ASDAdjoint.OrbifoldTransition E C C')
    (z : ASDAdjoint.OffAxisSource (G := G) ν C.chart)
    (w : ASDAdjoint.OffAxisSource (G := G) ν C'.chart)
    (hz : z.val ∈ F.change.source) (hw : w.val = F.change z.val)
    (σ : ASDAdjoint.Section E)
    (hσ : ContDiffOn ℝ ∞ (ASDAdjoint.localLift E C' σ)
      (ASDAdjoint.OffAxisSource (G := G) ν C'.chart))
    (v : Model 4) :
    let L := fun x => (F.linear x).symm.toContinuousLinearEquiv.toContinuousLinearMap
    let P := fderiv ℝ (fun y => F.change y) z.val
    fderiv ℝ (ASDAdjoint.localLift E C σ) z.val v =
      (F.linear z.val).symm (fderiv ℝ (ASDAdjoint.localLift E C' σ) w.val (P v)) +
        fderiv ℝ L z.val v (ASDAdjoint.localLift E C' σ w.val) := by
  intro L P
  let r := fun y => F.change y
  let s := ASDAdjoint.localLift E C σ
  let t := ASDAdjoint.localLift E C' σ
  have read (x : ASDAdjoint.OffAxisSource (G := G) ν C.chart) :
      s x.val = C.fiberIsometry x (σ (ASDAdjoint.coverPoint ν C.chart x)) :=
    dite_eq_left x.property
  have read' (y : ASDAdjoint.OffAxisSource (G := G) ν C'.chart) :
      t y.val = C'.fiberIsometry y (σ (ASDAdjoint.coverPoint ν C'.chart y)) :=
    dite_eq_left y.property
  have hU := F.change.open_source.mem_nhds hz
  have germ : s =ᶠ[𝓝 z.val] (fun x => L x ((t ∘ r) x)) := by
    filter_upwards [hU, C.offAxis_open.mem_nhds z.property] with x hs hx
    obtain ⟨y,hy,hp⟩ := change_off_axis_point F ⟨x,hx⟩ hs
    have he : r x = y.val := hy.symm
    change s x = (F.linear x).symm (t (r x))
    rw [he, read' y, show s x = _ from read ⟨x,hx⟩]
    exact inverse_reads_section F ⟨x,hx⟩ y hs hy hp σ
  have dL : DifferentiableAt ℝ L z.val :=
    (F.linear_inverse_smooth.contDiffAt hU).differentiableAt (by simp)
  have dr : DifferentiableAt ℝ r z.val :=
    (F.smooth.contDiffAt hU).differentiableAt (by simp)
  have he : r z.val = w.val := hw.symm
  have dt : DifferentiableAt ℝ t (r z.val) := by
    rw [he]
    exact (hσ.contDiffAt (C'.offAxis_open.mem_nhds w.property)).differentiableAt (by simp)
  have dc := dt.hasFDerivAt.comp z.val dr.hasFDerivAt
  have product := dL.hasFDerivAt.clm_apply dc
  have eq := (germ.fderiv_eq (𝕜 := ℝ)).trans product.fderiv
  have applied := congrArg (fun A : Model 4 →L[ℝ] V => A v) eq
  change fderiv ℝ s z.val v =
    L z.val (fderiv ℝ t (r z.val) (P v)) + fderiv ℝ L z.val v (t (r z.val)) at applied
  rw [he] at applied
  exact applied

end

private theorem inverse_frame_connection_derivative
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega)
    (C C' : ASDAdjoint.OrbifoldChart S.bundle ν omega)
    (F : ASDAdjoint.OrbifoldTransition S.bundle C C')
    (B B' : Model 4 → Model 4 →L[ℝ] V →L[ℝ] V)
    (hB : ASDAdjoint.CoverConnectionCondition S.bundle C S.adjoint S.reference.val.val
      S.nativeAdjoint B)
    (hB' : ASDAdjoint.CoverConnectionCondition S.bundle C' S.adjoint S.reference.val.val
      S.nativeAdjoint B')
    (z : ASDAdjoint.OffAxisSource (G := S.completion) ν C.chart)
    (w : ASDAdjoint.OffAxisSource (G := S.completion) ν C'.chart)
    (hz : z.val ∈ F.change.source) (hw : w.val = F.change z.val)
    (hp : ASDAdjoint.coverPoint ν C'.chart w = ASDAdjoint.coverPoint ν C.chart z)
    (ht : ∀ v : Model 4, (ASDAdjoint.coverTangent ν C'.chart w
      (fderiv ℝ (fun y => F.change y) z.val v) : Model 4) =
        (ASDAdjoint.coverTangent ν C.chart z v : Model 4))
    (v : Model 4) (a : V) :
    let τ := (F.linear z.val).symm
    let L := fun x => (F.linear x).symm.toContinuousLinearEquiv.toContinuousLinearMap
    let P := fderiv ℝ (fun y => F.change y) z.val
    fderiv ℝ L z.val v a = τ (B' w.val (P v) a) - B z.val v (τ a) := by
  intro τ L P
  let G := S.completion
  let := G.ambientCharts
  let := G.ambientManifold
  let := S.adjoint.fiberBundle
  let := S.adjoint.vectorBundle
  let := S.adjoint.smoothBundle
  let p := ASDAdjoint.coverPoint ν C.chart z
  let q := ASDAdjoint.coverPoint ν C'.chart w
  obtain ⟨σ,hσ,hval⟩ := global_adjoint_smooth_section_with_value S q
    ((C'.fiberIsometry w).symm a)
  have hread : C'.fiberIsometry w (σ q) = a := by
    rw [hval, LinearIsometryEquiv.apply_symm_apply]
  have hs : ASDAdjoint.localLift S.bundle C σ z.val = τ a := by
    have h : ASDAdjoint.localLift S.bundle C σ z.val = C.fiberIsometry z (σ p) :=
      dite_eq_left z.property
    exact h.trans ((inverse_reads_section F z w hz hw hp σ).trans (congrArg τ hread))
  have ht' : ASDAdjoint.localLift S.bundle C' σ w.val = a := by
    have h : ASDAdjoint.localLift S.bundle C' σ w.val = C'.fiberIsometry w (σ q) :=
      dite_eq_left w.property
    exact h.trans hread
  have smooth := original_cover_local_adjoint_lift_is_smooth S.bundle S.adjoint C' σ hσ
  have deriv := inverse_lift_product_rule F z w hz hw σ smooth v
  dsimp only at deriv
  rw [ht'] at deriv
  have dz := hB.2.2 σ hσ z v
  have dw := hB'.2.2 σ hσ w (P v)
  rw [fderivWithin_of_isOpen C.offAxis_open z.property, hs, deriv] at dz
  rw [fderivWithin_of_isOpen C'.offAxis_open w.property, ht'] at dw
  let D := S.nativeAdjoint.val
  let u : Model 4 := ASDAdjoint.coverTangent ν C.chart z v
  have native :
      C.fiberIsometry z (D σ p u) =
        τ (C'.fiberIsometry w (D σ q (ASDAdjoint.coverTangent ν C'.chart w (P v)))) := by
    calc
      _ = τ (C'.fiberIsometry w (D σ q u)) :=
        inverse_reads_section F z w hz hw hp (fun b => D σ b u)
      _ = _ := congrArg (fun x : Model 4 => τ (C'.fiberIsometry w (D σ q x))) (ht v).symm
  apply eq_sub_iff_add_eq.mpr
  apply add_left_cancel (a := τ (fderiv ℝ (ASDAdjoint.localLift S.bundle C' σ) w.val (P v)))
  rw [← add_assoc, ← map_add, dw]
  exact dz.trans native

theorem the_actual_inverse_orbifold_frame_intertwines_every_one_form_and_differentiates_by_the_two_native_connections :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ∀ (C C' : ASDAdjoint.OrbifoldChart S.bundle ν omega)
      (F : ASDAdjoint.OrbifoldTransition S.bundle C C')
      (B B' : Model 4 → Model 4 →L[ℝ] V →L[ℝ] V),
      let U := ASDAdjoint.OffAxisSource (G := G) ν C.chart
      let U' := ASDAdjoint.OffAxisSource (G := G) ν C'.chart
      let τ := fun x => (F.linear x).symm
      let L := fun x => (τ x).toContinuousLinearEquiv.toContinuousLinearMap
      let P := fun x => fderiv ℝ (fun y => F.change y) x
      ASDAdjoint.CoverConnectionCondition S.bundle C S.adjoint S.reference.val.val S.nativeAdjoint B →
      ASDAdjoint.CoverConnectionCondition S.bundle C' S.adjoint S.reference.val.val S.nativeAdjoint B' →
      ∀ (z : ↥U), z.val ∈ F.change.source → ∃ w : ↥U',
        w.val = F.change z.val ∧
        ASDAdjoint.coverPoint ν C'.chart w = ASDAdjoint.coverPoint ν C.chart z ∧
        (∀ v : Model 4, (ASDAdjoint.coverTangent ν C'.chart w (P z.val v) : Model 4) =
          (ASDAdjoint.coverTangent ν C.chart z v : Model 4)) ∧
        (∀ (a : ASDAdjoint.CovariantTensor S.bundle 1) (v : Model 4),
          C.fiberIsometry z (a (ASDAdjoint.coverPoint ν C.chart z)
            ![ASDAdjoint.coverTangent ν C.chart z v]) =
          τ z.val (C'.fiberIsometry w (a (ASDAdjoint.coverPoint ν C'.chart w)
            ![ASDAdjoint.coverTangent ν C'.chart w (P z.val v)]))) ∧
        ∀ (v : Model 4) (a : V), (fderiv ℝ L z.val v) a =
          τ z.val (B' w.val (P z.val v) a) - B z.val v (τ z.val a) := by
  intro K disk ν omega S G
  let := G.ambientCharts
  let := G.ambientManifold
  let := S.adjoint.fiberBundle
  let := S.adjoint.vectorBundle
  let := S.adjoint.smoothBundle
  intro C C' F B B' U U' τ L P hB hB' z hz
  obtain ⟨w,hw,hp,ht⟩ := change_off_axis_tangent F z hz
  refine ⟨w,hw,hp,ht,?_,?_⟩
  · intro a v
    let u : Model 4 := ASDAdjoint.coverTangent ν C.chart z v
    let q := ASDAdjoint.coverPoint ν C'.chart w
    calc
      _ = τ z.val (C'.fiberIsometry w (a q ![u])) :=
        inverse_reads_section F z w hz hw hp (fun b => a b ![u])
      _ = _ := congrArg (fun x : Model 4 => τ z.val (C'.fiberIsometry w (a q ![x]))) (ht v).symm
  · exact inverse_frame_connection_derivative S C C' F B B' hB hB' z w hz hw hp ht

end KnotHolonomy.ProofExecution20261113.OriginalOrbifoldTransitionsDifferentiateTheSameActualNativeReference
