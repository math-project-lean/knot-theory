import KnotHolonomy.ProofExecution20261021.Task0304OriginalSliceJointCollarSeamDifferential
import KnotHolonomy.ProofExecution20261021.Task0304ConvexC1LocalInjectivity
import Mathlib.Analysis.Normed.Operator.Banach

noncomputable section
open scoped Manifold ContDiff Topology

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 20000

universe u
namespace KnotHolonomy.ProofExecution20261021.Task0304OriginalSliceJointCollarLocalInjective

open Set Filter Metric Manifold IsManifold
open KnotHolonomy.Geometry
open SurfaceGenus SurfaceLocalGeometry SurfaceRelativeMorse
open SurfaceBoundaryAtlas SurfaceOuterCollarField SurfaceOuterCollar
open SurfaceNativeDiskRecognition
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Handoff20261011.ClassicalGenusComparison
open KnotHolonomy.Handoff20261011.TargetConvention
open KnotHolonomy.Family.DoubleTwistSeifertPositiveBandSurface
open KnotHolonomy.Dots.SharedGeometry
open Task0304PhysicalCompactSeifertBundle
open Task0304OriginalSliceJointCollarSeamDifferential
open Task0304ConvexC1LocalInjectivity

private theorem model_range_ball_interior
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) (a : E) (ha : a ∈ range I)
    (r : ℝ) (hr : 0 < r) :
    (interior (range I ∩ Metric.ball a r)).Nonempty := by
  obtain ⟨b, hb, hab⟩ :=
    (Metric.mem_closure_iff.mp (I.range_subset_closure_interior ha)) r hr
  refine ⟨b, ?_⟩
  rw [interior_inter, isOpen_ball.interior_eq]
  exact ⟨hb, Metric.mem_ball.mpr (by simpa only [dist_comm] using hab)⟩

private theorem native_local_injective
    {E V : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M]
    (F : M → V) (hF : ContMDiff I 𝓘(ℝ, V) ∞ F)
    (p : M) (hbij : Function.Bijective (mvfderiv I F p)) :
    ∃ U : Set M, IsOpen U ∧ p ∈ U ∧ Set.InjOn F U := by
  classical
  let e := extChartAt I p
  let a := e p
  let g : E → V := F ∘ e.symm
  have hMaps : MapsTo F e.source
      (extChartAt 𝓘(ℝ, V) (F p)).source := by
    intro x _
    rw [extChartAt_model_space_eq_id]
    exact mem_univ _
  have hChart : ContDiffOn ℝ ∞ g e.target := by
    have hh :=
      (contMDiffOn_iff_of_subset_source'
        (I := I) (I' := 𝓘(ℝ, V)) (n := ∞)
        (f := F) (x := p) (y := F p) (s := e.source)
        (show e.source ⊆ (extChartAt I p).source from Subset.rfl)
        hMaps).mp hF.contMDiffOn
    rw [extChartAt_model_space_eq_id] at hh
    change ContDiffOn ℝ ∞ g (e '' e.source) at hh
    rw [e.image_source_eq_target] at hh
    exact hh
  have haR : a ∈ range I := ⟨chartAt H p p, rfl⟩
  have hV : e.target ∈ 𝓝[range I] a :=
    extChartAt_target_mem_nhdsWithin (I := I) p
  obtain ⟨ρ, hρ, hρsub⟩ := Metric.mem_nhdsWithin_iff.mp hV
  let s : Set E := range I ∩ Metric.ball a ρ
  have hs : Convex ℝ s := I.convex_range.inter (convex_ball a ρ)
  have hInt : (interior s).Nonempty :=
    model_range_ball_interior I a haR ρ hρ
  have ha : a ∈ s := ⟨haR, Metric.mem_ball_self hρ⟩
  have hg1 : ContDiffOn ℝ 1 g s :=
    (hChart.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).mono
      (fun x hx => hρsub ⟨hx.2, hx.1⟩)
  let d : E →L[ℝ] V := fderivWithin ℝ g (range I) a
  let Cs : TangentSpace I p ≃L[ℝ] E := tangentSpaceCastModel I p
  have hM : MDifferentiableAt I 𝓘(ℝ, V) F p :=
    hF.mdifferentiableAt (by simp)
  have hw : writtenInExtChartAt I 𝓘(ℝ, V) p F = g := by
    unfold writtenInExtChartAt
    rw [extChartAt_model_space_eq_id]
    rfl
  have hDer : mfderiv I 𝓘(ℝ, V) F p =
      ((tangentSpaceCastModel 𝓘(ℝ, V) (F p)).symm :
        V →L[ℝ] TangentSpace 𝓘(ℝ, V) (F p)) ∘L
      d ∘L (Cs : TangentSpace I p →L[ℝ] E) := by
    rw [mfderiv, ite_eq_left hM, hw]
  have hB : mvfderiv I F p =
      d.comp (Cs : TangentSpace I p →L[ℝ] E) := by
    ext X
    change tangentSpaceCastModel 𝓘(ℝ, V) (F p)
        (mfderiv I 𝓘(ℝ, V) F p X) = d (Cs X)
    rw [hDer]
    change (tangentSpaceCastModel 𝓘(ℝ, V) (F p))
      ((tangentSpaceCastModel 𝓘(ℝ, V) (F p)).symm (d (Cs X))) = d (Cs X)
    exact (tangentSpaceCastModel 𝓘(ℝ, V) (F p)).apply_symm_apply (d (Cs X))
  have hdEq : d =
      (mvfderiv I F p).comp (Cs.symm : E →L[ℝ] TangentSpace I p) := by
    ext x
    rw [hB]
    change d x = d (Cs (Cs.symm x))
    exact (congrArg d (Cs.apply_symm_apply x)).symm
  have hdBij : Function.Bijective d := by
    rw [hdEq]
    exact hbij.comp Cs.symm.bijective
  let A : E ≃L[ℝ] V := ContinuousLinearEquiv.ofBijective d
    (LinearMap.ker_eq_bot.mpr hdBij.1)
    (LinearMap.range_eq_top.mpr hdBij.2)
  have hAd : (A : E →L[ℝ] V) = d :=
    ContinuousLinearEquiv.coe_ofBijective d _ _
  have hds : fderivWithin ℝ g s a = d :=
    fderivWithin_inter (Metric.ball_mem_nhds a hρ)
  have hAs : HasFDerivWithinAt g (A : E →L[ℝ] V) s a := by
    have hh := (hg1.differentiableOn_one a ha).hasFDerivWithinAt
    rw [hds, ← hAd] at hh
    exact hh
  obtain ⟨r, hr, hinj⟩ :=
    convex_contDiffOn_local_injOn s a hs hInt ha g hg1 A hAs
  let U : Set M := e.source ∩
    e ⁻¹' (Metric.ball a ρ ∩ Metric.ball a r)
  have hU : IsOpen U :=
    OpenPartialHomeomorph.isOpen_extend_preimage'
      (I := I) (f := chartAt H p) (isOpen_ball.inter isOpen_ball)
  refine ⟨U, hU, ?_, ?_⟩
  · exact ⟨mem_extChartAt_source p,
      Metric.mem_ball_self hρ, Metric.mem_ball_self hr⟩
  · intro x hx y hy hxy
    have hxR : e x ∈ range I := ⟨chartAt H p x, rfl⟩
    have hyR : e y ∈ range I := ⟨chartAt H p y, rfl⟩
    have hxS : e x ∈ s ∩ Metric.ball a r :=
      ⟨⟨hxR, hx.2.1⟩, hx.2.2⟩
    have hyS : e y ∈ s ∩ Metric.ball a r :=
      ⟨⟨hyR, hy.2.1⟩, hy.2.2⟩
    have hfx : g (e x) = F x := by
      change F (e.symm (e x)) = F x
      rw [e.left_inv hx.1]
    have hfy : g (e y) = F y := by
      change F (e.symm (e y)) = F y
      rw [e.left_inv hy.1]
    have hmodel : e x = e y :=
      hinj hxS hyS (hfx.trans (hxy.trans hfy.symm))
    calc
      x = e.symm (e x) := (e.left_inv hx.1).symm
      _ = e.symm (e y) := congrArg e.symm hmodel
      _ = y := e.left_inv hy.1

theorem original_slice_joint_collar_local_injective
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
          (OrientedSphereChart.embedding (finalBoundary m hm z) : E4)) ∧
        ∃ B : Circle → Module.Basis (Fin 4) ℝ E4,
          (∀ z : Circle,
            let pF := SF.boundary.map z
            let pS := w.surface.boundary.map (e z)
            let WF := normalizedInwardField fF bcF pF
            let WS := normalizedInwardField fS bcS pS
            let N := fderiv ℝ OrientedSphereChart.ambientMap (finalBoundary m hm z)
              (positiveUnitNormal m hm (positiveBoundaryCircle m hm z))
            let T := deriv (fun r : ℝ =>
              OrientedSphereChart.ambientMap (finalBoundary m hm (z * Circle.exp r))) 0
            let AF := mvfderiv boundaryModel
              (fun p : SF.core.carrier => (FF.embedding p : E4)) pF WF
            let AS := mvfderiv boundaryModel
              (fun p : w.surface.core.carrier => v.embedding p) pS WS
            (B z : Fin 4 → E4) = ![N, T, AF, AS]) ∧
          (∀ i : Fin 4,
            ContMDiff (𝓡 1) 𝓘(ℝ, E4) ∞ (fun z : Circle => B z i)) ∧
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
          let CF : Circle → ℝ → E4 := fun z t =>
            (FF.embedding (curve fF bcF (qF z, t)) : E4)
          let CS : Circle → ℝ → E4 := fun z t =>
            v.embedding (curve fS bcS (qS z, t))
          let q : Circle → E4 := fun z =>
            OrientedSphereChart.ambientMap (finalBoundary m hm z)
          let N : Circle → E4 := fun z =>
            fderiv ℝ OrientedSphereChart.ambientMap (finalBoundary m hm z)
              (positiveUnitNormal m hm (positiveBoundaryCircle m hm z))
          let AF : Circle → E4 := fun z =>
            let pF := SF.boundary.map z
            mvfderiv boundaryModel (fun p : SF.core.carrier => (FF.embedding p : E4))
              pF (normalizedInwardField fF bcF pF)
          let AS : Circle → E4 := fun z =>
            let pS := w.surface.boundary.map (e z)
            mvfderiv boundaryModel (fun p : w.surface.core.carrier => v.embedding p)
              pS (normalizedInwardField fS bcS pS)
          let J : Circle × (ℝ × (IF × IS)) → E4 := fun a =>
            CF a.1 a.2.2.1.val + CS a.1 a.2.2.2.val - q a.1 + a.2.1 • N a.1
          ContMDiff ((𝓡 1).prod ((𝓘(ℝ)).prod ((𝓡∂ 1).prod (𝓡∂ 1))))
            𝓘(ℝ, E4) ∞ J ∧
          (∀ z : Circle, ∀ tF : IF, J (z, (0, (tF, zeroS))) = CF z tF.val) ∧
          (∀ z : Circle, ∀ tS : IS, J (z, (0, (zeroF, tS))) = CS z tS.val) ∧
          (∀ z : Circle, J (z, (0, (zeroF, zeroS))) = q z) ∧
          (∀ z : Circle,
            HasDerivWithinAt (CF z) (AF z) (Set.Icc 0 epsF) 0 ∧
            HasDerivWithinAt (CS z) (AS z) (Set.Icc 0 epsS) 0) ∧
          ∀ z : Circle,
            ∃ U : Set (Circle × (ℝ × (IF × IS))),
              IsOpen U ∧ (z, (0, (zeroF, zeroS))) ∈ U ∧ Set.InjOn J U
    : Prop) := by
  classical
  intro SF FF fF bcF fS bcS
  obtain ⟨Kprime, v, e, hboundary, B, hcols, hB, hparent⟩ :=
    original_slice_joint_collar_seam_differential m hm h2 w
  refine ⟨Kprime, v, e, hboundary, B, hcols, hB, ?_⟩
  intro epsF epsS IF IS zeroF zeroS qF qS CF CS q N AF AS J
  let _ : Fact (0 < epsF) := ⟨(collarWidth_spec fF bcF).1⟩
  let _ : Fact (0 < epsS) := ⟨(collarWidth_spec fS bcS).1⟩
  let JD := (𝓡 1).prod ((𝓘(ℝ)).prod ((𝓡∂ 1).prod (𝓡∂ 1)))
  have hpackage :
      ContMDiff JD 𝓘(ℝ, E4) ∞ J ∧
      (∀ z : Circle, ∀ tF : IF, J (z, (0, (tF, zeroS))) = CF z tF.val) ∧
      (∀ z : Circle, ∀ tS : IS, J (z, (0, (zeroF, tS))) = CS z tS.val) ∧
      (∀ z : Circle, J (z, (0, (zeroF, zeroS))) = q z) ∧
      (∀ z : Circle,
        HasDerivWithinAt (CF z) (AF z) (Icc 0 epsF) 0 ∧
        HasDerivWithinAt (CS z) (AS z) (Icc 0 epsS) 0) ∧
      (∀ z : Circle,
        Function.Bijective (mvfderiv JD J (z, (0, (zeroF, zeroS))))) := by
    refine ⟨hparent.1, hparent.2.1, hparent.2.2.1,
      hparent.2.2.2.1, hparent.2.2.2.2.1, ?_⟩
    intro z
    exact (hparent.2.2.2.2.2 z).2.2.2
  obtain ⟨hJ, hfaceF, hfaceS, hseam, hend, hNativeBij⟩ := hpackage
  refine ⟨hJ, hfaceF, hfaceS, hseam, hend, ?_⟩
  intro z
  exact native_local_injective JD J hJ (z, (0, (zeroF, zeroS))) (hNativeBij z)

end KnotHolonomy.ProofExecution20261021.Task0304OriginalSliceJointCollarLocalInjective
