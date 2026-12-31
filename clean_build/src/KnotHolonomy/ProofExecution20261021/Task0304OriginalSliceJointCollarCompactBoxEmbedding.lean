import KnotHolonomy.ProofExecution20261021.Task0304OriginalSliceJointCollarUniformInjective
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.MetricSpace.Pseudo.Constructions
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Tactic.Linarith

noncomputable section
open scoped Manifold ContDiff Topology

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 20000

universe u
namespace KnotHolonomy.ProofExecution20261021.Task0304OriginalSliceJointCollarCompactBoxEmbedding

open Set Manifold IsManifold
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
open Task0304OriginalSliceJointCollarUniformInjective

private theorem compact_seam_closed_ball_embedding
    {X Y Z : Type*} [TopologicalSpace X] [CompactSpace X]
    [PseudoMetricSpace Y] [ProperSpace Y]
    [TopologicalSpace Z] [T2Space Z]
    (J : X × Y → Z) (hJ : Continuous J) (y0 : Y)
    (U : Set (X × Y)) (hU : IsOpen U)
    (hseam : ∀ x : X, (x, y0) ∈ U) (hinj : Set.InjOn J U)
    (η : ℝ) (hη : 0 < η) :
  ∃ δ : ℝ, 0 < δ ∧ δ < η ∧
    let T : Set (X × Y) := Set.univ ×ˢ Metric.closedBall y0 δ
    IsCompact T ∧ T ⊆ U ∧
      Topology.IsEmbedding (fun a : T => J a.val) := by
  classical
  have hprod : (Set.univ : Set X) ×ˢ ({y0} : Set Y) ⊆ U := by
    rintro ⟨x, y⟩ ⟨_, hy⟩
    have hy0 : y = y0 := Set.mem_singleton_iff.mp hy
    subst y
    exact hseam x
  obtain ⟨A, V, _hA, hV, hXA, hYV, hAV⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton hU hprod
  have hyV : y0 ∈ V := hYV (Set.mem_singleton_iff.mpr rfl)
  obtain ⟨ρ, hρ, hρV⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds hyV)
  let δ : ℝ := min ρ η / 2
  have hminpos : 0 < min ρ η := lt_min hρ hη
  have hδpos : 0 < δ := by
    dsimp only [δ]
    linarith
  have hδρ : δ < ρ := by
    have hmin : min ρ η ≤ ρ := min_le_left ρ η
    dsimp only [δ]
    linarith
  have hδη : δ < η := by
    have hmin : min ρ η ≤ η := min_le_right ρ η
    dsimp only [δ]
    linarith
  let T : Set (X × Y) := Set.univ ×ˢ Metric.closedBall y0 δ
  have hT : IsCompact T := isCompact_univ.prod (isCompact_closedBall y0 δ)
  have hTU : T ⊆ U := by
    rintro ⟨x, y⟩ ⟨_, hy⟩
    exact hAV ⟨hXA (Set.mem_univ x), hρV (Metric.closedBall_subset_ball hδρ hy)⟩
  let _ : CompactSpace T := isCompact_iff_compactSpace.mp hT
  have hcontinuous : Continuous (fun a : T => J a.val) :=
    hJ.comp continuous_subtype_val
  have hinjective : Function.Injective (fun a : T => J a.val) := by
    intro a b hab
    exact Subtype.ext (hinj (hTU a.property) (hTU b.property) hab)
  exact ⟨δ, hδpos, hδη, hT, hTU,
    (hcontinuous.isClosedEmbedding hinjective).isEmbedding⟩

private theorem native_tail_dist
    (epsF epsS : ℝ) (hF : 0 ≤ epsF) (hS : 0 ≤ epsS)
    (u : ℝ) (tF : ↥(Set.Icc (0 : ℝ) epsF))
    (tS : ↥(Set.Icc (0 : ℝ) epsS)) :
    dist (u, (tF, tS))
      (0, ((⟨0, le_rfl, hF⟩ : ↥(Set.Icc (0 : ℝ) epsF)),
           (⟨0, le_rfl, hS⟩ : ↥(Set.Icc (0 : ℝ) epsS)))) =
      max |u| (max tF.val tS.val) := by
  simp only [Prod.dist_eq, Subtype.dist_eq, Real.dist_eq, sub_zero,
    abs_of_nonneg tF.property.1, abs_of_nonneg tS.property.1]

private theorem native_box_eq_product_closedBall
    {X : Type*} (epsF epsS : ℝ) (hF : 0 ≤ epsF) (hS : 0 ≤ epsS)
    (δ : ℝ) :
    {a : X × (ℝ × (↥(Set.Icc (0 : ℝ) epsF) × ↥(Set.Icc (0 : ℝ) epsS))) |
      |a.2.1| ≤ δ ∧ a.2.2.1.val ≤ δ ∧ a.2.2.2.val ≤ δ} =
    Set.univ ×ˢ Metric.closedBall
      (0, ((⟨0, le_rfl, hF⟩ : ↥(Set.Icc (0 : ℝ) epsF)),
           (⟨0, le_rfl, hS⟩ : ↥(Set.Icc (0 : ℝ) epsS)))) δ := by
  ext a
  rcases a with ⟨_z, u, tF, tS⟩
  simp only [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_univ, true_and,
    Metric.mem_closedBall, native_tail_dist epsF epsS hF hS, max_le_iff]

theorem original_slice_joint_collar_compact_box_embedding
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
          ∃ U : Set (Circle × (ℝ × (IF × IS))),
            IsOpen U ∧ (∀ z : Circle, (z, (0, (zeroF, zeroS))) ∈ U) ∧ Set.InjOn J U ∧
            ∃ δ : ℝ, 0 < δ ∧ δ < epsF ∧ δ < epsS ∧
              let Tδ : Set (Circle × (ℝ × (IF × IS))) :=
                {a | |a.2.1| ≤ δ ∧ a.2.2.1.val ≤ δ ∧ a.2.2.2.val ≤ δ}
              IsCompact Tδ ∧ Tδ ⊆ U ∧
                Topology.IsEmbedding (fun a : Tδ => J a.val)
    : Prop) := by
  classical
  intro SF FF fF bcF fS bcS
  obtain ⟨Kprime, v, e, halign, B, hB, hBsmooth, hrest⟩ :=
    original_slice_joint_collar_uniform_injective m hm h2 w
  refine ⟨Kprime, v, e, halign, B, hB, hBsmooth, ?_⟩
  intro epsF epsS
  have hF : 0 < epsF := (collarWidth_spec fF bcF).1
  have hS : 0 < epsS := (collarWidth_spec fS bcS).1
  let _ : Fact (0 < epsF) := ⟨hF⟩
  let _ : Fact (0 < epsS) := ⟨hS⟩
  intro IF IS zeroF zeroS qF qS CF CS q N AF AS J
  obtain ⟨hJ, hfaceF, hfaceS, hseam, hend, U, hU, hseamU, hinj⟩ := hrest
  refine ⟨hJ, hfaceF, hfaceS, hseam, hend, U, hU, hseamU, hinj, ?_⟩
  let _ : ProperSpace IF :=
    ProperSpace.of_isClosed (s := Set.Icc (0 : ℝ) epsF) isClosed_Icc
  let _ : ProperSpace IS :=
    ProperSpace.of_isClosed (s := Set.Icc (0 : ℝ) epsS) isClosed_Icc
  obtain ⟨δ, hδpos, hδwidth, hcompact, hsubset, hembedding⟩ :=
    compact_seam_closed_ball_embedding J hJ.continuous (0, (zeroF, zeroS))
      U hU hseamU hinj (min epsF epsS) (lt_min hF hS)
  refine ⟨δ, hδpos, hδwidth.trans_le (min_le_left epsF epsS),
    hδwidth.trans_le (min_le_right epsF epsS), ?_⟩
  have hbox :
      ({a : Circle × (ℝ × (IF × IS)) |
        |a.2.1| ≤ δ ∧ a.2.2.1.val ≤ δ ∧ a.2.2.2.val ≤ δ} :
        Set (Circle × (ℝ × (IF × IS)))) =
      Set.univ ×ˢ Metric.closedBall (0, (zeroF, zeroS)) δ := by
    simpa only [IF, IS, zeroF, zeroS] using
      (native_box_eq_product_closedBall (X := Circle) epsF epsS hF.le hS.le δ)
  rw [hbox]
  exact ⟨hcompact, hsubset, hembedding⟩

end KnotHolonomy.ProofExecution20261021.Task0304OriginalSliceJointCollarCompactBoxEmbedding
