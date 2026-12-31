import KnotHolonomy.ProofExecution20261021.Task0304OriginalSliceJointCollarCompactBoxEmbedding
import Mathlib.Topology.Constructions
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Algebra.Order.Group.Unbundled.Abs

noncomputable section
open scoped Manifold ContDiff Topology

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 20000

universe u
namespace KnotHolonomy.ProofExecution20261021.Task0304OriginalSliceJointCollarOpenBoxEmbedding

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
open Task0304OriginalSliceJointCollarCompactBoxEmbedding

private theorem isEmbedding_restrict_of_subset
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) {A T : Set X} (hAT : A ⊆ T)
    (hT : Topology.IsEmbedding (fun a : T => f a.val)) :
    Topology.IsEmbedding (fun a : A => f a.val) := by
  exact hT.comp (Topology.IsEmbedding.inclusion hAT)

theorem original_slice_joint_collar_open_box_embedding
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
                Topology.IsEmbedding (fun a : Tδ => J a.val) ∧
                let Aδ : Set (Circle × (ℝ × (IF × IS))) :=
                  {a | |a.2.1| < δ ∧ a.2.2.1.val < δ ∧ a.2.2.2.val < δ}
                IsOpen Aδ ∧
                  (∀ z : Circle, (z, (0, (zeroF, zeroS))) ∈ Aδ) ∧
                  Aδ ⊆ Tδ ∧ Topology.IsEmbedding (fun a : Aδ => J a.val)
    : Prop) := by
  classical
  intro SF FF fF bcF fS bcS
  obtain ⟨Kprime, v, e, halign, B, hB, hBsmooth, hrest⟩ :=
    original_slice_joint_collar_compact_box_embedding m hm h2 w
  refine ⟨Kprime, v, e, halign, B, hB, hBsmooth, ?_⟩
  intro epsF epsS
  have hF : 0 < epsF := (collarWidth_spec fF bcF).1
  have hS : 0 < epsS := (collarWidth_spec fS bcS).1
  let _ : Fact (0 < epsF) := ⟨hF⟩
  let _ : Fact (0 < epsS) := ⟨hS⟩
  intro IF IS zeroF zeroS qF qS CF CS q N AF AS J
  obtain ⟨hJ, hfaceF, hfaceS, hseam, hend, U, hU, hseamU, hinj,
    δ, hδ, hδF, hδS, hbox⟩ := hrest
  refine ⟨hJ, hfaceF, hfaceS, hseam, hend, U, hU, hseamU, hinj,
    δ, hδ, hδF, hδS, ?_⟩
  intro Tδ
  obtain ⟨hcompact, hTU, hTembed⟩ := hbox
  refine ⟨hcompact, hTU, hTembed, ?_⟩
  intro Aδ
  let D := Circle × (ℝ × (IF × IS))
  have hu : Continuous (fun a : D => a.2.1) :=
    continuous_fst.comp continuous_snd
  have hIF : Continuous (fun a : D => a.2.2.1) :=
    continuous_fst.comp (continuous_snd.comp continuous_snd)
  have hIS : Continuous (fun a : D => a.2.2.2) :=
    continuous_snd.comp (continuous_snd.comp continuous_snd)
  have hFval : Continuous (fun a : D => a.2.2.1.val) :=
    continuous_subtype_val.comp hIF
  have hSval : Continuous (fun a : D => a.2.2.2.val) :=
    continuous_subtype_val.comp hIS
  have hlow : IsOpen {a : D | -δ < a.2.1} :=
    isOpen_lt continuous_const hu
  have hhigh : IsOpen {a : D | a.2.1 < δ} :=
    isOpen_lt hu continuous_const
  have hnormal : IsOpen {a : D | |a.2.1| < δ} := by
    have htwo : IsOpen {a : D | -δ < a.2.1 ∧ a.2.1 < δ} :=
      hlow.inter hhigh
    simpa only [abs_lt] using htwo
  have hFopen : IsOpen {a : D | a.2.2.1.val < δ} :=
    isOpen_lt hFval continuous_const
  have hSopen : IsOpen {a : D | a.2.2.2.val < δ} :=
    isOpen_lt hSval continuous_const
  have hAopen : IsOpen Aδ := by
    change IsOpen {a : D | |a.2.1| < δ ∧ a.2.2.1.val < δ ∧ a.2.2.2.val < δ}
    exact hnormal.inter (hFopen.inter hSopen)
  have hseamA : ∀ z : Circle, (z, (0, (zeroF, zeroS))) ∈ Aδ := by
    intro z
    change |(0 : ℝ)| < δ ∧ (0 : ℝ) < δ ∧ (0 : ℝ) < δ
    exact ⟨by simpa only [abs_zero] using hδ, hδ, hδ⟩
  have hAT : Aδ ⊆ Tδ := by
    intro x hx
    change |x.2.1| < δ ∧ x.2.2.1.val < δ ∧ x.2.2.2.val < δ at hx
    change |x.2.1| ≤ δ ∧ x.2.2.1.val ≤ δ ∧ x.2.2.2.val ≤ δ
    exact ⟨hx.1.le, hx.2.1.le, hx.2.2.le⟩
  exact ⟨hAopen, hseamA, hAT, isEmbedding_restrict_of_subset J hAT hTembed⟩

end KnotHolonomy.ProofExecution20261021.Task0304OriginalSliceJointCollarOpenBoxEmbedding
