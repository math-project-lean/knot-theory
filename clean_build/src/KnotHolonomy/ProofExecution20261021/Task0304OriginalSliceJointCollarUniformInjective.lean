import KnotHolonomy.ProofExecution20261021.Task0304OriginalSliceJointCollarLocalInjective
import KnotHolonomy.ProofExecution20261021.Task0304CompactUniformInjectivity
import Mathlib.Analysis.Complex.Circle

noncomputable section
open scoped Manifold ContDiff Topology

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 20000

universe u
namespace KnotHolonomy.ProofExecution20261021.Task0304OriginalSliceJointCollarUniformInjective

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
open Task0304OriginalSliceJointCollarLocalInjective
open Task0304CompactUniformInjectivity

theorem original_slice_joint_collar_uniform_injective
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
            IsOpen U ∧ (∀ z : Circle, (z, (0, (zeroF, zeroS))) ∈ U) ∧ Set.InjOn J U
    : Prop) := by
  classical
  intro SF FF fF bcF fS bcS
  obtain ⟨Kprime, v, e, halign, B, hB, hBsmooth, hrest⟩ :=
    original_slice_joint_collar_local_injective m hm h2 w
  refine ⟨Kprime, v, e, halign, B, hB, hBsmooth, ?_⟩
  let epsF := collarWidth fF bcF
  let epsS := collarWidth fS bcS
  let _ : Fact (0 < epsF) := ⟨(collarWidth_spec fF bcF).1⟩
  let _ : Fact (0 < epsS) := ⟨(collarWidth_spec fS bcS).1⟩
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
  let D := Circle × (ℝ × (IF × IS))
  let J : D → E4 := fun x =>
    CF x.1 x.2.2.1.val + CS x.1 x.2.2.2.val - q x.1 + x.2.1 • N x.1
  rcases hrest with ⟨hJ, hJF, hJS, hJ0, hder, hloc⟩
  have hcontinuous : Continuous J := hJ.continuous
  change ∀ z : Circle, ∃ U : Set D,
    IsOpen U ∧ (z, (0, (zeroF, zeroS))) ∈ U ∧ Set.InjOn J U at hloc
  refine ⟨hJ, hJF, hJS, hJ0, hder, ?_⟩
  have hq : ∀ z : Circle, q z = (FF.embedding (SF.boundary.map z) : E4) := by
    intro z
    calc
      q z = J (z, (0, (zeroF, zeroS))) := (hJ0 z).symm
      _ = CF z zeroF.val := hJF z zeroF
      _ = (FF.embedding (SF.boundary.map z) : E4) := by
        change (FF.embedding (curve fF bcF (qF z, 0)) : E4) = _
        rw [curve_zero]
  have hFF : Function.Injective FF.embedding := FF.embedding.isEmbedding.injective
  have hbeta : Function.Injective SF.boundary.map := SF.boundary.map.isEmbedding.injective
  have hqinj : Function.Injective q := by
    intro z z' hz
    have heq : (FF.embedding (SF.boundary.map z) : E4) =
        (FF.embedding (SF.boundary.map z') : E4) :=
      (hq z).symm.trans (hz.trans (hq z'))
    have hs : FF.embedding (SF.boundary.map z) =
        FF.embedding (SF.boundary.map z') := Subtype.ext heq
    exact hbeta (hFF hs)
  let tail : ℝ × (IF × IS) := (0, (zeroF, zeroS))
  let seam : Set D := (Set.univ : Set Circle) ×ˢ ({tail} : Set (ℝ × (IF × IS)))
  have hcompact : IsCompact seam :=
    (isCompact_univ : IsCompact (Set.univ : Set Circle)).prod
      (isCompact_singleton : IsCompact ({tail} : Set (ℝ × (IF × IS))))
  have hseaminj : Set.InjOn J seam := by
    intro x hx y hy hxy
    have hx2 : x.2 = tail := hx.2
    have hy2 : y.2 = tail := hy.2
    have hqxy : q x.1 = q y.1 := by
      calc
        q x.1 = J (x.1, tail) := (hJ0 x.1).symm
        _ = J x := congrArg J (Prod.ext rfl hx2.symm)
        _ = J y := hxy
        _ = J (y.1, tail) := congrArg J (Prod.ext rfl hy2)
        _ = q y.1 := hJ0 y.1
    exact Prod.ext (hqinj hqxy) (hx2.trans hy2.symm)
  have hlocal : ∀ x ∈ seam, ∃ U : Set D, IsOpen U ∧ x ∈ U ∧ Set.InjOn J U := by
    intro x hx
    have hx2 : x.2 = tail := hx.2
    obtain ⟨U, hU, hxU, hUi⟩ := hloc x.1
    refine ⟨U, hU, ?_, hUi⟩
    have hxs : x = (x.1, tail) := Prod.ext rfl hx2
    exact hxs.symm ▸ hxU
  obtain ⟨U, hU, hseamU, hUi⟩ :=
    compact_uniform_injective_neighborhood J hcontinuous seam hcompact hseaminj hlocal
  refine ⟨U, hU, ?_, hUi⟩
  intro z
  exact hseamU ⟨Set.mem_univ z, rfl⟩

end KnotHolonomy.ProofExecution20261021.Task0304OriginalSliceJointCollarUniformInjective
