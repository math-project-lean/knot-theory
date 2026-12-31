import KnotHolonomy.ProofExecution20261113.OriginalTheMeasuredChangeKeepsTheWholeOuterFrameAndItsActualFirstProjection
import KnotHolonomy.ProofExecution20261113.OriginalTheZeroLineSplitsTheMeasuredBundleInTheActualFirstCoordinate

noncomputable section
open Set Function Bundle Manifold
open scoped _root_.Topology Bundle Manifold ContDiff Matrix InnerProductSpace ComplexConjugate
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 32768
set_option synthInstance.maxHeartbeats 3000000
set_option synthInstance.maxSize 8100
set_option maxHeartbeats 45000000
open KnotHolonomy.ProofExecution20261113.OriginalTheMeasuredChangeKeepsTheWholeOuterFrameAndItsActualFirstProjection
open KnotHolonomy.ProofExecution20261113.OriginalTheZeroLineSplitsTheMeasuredBundleInTheActualFirstCoordinate

namespace KnotHolonomy.ProofExecution20261113.OriginalTheVerySameMeasuredChangeAdmitsTheActualZeroSectorAndItsNormalProjection

theorem the_very_same_measured_change_admits_the_actual_zero_sector_and_its_normal_projection :
∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S R : ASDSetup.Raw.{0} d ν omega)
    (_hF : R.bundle.AmbientFiber = S.bundle.AmbientFiber)
    (hN : R.normalReduction.neighborhood = S.normalReduction.neighborhood),
    let A := S.completion.ambientCharts
    let B := R.completion.ambientCharts
    let W := Completion.Ambient d
    let outer := Completion.outerEnd d
    let inner := Completion.innerEndMap d
    let oldBundle := @FramedSU2BundleData.bundle W _ A outer inner S.bundle
    let newBundle := @FramedSU2BundleData.bundle W _ B outer inner R.bundle
    HEq (@NativeSU2Bundle.normedFiber W _ B newBundle)
      (@NativeSU2Bundle.normedFiber W _ A oldBundle) →
    HEq (@NativeSU2Bundle.hermitianFiber W _ B newBundle)
      (@NativeSU2Bundle.hermitianFiber W _ A oldBundle) →
    HEq (@NativeSU2Bundle.totalTopology W _ B newBundle)
      (@NativeSU2Bundle.totalTopology W _ A oldBundle) →
    HEq (@NativeSU2Bundle.determinant W _ B newBundle)
      (@NativeSU2Bundle.determinant W _ A oldBundle) →
    HEq (@FramedSU2BundleData.outer W _ B outer inner R.bundle)
      (@FramedSU2BundleData.outer W _ A outer inner S.bundle) →
    HEq (@FramedSU2BundleData.inner W _ B outer inner R.bundle)
      (@FramedSU2BundleData.inner W _ A outer inner S.bundle) →
    (∀ q : R.normalReduction.neighborhood, HEq (R.normalReduction.projection q)
      (S.normalReduction.projection ⟨q.val, Eq.mp
        (congrArg (fun V : TopologicalSpace.Opens W => q.val ∈ V) hN) q.property⟩)) →
    let data := fun T : ASDSetup.Raw.{0} d ν omega =>
      let E := T.bundle
      let G := T.completion
      letI := G.ambientCharts
      letI := G.ambientManifold
      letI := E.bundle.normedFiber
      letI := E.bundle.hermitianFiber
      letI := E.bundle.realNormedFiber
      letI := E.bundle.scalarTower
      letI := E.bundle.totalTopology
      letI := E.bundle.fiberBundle
      letI := E.bundle.complexVectorBundle
      letI := E.bundle.realVectorBundle
      letI := E.bundle.smoothVectorBundle
      E.outer.baseSet = Set.univ ∧
      E.inner = E.outer ∧
      (∀ q (v w : SU2Model),
        Inner.inner ℂ (E.outer.symmL ℂ q v) (E.outer.symmL ℂ q w) = Inner.inner ℂ v w) ∧
      (∀ q (v w : SU2Model), E.bundle.determinant q
        ![E.outer.symmL ℂ q v, E.outer.symmL ℂ q w] = v 0 * w 1 - v 1 * w 0) ∧
      ∀ (q : T.normalReduction.neighborhood) (w : E.AmbientFiber q.val),
        E.outer.symmL ℂ q.val
          (((E.outer (⟨q.val, w⟩ : TotalSpace SU2Model E.AmbientFiber)).2 0) •
            EuclideanSpace.basisFun (Fin 2) ℂ 0) = T.normalReduction.projection q w
    data S → data R ∧
    (let E := R.bundle
     let G := R.completion
     letI := G.ambientCharts
     letI := G.ambientManifold
     letI := E.bundle.normedFiber
     letI := E.bundle.hermitianFiber
     letI := E.bundle.realNormedFiber
     letI := E.bundle.scalarTower
     letI := E.bundle.totalTopology
     letI := E.bundle.fiberBundle
     letI := E.bundle.complexVectorBundle
     letI := E.bundle.realVectorBundle
     letI := E.bundle.smoothVectorBundle
     ∃ (L : ASDSectors.LineSector.{0} d G (fun _ => -(0 : ℤ)))
       (e : ASDSectors.SplitBundleIso G L.toFramedLine E),
       (∀ q (w : E.AmbientFiber q), e.val q (((e.val q).symm w).1, 0) =
         E.outer.symmL ℂ q (((E.outer (⟨q, w⟩ : TotalSpace SU2Model E.AmbientFiber)).2 0) •
           EuclideanSpace.basisFun (Fin 2) ℂ 0)) ∧
       ∀ (q : R.normalReduction.neighborhood) (w : E.AmbientFiber q.val),
         e.val q.val (((e.val q.val).symm w).1, 0) = R.normalReduction.projection q w) := by
  intro K d ν omega S R hF hN A B W outer inner oldBundle newBundle
    hNorm hHerm hTop hDet hOuter hInner hProj data hS
  have hR := the_measured_change_keeps_the_whole_outer_frame_and_its_actual_first_projection
    S R hF hN hNorm hHerm hTop hDet hOuter hInner hProj hS
  refine ⟨hR, ?_⟩
  obtain ⟨L, e, he⟩ :=
    the_zero_line_splits_the_measured_bundle_in_the_actual_first_coordinate
      R.completion R.bundle hR.1 hR.2.1 hR.2.2.1 hR.2.2.2.1
  refine ⟨L, e, he, ?_⟩
  intro q w
  exact (he q.val w).trans (hR.2.2.2.2 q w)

private theorem checkedExpected :
  ∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S R : ASDSetup.Raw.{0} d ν omega)
    (_hF : R.bundle.AmbientFiber = S.bundle.AmbientFiber)
    (hN : R.normalReduction.neighborhood = S.normalReduction.neighborhood),
    let A := S.completion.ambientCharts
    let B := R.completion.ambientCharts
    let W := Completion.Ambient d
    let outer := Completion.outerEnd d
    let inner := Completion.innerEndMap d
    let oldBundle := @FramedSU2BundleData.bundle W _ A outer inner S.bundle
    let newBundle := @FramedSU2BundleData.bundle W _ B outer inner R.bundle
    HEq (@NativeSU2Bundle.normedFiber W _ B newBundle)
      (@NativeSU2Bundle.normedFiber W _ A oldBundle) →
    HEq (@NativeSU2Bundle.hermitianFiber W _ B newBundle)
      (@NativeSU2Bundle.hermitianFiber W _ A oldBundle) →
    HEq (@NativeSU2Bundle.totalTopology W _ B newBundle)
      (@NativeSU2Bundle.totalTopology W _ A oldBundle) →
    HEq (@NativeSU2Bundle.determinant W _ B newBundle)
      (@NativeSU2Bundle.determinant W _ A oldBundle) →
    HEq (@FramedSU2BundleData.outer W _ B outer inner R.bundle)
      (@FramedSU2BundleData.outer W _ A outer inner S.bundle) →
    HEq (@FramedSU2BundleData.inner W _ B outer inner R.bundle)
      (@FramedSU2BundleData.inner W _ A outer inner S.bundle) →
    (∀ q : R.normalReduction.neighborhood, HEq (R.normalReduction.projection q)
      (S.normalReduction.projection ⟨q.val, Eq.mp
        (congrArg (fun V : TopologicalSpace.Opens W => q.val ∈ V) hN) q.property⟩)) →
    let data := fun T : ASDSetup.Raw.{0} d ν omega =>
      let E := T.bundle
      let G := T.completion
      letI := G.ambientCharts
      letI := G.ambientManifold
      letI := E.bundle.normedFiber
      letI := E.bundle.hermitianFiber
      letI := E.bundle.realNormedFiber
      letI := E.bundle.scalarTower
      letI := E.bundle.totalTopology
      letI := E.bundle.fiberBundle
      letI := E.bundle.complexVectorBundle
      letI := E.bundle.realVectorBundle
      letI := E.bundle.smoothVectorBundle
      E.outer.baseSet = Set.univ ∧
      E.inner = E.outer ∧
      (∀ q (v w : SU2Model),
        Inner.inner ℂ (E.outer.symmL ℂ q v) (E.outer.symmL ℂ q w) = Inner.inner ℂ v w) ∧
      (∀ q (v w : SU2Model), E.bundle.determinant q
        ![E.outer.symmL ℂ q v, E.outer.symmL ℂ q w] = v 0 * w 1 - v 1 * w 0) ∧
      ∀ (q : T.normalReduction.neighborhood) (w : E.AmbientFiber q.val),
        E.outer.symmL ℂ q.val
          (((E.outer (⟨q.val, w⟩ : TotalSpace SU2Model E.AmbientFiber)).2 0) •
            EuclideanSpace.basisFun (Fin 2) ℂ 0) = T.normalReduction.projection q w
    data S → data R ∧
    (let E := R.bundle
     let G := R.completion
     letI := G.ambientCharts
     letI := G.ambientManifold
     letI := E.bundle.normedFiber
     letI := E.bundle.hermitianFiber
     letI := E.bundle.realNormedFiber
     letI := E.bundle.scalarTower
     letI := E.bundle.totalTopology
     letI := E.bundle.fiberBundle
     letI := E.bundle.complexVectorBundle
     letI := E.bundle.realVectorBundle
     letI := E.bundle.smoothVectorBundle
     ∃ (L : ASDSectors.LineSector.{0} d G (fun _ => -(0 : ℤ)))
       (e : ASDSectors.SplitBundleIso G L.toFramedLine E),
       (∀ q (w : E.AmbientFiber q), e.val q (((e.val q).symm w).1, 0) =
         E.outer.symmL ℂ q (((E.outer (⟨q, w⟩ : TotalSpace SU2Model E.AmbientFiber)).2 0) •
           EuclideanSpace.basisFun (Fin 2) ℂ 0)) ∧
       ∀ (q : R.normalReduction.neighborhood) (w : E.AmbientFiber q.val),
         e.val q.val (((e.val q.val).symm w).1, 0) = R.normalReduction.projection q w) := the_very_same_measured_change_admits_the_actual_zero_sector_and_its_normal_projection

end KnotHolonomy.ProofExecution20261113.OriginalTheVerySameMeasuredChangeAdmitsTheActualZeroSectorAndItsNormalProjection
