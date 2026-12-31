import KnotHolonomy.ProofExecution20261113.OriginalTheWholeUnitLineAndItsGenuineDualGiveTheTwoComplexCoordinates
import KnotHolonomy.ProofExecution20261113.OriginalOneActualZeroSectorHasTheSameGlobalUnitFrameAtBothEnds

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
open KnotHolonomy.ProofExecution20261113.OriginalTheWholeUnitLineAndItsGenuineDualGiveTheTwoComplexCoordinates
open KnotHolonomy.ProofExecution20261113.OriginalOneActualZeroSectorHasTheSameGlobalUnitFrameAtBothEnds

namespace KnotHolonomy.ProofExecution20261113.OriginalTheZeroLineSplitsTheMeasuredBundleInTheActualFirstCoordinate

/-- The actual zero sector, in the whole outer frame of the measured bundle.
The same isomorphism gives the two end formulas and the projection identity. -/
theorem the_zero_line_splits_the_measured_bundle_in_the_actual_first_coordinate :
∀ {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d),
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ E : FramedSU2Bundle.{0} d G,
    letI := E.bundle.normedFiber
    letI := E.bundle.hermitianFiber
    letI := E.bundle.realNormedFiber
    letI := E.bundle.scalarTower
    letI := E.bundle.totalTopology
    letI := E.bundle.fiberBundle
    letI := E.bundle.complexVectorBundle
    letI := E.bundle.realVectorBundle
    letI := E.bundle.smoothVectorBundle
    E.outer.baseSet = Set.univ →
    E.inner = E.outer →
    (∀ q (v w : SU2Model), inner ℂ (E.outer.symmL ℂ q v) (E.outer.symmL ℂ q w) =
      inner ℂ v w) →
    (∀ q (v w : SU2Model), E.bundle.determinant q
      ![E.outer.symmL ℂ q v, E.outer.symmL ℂ q w] = v 0 * w 1 - v 1 * w 0) →
    ∃ (L : ASDSectors.LineSector.{0} d G (fun _ => -(0 : ℤ)))
      (e : ASDSectors.SplitBundleIso G L.toFramedLine E),
      ∀ q (w : E.AmbientFiber q), e.val q (((e.val q).symm w).1, 0) =
        E.outer.symmL ℂ q (((E.outer (⟨q, w⟩ : TotalSpace SU2Model E.AmbientFiber)).2 0) •
          EuclideanSpace.basisFun (Fin 2) ℂ 0) := by
  intro K d G E hbase hsame hunit hdet
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := E.bundle.normedFiber
  let _ := E.bundle.hermitianFiber
  let _ := E.bundle.realNormedFiber
  let _ := E.bundle.scalarTower
  let _ := E.bundle.totalTopology
  let _ := E.bundle.fiberBundle
  let _ := E.bundle.complexVectorBundle
  let _ := E.bundle.realVectorBundle
  let _ := E.bundle.smoothVectorBundle
  let _ := FiberBundle.chartedSpace (B := Completion.Ambient d) (HB := Model 4)
    (F := SU2Model) (E := E.bundle.Fiber)
  obtain ⟨A, hA⟩ := one_actual_zero_sector_has_the_same_global_unit_frame_at_both_ends G
  let L := A.toFramedLine
  let _ := L.line.normedFiber
  let _ := L.line.fiberBundle
  let _ := L.line.splitFiberBundle
  let _ := L.splitRegularity.realBundle
  let _ := L.splitRegularity.smoothBundle
  let _ := FiberBundle.chartedSpace (B := Completion.Ambient d) (HB := Model 4)
    (F := SplitModel) (E := L.line.SplitFiber)
  have hLbase : L.outer.baseSet = Set.univ := hA.1
  have hLsame : L.inner = L.outer := hA.2.1
  obtain ⟨T, _hread, hHerm, hDet, hRec, hFirst, hForward, hInverse⟩ :=
    the_whole_unit_line_and_its_genuine_dual_give_the_two_complex_coordinates G L hLbase hA.2.2
  have ho (q : Completion.Ambient d) : q ∈ E.outer.baseSet := by
    rw [hbase]
    exact Set.mem_univ _
  let F (q : Completion.Ambient d) : E.bundle.Fiber q ≃L[ℂ] SU2Model :=
    E.outer.continuousLinearEquivAt ℂ q (ho q)
  have hF (q : Completion.Ambient d) (v : SU2Model) :
      (F q).symm v = E.outer.symmL ℂ q v :=
    (E.outer.symmL_apply (R := ℂ) (ho q) v).symm
  let e (q : Completion.Ambient d) : L.line.SplitFiber q ≃L[ℂ] E.bundle.Fiber q :=
    (T q).trans (F q).symm
  have he (q : Completion.Ambient d) (v : L.line.SplitFiber q) :
      e q v = E.outer.symmL ℂ q (T q v) := hF q (T q v)
  have hs (x : TotalSpace SU2Model E.bundle.Fiber) : x ∈ E.outer.source :=
    E.outer.mem_source.mpr (ho x.proj)
  have hReadE : ContMDiff ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
      (fun x : TotalSpace SU2Model E.bundle.Fiber => (x.proj, F x.proj x.snd)) := by
    have hId : ContMDiff ((𝓡 4).prod 𝓘(ℝ, SU2Model))
        ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞ (id : TotalSpace SU2Model E.bundle.Fiber → _) :=
      contMDiff_id
    have hParts := (E.outer.contMDiff_iff (f := id) (IB := 𝓡 4)
      (IM := (𝓡 4).prod 𝓘(ℝ, SU2Model)) (n := ∞) hs).1 hId
    exact hParts.1.prodMk hParts.2
  have hLiftE : ContMDiff ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
      (fun x : Completion.Ambient d × SU2Model =>
        (⟨x.1, (F x.1).symm x.2⟩ : TotalSpace SU2Model E.bundle.Fiber)) := by
    let g := fun x : Completion.Ambient d × SU2Model =>
      (⟨x.1, (F x.1).symm x.2⟩ : TotalSpace SU2Model E.bundle.Fiber)
    have hc : (fun x => (E.outer (g x)).2) =
        (Prod.snd : Completion.Ambient d × SU2Model → SU2Model) :=
      funext fun x => (F x.1).apply_symm_apply x.2
    apply (E.outer.contMDiff_iff (f := g) (fun p => hs (g p))).2
    refine ⟨contMDiff_fst, ?_⟩
    rw [hc]
    exact contMDiff_snd
  have hFrame (q : Completion.Ambient d) (v : SU2Model) :
      e q (L.outer.symmL ℂ q (v 0), v 1 • L.outer.continuousLinearMapAt ℂ q) =
        E.outer.symmL ℂ q v := by
    rw [he, hRec]
  have hProof : ∃ iso : ASDSectors.SplitBundleIso G L E, iso.val = e := by
    refine ⟨⟨e, ?_, ?_, ?_, ?_, ?_, ?_⟩, rfl⟩
    · exact hLiftE.comp hForward
    · exact hInverse.comp hReadE
    · intro q v w
      rw [he, he, hunit, hHerm]
    · intro q v w
      rw [he, he, hdet, hDet]
    · intro p v
      exact hFrame (Completion.outerEnd d p) v
    · intro p v
      let q := Completion.innerEndMap d p
      have hli : q ∈ L.inner.baseSet := L.inner_end ⟨p, rfl⟩
      have hlo : q ∈ L.outer.baseSet := by
        rw [hLbase]
        exact Set.mem_univ _
      have hei : q ∈ E.inner.baseSet := E.inner_end ⟨p, rfl⟩
      have hl : L.inner.symmL ℂ q (v 0) = L.outer.symmL ℂ q (v 0) := by
        rw [L.inner.symmL_apply hli, L.outer.symmL_apply hlo, hLsame]
      have hd : L.inner.continuousLinearMapAt ℂ q = L.outer.continuousLinearMapAt ℂ q := by
        apply ContinuousLinearMap.ext
        intro x
        rw [L.inner.continuousLinearMapAt_apply_of_mem ℂ hli,
          L.outer.continuousLinearMapAt_apply_of_mem ℂ hlo, hLsame]
      have hr : E.inner.symmL ℂ q v = E.outer.symmL ℂ q v := by
        rw [E.inner.symmL_apply hei, E.outer.symmL_apply (ho q), hsame]
      change e q (L.inner.symmL ℂ q (v 0), v 1 • L.inner.continuousLinearMapAt ℂ q) =
        E.inner.symmL ℂ q v
      rw [hl, hd, hr]
      exact hFrame q v
  obtain ⟨iso, hiso⟩ := hProof
  refine ⟨A, iso, ?_⟩
  intro q w
  change iso.val q (((iso.val q).symm w).1, 0) =
    E.outer.symmL ℂ q ((F q w 0) • EuclideanSpace.basisFun (Fin 2) ℂ 0)
  rw [hiso, he, hFirst q ((e q).symm w)]
  have hc : T q ((e q).symm w) = F q w :=
    (T q).apply_symm_apply (F q w)
  rw [hc]

private theorem checkedExpected :
  ∀ {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d),
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ E : FramedSU2Bundle.{0} d G,
    letI := E.bundle.normedFiber
    letI := E.bundle.hermitianFiber
    letI := E.bundle.realNormedFiber
    letI := E.bundle.scalarTower
    letI := E.bundle.totalTopology
    letI := E.bundle.fiberBundle
    letI := E.bundle.complexVectorBundle
    letI := E.bundle.realVectorBundle
    letI := E.bundle.smoothVectorBundle
    E.outer.baseSet = Set.univ →
    E.inner = E.outer →
    (∀ q (v w : SU2Model), inner ℂ (E.outer.symmL ℂ q v) (E.outer.symmL ℂ q w) =
      inner ℂ v w) →
    (∀ q (v w : SU2Model), E.bundle.determinant q
      ![E.outer.symmL ℂ q v, E.outer.symmL ℂ q w] = v 0 * w 1 - v 1 * w 0) →
    ∃ (L : ASDSectors.LineSector.{0} d G (fun _ => -(0 : ℤ)))
      (e : ASDSectors.SplitBundleIso G L.toFramedLine E),
      ∀ q (w : E.AmbientFiber q), e.val q (((e.val q).symm w).1, 0) =
        E.outer.symmL ℂ q (((E.outer (⟨q, w⟩ : TotalSpace SU2Model E.AmbientFiber)).2 0) •
          EuclideanSpace.basisFun (Fin 2) ℂ 0) := the_zero_line_splits_the_measured_bundle_in_the_actual_first_coordinate

end KnotHolonomy.ProofExecution20261113.OriginalTheZeroLineSplitsTheMeasuredBundleInTheActualFirstCoordinate
