import P026TrivialityWeightedGenerators
import P026TrivialitySpecialClosed
import P026TrivialityEndCoverage
import P026TrivialityBundleRecovery
import P026NativeRoute2SmoothGlobal

/-! A global nowhere-zero smooth section of the supplied original ambient
SU2 bundle, constructed from the original geometry and bundle.  The finite
embedding, constant projection on exceptional spheres/ends, blowdown,
puncture filling, projection transport, original section recovery and
smoothing are all carried out internally. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
open Set Function Filter Bundle Manifold Topology
open scoped Topology Manifold ContDiff
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDSectors ASDReference Completion
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261025.NativeOriginalEndMetricCutoff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P026Triviality
universe u
variable {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)

/-- Absolute smooth triviality witness for the same original bundle.  No
ordinary chart is shrunk, no original bundle or connection is replaced, and
no global frame hypothesis is added. -/
theorem exists_originalAmbient_smooth_nonzero (E : FramedSU2Bundle.{u} d G) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∃ s : (q : Completion.Ambient d) → E.AmbientFiber q,
      SmoothAmbientSection E s ∧ ∀ q, s q ≠ 0 := by
  classical
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI : LocallyCompactSpace (Completion.Ambient d) :=
    ChartedSpace.locallyCompactSpace (Model 4) _
  letI (q : Completion.Ambient d) : InnerProductSpace ℝ (E.bundle.Fiber q) :=
    nativeRealInner E.bundle q
  obtain ⟨σ, hσ, _, _, hσends, hσex⟩ :=
    P026NativeRoute2.exists_nonzero_on_actualExceptionalSpheres_originalEnds G E
  let A := originalSpecialClosed d
  have hσA : ∀ q ∈ A, σ q ≠ 0 := by
    intro q hq
    rcases hq with h | h
    · exact hσends q h
    · obtain ⟨y, hy⟩ := mem_iUnion.mp h
      obtain ⟨s, rfl⟩ := hy
      exact hσex y s
  have hcover : ∀ q : Completion.Ambient d, q ∈ range (Completion.ambientCore d) ∨ q ∈ A := by
    intro q
    rcases originalAmbient_core_or_closedEnds d q with h | h
    · exact Or.inl h
    · exact Or.inr (originalSpecialClosed_ends d h)
  obtain ⟨n, S, hS, hspan, hconstant⟩ := exists_weighted_global_generators E.bundle σ hσ
    A (range (Completion.ambientCore d)) (originalSpecialClosed_isClosed d)
    (originalCore_range_isCompact d) hcover hσA
  let W := EuclideanSpace ℝ (Fin (Module.finrank ℝ SU2Model + n))
  let P : C(Completion.Ambient d, W →L[ℝ] W) :=
    ⟨originalSectionProjection S, continuousOn_univ.mp
      (originalSectionProjection_continuousOn SU2Model E.bundle.normSquare_smooth S hS univ
        (fun q _ => hspan q))⟩
  let c : W →L[ℝ] W := fixedFirstBlockProjection (Module.finrank ℝ SU2Model) n
  have hP : ∀ q w, P q (P q w) = P q w :=
    fun q w => innerFamilyProjection_idempotent (fun i => S i q) w
  have hex : ∀ (y : ActualDoublePoint d) (s : BlowupSphere),
      P (Completion.ambientCore d (globalExceptionalMap d y s)) = c := by
    intro y s
    exact hconstant _ (originalSpecialClosed_exceptional d y s)
  have hends : ∀ (b : Completion.AmbientBoundary d) (t : Completion.EndTime),
      P (Completion.endMap (Completion.AmbientBoundary d) (b, t)) = c := by
    intro b t
    exact hconstant _ (originalSpecialClosed_ends d (originalEndMap_mem_closedEnds d b t))
  let s0 : UnitS3 := unknotRepresentative 1
  let q0 : Completion.Ambient d := Completion.endMap (Completion.AmbientBoundary d)
    (Completion.innerBoundary d s0, Completion.endTimeZero)
  have hq0 : q0 ∈ A := originalSpecialClosed_ends d
    (originalEndMap_mem_closedEnds d (Completion.innerBoundary d s0) Completion.endTimeZero)
  let v : W := originalSectionEmbedding S q0 (σ q0)
  have hfixed : c v = v := by
    calc
      c v = originalSectionProjection S q0 v :=
        congrArg (fun T : W →L[ℝ] W => T v) (hconstant q0 hq0).symm
      _ = v := innerFamilyProjection_embedding (fun i => S i q0) (σ q0)
  have hv : v ≠ 0 := by
    intro hz
    apply hσA q0 hq0
    apply originalSectionEmbedding_injective S q0 (hspan q0)
    exact hz.trans (map_zero _).symm
  obtain ⟨w, hw⟩ := ambientProjection_nonzero d P hP c hex hends v hfixed hv
  have hpre : ∀ q, ∃ a : E.bundle.Fiber q, originalSectionEmbedding S q a = w q := by
    intro q
    exact (innerFamilyProjection_fixed_iff (fun i => S i q) (w q)).mp (hw q).1
  choose sectionOne hsectionOne using hpre
  have hc : Continuous (fun q => (⟨q, sectionOne q⟩ : TotalSpace SU2Model E.bundle.Fiber)) := by
    apply originalSectionEmbedding_reflects_continuity SU2Model E.bundle.normSquare_smooth S hS
      id continuous_id hspan sectionOne
    exact w.continuous.congr (fun q => (hsectionOne q).symm)
  have hnz : ∀ q, sectionOne q ≠ 0 := by
    intro q hz
    apply (hw q).2
    rw [← hsectionOne q, hz, map_zero]
  obtain ⟨s, hs, _, hnzs⟩ :=
    P026NativeRoute2.exists_smoothAmbientSection_nonzero_of_continuous G E sectionOne hc hnz
  exact ⟨s, hs, hnzs⟩

#print axioms exists_originalAmbient_smooth_nonzero
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P026Triviality
